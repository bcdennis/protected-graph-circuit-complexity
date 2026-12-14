from pathlib import Path
#!/usr/bin/env python3
"""
Hostile Independent Audit of @q3-sat-killer Package 3 (Exact Non-Monotone FC U_2 LRAT Proofs)
& Package 4 (Sharp Bare delta>=2 Ratio Theorems):
  1. Verifies all 4 base_lb/*.jsonl certs via UNMODIFIED Round-4 verify_cert_v4.py + exact graph iso.
  2. Runs planted-circuit SAT calibration of build_factored_fc_cnf (exact UBs + 100 random 4v/5v FC).
  3. Compiles emit_lrat_fc.cpp and emits all 33 FC LRAT proofs (9 C_6 + 9 K_{2,3} + 15 F3_bare)
     unless --skip-emit is passed (and proofs already exist).
  4. Independently verifies all 33 trimmed FC LRAT proofs via pure-Python verify_lrat_fc_exact.py
     (zero C++ in TCB!).
  5. Verifies verify_bare_delta2_theorems.py (76/76 delta>=2 |V|<=6 + all 2^|E| UB circuits).
  6. Records exact SHA-256 digests of all scripts, base_lb certs, and emitted LRAT bundle.
"""
import argparse
import hashlib
import os
import subprocess
import sys
import time

SCRATCH = str(Path(__file__).resolve().parent.parent)
R5_Q3 = os.path.join(SCRATCH, "r5_q3")
R5_AUDIT = os.path.join(SCRATCH, "r5_audit")

sys.path.insert(0, SCRATCH)
sys.path.insert(0, R5_AUDIT)
sys.path.insert(0, R5_Q3)

import verify_cert_v4 as v4
from hostile_audit_tools import build_graph_cnf, normalize_cnf, cnf_find_isomorphism, sha256_file
import audit_pkg34_check as calib


def verify_base_lb_v4():
    print("=== [1/5] UNMODIFIED ROUND-4 verify_cert_v4.py CHECK ON r5_q3/base_lb/*.jsonl ===")
    specs = [
        ("c6_bare_fc_7.jsonl", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)], 7),
        ("k4_bare_fc_8.jsonl", 4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], 8),
        ("k23_bare_fc_8.jsonl", 5, [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)], 8),
        ("f3_bare_fc_9.jsonl", 6, [(0,1),(2,3),(4,5),(0,2),(2,4),(1,3),(3,5)], 9),
    ]
    import json
    for fn, nv, edges, min_tgt in specs:
        p = os.path.join(R5_Q3, "base_lb", fn)
        with open(p) as fh:
            hdr = json.loads(fh.readline())
        assert hdr["mode"] == "free_complement", f"{fn}: mode != free_complement"
        assert hdr["target"] >= min_tgt, f"{fn}: target < {min_tgt}"
        gcnf = build_graph_cnf(nv, edges)
        rcnf = normalize_cnf(hdr["root_clauses"])
        mp = cnf_find_isomorphism(rcnf, gcnf)
        assert mp is not None, f"{fn}: graph-CNF isomorphism failed"
        v4.verify_certificate(p)
        print(f"  base_lb/{fn:24s} sha256={sha256_file(p)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lrat-dir", default=os.path.join(R5_AUDIT, "lrat_fc_r5"))
    ap.add_argument("--skip-emit", action="store_true")
    ap.add_argument("--threads", type=int, default=8)
    args = ap.parse_args()

    t0 = time.time()
    verify_base_lb_v4()

    print("\n=== [2/5] PLANTED-CIRCUIT SAT CALIBRATION (FC U_2) ===")
    calib.test_planted_fc_calibration()

    lrat_dir = args.lrat_dir
    os.makedirs(lrat_dir, exist_ok=True)
    if not args.skip_emit:
        print(f"\n=== [3/5] COMPILING & EMITTING ALL 33 FC LRAT PROOFS (9+9+15) INTO {lrat_dir} ===")
        bin_path = os.path.join(R5_AUDIT, "emit_lrat_fc_bin")
        subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++20",
             os.path.join(R5_Q3, "emit_lrat_fc.cpp"), "-o", bin_path],
            check=True,
        )
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = str(args.threads)
        subprocess.run([bin_path, lrat_dir], check=True, env=env)
    else:
        print(f"\n=== [3/5] SKIPPING EMISSION (--skip-emit); USING EXISTING {lrat_dir} ===")

    print("\n=== [4/5] INDEPENDENT PURE-PYTHON VERIFICATION OF ALL 33 FC LRAT PROOFS ===")
    subprocess.run(
        ["python3", os.path.join(R5_Q3, "verify_lrat_fc_exact.py"), lrat_dir],
        check=True,
    )

    # Compute exact file count, size, and bundle SHA-256 over all 33 .vecs + 33 .lrat files
    expected = (
        [f"c6_fc_g7_orb{i}" for i in range(9)] +
        [f"k23_fc_g8_orb{i}" for i in range(9)] +
        [f"f3_fc_g9_orb{i}" for i in range(15)]
    )
    h = hashlib.sha256()
    tot_bytes = 0
    for stem in expected:
        for ext in (".vecs", ".lrat"):
            fp = os.path.join(lrat_dir, stem + ext)
            assert os.path.isfile(fp), f"Missing {fp}"
            sz = os.path.getsize(fp)
            tot_bytes += sz
            fh_dig = sha256_file(fp)
            h.update(f"{stem}{ext} {sz} {fh_dig}\n".encode())
    print(f"\n  ALL 33 FC LRAT + 33 VECS FILES VERIFIED: {tot_bytes:,} bytes, bundle_sha256={h.hexdigest()}")

    print("\n=== [5/5] SHARP BARE DELTA>=2 RATIO THEOREMS + SHA-256 MANIFEST ===")
    subprocess.run(["python3", os.path.join(R5_Q3, "verify_bare_delta2_theorems.py")], check=True)
    for fn in ["README.md", "LRAT_FC_EXACT_PROOF.md", "LRAT_MON_EXACT_PROOF.md",
               "emit_lrat_fc.cpp", "verify_lrat_fc_exact.py", "verify_lrat_mon_exact.py",
               "BARE_DELTA2_RATIO_THEOREMS.md", "verify_bare_delta2_theorems.py"]:
        p = os.path.join(R5_Q3, fn)
        print(f"  r5_q3/{fn:32s} {sha256_file(p)}")

    print(f"\nALL PKG 3 & PKG 4 HOSTILE AUDIT CHECKS PASSED IN {time.time() - t0:.1f}s!")


if __name__ == "__main__":
    main()
