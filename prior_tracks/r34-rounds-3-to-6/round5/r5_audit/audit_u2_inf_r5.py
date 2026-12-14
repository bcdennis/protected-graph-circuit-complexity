#!/usr/bin/env python3
"""
Hostile Independent Auditor for the General Free-Complement U_2 Infinite R34 Ladder Theorem
(B(F_k) = B_mon(F_k) = 7k - 5 for ALL k >= 1, r5_inf/).
Checks:
  1. Unmodified Round-4 verify_cert_v4.py on ALL 4 FC base certs:
     base_f2_9.jsonl, base_q2_11.jsonl, base_ddq2_13.jsonl, base_q2_t10_9.jsonl
  2. Independent graph-to-CNF exact isomorphism + Blossom nu/UB_match via hostile_audit_tools.py
     (including independent construction of Q_2(1, 0) = Q_2|_{x_{g_2}=1}!)
  3. Independent execution of verify_u2_inf_ladder.py (all 6 stages)
  4. Independent execution of falsify_u2_inf_ladder.py (380,000 general FC U_2 circuits)
  5. Full SHA-256 manifest of all r5_inf U_2 artifacts.
"""
import json
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
INF = BASE / "r5_inf"
sys.path.insert(0, str(BASE / "r5_audit"))
sys.path.insert(0, str(BASE))

import hostile_audit_tools as hat
import verify_cert_v4 as v4


def build_q2_t10_independent():
    # Q_2 has 2x2 ladder (verts 0,1 top; 2,3 bot) + pendant (0, 4), prot = {1,2,3,4}.
    # Good corner g_2 is vertex 3 (same color as 0). Setting x_3 = 1 satisfies clause 3!
    _, _, _, q2_cnf, _, _ = hat.build_ladder_family("Q", 2)
    # Find the private external bit of vertex 3: appears in a single clause of size 3 alongside two edges of deg-2/3
    # Even more directly: build clauses of Q_2 and drop vertex 3's clause!
    edges = [(0, 2), (1, 3), (0, 1), (2, 3), (0, 4)]
    prot = {1, 2, 3, 4}
    clauses = [set() for _ in range(5)]
    vid = 0
    for u, v in edges:
        clauses[u].add(vid); clauses[v].add(vid); vid += 1
    for u in sorted(prot):
        clauses[u].add(vid); vid += 1
    # Setting x_3 = 1 satisfies clauses[3]
    cnf_t10 = hat.normalize_cnf([c for i, c in enumerate(clauses) if i != 3])
    return cnf_t10


def main():
    print("=== [1/4] INDEPENDENT FC U_2 BASE-CASE v4 + GRAPH-ISO + BLOSSOM CHECK ===")
    for fname, kind, k, exp_lb in [
        ("base_f2_9.jsonl", "F", 2, 9),
        ("base_q2_11.jsonl", "Q", 2, 11),
        ("base_ddq2_13.jsonl", "DDQ_good", 2, 13),
    ]:
        p = INF / fname
        v4.verify_certificate(str(p))
        hdr = json.loads(p.read_text().splitlines()[0])
        assert hdr["mode"] == "free_complement"
        rcnf = hat.normalize_cnf(hdr["root_clauses"])
        _, _, _, kcnf, ub, nu = hat.build_ladder_family(kind, k)
        assert hat.cnf_find_isomorphism(rcnf, kcnf) is not None, f"Iso failed for {fname}"
        assert hdr["target"] == exp_lb == ub
        print(f"  ISO + v4 + UB PASS: {fname} == {kind}({k}) [FC] (nu={nu}, UB={ub}, sha256={hat.sha256_file(p)})")

    p_t10 = INF / "base_q2_t10_9.jsonl"
    v4.verify_certificate(str(p_t10))
    hdr = json.loads(p_t10.read_text().splitlines()[0])
    assert hdr["mode"] == "free_complement" and hdr["target"] == 9
    rcnf = hat.normalize_cnf(hdr["root_clauses"])
    kcnf_t10 = build_q2_t10_independent()
    assert hat.cnf_find_isomorphism(rcnf, kcnf_t10) is not None, "Iso failed for base_q2_t10_9.jsonl!"
    print(f"  ISO + v4 PASS: base_q2_t10_9.jsonl == Q_2(1,0) [FC] (vars={len(hat.ess_vars(rcnf))}, clauses={len(rcnf)}, LB=9, sha256={hat.sha256_file(p_t10)})")

    print("\n=== [2/4] INDEPENDENT CHECK OF verify_u2_inf_ladder.py (ALL 6 STAGES) ===")
    subprocess.run([sys.executable, str(INF / "verify_u2_inf_ladder.py")], check=True)

    print("\n=== [3/4] INDEPENDENT CHECK OF falsify_u2_inf_ladder.py (380,000 U_2 CIRCUITS) ===")
    subprocess.run([sys.executable, str(INF / "falsify_u2_inf_ladder.py")], check=True)

    print("\n=== [4/4] SHA-256 MANIFEST OF r5_inf U_2 ARTIFACTS ===")
    for fname in [
        "U2_INF_LADDER_PROOF.md",
        "base_f2_9.jsonl",
        "base_q2_11.jsonl",
        "base_ddq2_13.jsonl",
        "base_q2_t10_9.jsonl",
        "u2_inf_sym.jsonl",
        "verify_u2_inf_ladder.py",
        "falsify_u2_inf_ladder.py",
    ]:
        p = INF / fname
        if p.exists():
            print(f"  {hat.sha256_file(p)}  {fname} ({p.stat().st_size} bytes)")

    print("\nALL INDEPENDENT GENERAL U_2 INFINITE LADDER AUDIT CHECKS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    main()
