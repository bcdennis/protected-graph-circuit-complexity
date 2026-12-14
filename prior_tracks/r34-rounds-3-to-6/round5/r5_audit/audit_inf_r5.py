#!/usr/bin/env python3
"""
Hostile Independent Auditor for Round-5 Infinite Monotone Ladder Theorem (r5_inf/).
Checks:
  1. Unmodified Round-4 verify_cert_v4.py on base_f2_9.jsonl, base_q2_11.jsonl, base_ddq2_13.jsonl
  2. Independent graph-to-CNF exact isomorphism + Blossom nu/UB_match via hostile_audit_tools.py
  3. Independent execution of verify_monotone_inf_ladder.py (all 5 stages)
  4. Independent execution of falsify_monotone_prefix_cone.py (105,000 circuits)
  5. Full SHA-256 manifest of all r5_inf artifacts.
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


def main():
    print("=== [1/4] INDEPENDENT BASE-CASE v4 + GRAPH-ISO + BLOSSOM CHECK ===")
    base_specs = [
        ("base_f2_9.jsonl", "F", 2, 9),
        ("base_q2_11.jsonl", "Q", 2, 11),
        ("base_ddq2_13.jsonl", "DDQ_good", 2, 13),
    ]
    for fname, kind, k, exp_lb in base_specs:
        p = INF / fname
        assert p.exists(), f"Missing {p}"
        v4.verify_certificate(str(p))
        hdr = json.loads(p.read_text().splitlines()[0])
        rcnf = hat.normalize_cnf(hdr["root_clauses"])
        nv, es, prot, kcnf, ub, nu = hat.build_ladder_family(kind, k)
        perm = hat.cnf_find_isomorphism(rcnf, kcnf)
        assert perm is not None, f"Graph isomorphism FAILED for {fname} vs {kind}({k})!"
        assert hdr["target"] == exp_lb == ub, f"Target {hdr['target']} != expected {exp_lb} / UB {ub}"
        print(f"  ISO + v4 + UB PASS: {fname} == {kind}({k}) (nu={nu}, UB={ub}, sha256={hat.sha256_file(p)})")

    print("\n=== [2/4] INDEPENDENT CHECK OF verify_monotone_inf_ladder.py ===")
    subprocess.run([sys.executable, str(INF / "verify_monotone_inf_ladder.py")], check=True)

    print("\n=== [3/4] INDEPENDENT CHECK OF falsify_monotone_prefix_cone.py ===")
    subprocess.run([sys.executable, str(INF / "falsify_monotone_prefix_cone.py")], check=True)

    print("\n=== [4/4] SHA-256 MANIFEST OF r5_inf ARTIFACTS ===")
    for fname in [
        "MONOTONE_INF_LADDER_PROOF.md",
        "base_f2_9.jsonl",
        "base_q2_11.jsonl",
        "base_ddq2_13.jsonl",
        "monotone_inf_sym.jsonl",
        "verify_monotone_inf_ladder.py",
        "falsify_monotone_prefix_cone.py",
    ]:
        p = INF / fname
        if p.exists():
            print(f"  {hat.sha256_file(p)}  {fname} ({p.stat().st_size} bytes)")

    print("\nALL INDEPENDENT INFINITE MONOTONE LADDER AUDIT CHECKS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    main()
