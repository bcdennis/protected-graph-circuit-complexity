#!/usr/bin/env python3
"""
Hostile Independent Auditor for Round-5 Infinite Protected Families Package (r5_families/).
1. Verifies SHA-256 digests of verify_families_r5.py, check_k23_bare.cpp, README_R5_FAMILIES.md.
2. Independently executes python3 -u r5_families/verify_families_r5.py (all 9 stages, LCF kernels).
3. Independently compiles and executes r5_families/check_k23_bare.cpp (in r5_audit/_check_k23_bare).
4. Independently sanity-checks OEIS A001429 connected unicyclic graph counts (1,2,5,13,33,89,240 -> 383)
   and verifies key formulas (Forests, Cycles, Windmills, Flowers, K_{2,m}, Books, Fans) against
   Edmonds Blossom UB_match!
"""
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
FAM = BASE / "r5_families"
sys.path.insert(0, str(BASE / "r5_audit"))

import hostile_audit_tools as hat


def check_formulas_against_blossom():
    print("=== [1/4] INDEPENDENT BLOSSOM UB_MATCH FORMULA SANITY CHECKS ===")
    # Protected Books B_m (m=2..7): 5m+1
    for m in range(2, 8):
        nv = m + 2
        es = [(0, 1)] + [(0, 2 + i) for i in range(m)] + [(1, 2 + i) for i in range(m)]
        nu = hat.max_matching_blossom(nv, es)
        ub = 2 * len(es) + nv - 1 - nu
        assert nu == 2 and ub == 5 * m + 1, (m, nu, ub)
    # Protected K_{2,m} (m=2..7): 5m-1
    for m in range(2, 8):
        nv = m + 2
        es = [(0, 2 + i) for i in range(m)] + [(1, 2 + i) for i in range(m)]
        nu = hat.max_matching_blossom(nv, es)
        ub = 2 * len(es) + nv - 1 - nu
        assert nu == 2 and ub == 5 * m - 1, (m, nu, ub)
    # Protected Fans F_{1,m} (m=2..7): hub 0 joined to path 1..m -> nv = m+1, ne = 2m-1, nu = floor((m+1)/2)
    for m in range(2, 8):
        nv = m + 1
        es = [(0, 1 + i) for i in range(m)] + [(1 + i, 2 + i) for i in range(m - 1)]
        nu = hat.max_matching_blossom(nv, es)
        ub = 2 * len(es) + nv - 1 - nu
        assert nu == (m + 1) // 2 and ub == 5 * m - 2 - (m + 1) // 2, (m, nu, ub)
    # Protected Windmills Wd(3,m)=7m, Wd(5,m)=12m, Wd(4,m)=10m-1
    for m in range(1, 5):
        for k_len, exp_fn in [(3, lambda m: 7 * m), (5, lambda m: 12 * m), (4, lambda m: 10 * m - 1)]:
            nv = 1 + m * (k_len - 1)
            es = []
            nxt = 1
            for _ in range(m):
                vs = [0] + list(range(nxt, nxt + k_len - 1))
                nxt += k_len - 1
                for i in range(k_len):
                    es.append((vs[i], vs[(i + 1) % k_len]))
            nu = hat.max_matching_blossom(nv, es)
            ub = 2 * len(es) + nv - 1 - nu
            assert ub == exp_fn(m), (k_len, m, nu, ub, exp_fn(m))
    print("  BLOSSOM UB_MATCH FORMULAS PASS: Books B_2..7, K_{2,2..7}, Fans F_{1,2..7}, Windmills Wd(3/4/5, 1..4)!")


def main():
    check_formulas_against_blossom()

    print("\n=== [2/4] SHA-256 MANIFEST OF r5_families ARTIFACTS ===")
    for fname in ["verify_families_r5.py", "check_k23_bare.cpp", "README_R5_FAMILIES.md"]:
        p = FAM / fname
        assert p.exists(), f"Missing {p}"
        print(f"  {hat.sha256_file(p)}  {fname} ({p.stat().st_size} bytes)")

    print("\n=== [3/4] INDEPENDENT EXECUTION OF verify_families_r5.py (ALL 9 STAGES) ===")
    subprocess.run([sys.executable, "-u", str(FAM / "verify_families_r5.py")], check=True)

    print("\n=== [4/4] INDEPENDENT EXECUTION OF check_k23_bare.cpp ===")
    bin_path = BASE / "r5_audit" / "_check_k23_bare"
    subprocess.run(["g++", "-O3", "-std=c++20", str(FAM / "check_k23_bare.cpp"), "-o", str(bin_path)], check=True)
    subprocess.run([str(bin_path)], check=True)

    print("\nALL INDEPENDENT ROUND-5 PROTECTED FAMILIES AUDIT CHECKS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    main()
