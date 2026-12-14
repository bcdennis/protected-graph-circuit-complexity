#!/usr/bin/env python3
"""
Hostile Independent Certificate Auditor for R34 Round-5.
1. Runs Round-4's verify_cert_v4.py on each certificate.
2. Independently checks graph-to-CNF exact isomorphism against hostile_audit_tools.py
   for known ladder / graph families (preventing any graph encoding mistake!).
3. Records exact lines, declarations, FG cases, rule counts, and SHA-256 digests.
"""
import glob
import importlib.util
import json
import os
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "r5_audit"))
sys.path.insert(0, str(BASE))

import hostile_audit_tools as hat
import verify_cert_v4 as v4


def build_known_ladders():
    known = {}
    for k in range(2, 10):
        for kind, prefix in [
            ("F", f"F_{k}"),
            ("P", f"P_{k}"),
            ("Q", f"Q_{k}"),
            ("DQ_same", f"DQ_same({k})"),
            ("DQ_opp", f"DQ_opp({k})"),
            ("DDQ_good", f"DDQ_good({k})"),
        ]:
            nv, es, prot, cnf, ub, nu = hat.build_ladder_family(kind, k)
            known[prefix] = (nv, len(es), len(prot), len(hat.ess_vars(cnf)), len(cnf), ub, nu, cnf)
    return known


def audit_directory(dir_path):
    p = Path(dir_path)
    if not p.exists():
        print(f"[SKIP] Directory does not exist: {dir_path}")
        print(f"  Existing r5* entries in {BASE}:", sorted(x.name for x in BASE.glob("r5*")))
        print(f"  Recent entries in {BASE}:", sorted(x.name for x in BASE.iterdir())[-30:])
        return
    certs = sorted(p.rglob("*.jsonl"))
    print(f"=== AUDITING {len(certs)} CERTIFICATES IN {dir_path} ===")
    known = build_known_ladders()

    for cpath in certs:
        sha = hat.sha256_file(cpath)
        with open(cpath, "r") as fp:
            lines = [ln for ln in fp if ln.strip()]
        header = json.loads(lines[0])
        root_cnf = hat.normalize_cnf(header["root_clauses"])
        n_vars = len(hat.ess_vars(root_cnf))
        n_cl = len(root_cnf)

        print(f"\n--- {cpath.name} ---")
        print(f"  Name:   {header.get('name', '?')}")
        print(f"  Mode:   {header.get('mode', '?')}, Target: {header.get('target', '?')}, Lines: {len(lines)}, Vars: {n_vars}, Clauses: {n_cl}")
        print(f"  SHA256: {sha}")

        # 1. Full independent v4 proof check
        v4.verify_certificate(str(cpath))

        # 2. Independent graph-to-CNF exact isomorphism check against ladder library
        matched = []
        for label, (nv, ne, nprot, kv, kcl, ub, nu, kcnf) in known.items():
            if kv == n_vars and kcl == n_cl:
                perm = hat.cnf_find_isomorphism(root_cnf, kcnf)
                if perm is not None:
                    matched.append((label, ub, nu))
        if matched:
            for label, ub, nu in matched:
                tight = "EXACT TIGHT (LB == UB_match)" if header["target"] == ub else f"target={header['target']} vs UB_match={ub}"
                print(f"  ISO MATCH: {label} (nu={nu}, UB_match={ub}) -> {tight}")
                assert header["target"] <= ub, f"IMPOSSIBLE! Cert target {header['target']} > UB_match {ub} for {label}!"
        else:
            print(f"  ISO MATCH: (not in standard F/P/Q/DQ/DDQ k=2..9 library; check graph manually!)")


if __name__ == "__main__":
    targets = sys.argv[1:] if len(sys.argv) > 1 else [str(BASE / "r5_f7")]
    for t in targets:
        audit_directory(t)
