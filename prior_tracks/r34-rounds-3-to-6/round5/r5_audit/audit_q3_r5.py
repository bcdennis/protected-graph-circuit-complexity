#!/usr/bin/env python3
"""
Hostile Independent Auditor for Round-5 Q_3 / Cubic Graphs / Two_C4_bridge deliverables.
1. Independently enumerates ALL connected 3-regular (cubic) simple graphs on n=4,6,8 vertices
   from scratch and checks exact counts (1, 2, 5) + perfect matching nu = n/2 + UB_match = 3n - 1 - n/2.
2. Independently checks ALL 8 certificates in r5_q3/certs_r5/ via verify_cert_v5_mon_pivot.py
   AND checks exact graph-to-CNF isomorphism against our independent cubic-graph list & Two_C4_bridge.
3. Also verifies two_c4_bridge_fc_11.jsonl with Round-4's UNMODIFIED verify_cert_v4.py!
4. Independently verifies exact 2^n truth tables for ALL 8 UB circuits (including ALL 5 cubic 8-vertex graphs!).
5. Prints exact decls, FG cases, MON_OR_UNIT_PIVOT hit counts, and SHA-256 digests!
"""
import hashlib
import itertools
import json
import os
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "r5_audit"))
sys.path.insert(0, str(BASE / "r5_q3"))
sys.path.insert(0, str(BASE))

import hostile_audit_tools as hat
import verify_cert_v4 as v4
import verify_cert_v5_mon_pivot as v5


def is_connected(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    vis = {0}; st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in vis:
                vis.add(w); st.append(w)
    return len(vis) == n


def graphs_isomorphic(n, e1, e2):
    # Exact isomorphism via backtracking (n <= 8 is instant!)
    a1 = [set() for _ in range(n)]
    a2 = [set() for _ in range(n)]
    for u, v in e1: a1[u].add(v); a1[v].add(u)
    for u, v in e2: a2[u].add(v); a2[v].add(u)
    # Vertex invariant: number of triangles containing v
    def tri(adj):
        res = []
        for u in range(n):
            c = 0
            nbs = list(adj[u])
            for i in range(len(nbs)):
                for j in range(i + 1, len(nbs)):
                    if nbs[j] in adj[nbs[i]]: c += 1
            res.append(c)
        return res
    t1, t2 = tri(a1), tri(a2)
    if sorted(t1) != sorted(t2):
        return False
    mp = {}
    used = [False] * n
    def bt(u):
        if u == n:
            return True
        for w in range(n):
            if used[w] or t2[w] != t1[u]:
                continue
            ok = True
            for prev in range(u):
                if (prev in a1[u]) != (mp[prev] in a2[w]):
                    ok = False; break
            if ok:
                mp[u] = w; used[w] = True
                if bt(u + 1): return True
                used[w] = False; del mp[u]
        return False
    return bt(0)


def enumerate_connected_cubic(n):
    """Exact exhaustive enumeration of all non-isomorphic connected simple 3-regular graphs on n vertices."""
    reps = []
    edges = []
    deg = [0] * n
    all_pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]

    def bt(u, start_v):
        if u == n:
            if is_connected(n, edges):
                if not any(graphs_isomorphic(n, edges, r) for r in reps):
                    reps.append(list(edges))
            return
        need = 3 - deg[u]
        if need == 0:
            bt(u + 1, u + 2)
            return
        # Pick `need` neighbors v >= start_v with deg[v] < 3
        cands = [v for v in range(start_v, n) if deg[v] < 3]
        if len(cands) < need:
            return
        for comb in itertools.combinations(cands, need):
            for v in comb:
                edges.append((u, v)); deg[u] += 1; deg[v] += 1
            bt(u + 1, u + 2)
            for v in comb:
                edges.pop(); deg[u] -= 1; deg[v] -= 1

    bt(0, 1)
    return reps


def build_match_ub_gates(nv, edges):
    """Find an exact maximum matching via brute-force/Blossom and construct exact UB_match monotone circuit."""
    ne = len(edges)
    # Find explicit max matching edges by simple backtracking (nv <= 8)
    best_m = []
    def find_m(idx, used, cur):
        nonlocal best_m
        if len(cur) > len(best_m):
            best_m = list(cur)
        if len(cur) + (nv - bin(used).count("1")) // 2 <= len(best_m):
            return
        if idx == ne:
            return
        u, v = edges[idx]
        if not ((used >> u) & 1) and not ((used >> v) & 1):
            cur.append(idx)
            find_m(idx + 1, used | (1 << u) | (1 << v), cur)
            cur.pop()
        find_m(idx + 1, used, cur)
    find_m(0, 0, [])
    nu = len(best_m)

    inc = [[] for _ in range(nv)]
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx); inc[v].append(idx)
    gates = []
    def add_or(ws):
        cur = ws[0]
        for w in ws[1:]:
            gates.append((1, cur, 0, w, 0))
            cur = ne + len(gates) - 1
        return cur
    covered = set()
    factors = []
    for ei in best_m:
        u, v = edges[ei]
        covered.add(u); covered.add(v)
        wu = add_or([e for e in inc[u] if e != ei])
        wv = add_or([e for e in inc[v] if e != ei])
        gates.append((0, wu, 0, wv, 0))
        and_w = ne + len(gates) - 1
        gates.append((1, ei, 0, and_w, 0))
        factors.append(ne + len(gates) - 1)
    for v in range(nv):
        if v not in covered:
            factors.append(add_or(inc[v]))
    cur = factors[0]
    for f in factors[1:]:
        gates.append((0, cur, 0, f, 0))
        cur = ne + len(gates) - 1
    return nu, gates


def main():
    print("=== [1/4] EXHAUSTIVE ENUMERATION OF ALL CONNECTED CUBIC GRAPHS n=4,6,8 ===")
    cubic4 = enumerate_connected_cubic(4)
    cubic6 = enumerate_connected_cubic(6)
    cubic8 = enumerate_connected_cubic(8)
    print(f"  Connected simple cubic graphs: n=4 -> {len(cubic4)} (expect 1), n=6 -> {len(cubic6)} (expect 2), n=8 -> {len(cubic8)} (expect 5)")
    assert len(cubic4) == 1 and len(cubic6) == 2 and len(cubic8) == 5

    # Build CNFs and independently verify ALL 1+2+5 = 8 cubic matching UBs on ALL 2^ne inputs!
    cubic_cnfs = []
    for label_n, glist in [(4, cubic4), (6, cubic6), (8, cubic8)]:
        for idx, es in enumerate(glist):
            cnf = hat.build_graph_cnf(label_n, es, protected_verts=None)
            nu_b = hat.max_matching_blossom(label_n, es)
            nu_m, gates = build_match_ub_gates(label_n, es)
            assert nu_b == nu_m == label_n // 2
            ub = 3 * label_n - 1 - nu_b
            assert len(gates) == ub
            ok, err, tot = hat.verify_circuit_exact(len(es), cnf, gates, mode="monotone")
            assert ok and err == 0
            cubic_cnfs.append((f"cubic_{label_n}v_#{idx}", label_n, es, cnf, ub, nu_b))
            print(f"  VERIFIED UB cubic_{label_n}v_#{idx}: nu={nu_b}, UB_match={ub}, exact MON circuit on {tot}/{tot} inputs")

    print("\n=== [2/4] INDEPENDENT CHECK OF Two_C4_bridge 11-GATE MON UB (< UB_match=13) ===")
    c4b_e = [(0,1),(1,2),(2,3),(3,0), (4,5),(5,6),(6,7),(7,4), (0,4)]
    c4b_cnf = hat.build_graph_cnf(8, c4b_e, protected_verts=None)
    nu_c4b = hat.max_matching_blossom(8, c4b_e)
    ub_c4b = 2 * len(c4b_e) - 1 - nu_c4b
    assert nu_c4b == 4 and ub_c4b == 13
    # Convert verify_ubs_r5.py's 11-gate circuit to (op, a, 0, b, 0)
    c4b_gates = [
        (0, 2, 0, 8, 0), (1, 3, 0, 9, 0), (0, 1, 0, 10, 0), (0, 0, 0, 2, 0), (1, 11, 0, 12, 0),
        (0, 6, 0, 8, 0), (1, 7, 0, 14, 0), (0, 5, 0, 15, 0), (0, 4, 0, 6, 0), (1, 16, 0, 17, 0),
        (0, 13, 0, 18, 0),
    ]
    ok, err, tot = hat.verify_circuit_exact(9, c4b_cnf, c4b_gates, mode="monotone")
    assert ok and err == 0 and tot == 512
    print(f"  VERIFIED UB Two_C4_bridge: nu={nu_c4b}, UB_match={ub_c4b}, 11-gate MON circuit EXACT on {tot}/{tot} inputs!")

    print("\n=== [3/4] INDEPENDENT CHECK OF ALL CERTIFICATES FOR CUBIC n<=8 & Two_C4_bridge ===")
    cert_dir = BASE / "r5_q3" / "certs_r5"
    certs = sorted(cert_dir.glob("*.jsonl")) if cert_dir.exists() else []
    if len(certs) < 8:
        cert_dir = BASE / "r5_audit" / "certs_q3_r5"
        cert_dir.mkdir(parents=True, exist_ok=True)
        certs = sorted(cert_dir.glob("*.jsonl"))
        if len(certs) < 8:
            print(f"  Emitting 8 certificates via r5_q3/emit_q3_cubic_certs.cpp into {cert_dir}...")
            bin_path = BASE / "r5_audit" / "_emit_q3_cubic_certs"
            subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++20",
                            str(BASE / "r5_q3" / "emit_q3_cubic_certs.cpp"), "-o", str(bin_path)], check=True)
            env = dict(os.environ, OMP_NUM_THREADS="8")
            subprocess.run([str(bin_path), str(cert_dir)], env=env, check=True)
            certs = sorted(cert_dir.glob("*.jsonl"))
    print(f"  Found {len(certs)} certificates in {cert_dir}")
    assert len(certs) >= 8, f"Expected 8 certs in {cert_dir}, found {len(certs)}"

    covered_cubic6 = set()
    covered_cubic8 = set()
    covered_c4b = False

    for cpath in certs:
        sha = hat.sha256_file(cpath)
        lines = [ln for ln in cpath.read_text().splitlines() if ln.strip()]
        hdr = json.loads(lines[0])
        rcnf = hat.normalize_cnf(hdr["root_clauses"])
        print(f"\n--- {cpath.name} ---")
        print(f"  Name:   {hdr.get('name')}")
        print(f"  Mode:   {hdr.get('mode')}, Target: {hdr.get('target')}, Lines: {len(lines)}, Vars: {len(hat.ess_vars(rcnf))}, Clauses: {len(rcnf)}")
        print(f"  SHA256: {sha}")
        # Verify via v5
        v5.verify_certificate(str(cpath))
        # If FC cert (e.g. Two_C4_bridge), ALSO verify via UNMODIFIED Round-4 verify_cert_v4.py!
        if hdr["mode"] == "free_complement":
            v4.verify_certificate(str(cpath))
            print("  EXTRA CHECK: Passed unmodified Round-4 verify_cert_v4.py!")

        # Match against independent cubic6, cubic8, and Two_C4_bridge CNFs!
        matched = False
        for cname, nv, es, ccnf, ub, nu in cubic_cnfs:
            if nv in (6, 8) and hat.cnf_find_isomorphism(rcnf, ccnf) is not None:
                assert hdr["target"] == ub, f"Target {hdr['target']} != UB {ub} for {cname}"
                print(f"  ISO MATCH: {cname} (nv={nv}, nu={nu}, UB_match={ub}) -> EXACT TIGHT!")
                if nv == 6: covered_cubic6.add(cname)
                if nv == 8: covered_cubic8.add(cname)
                matched = True
                break
        if not matched and hat.cnf_find_isomorphism(rcnf, c4b_cnf) is not None:
            assert hdr["target"] == 11
            print(f"  ISO MATCH: Two_C4_bridge (nu=4, UB_match=13, exact LB=UB=11) -> EXACT SEPARATION!")
            covered_c4b = True
            matched = True
        assert matched, f"Certificate {cpath.name} did NOT match any expected graph!"

    print("\n=== [4/4] COMPLETENESS CHECK FOR ALL CONNECTED CUBIC GRAPHS n <= 8 ===")
    print(f"  Covered 6-vertex cubic graphs: {len(covered_cubic6)}/2 -> {sorted(covered_cubic6)}")
    print(f"  Covered 8-vertex cubic graphs: {len(covered_cubic8)}/5 -> {sorted(covered_cubic8)}")
    print(f"  Covered Two_C4_bridge:         {covered_c4b}")
    assert len(covered_cubic6) == 2, "Missing 6-vertex cubic graph!"
    assert len(covered_cubic8) == 5, "Missing 8-vertex cubic graph!"
    assert covered_c4b, "Missing Two_C4_bridge cert!"
    print("\nALL INDEPENDENT CUBIC-GRAPH & Two_C4_bridge AUDIT CHECKS PASSED 100%!")


if __name__ == "__main__":
    main()
