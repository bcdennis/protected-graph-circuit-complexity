#!/usr/bin/env python3
"""
Standalone Zero-Dependency Pure-Python 3 Verifier for Sharp Bare-vs-UB_match Ratio Theorems!
Independently verifies:
  1. Theorem 1: Corona K_n o K_1 (delta=1) exact truth tables (n=3,4) -> ratio 1/(n+1) -> 0.
  2. Theorem 2: Essentiality of EVERY edge in ALL 76 connected delta>=2 graphs on |V|<=6.
  3. Theorem 3: Exhaustive enumeration of ALL 76 connected delta>=2 simple graphs on |V|<=6,
     proving C_4 is the UNIQUE read-once connected delta>=2 graph on |V|<=6.
  4. Theorem 4: Exact 2^|E| truth-table verification of ALL sub-UB_match delta>=2 circuits:
     - C_4 (3/5 = 0.600)
     - 2 * C_4 (7/11 = 0.6364; general k*C_4 -> (4k-1)/(6k-1) -> 2/3)
     - Two_C4_bridge (11/13 = 0.8462)
     - C4_bridge_K3 (11/12 = 0.9167)
     - C4_bridge_star(m=2) (13/15 = 0.8667; general (7m-1)/(8m-1) -> 7/8)
     - C4_bridge_crown(m=2) (18/21 = 6/7 = 0.8571; general (7m+4)/(8m+5) -> 7/8)
"""
import itertools


def graph_tt(nv, edges):
    ne = len(edges)
    cl = [0] * nv
    for i, (u, v) in enumerate(edges):
        cl[u] |= 1 << i
        cl[v] |= 1 << i
    return [1 if all((x & c) != 0 for c in cl) else 0 for x in range(1 << ne)]


def max_matching(nv, edges):
    dp = [0] * (1 << nv)
    for mask in range(1, 1 << nv):
        v = (mask & -mask).bit_length() - 1
        best = dp[mask ^ (1 << v)]
        for a, b in edges:
            if a == v and ((mask >> b) & 1):
                cand = 1 + dp[mask ^ (1 << a) ^ (1 << b)]
                if cand > best: best = cand
            elif b == v and ((mask >> a) & 1):
                cand = 1 + dp[mask ^ (1 << a) ^ (1 << b)]
                if cand > best: best = cand
        dp[mask] = best
    return dp[(1 << nv) - 1]


def verify_mon_circuit(name, nv, edges, gates, check_ub_beat=True):
    ne = len(edges)
    nu = max_matching(nv, edges)
    ub_m = 2 * ne - 1 - nu
    tt = graph_tt(nv, edges)
    for x in range(1 << ne):
        w = x
        for i, (op, a, b) in enumerate(gates):
            va, vb = (w >> a) & 1, (w >> b) & 1
            if (va & vb) if op == "&" else (va | vb):
                w |= 1 << (ne + i)
        assert ((w >> (ne + len(gates) - 1)) & 1) == tt[x], f"MISMATCH {name} at x={x}"
    ratio = len(gates) / ub_m
    if check_ub_beat:
        assert len(gates) < ub_m, f"{name} did not beat UB_match!"
    print(f"  OK {name:24s}: |V|={nv:2d} |E|={ne:2d} nu={nu} UB_match={ub_m:2d} B_mon<={len(gates):2d} "
          f"ratio={len(gates)}/{ub_m} = {ratio:.4f} (all {1<<ne}/{1<<ne} TT verified!)")


def is_read_once_cnf(clauses):
    cls = []
    for c in sorted(set(clauses), key=lambda s: (len(s), sorted(s))):
        if not any(k.issubset(c) for k in cls):
            cls.append(c)
    vars_set = set().union(*cls) if cls else set()
    if len(vars_set) <= 1:
        return True
    vlist = sorted(vars_set)
    adj = {v: set() for v in vlist}
    for c in cls:
        for u in c:
            adj[u].update(c - {u})
    vis, q = {vlist[0]}, [vlist[0]]
    while q:
        u = q.pop()
        for w in adj[u]:
            if w not in vis: vis.add(w); q.append(w)
    if len(vis) < len(vlist):
        c1 = [c for c in cls if c & vis]
        c2 = [c for c in cls if not (c & vis)]
        return is_read_once_cnf(c1) and is_read_once_cnf(c2)
    cvis, cq = {vlist[0]}, [vlist[0]]
    while cq:
        u = cq.pop()
        for w in vlist:
            if w != u and w not in adj[u] and w not in cvis:
                cvis.add(w); cq.append(w)
    if len(cvis) == len(vlist):
        return False
    A, B = cvis, set(vlist) - cvis
    cA, cB = set(), set()
    for c in cls:
        a, b = c & A, c & B
        if not a or not b: return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(cls):
        return False
    return is_read_once_cnf(list(cA)) and is_read_once_cnf(list(cB))


def test_theorem_1_coronas():
    print("=== THEOREM 1: Corona K_n o K_1 (delta=1 -> ratio 1/(n+1) -> 0) ===")
    for n in (3, 4):
        edges = [(v, n + v) for v in range(n)] + [(u, v) for u in range(n) for v in range(u + 1, n)]
        gates, cur = [], 0
        for i in range(1, n):
            gates.append(("&", cur, i))
            cur = len(edges) + len(gates) - 1
        verify_mon_circuit(f"Corona K_{n} o K_1", 2 * n, edges, gates)


def test_theorems_2_3_exhaustive_nv6():
    print("\n=== THEOREMS 2 & 3: Exhaustive ALL connected delta>=2 simple graphs on |V|<=6 ===")
    total_graphs, ro_graphs = 0, []
    for nv in range(3, 7):
        all_pairs = [(u, v) for u in range(nv) for v in range(u + 1, nv)]
        seen_canon, cnt_n = set(), 0
        for mask in range(1 << len(all_pairs)):
            deg, es = [0] * nv, []
            for idx, (u, v) in enumerate(all_pairs):
                if (mask >> idx) & 1:
                    deg[u] += 1; deg[v] += 1; es.append((u, v))
            if any(d < 2 for d in deg): continue
            adj = [[] for _ in range(nv)]
            for u, v in es: adj[u].append(v); adj[v].append(u)
            vis, q = {0}, [0]
            while q:
                u = q.pop()
                for w in adj[u]:
                    if w not in vis: vis.add(w); q.append(w)
            if len(vis) != nv: continue
            best = None
            for p in itertools.permutations(range(nv)):
                inv = [0] * nv
                for i, pi in enumerate(p): inv[pi] = i
                canon = tuple(sorted((min(inv[u], inv[v]), max(inv[u], inv[v])) for u, v in es))
                if best is None or canon < best: best = canon
            if best in seen_canon: continue
            seen_canon.add(best); cnt_n += 1; total_graphs += 1
            cl = [frozenset(i for i, (a, b) in enumerate(es) if a == v or b == v) for v in range(nv)]
            for ei, (u, v) in enumerate(es):
                w0 = {j for j, (a, b) in enumerate(es) if a != u and b != u}
                w1 = w0 | {ei}
                assert not all(bool(c & w0) for c in cl) and all(bool(c & w1) for c in cl)
            if is_read_once_cnf(cl): ro_graphs.append((nv, len(es), best))
        print(f"  |V|={nv}: {cnt_n} non-isomorphic connected delta>=2 graphs checked (100% edges essential!)")
    assert total_graphs == 76 and len(ro_graphs) == 1 and ro_graphs[0][:2] == (4, 4)
    print(f"  VERIFIED OK: {total_graphs}/76 graphs checked; UNIQUE read-once graph = C_4 (|V|=4, |E|=4)!")


def test_theorem_4_constructions():
    print("\n=== THEOREM 4: Verified sub-UB_match delta>=2 circuits (all 2^|E| inputs) ===")
    verify_mon_circuit("C_4 (2-connected)", 4, [(0,1),(1,2),(2,3),(3,0)], [("&",0,2),("&",1,3),("|",4,5)])
    verify_mon_circuit("2*C_4 (disconn., ->2/3)", 8, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)],
                       [("&",0,2),("&",1,3),("|",8,9),("&",4,6),("&",5,7),("|",11,12),("&",10,13)])
    verify_mon_circuit("Two_C4_bridge (conn.)", 8, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4)],
                       [("&",0,2),("&",2,8),("|",3,10),("&",1,11),("|",9,12),
                        ("&",4,6),("&",6,8),("|",7,15),("&",5,16),("|",14,17),("&",13,18)])
    verify_mon_circuit("C4_bridge_K3 (conn.)", 7, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,4),(0,4)],
                       [("&",0,2),("&",2,7),("|",3,9),("&",1,10),("|",8,11),
                        ("&",4,6),("|",4,6),("|",7,14),("&",5,15),("|",13,16),("&",12,17)])
    verify_mon_circuit("C4_bridge_star(m=2)", 9, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,8),(4,8)],
                       [("&",0,2),("&",2,8),("|",3,11),("&",1,12),("|",10,13),
                        ("&",4,6),("&",6,9),("|",7,16),("&",5,17),("|",15,18),("|",8,9),("&",14,19),("&",20,21)])
    verify_mon_circuit("C4_bridge_crown(m=2)", 12,
                       [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(8,9),(9,10),(10,11),(11,8),(0,4),(0,8)],
                       [("|",12,13),
                        ("&",0,2),("&",2,14),("|",3,16),("&",1,17),("|",15,18),
                        ("&",4,6),("&",6,12),("|",7,21),("&",5,22),("|",20,23),
                        ("&",8,10),("&",10,13),("|",11,26),("&",9,27),("|",25,28),("&",19,24),("&",29,30)])
    print("\nALL BARE DELTA>=2 RATIO THEOREMS VERIFIED OK!")


if __name__ == "__main__":
    test_theorem_1_coronas()
    test_theorems_2_3_exhaustive_nv6()
    test_theorem_4_constructions()
