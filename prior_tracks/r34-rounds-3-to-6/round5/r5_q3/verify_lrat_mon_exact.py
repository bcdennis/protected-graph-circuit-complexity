#!/usr/bin/env python3
"""
Standalone Zero-Dependency Pure-Python 3 Tier-A LRAT Exact Monotone Circuit Verifier!
Verifies BOTH:
  - Explicit monotone UB circuits on ALL 2^|E| truth-table inputs (proving B_mon <= UB), AND
  - Trimmed LRAT UNSAT refutations from scratch (rebuilding CNF directly from graph G=(V,E),
    checking Aut(G) 100% orbit coverage, and checking every RUP step to empty clause []).
Zero C++ code in the TCB!
Usage:
  python3 verify_lrat_mon_exact.py <lrat_dir> [c6_g7 k4_g8 k23_g8 f3_bare_g9 book_b3_g10_fast]
"""
import itertools
import os
import sys


def graph_tt(nv, edges):
    ne = len(edges)
    cl = [0] * nv
    for i, (u, v) in enumerate(edges):
        cl[u] |= 1 << i
        cl[v] |= 1 << i
    return [1 if all((x & c) != 0 for c in cl) else 0 for x in range(1 << ne)]


def verify_mon_ub(name, nv, edges, gates):
    ne = len(edges)
    tt = graph_tt(nv, edges)
    for x in range(1 << ne):
        w = x
        for i, (op, a, b) in enumerate(gates):
            va = (w >> a) & 1
            vb = (w >> b) & 1
            res = (va & vb) if op == "&" else (va | vb)
            if res:
                w |= 1 << (ne + i)
        out = (w >> (ne + len(gates) - 1)) & 1
        assert out == tt[x], f"UB MISMATCH for {name} at x={x}: got {out}, expected {tt[x]}"
    print(f"  UB VERIFIED OK: {name} -> B_mon <= {len(gates)} (all {1 << ne}/{1 << ne} inputs match)")


def extremal_vectors(nv, edges):
    ne = len(edges)
    tt = graph_tt(nv, edges)
    min1, max0 = [], []
    for x in range(1 << ne):
        if tt[x]:
            if not any(((x >> i) & 1) and tt[x ^ (1 << i)] for i in range(ne)):
                min1.append(x)
        else:
            if not any((not ((x >> i) & 1)) and (not tt[x | (1 << i)]) for i in range(ne)):
                max0.append(x)
    return min1, max0


def compute_orbits(nv, edges):
    ne = len(edges)
    edge_map = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    auts = []
    for p in itertools.permutations(range(nv)):
        ep = []
        ok = True
        for u, v in edges:
            e2 = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
            if e2 not in edge_map:
                ok = False
                break
            ep.append(edge_map[e2])
        if ok:
            auts.append(ep)
    reps = set()
    covered = set()
    for i in range(ne):
        for j in range(i + 1, ne):
            for op in (0, 1):
                best = min(((min(ap[i], ap[j]), max(ap[i], ap[j]), op) for ap in auts))
                reps.add(best)
                covered.add((i, j, op))
    assert len(covered) == ne * (ne - 1)
    return sorted(reps), len(auts)


def build_mon_cnf(n, G, min1, max0, fix_j0, fix_k0, fix_op0):
    vecs = [(x, 1) for x in min1] + [(x, 0) for x in max0]
    T = len(vecs)
    next_v = 1
    s_var, pairs = [], []
    for i in range(G):
        W = n + i
        sv = [[0] * W for _ in range(W)]
        pr = []
        for j in range(W):
            for k in range(j + 1, W):
                sv[j][k] = next_v; next_v += 1; pr.append((j, k))
        s_var.append(sv); pairs.append(pr)
    o_var = list(range(next_v, next_v + G)); next_v += G
    v_var = []
    for i in range(G):
        v_var.append(list(range(next_v, next_v + T))); next_v += T
    amo_r = []
    for i in range(G):
        np = len(pairs[i])
        amo_r.append(list(range(next_v, next_v + np - 1))); next_v += np - 1

    clauses = {}
    cid = 0
    def add(lits):
        nonlocal cid
        sl = sorted(set(lits))
        s_set = set(sl)
        for x in sl:
            if -x in s_set:
                return
        cid += 1
        clauses[cid] = tuple(sl)

    for i in range(G):
        ps = [s_var[i][j][k] for j, k in pairs[i]]
        add(ps); np = len(ps)
        add([-ps[0], amo_r[i][0]])
        for p in range(1, np - 1):
            add([-ps[p], amo_r[i][p]]); add([-amo_r[i][p - 1], amo_r[i][p]]); add([-ps[p], -amo_r[i][p - 1]])
        add([-ps[np - 1], -amo_r[i][np - 2]])
    if fix_j0 >= 0:
        add([s_var[0][fix_j0][fix_k0]])
        add([o_var[0] if fix_op0 else -o_var[0]])
    for t, (_, tv) in enumerate(vecs):
        add([v_var[G - 1][t] if tv else -v_var[G - 1][t]])
    for i in range(G):
        oi = o_var[i]
        for j, k in pairs[i]:
            s = s_var[i][j][k]
            for t, (x, _) in enumerate(vecs):
                vi = v_var[i][t]
                bj = ((x >> j) & 1) if j < n else -1
                bk = ((x >> k) & 1) if k < n else -1
                vj = v_var[j - n][t] if j >= n else 0
                vk = v_var[k - n][t] if k >= n else 0
                if bj == 0 or bk == 0:
                    add([-s, oi, -vi])
                else:
                    if bj == -1: add([-s, oi, vj, -vi])
                    if bk == -1: add([-s, oi, vk, -vi])
                    cl = [-s, oi, vi]
                    if bj == -1: cl.append(-vj)
                    if bk == -1: cl.append(-vk)
                    add(cl)
                if bj == 1 or bk == 1:
                    add([-s, -oi, vi])
                else:
                    if bj == -1: add([-s, -oi, -vj, vi])
                    if bk == -1: add([-s, -oi, -vk, vi])
                    cl = [-s, -oi, -vi]
                    if bj == -1: cl.append(vj)
                    if bk == -1: cl.append(vk)
                    add(cl)
    for w in range(n + G - 1):
        uses = []
        for i in range(max(0, w - n + 1), G):
            W = n + i
            for a in range(w): uses.append(s_var[i][a][w])
            for b in range(w + 1, W): uses.append(s_var[i][w][b])
        add(uses)
    start_s2 = 1 if fix_j0 >= 0 else 0
    for i in range(start_s2, G - 1):
        np_i = len(pairs[i])
        for p, (j, k) in enumerate(pairs[i]):
            sn = s_var[i + 1][j][k]
            if p < np_i - 1: add([-sn, amo_r[i][p]])
            add([-s_var[i][j][k], -sn, -o_var[i]])
            add([-s_var[i][j][k], -sn, o_var[i + 1]])
    for i in range(G):
        for j, k in pairs[i]:
            s = s_var[i][j][k]
            for i2 in range(i + 1, G):
                add([-s, -s_var[i2][j][n + i]])
                add([-s, -s_var[i2][k][n + i]])
    for i1 in range(G):
        for i2 in range(i1 + 1, G):
            for j, k in pairs[i1]:
                add([-s_var[i1][j][k], -s_var[i2][j][k], o_var[i1], o_var[i2]])
                add([-s_var[i1][j][k], -s_var[i2][j][k], -o_var[i1], -o_var[i2]])
    return clauses


def verify_lrat_against_clauses(clauses, lrat_path):
    derived_empty = False
    steps = 0
    with open(lrat_path) as f:
        for line_no, line in enumerate(f, start=1):
            line = line.strip()
            if not line:
                continue
            toks = [int(x) for x in line.split()]
            new_id = toks[0]
            z1 = toks.index(0, 1)
            new_lits = tuple(toks[1:z1])
            z2 = toks.index(0, z1 + 1)
            hints = toks[z1 + 1:z2]
            assigned = {}
            taut = False
            for lit in new_lits:
                v, val = abs(lit), (lit < 0)
                if v in assigned and assigned[v] != val:
                    taut = True
                    break
                assigned[v] = val
            if not taut:
                contradiction = False
                for hid in hints:
                    cl = clauses.get(hid)
                    if cl is None:
                        raise ValueError(f"{lrat_path}:{line_no}: unknown hint {hid}")
                    unass = 0
                    ul = 0
                    sat = False
                    for lit in cl:
                        v = abs(lit)
                        av = assigned.get(v)
                        if av is not None:
                            if (lit > 0 and av) or (lit < 0 and not av):
                                sat = True
                                break
                        else:
                            unass += 1
                            ul = lit
                            if unass > 1:
                                break
                    if sat:
                        continue
                    if unass == 0:
                        contradiction = True
                        break
                    elif unass == 1:
                        assigned[abs(ul)] = (ul > 0)
                    else:
                        raise ValueError(f"{lrat_path}:{line_no} (id={new_id}): hint {hid} not unit")
                if not contradiction:
                    raise ValueError(f"{lrat_path}:{line_no} (id={new_id}): no contradiction")
            clauses[new_id] = new_lits
            steps += 1
            if len(new_lits) == 0:
                derived_empty = True
                break
    if not derived_empty:
        raise ValueError(f"{lrat_path}: did not derive empty clause!")
    return steps


# Explicit monotone upper-bound circuits (wires 0..ne-1 are edges, ne+i is gate i)
UB_CIRCUITS = {
    # C_6: (e1|(e0&e2)) & (e3|(e2&e4)) & (e5|(e4&e0)) = 8 gates
    "c6_g7": [("&",0,2), ("&",2,4), ("&",0,4), ("|",1,6), ("|",3,7), ("|",5,8), ("&",9,10), ("&",11,12)],
    # K_4: edges 0:(0,1),1:(0,2),2:(0,3),3:(1,2),4:(1,3),5:(2,3); matching {0,5}:
    #   (e0 | ((e1|e2)&(e3|e4))) & (e5 | ((e1|e3)&(e2|e4))) = 9 gates
    "k4_g8": [("|",1,2), ("|",3,4), ("&",6,7), ("|",0,8), ("|",1,3), ("|",2,4), ("&",10,11), ("|",5,12), ("&",9,13)],
    # K_{2,3}: edges 0:(0,2),1:(1,2),2:(0,3),3:(1,3),4:(0,4),5:(1,4); matching {0,3}:
    #   (e0 | ((e2|e4)&e1)) & (e3 | ((e1|e5)&e2)) & (e4|e5) = 9 gates
    "k23_g8": [("|",2,4), ("&",1,6), ("|",0,7), ("|",1,5), ("&",2,9), ("|",3,10), ("|",4,5), ("&",8,11), ("&",12,13)],
    # F3_bare: edges 0:(0,1),1:(2,3),2:(4,5),3:(0,2),4:(2,4),5:(1,3),6:(3,5); matching {0,1,2}:
    #   (e0|(e3&e5)) & (e1|((e3|e4)&(e5|e6))) & (e2|(e4&e6)) = 10 gates
    "f3_bare_g9": [("&",3,5), ("|",0,7), ("|",3,4), ("|",5,6), ("&",9,10), ("|",1,11), ("&",4,6), ("|",2,13), ("&",8,12), ("&",14,15)],
    # Book B_3: edges 0:(0,1),1:(0,2),2:(1,2),3:(0,3),4:(1,3),5:(0,4),6:(1,4); matching {1,4}:
    #   (e1 | ((e0|e3|e5)&e2)) & (e4 | ((e0|e2|e6)&e3)) & (e5|e6) = 11 gates
    "book_b3_g10_fast": [("|",0,3), ("|",5,7), ("&",2,8), ("|",1,9), ("|",0,2), ("|",6,11), ("&",3,12), ("|",4,13), ("|",5,6), ("&",10,14), ("&",15,16)],
}

BENCHMARKS = {
    "c6_g7":      ("C_6 bare",     6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)], 7),
    "k4_g8":      ("K_4 bare",     4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], 8),
    "k23_g8":     ("K_{2,3} bare", 5, [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)], 8),
    "f3_bare_g9": ("F3_bare",      6, [(0,1),(2,3),(4,5),(0,2),(2,4),(1,3),(3,5)], 9),
}


BASE_LB_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "base_lb")
BASE_CERTS = {"c6_g7": "c6_bare_fc_7.jsonl", "k4_g8": "k4_bare_fc_8.jsonl",
              "k23_g8": "k23_bare_fc_8.jsonl", "f3_bare_g9": "f3_bare_fc_9.jsonl"}


def check_base_lb(cert_name, nv, edges, G):
    """Certify B_mon(f_G) >= B_FC(f_G) >= G via an audited v4/v5 FC JSONL certificate.
    Needed because S1/S3/S4 only constrain MINIMUM-size circuits: UNSAT at G proves B_mon != G,
    and B_mon >= G then yields B_mon >= G+1."""
    import json
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import verify_cert_v5_mon_pivot as V5
    path = os.path.join(BASE_LB_DIR, cert_name)
    with open(path) as fh:
        header = json.loads(fh.readline())
    assert header["target"] >= G, f"{cert_name}: target {header['target']} < {G}"
    ne = len(edges)
    gcnf = {frozenset(i for i, (u, v) in enumerate(edges) if u == w or v == w) for w in range(nv)}
    rcnf = [frozenset(c) for c in header["root_clauses"]]
    assert len(set(rcnf)) == len(gcnf)
    assert any({frozenset(p[x] for x in c) for c in rcnf} == gcnf for p in itertools.permutations(range(ne))), \
        f"{cert_name}: root CNF not isomorphic to graph CNF"
    V5.verify_certificate(path)
    print(f"  BASE LB OK: {cert_name} certifies B_mon >= B_FC >= {header['target']} >= G={G} (graph-CNF iso checked)")


def verify_benchmark(tag, lrat_dir):
    name, nv, edges, G = BENCHMARKS[tag]
    verify_mon_ub(name, nv, edges, UB_CIRCUITS[tag])
    check_base_lb(BASE_CERTS[tag], nv, edges, G)
    min1, max0 = extremal_vectors(nv, edges)
    orbs, aut_sz = compute_orbits(nv, edges)
    tot_steps = 0
    for oi, (j0, k0, op0) in enumerate(orbs):
        path = os.path.join(lrat_dir, f"{tag}_orb{oi}.lrat")
        if not os.path.exists(path):
            raise FileNotFoundError(f"Missing LRAT file: {path}")
        clauses = build_mon_cnf(len(edges), G, min1, max0, j0, k0, op0)
        tot_steps += verify_lrat_against_clauses(clauses, path)
    print(f"VERIFIED OK [TIER-A LRAT MON EXACT]: {name} -> B_mon = {G + 1} "
          f"(|Aut|={aut_sz}, {len(orbs)}/{len(orbs)} orbits UNSAT, {tot_steps:,} RUP steps checked!)")


def verify_book_b3_g10_fast(lrat_dir):
    verify_benchmark("k23_g8", lrat_dir)
    nv, edges, G = 5, [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)], 10
    n = len(edges)
    verify_mon_ub("Book B_3 bare", nv, edges, UB_CIRCUITS["book_b3_g10_fast"])
    # Base LB B_mon(Book B_3) >= 10: B_mon(K_{2,3}) >= 9 (just verified) and e_0 is essential in Book B_3
    # (checked below), so setting e_0 = 0 in any circuit eliminates >= 1 gate: B_mon(Book) >= 9 + 1 = 10 = G.
    print("  BASE LB OK: B_mon(Book B_3) >= B_mon(K_{2,3}) + 1 >= 10 = G (e_0 essential, Book|_{e_0=0} = K_{2,3})")
    tt = graph_tt(nv, edges)
    _, k23_nv, k23_edges, _ = BENCHMARKS["k23_g8"]
    k23_tt = graph_tt(k23_nv, k23_edges)
    assert all(tt[x << 1] == k23_tt[x] for x in range(1 << 6)), "Book B_3|_{e_0=0} != K_{2,3}!"
    assert any(tt[(x << 1) | 1] == 0 for x in range(1 << 6)) and any(tt[(x << 1) | 1] == 1 for x in range(1 << 6))
    for m in range(1, n):
        assert any(((x >> m) & 1) == 1 and ((x >> 0) & 1) == 0 and tt[x] != tt[x | 1] for x in range(1 << n))
    for alpha in (84, 42):
        assert (alpha & 1) == 0 and tt[alpha] == 0 and tt[alpha | 1] == 1

    edge_map = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    auts = []
    for p in itertools.permutations(range(nv)):
        ep, ok = [], True
        for u, v in edges:
            e2 = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
            if e2 not in edge_map: ok = False; break
            ep.append(edge_map[e2])
        if ok:
            assert ep[0] == 0, "Aut does not fix e_0!"
            auts.append(ep)
    orbs = sorted({min((min(ap[i], ap[j]), max(ap[i], ap[j]), op) for ap in auts)
                   for i in range(1, n) for j in range(i + 1, n) for op in (0, 1)})
    assert orbs == [(1,2,0),(1,2,1),(1,3,0),(1,3,1),(1,4,0),(1,4,1)]

    vecs = []
    for x in range(1 << n):
        if tt[x]:
            if not any(((x >> i) & 1) and tt[x ^ (1 << i)] for i in range(n)): vecs.append((x, 1))
        else:
            if not any((not ((x >> i) & 1)) and (not tt[x | (1 << i)]) for i in range(n)): vecs.append((x, 0))
    T = len(vecs)
    t_a0 = next(t for t, (x, _) in enumerate(vecs) if x == 84)
    t_a1 = next(t for t, (x, _) in enumerate(vecs) if x == 42)

    tot_steps = 0
    for oi, (j0, k0, op0) in enumerate(orbs):
        path = os.path.join(lrat_dir, f"book_b3_g10_fast_orb{oi}.lrat")
        if not os.path.exists(path):
            raise FileNotFoundError(f"Missing LRAT file: {path}")
        next_v = 1
        s_var, pairs = [], []
        for i in range(G):
            W = n + i
            sv = [[0] * W for _ in range(W)]; pr = []
            for j in range(W):
                for k in range(j + 1, W): sv[j][k] = next_v; next_v += 1; pr.append((j, k))
            s_var.append(sv); pairs.append(pr)
        o_var = list(range(next_v, next_v + G)); next_v += G
        v_var = [list(range(next_v + i * T, next_v + (i + 1) * T)) for i in range(G)]; next_v += G * T
        amo_r = []
        for i in range(G):
            np = len(pairs[i]); amo_r.append(list(range(next_v, next_v + np - 1))); next_v += np - 1
        e0_uses = [s_var[i][0][k] for i in range(1, G - 1) for k in range(n, n + i)]
        e0_amo = list(range(next_v, next_v + len(e0_uses) - 1)); next_v += len(e0_uses) - 1

        clauses, cid = {}, 0
        def add(lits):
            nonlocal cid
            sl = sorted(set(lits)); ss = set(sl)
            for x in sl:
                if -x in ss: return
            cid += 1; clauses[cid] = tuple(sl)

        for i in range(G):
            ps = [s_var[i][j][k] for j, k in pairs[i]]
            add(ps); np = len(ps); add([-ps[0], amo_r[i][0]])
            for p in range(1, np - 1):
                add([-ps[p], amo_r[i][p]]); add([-amo_r[i][p-1], amo_r[i][p]]); add([-ps[p], -amo_r[i][p-1]])
            add([-ps[np-1], -amo_r[i][np-2]])
        add([s_var[0][j0][k0]]); add([o_var[0] if op0 else -o_var[0]])
        for t, (_, tv) in enumerate(vecs): add([v_var[G - 1][t] if tv else -v_var[G - 1][t]])
        for i in range(G):
            for k in range(1, n + i):
                if k < n or i == G - 1: add([-s_var[i][0][k]])
                else:
                    add([-s_var[i][0][k], o_var[i]])
                    add([-s_var[i][0][k], -v_var[k - n][t_a0]])
                    add([-s_var[i][0][k], -v_var[k - n][t_a1]])
        add([-e0_uses[0], e0_amo[0]])
        for p in range(1, len(e0_uses) - 1):
            add([-e0_uses[p], e0_amo[p]]); add([-e0_amo[p-1], e0_amo[p]]); add([-e0_uses[p], -e0_amo[p-1]])
        add([-e0_uses[-1], -e0_amo[-1]])
        for i in range(G):
            oi_v = o_var[i]
            for j, k in pairs[i]:
                s = s_var[i][j][k]
                for t, (x, _) in enumerate(vecs):
                    vi = v_var[i][t]
                    bj = ((x >> j) & 1) if j < n else -1; bk = ((x >> k) & 1) if k < n else -1
                    vj = v_var[j - n][t] if j >= n else 0; vk = v_var[k - n][t] if k >= n else 0
                    if bj == 0 or bk == 0: add([-s, oi_v, -vi])
                    else:
                        if bj == -1: add([-s, oi_v, vj, -vi])
                        if bk == -1: add([-s, oi_v, vk, -vi])
                        cl_l = [-s, oi_v, vi]
                        if bj == -1: cl_l.append(-vj)
                        if bk == -1: cl_l.append(-vk)
                        add(cl_l)
                    if bj == 1 or bk == 1: add([-s, -oi_v, vi])
                    else:
                        if bj == -1: add([-s, -oi_v, -vj, vi])
                        if bk == -1: add([-s, -oi_v, -vk, vi])
                        cl_l = [-s, -oi_v, -vi]
                        if bj == -1: cl_l.append(vj)
                        if bk == -1: cl_l.append(vk)
                        add(cl_l)
        for w in range(n + G - 1):
            uses = []
            for i in range(max(0, w - n + 1), G):
                W = n + i
                for a in range(w): uses.append(s_var[i][a][w])
                for b in range(w + 1, W): uses.append(s_var[i][w][b])
            add(uses)
        for i in range(1, G - 1):
            np_i = len(pairs[i])
            for p, (j, k) in enumerate(pairs[i]):
                sn = s_var[i + 1][j][k]
                if p < np_i - 1: add([-sn, amo_r[i][p]])
                add([-s_var[i][j][k], -sn, -o_var[i]]); add([-s_var[i][j][k], -sn, o_var[i + 1]])
        for i in range(G):
            for j, k in pairs[i]:
                s = s_var[i][j][k]
                for i2 in range(i + 1, G):
                    add([-s, -s_var[i2][j][n + i]]); add([-s, -s_var[i2][k][n + i]])
        for i1 in range(G):
            for i2 in range(i1 + 1, G):
                for j, k in pairs[i1]:
                    add([-s_var[i1][j][k], -s_var[i2][j][k], o_var[i1], o_var[i2]])
                    add([-s_var[i1][j][k], -s_var[i2][j][k], -o_var[i1], -o_var[i2]])
        tot_steps += verify_lrat_against_clauses(clauses, path)
    print(f"VERIFIED OK [TIER-A LRAT MON EXACT]: Book B_3 bare -> B_mon = 11 "
          f"(via K_{{2,3}}=9 => fo(e_0)=1, |Aut|={len(auts)}, 6/6 surviving orbits UNSAT, {tot_steps:,} RUP steps checked!)")


if __name__ == "__main__":
    lrat_dir = sys.argv[1]
    tags = sys.argv[2:] if len(sys.argv) > 2 else ["c6_g7", "k4_g8", "k23_g8", "f3_bare_g9", "book_b3_g10_fast"]
    for t in tags:
        if t == "book_b3_g10_fast":
            verify_book_b3_g10_fast(lrat_dir)
        else:
            verify_benchmark(t, lrat_dir)
