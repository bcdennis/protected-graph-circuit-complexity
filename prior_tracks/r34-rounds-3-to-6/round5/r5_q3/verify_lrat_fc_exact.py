#!/usr/bin/env python3
"""
Standalone Zero-Dependency Pure-Python 3 Tier-A LRAT Exact Non-Monotone FC (U_2) Verifier!
Independently:
  1. Verifies explicit UB circuits on all 2^|E| inputs.
  2. Computes exact Aut(G) FC orbits on all C(|E|, 2) * 4 bottom gates (j, k, pa, pb).
  3. Reads the finite CEGAR-discovered input subset S_vecs from <tag>_orb<oi>.vecs,
     checks every x in S_vecs lies in [0, 2^|E|-1], computes true f_G(x) directly from G=(V,E),
     and rebuilds the EXACT factored 4-op all-AND U_2 CNF from scratch in pure Python 3.
  4. Verifies every trimmed LRAT proof file in linear time down to the empty clause [].
  5. For k23_fc_g8 (all 9/9 Aut orbits UNSAT -> B_FC(K_{2,3}) = 9), additionally verifies
     Book B_3|_{e_0=0} == K_{2,3} and e_0 in ess(Book B_3) -> immediate Tier-A B_FC(Book B_3) >= 10!
  6. For f3_fc_g9: verifies c6_fc_g7 (B_FC(C_6)>=8 => fo(e_1)=1), independently verifies
     B_FC(F3_bare|_{e_0=1}) >= 7 (SPLIT_2 to two 5-var non-RO CNFs) and all 41/84 sound v4
     gate-elimination kills (CTRL/NCTRL/PAIR_XY with dx+dy), verifies all semantic preconditions
     of the fo(e_1)=1 & orb-0 fo_{1..8}(e_0)=1 reductions, and verifies all 15/15 surviving FC
     orbit LRAT proofs -> B_FC(F3_bare) = 10 EXACT!
  7. Base LB: certifies B_FC(f_G) >= G via audited v4 certs in base_lb/ (verify_cert_v5_mon_pivot.py
     + graph-CNF isomorphism), since UNSAT(G) under S1/S3/S4 alone proves B_FC(f_G) != G.
Zero C++ code in the TCB!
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
            va, vb = (w >> a) & 1, (w >> b) & 1
            if (va & vb) if op == "&" else (va | vb):
                w |= 1 << (ne + i)
        assert ((w >> (ne + len(gates) - 1)) & 1) == tt[x], f"UB MISMATCH {name} x={x}"
    print(f"  UB VERIFIED OK: {name} -> B_FC <= B_mon <= {len(gates)} (all {1<<ne}/{1<<ne} TT verified)")


def compute_fc_orbits(nv, edges):
    ne = len(edges)
    edge_map = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    auts = []
    for p in itertools.permutations(range(nv)):
        ep, ok = [], True
        for u, v in edges:
            e2 = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
            if e2 not in edge_map:
                ok = False; break
            ep.append(edge_map[e2])
        if ok:
            auts.append(ep)
    reps = set()
    for i in range(ne):
        for j in range(i + 1, ne):
            for pa in (0, 1):
                for pb in (0, 1):
                    best = None
                    for ap in auts:
                        a, b, qa, qb = ap[i], ap[j], pa, pb
                        if a > b:
                            a, b, qa, qb = b, a, qb, qa
                        cand = (a, b, qa, qb)
                        if best is None or cand < best:
                            best = cand
                    reps.add(best)
    return sorted(reps), auts


def build_factored_fc_cnf(n, G, tt, S_vecs, j0, k0, pa0, pb0, mode_extra=0, flips=()):
    next_v = 0
    def new_var():
        nonlocal next_v
        next_v += 1
        return next_v

    L, R, l_amo, r_amo, pa, pb = [], [], [], [], [], []
    for i in range(G):
        W = n + i
        li, ri = [0] * W, [0] * W
        for j in range(W - 1): li[j] = new_var()
        for k in range(1, W): ri[k] = new_var()
        L.append(li); R.append(ri)
        l_amo.append([new_var() for _ in range(W - 2)])
        r_amo.append([new_var() for _ in range(W - 2)])
        pa.append(new_var()); pb.append(new_var())
    out_inv = new_var()

    clauses, cid = {}, 0
    def add(lits):
        nonlocal cid
        sl = sorted(set(lits))
        ss = set(sl)
        for x in sl:
            if -x in ss: return
        cid += 1
        clauses[cid] = tuple(sl)

    for i in range(G):
        W = n + i; m = W - 1
        ls = [L[i][j] for j in range(m)]
        rs = [R[i][k] for k in range(1, m + 1)]
        add(ls); add(rs)
        add([-ls[0], l_amo[i][0]])
        for p in range(1, m - 1):
            add([-ls[p], l_amo[i][p]]); add([-l_amo[i][p-1], l_amo[i][p]]); add([-ls[p], -l_amo[i][p-1]])
        add([-ls[m-1], -l_amo[i][m-2]])
        add([-rs[0], r_amo[i][0]])
        for p in range(1, m - 1):
            add([-rs[p], r_amo[i][p]]); add([-r_amo[i][p-1], r_amo[i][p]]); add([-rs[p], -r_amo[i][p-1]])
        add([-rs[m-1], -r_amo[i][m-2]])
        for k in range(1, W - 1): add([-R[i][k], l_amo[i][k - 1]])

    add([L[0][j0]]); add([R[0][k0]])
    add([pa[0] if pa0 else -pa[0]]); add([pb[0] if pb0 else -pb[0]])

    for w in range(n + G - 1):
        uses = []
        for i in range(max(0, w - n + 1), G):
            W = n + i
            if w <= W - 2: uses.append(L[i][w])
            if 1 <= w <= W - 1: uses.append(R[i][w])
        add(uses)

    if mode_extra == 1:
        add([-L[G - 1][1]]); add([-R[G - 1][1]])
        sp_uses = []
        for i in range(G - 1): sp_uses.append(L[i][1]); sp_uses.append(R[i][1])
        sp_amo = [new_var() for _ in range(len(sp_uses) - 1)]
        add([-sp_uses[0], sp_amo[0]])
        for p in range(1, len(sp_uses) - 1):
            add([-sp_uses[p], sp_amo[p]]); add([-sp_amo[p-1], sp_amo[p]]); add([-sp_uses[p], -sp_amo[p-1]])
        add([-sp_uses[-1], -sp_amo[-1]])
        for i in range(G - 1):
            add([-L[i][1], pa[i]])
            for m in range(2, n):
                if m != 2: add([-L[i][1], -R[i][m], pb[i]])
                add([-L[i][1], -R[i][m], -pb[i]])
            add([-R[i][1], pb[i]])
            add([-R[i][1], -L[i][0], -pa[i]])
    elif mode_extra == 2:
        for i in range(1, G): add([-L[i][1]]); add([-R[i][1]])
        add([-L[1][0]]); add([-L[G - 1][0]])
        e0h = [L[h][0] for h in range(2, G - 1)]
        add(e0h)
        for a in range(len(e0h)):
            for b in range(a + 1, len(e0h)): add([-e0h[a], -e0h[b]])
        for h in range(2, G - 1):
            add([-L[h][0], -pa[h]])
            for k in range(2, 8): add([-L[h][0], -R[h][k]])

    for i in range(1, G - 1):
        Wi = n + i
        for k in range(1, Wi - 1): add([-R[i + 1][k], r_amo[i][k - 1]])
        eqR = new_var(); eqLR = new_var()
        for k in range(1, Wi): add([-R[i][k], -R[i + 1][k], eqR])
        for j in range(0, Wi - 2): add([-eqR, -L[i + 1][j], l_amo[i][j]])
        for j in range(0, Wi - 1): add([-eqR, -L[i][j], -L[i + 1][j], eqLR])
        add([-eqLR, -pa[i], pa[i + 1]])
        for q in (0, 1):
            l1 = -pa[i] if q else pa[i]; l2 = -pa[i + 1] if q else pa[i + 1]
            add([-eqLR, l1, l2, -pb[i]]); add([-eqLR, l1, l2, pb[i + 1]])

    for i in range(G):
        Wi = n + i
        for i2 in range(i + 1, G):
            for w in range(0, Wi - 1): add([-R[i2][Wi], -L[i][w], -L[i2][w]])
            for w in range(1, Wi): add([-R[i2][Wi], -R[i][w], -L[i2][w]])
    for i1 in range(G):
        for i2 in range(i1 + 1, G):
            W1 = n + i1; sL = new_var(); sR = new_var()
            for j in range(0, W1 - 1): add([-L[i1][j], -L[i2][j], sL])
            for k in range(1, W1): add([-R[i1][k], -R[i2][k], sR])
            for qa in (0, 1):
                for qb in (0, 1):
                    add([-sL, -sR, -pa[i1] if qa else pa[i1], -pb[i1] if qb else pb[i1],
                         -pa[i2] if qa else pa[i2], -pb[i2] if qb else pb[i2]])

    fl_set = set(flips)
    for x in S_vecs:
        assert 0 <= x < (1 << n)
        is_fl = x in fl_set
        v = [0] * G
        for i in range(G):
            W = n + i
            la = new_var(); rb = new_var(); ua = new_var(); ub = new_var(); v[i] = new_var()
            for j in range(0, W - 1):
                if j < n: add([-L[i][j], la if ((x >> j) & 1) else -la])
                else: add([-L[i][j], -v[j - n], la]); add([-L[i][j], v[j - n], -la])
            for k in range(1, W):
                if k < n: add([-R[i][k], rb if ((x >> k) & 1) else -rb])
                else: add([-R[i][k], -v[k - n], rb]); add([-R[i][k], v[k - n], -rb])
            add([-la, -pa[i], -ua]); add([la, pa[i], -ua]); add([-la, pa[i], ua]); add([la, -pa[i], ua])
            add([-rb, -pb[i], -ub]); add([rb, pb[i], -ub]); add([-rb, pb[i], ub]); add([rb, -pb[i], ub])
            add([-v[i], ua]); add([-v[i], ub]); add([-ua, -ub, v[i]])
            if mode_extra == 1 and is_fl and i < G - 1: add([-L[i][1], ub]); add([-R[i][1], ua])
            elif mode_extra == 2 and is_fl and 2 <= i <= G - 2: add([-L[i][0], ub])
        vg = v[G - 1]
        if tt[x]: add([vg, out_inv]); add([-vg, -out_inv])
        else: add([-vg, out_inv]); add([vg, -out_inv])
    return clauses


def verify_lrat(clauses, lrat_path):
    derived_empty, steps = False, 0
    with open(lrat_path) as f:
        for line_no, line in enumerate(f, start=1):
            line = line.strip()
            if not line: continue
            toks = [int(x) for x in line.split()]
            new_id = toks[0]
            z1 = toks.index(0, 1)
            new_lits = tuple(toks[1:z1])
            z2 = toks.index(0, z1 + 1)
            hints = toks[z1 + 1:z2]
            assigned, taut = {}, False
            for lit in new_lits:
                v, val = abs(lit), (lit < 0)
                if v in assigned and assigned[v] != val: taut = True; break
                assigned[v] = val
            if not taut:
                contradiction = False
                for hid in hints:
                    cl = clauses.get(hid)
                    if cl is None: raise ValueError(f"{lrat_path}:{line_no}: unknown hint {hid}")
                    unass, ul, sat = 0, 0, False
                    for lit in cl:
                        v = abs(lit); av = assigned.get(v)
                        if av is not None:
                            if (lit > 0 and av) or (lit < 0 and not av): sat = True; break
                        else:
                            unass += 1; ul = lit
                            if unass > 1: break
                    if sat: continue
                    if unass == 0: contradiction = True; break
                    elif unass == 1: assigned[abs(ul)] = (ul > 0)
                    else: raise ValueError(f"{lrat_path}:{line_no} (id={new_id}): hint {hid} not unit")
                if not contradiction: raise ValueError(f"{lrat_path}:{line_no} (id={new_id}): no contradiction")
            clauses[new_id] = new_lits
            steps += 1
            if len(new_lits) == 0: derived_empty = True; break
    if not derived_empty: raise ValueError(f"{lrat_path}: did not derive empty clause!")
    return steps


def is_read_once_cnf(clauses):
    cls = []
    for c in sorted(set(clauses), key=lambda s: (len(s), sorted(s))):
        if not any(k.issubset(c) for k in cls): cls.append(c)
    vars_set = set().union(*cls) if cls else set()
    if len(vars_set) <= 1: return True
    vlist = sorted(vars_set)
    adj = {v: set() for v in vlist}
    for c in cls:
        for u in c: adj[u].update(c - {u})
    vis, q = {vlist[0]}, [vlist[0]]
    while q:
        u = q.pop()
        for w in adj[u]:
            if w not in vis: vis.add(w); q.append(w)
    if len(vis) < len(vlist):
        return is_read_once_cnf([c for c in cls if c & vis]) and is_read_once_cnf([c for c in cls if not (c & vis)])
    cvis, cq = {vlist[0]}, [vlist[0]]
    while cq:
        u = cq.pop()
        for w in vlist:
            if w != u and w not in adj[u] and w not in cvis: cvis.add(w); cq.append(w)
    if len(cvis) == len(vlist): return False
    A, B = cvis, set(vlist) - cvis
    cA, cB = set(), set()
    for c in cls:
        a, b = c & A, c & B
        if not a or not b: return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(cls): return False
    return is_read_once_cnf(list(cA)) and is_read_once_cnf(list(cB))


def restrict_cnf(clauses, v, val):
    out = []
    for c in clauses:
        if val == 1:
            if v not in c: out.append(c)
        else:
            nc = c - {v}
            if not nc: return [frozenset()]
            out.append(nc)
    cls = []
    for c in sorted(set(out), key=lambda s: (len(s), sorted(s))):
        if not any(k.issubset(c) for k in cls): cls.append(c)
    return cls


BASE_LB_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "base_lb")
BASE_CERTS = {"c6_fc_g7": "c6_bare_fc_7.jsonl", "k23_fc_g8": "k23_bare_fc_8.jsonl"}


def check_base_lb(cert_name, nv, edges, G):
    """Certify B_FC(f_G) >= G via an audited v4/v5 JSONL certificate (S1/S3/S4 only constrain
    MINIMUM-size circuits: UNSAT at G proves B != G; B >= G then gives B >= G+1)."""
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
    print(f"  BASE LB OK: {cert_name} certifies B_FC >= {header['target']} >= G={G} (graph-CNF iso checked)")


def verify_full_fc(tag, name, nv, edges, G, ub_gates, lrat_dir):
    verify_mon_ub(name, nv, edges, ub_gates)
    check_base_lb(BASE_CERTS[tag], nv, edges, G)
    tt = graph_tt(nv, edges)
    orbs, auts = compute_fc_orbits(nv, edges)
    tot_steps = 0
    for oi, (j0, k0, pa0, pb0) in enumerate(orbs):
        vpath = os.path.join(lrat_dir, f"{tag}_orb{oi}.vecs")
        lpath = os.path.join(lrat_dir, f"{tag}_orb{oi}.lrat")
        S_vecs = [int(w) for w in open(vpath).read().split()]
        clauses = build_factored_fc_cnf(len(edges), G, tt, S_vecs, j0, k0, pa0, pb0, 0)
        tot_steps += verify_lrat(clauses, lpath)
    print(f"VERIFIED OK [TIER-A LRAT FC (U_2) EXACT]: {name} -> B_FC = {G + 1} "
          f"(|Aut|={len(auts)}, {len(orbs)}/{len(orbs)} FC orbits UNSAT, {tot_steps:,} RUP steps checked!)")

    if tag == "k23_fc_g8":
        b3_edges = [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)]
        b3_tt = graph_tt(5, b3_edges)
        assert all(b3_tt[x << 1] == tt[x] for x in range(1 << 6))
        assert any(b3_tt[x << 1] != b3_tt[(x << 1) | 1] for x in range(1 << 6))
        print("VERIFIED OK [TIER-A COROLLARY]: Book B_3|_{e_0=0} == K_{2,3} & e_0 ess => B_FC(Book B_3) >= 10!")


def verify_f3_fc_g9(lrat_dir):
    verify_full_fc("c6_fc_g7", "C_6 bare", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)], 7,
                   [("&",0,2),("&",2,4),("&",0,4),("|",1,6),("|",3,7),("|",5,8),("&",9,10),("&",11,12)], lrat_dir)

    nv, edges, G = 6, [(0,1),(2,3),(4,5),(0,2),(2,4),(1,3),(3,5)], 9
    n = len(edges)
    verify_mon_ub("F3_bare", nv, edges,
                  [("&",3,5),("|",0,7),("|",3,4),("|",5,6),("&",9,10),("|",1,11),("&",4,6),("|",2,13),("&",8,12),("&",14,15)])
    check_base_lb("f3_bare_fc_9.jsonl", nv, edges, G)
    tt = graph_tt(nv, edges)
    f3_cnf = [frozenset(i for i, (u, v) in enumerate(edges) if u == w or v == w) for w in range(nv)]

    c6_tt = graph_tt(6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)])
    cyc_e = [0, 5, 6, 2, 4, 3]
    for x in range(1 << 6):
        fx = 0
        for b in range(6):
            if (x >> b) & 1: fx |= 1 << cyc_e[b]
        assert tt[fx] == c6_tt[x]

    f_e01 = restrict_cnf(f3_cnf, 0, 1)
    assert len(set().union(*restrict_cnf(f_e01, 3, 0))) == 5 and not is_read_once_cnf(restrict_cnf(f_e01, 3, 0))
    assert len(set().union(*restrict_cnf(f_e01, 3, 1))) == 5 and not is_read_once_cnf(restrict_cnf(f_e01, 3, 1))
    f_e21 = restrict_cnf(f3_cnf, 2, 1)
    assert len(set().union(*restrict_cnf(f_e21, 4, 0))) == 5 and not is_read_once_cnf(restrict_cnf(f_e21, 4, 0))
    assert len(set().union(*restrict_cnf(f_e21, 4, 1))) == 5 and not is_read_once_cnf(restrict_cnf(f_e21, 4, 1))

    def ess_vars(cnf): return set().union(*cnf) if cnf and cnf != [frozenset()] else set()
    def quick_lb(cnf):
        if not cnf or cnf == [frozenset()]: return 0
        if cnf == restrict_cnf(f3_cnf, 1, 0): return 8
        if cnf == f_e01 or cnf == f_e21: return 7
        k = len(ess_vars(cnf))
        return (k - 1) if is_read_once_cnf(cnf) else k

    killed = set()
    for i in range(n):
        for j in range(i + 1, n):
            for a in (0, 1):
                fxc = restrict_cnf(f3_cnf, i, a); fxnc = restrict_cnf(f3_cnf, i, 1 - a)
                dy = 2 if j in ess_vars(fxc) else 1
                for b in (0, 1):
                    fyc = restrict_cnf(f3_cnf, j, b); fync = restrict_cnf(f3_cnf, j, 1 - b)
                    dx = 2 if i in ess_vars(fyc) else 1
                    ok = False
                    if quick_lb(fxc) >= 10 - (dx + 1): ok = True
                    elif quick_lb(fyc) >= 10 - (dy + 1): ok = True
                    elif dx == 2 and quick_lb(fxnc) >= 8: ok = True
                    elif dy == 2 and quick_lb(fync) >= 8: ok = True
                    elif dx + dy >= 3:
                        # SOUND v4 PAIR_XY (as in verify_cert_v4/v5): eliminates exactly dx+dy gates
                        for cx in (0, 1):
                            for cy in (0, 1):
                                f2 = restrict_cnf(restrict_cnf(f3_cnf, i, cx), j, cy)
                                if f2 and f2 != [frozenset()] and quick_lb(f2) >= 10 - (dx + dy): ok = True; break
                            if ok: break
                    if ok: killed.add((i, j, a, b))
    assert len(killed) == 41, f"Expected 41 sound-v4-killed cases, got {len(killed)}"

    _, auts = compute_fc_orbits(nv, edges)
    for ap in auts: assert ap[1] == 1
    surv_orbs = [
        (0,1,0,1), (0,2,0,0), (0,3,0,0), (0,3,0,1), (0,4,0,0), (0,4,0,1),
        (3,4,0,0), (3,4,0,1), (3,5,0,0), (3,5,1,1), (3,6,0,0), (3,6,0,1), (3,6,1,1),
        (3,4,1,1), (3,5,0,1)
    ]
    surv_set = set(surv_orbs)
    for i in range(n):
        for j in range(i + 1, n):
            for a in (0, 1):
                for b in (0, 1):
                    if (i, j, a, b) in killed: continue
                    rep = min(((min(ap[i], ap[j]), max(ap[i], ap[j]), a if ap[i] < ap[j] else b, b if ap[i] < ap[j] else a) for ap in auts))
                    assert rep in surv_set

    assert any(tt[x] == 0 for x in range(1 << n) if (x >> 1) & 1) and any(tt[x] == 1 for x in range(1 << n) if (x >> 1) & 1)
    assert any(tt[x] == 0 for x in range(1 << n) if not (x & 1)) and any(tt[x] == 1 for x in range(1 << n) if not (x & 1))
    for m in range(n):
        if m == 1: continue
        for b in (0, 1):
            ess = any(((x >> m) & 1) == b and ((x >> 1) & 1) == 0 and tt[x] != tt[x | 2] for x in range(1 << n))
            if (m, b) not in {(0, 0), (2, 0)}: assert ess
    flips1 = [5, 13, 21, 29, 37, 69, 101]
    for x in flips1: assert ((x >> 1) & 1) == 0 and tt[x] == 0 and tt[x | 2] == 1
    for m in range(2, n):
        for b in (0, 1):
            assert any(((x >> 1) & 1) == 1 and ((x >> m) & 1) == b and (x & 1) == 0 and tt[x] != tt[x | 1] for x in range(1 << n))
    flips2 = [6, 14, 22, 30, 38, 54, 70, 78, 82, 86, 90, 94, 102, 114, 118]
    for x in flips2: assert ((x >> 1) & 1) == 1 and (x & 1) == 0 and tt[x] == 0 and tt[x | 1] == 1

    tot_steps = 0
    for oi, (j0, k0, pa0, pb0) in enumerate(surv_orbs):
        vpath = os.path.join(lrat_dir, f"f3_fc_g9_orb{oi}.vecs")
        lpath = os.path.join(lrat_dir, f"f3_fc_g9_orb{oi}.lrat")
        S_vecs = [int(w) for w in open(vpath).read().split()]
        m_ex = 2 if oi == 0 else 1
        fls = flips2 if oi == 0 else flips1
        clauses = build_factored_fc_cnf(n, G, tt, S_vecs, j0, k0, pa0, pb0, m_ex, fls)
        tot_steps += verify_lrat(clauses, lpath)
    print(f"VERIFIED OK [TIER-A LRAT+v4 FC (U_2) EXACT]: F3_bare -> B_FC = 10 = B_mon "
          f"(41/84 sound-v4-killed + 15/15 surviving FC orbits UNSAT, {tot_steps:,} RUP steps checked!)")


if __name__ == "__main__":
    lrat_dir = sys.argv[1]
    tags = sys.argv[2:] if len(sys.argv) > 2 else ["c6_fc_g7", "k23_fc_g8", "f3_fc_g9"]
    for t in tags:
        if t == "c6_fc_g7":
            verify_full_fc("c6_fc_g7", "C_6 bare", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)], 7,
                           [("&",0,2),("&",2,4),("&",0,4),("|",1,6),("|",3,7),("|",5,8),("&",9,10),("&",11,12)], lrat_dir)
        elif t == "k23_fc_g8":
            verify_full_fc("k23_fc_g8", "K_{2,3} bare", 5, [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)], 8,
                           [("|",2,4),("&",1,6),("|",0,7),("|",1,5),("&",2,9),("|",3,10),("|",4,5),("&",8,11),("&",12,13)], lrat_dir)
        elif t == "f3_fc_g9":
            verify_f3_fc_g9(lrat_dir)
        else:
            raise ValueError(f"Unknown tag: {t}")
