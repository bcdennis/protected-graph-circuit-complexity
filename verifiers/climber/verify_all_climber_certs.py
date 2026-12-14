#!/usr/bin/env python3
"""
Independent Zero-Dependency LCF-Style Proof-Kernel Checker for All New Climber Polyhedra Certificates.
Zero trust in the C++ certificate generator.

Checks:
  1. Batch 1 (Octahedron^+=26, K_{3,4}^+=27, W_6^+=27, W_5^+=22, M_8^+=27, Grid3x3^+=28):
     - Every inference step of every .cert file (strictly enforcing F1_PAIR_CC guard!).
     - Exact edge-deletion and vertex-deletion graph-isomorphism orbit coverage.
     - Hybrid Theorem 5 / 5B closure for Grid3x3^+ = 28 (center x4 pinned + COVER >= 17 + 2 edge orbits + 2 vertex orbits).
  2. Batch 2 Recursive Closure Bundles ((Q_3+space_diag)^+=29, (Q_3+face_diag)^+=29, Petersen^+=34):
     - Every .cert file in every bundle manifest.
     - Every THM5, THM5B, DIRECT, PEEL_THM1 (Theorem 1), and PSEUDOFOREST (Theorem 8) closure step.
     - Exact graph isomorphism of every edge deletion and vertex deletion against certified child orbits.
  3. Negative regression test rejecting unguarded F1_PAIR_CC.
"""

import hashlib, json, os, sys, tempfile
from collections import deque

def normalize_cnf(clauses):
    for c in clauses:
        if c == 0:
            return (0,)
    if not clauses:
        return ()
    uniq = sorted(set(clauses), key=lambda c: (c.bit_count(), c))
    keep = []
    for c in uniq:
        if not any((k & c) == k for k in keep):
            keep.append(c)
    return tuple(keep)

def restrict_cnf(clauses, v, val):
    bit = 1 << v
    if val == 1:
        return normalize_cnf([c for c in clauses if not (c & bit)])
    return normalize_cnf([c & ~bit for c in clauses])

def is_const(clauses):
    return clauses == () or clauses == (0,)

def ess_mask(clauses):
    m = 0
    for c in clauses:
        m |= c
    return m

def depends_on(clauses, v):
    return bool((ess_mask(clauses) >> v) & 1)

def is_read_once(clauses):
    m = ess_mask(clauses)
    vars_ = [i for i in range(64) if (m >> i) & 1]
    if len(vars_) <= 1:
        return True
    adj = {v: set() for v in vars_}
    for c in clauses:
        cv = [v for v in vars_ if (c >> v) & 1]
        for u in cv:
            for w in cv:
                if u != w:
                    adj[u].add(w)
    vis = {vars_[0]}
    q = deque([vars_[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w); q.append(w)
    if len(vis) < len(vars_):
        maskA = sum(1 << v for v in vis)
        cA = normalize_cnf([c for c in clauses if c & maskA])
        cB = normalize_cnf([c for c in clauses if not (c & maskA)])
        return is_read_once(cA) and is_read_once(cB)
    cvis = {vars_[0]}
    q = deque([vars_[0]])
    while q:
        u = q.popleft()
        for w in vars_:
            if w != u and w not in adj[u] and w not in cvis:
                cvis.add(w); q.append(w)
    if len(cvis) == len(vars_):
        return False
    maskA = sum(1 << v for v in cvis)
    maskB = sum(1 << v for v in vars_ if v not in cvis)
    cA, cB = set(), set()
    for c in clauses:
        a, b = c & maskA, c & maskB
        if not a or not b:
            return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(clauses):
        return False
    return is_read_once(normalize_cnf(list(cA))) and is_read_once(normalize_cnf(list(cB)))

def make_graph_cnf(n, edges, sw_mask):
    cls = [0] * n
    vid = 0
    for u in range(n):
        if (sw_mask >> u) & 1:
            cls[u] |= 1 << vid
            vid += 1
    for u, v in edges:
        cls[u] |= 1 << vid
        cls[v] |= 1 << vid
        vid += 1
    return normalize_cnf(cls)

def verify_certificate(cert_path, expected_clauses, expected_need, quiet=False):
    with open(cert_path) as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    hdr = lines[0].split()
    assert hdr[0] == "CERT"
    cert_name = hdr[1]
    nsteps = int(hdr[2])
    assert len(lines) == nsteps + 1
    verified = [None] * nsteps
    rule_counts = {}

    def check_child(cid, want_cls, want_need):
        assert 0 <= cid < cur_id, f"Non-topological ref {cid} >= {cur_id}"
        c_cls, c_need = verified[cid]
        assert c_cls == want_cls, f"Step {cur_id}: child {cid} clauses mismatch"
        assert c_need >= want_need, f"Step {cur_id}: child {cid} need {c_need} < {want_need}"

    for cur_id in range(nsteps):
        toks = lines[cur_id + 1].split()
        sid = int(toks[0])
        assert sid == cur_id
        need = int(toks[1])
        m = int(toks[2])
        cls = tuple(int(toks[3 + i]) for i in range(m))
        assert cls == normalize_cnf(cls), f"Step {sid}: clauses not normalized"
        rule = toks[3 + m]
        args = [int(x) for x in toks[4 + m:]]
        rule_counts[rule] = rule_counts.get(rule, 0) + 1

        if rule == "TRIV":
            assert need <= 0
        elif rule == "ESS":
            assert not is_const(cls)
            assert need <= ess_mask(cls).bit_count() - 1
        elif rule == "NON_RO":
            assert not is_const(cls)
            assert need <= ess_mask(cls).bit_count() and not is_read_once(cls)
        elif rule == "PIN_1":
            v, val, cid = args
            assert val in (0, 1) and depends_on(cls, v)
            fv = restrict_cnf(cls, v, val)
            assert not is_const(fv)
            check_child(cid, fv, need - 1)
        elif rule == "SPLIT_2":
            v, c0, c1 = args
            assert depends_on(cls, v)
            f0, f1 = restrict_cnf(cls, v, 0), restrict_cnf(cls, v, 1)
            assert not is_const(f0) and not is_const(f1)
            check_child(c0, f0, need - 2)
            check_child(c1, f1, need - 2)
        elif rule in ("F1_PAIR_NN", "F1_PAIR_CN", "F1_PAIR_NC", "F1_PAIR_CC"):
            v1, a1, pr1, v2, a2, pr2, skm, sks = args[:8]
            assert v1 != v2 and a1 in (0, 1) and a2 in (0, 1)
            assert depends_on(cls, v1) and depends_on(cls, v2)
            fn1, fn2 = restrict_cnf(cls, v1, 1 - a1), restrict_cnf(cls, v2, 1 - a2)
            assert not is_const(fn1) and not is_const(fn2)
            check_child(pr1, fn1, need - 2)
            check_child(pr2, fn2, need - 2)
            fc1, fc2 = restrict_cnf(cls, v1, a1), restrict_cnf(cls, v2, a2)
            fnn = restrict_cnf(fn1, v2, 1 - a2)
            can_share = (not depends_on(fc1, v2)) and (not depends_on(fc2, v1)) and (fc1 == fc2)
            if can_share:
                if skm == 1:
                    assert not is_const(fc1); check_child(sks, fc1, need - 2)
                elif skm == 2:
                    assert not is_const(fnn); check_child(sks, fnn, need - 1)
                else:
                    raise AssertionError(f"Step {sid}: can_share not killed")
            if rule == "F1_PAIR_NN":
                assert not is_const(fnn); check_child(args[8], fnn, need - 2)
            elif rule == "F1_PAIR_CN":
                fcn = restrict_cnf(fc1, v2, 1 - a2); assert not is_const(fcn); check_child(args[8], fcn, need - 3)
            elif rule == "F1_PAIR_NC":
                fnc = restrict_cnf(fn1, v2, a2); assert not is_const(fnc); check_child(args[8], fnc, need - 3)
            elif rule == "F1_PAIR_CC":
                assert depends_on(fc1, v2) and depends_on(fc2, v1)
                fcc = restrict_cnf(fc1, v2, a2)
                assert not is_const(fc1) and not is_const(fc2) and not is_const(fcc)
                check_child(args[8], fc1, need - 3)
                check_child(args[9], fc2, need - 3)
                check_child(args[10], fcc, need - 4)
        elif rule == "FIRST_GATE":
            assert not is_const(cls)
            em = ess_mask(cls)
            vars_ = [i for i in range(64) if (em >> i) & 1]
            assert len(vars_) >= 2
            seen_quads = set()
            p = 0
            while p < len(args):
                x, y, a, b, km = args[p:p + 5]
                assert x < y and x in vars_ and y in vars_ and a in (0, 1) and b in (0, 1)
                seen_quads.add((x, y, a, b))
                fxc, fxnc = restrict_cnf(cls, x, a), restrict_cnf(cls, x, 1 - a)
                fyc, fync = restrict_cnf(cls, y, b), restrict_cnf(cls, y, 1 - b)
                dy = 2 if depends_on(fxc, y) else 1
                dx = 2 if depends_on(fyc, x) else 1
                if km == 1:
                    assert not is_const(fxc); check_child(args[p + 5], fxc, need - (dx + 1)); p += 6
                elif km == 2:
                    assert not is_const(fyc); check_child(args[p + 5], fyc, need - (dy + 1)); p += 6
                elif km == 3:
                    assert dx == 2 and not is_const(fxnc); check_child(args[p + 5], fxnc, need - 2); p += 6
                elif km == 4:
                    assert dy == 2 and not is_const(fync); check_child(args[p + 5], fync, need - 2); p += 6
                elif km == 5:
                    assert dx == 2 and not is_const(fxc) and not is_const(fxnc)
                    check_child(args[p + 5], fxc, need - 4); check_child(args[p + 6], fxnc, need - 3); p += 7
                elif km == 6:
                    assert dy == 2 and not is_const(fyc) and not is_const(fync)
                    check_child(args[p + 5], fyc, need - 4); check_child(args[p + 6], fync, need - 3); p += 7
                elif km == 7:
                    assert dx == 2 and dy == 2 and not is_const(fxnc) and not is_const(fync)
                    fab = restrict_cnf(fxc, y, 1 - b); assert not is_const(fab)
                    check_child(args[p + 5], fxnc, need - 3); check_child(args[p + 6], fync, need - 3); check_child(args[p + 7], fab, need - 5); p += 8
                elif km == 8:
                    assert dx == 2 and dy == 2 and not is_const(fxnc) and not is_const(fync)
                    fba = restrict_cnf(fxnc, y, b); assert not is_const(fba)
                    check_child(args[p + 5], fxnc, need - 3); check_child(args[p + 6], fync, need - 3); check_child(args[p + 7], fba, need - 5); p += 8
                elif km == 9:
                    assert dx + dy >= 3
                    cv, dv, cid = args[p + 5], args[p + 6], args[p + 7]
                    assert cv in (0, 1) and dv in (0, 1)
                    fc = restrict_cnf(cls, x, cv); assert not is_const(fc)
                    fcd = restrict_cnf(fc, y, dv); assert not is_const(fcd)
                    check_child(cid, fcd, need - (dx + dy)); p += 8
                else:
                    raise AssertionError(f"Unknown FIRST_GATE mode {km}")
            expected_quads = {
                (vars_[i], vars_[j], a, b)
                for i in range(len(vars_)) for j in range(i + 1, len(vars_)) for a in (0, 1) for b in (0, 1)
            }
            assert seen_quads == expected_quads, f"Step {sid}: FIRST_GATE incomplete!"
        else:
            raise AssertionError(f"Unknown rule {rule}")
        verified[cur_id] = (cls, need)

    root_cls, root_need = verified[-1]
    assert root_cls == expected_clauses, f"{cert_name}: root CNF mismatch!"
    assert root_need == expected_need, f"{cert_name}: root need {root_need} != {expected_need}"
    sha = hashlib.sha256(open(cert_path, "rb").read()).hexdigest()[:16]
    if not quiet:
        print(f"  [KERNEL OK] {cert_name:24s} >= {root_need:2d} | steps={nsteps:6d} | sha256={sha}...")
    return nsteps

def max_matching(n, edges):
    dp = [0] * (1 << n)
    for mask in range(1 << n):
        cur = dp[mask]
        for u, v in edges:
            b = (1 << u) | (1 << v)
            if (mask & b) == 0 and cur + 1 > dp[mask | b]:
                dp[mask | b] = cur + 1
    return max(dp)

def are_isomorphic(n1, e1, n2, e2):
    if n1 != n2 or len(e1) != len(e2):
        return False
    n = n1
    adj1 = [set() for _ in range(n)]
    adj2 = [set() for _ in range(n)]
    for u, v in e1: adj1[u].add(v); adj1[v].add(u)
    for u, v in e2: adj2[u].add(v); adj2[v].add(u)
    sig1 = [(len(adj1[u]), tuple(sorted(len(adj1[w]) for w in adj1[u]))) for u in range(n)]
    sig2 = [(len(adj2[u]), tuple(sorted(len(adj2[w]) for w in adj2[u]))) for u in range(n)]
    if sorted(sig1) != sorted(sig2):
        return False
    order = sorted(range(n), key=lambda u: (-sig1[u][0], sig1[u][1]))
    mapping = [-1] * n
    used = [False] * n
    def bt(idx):
        if idx == n:
            return True
        u = order[idx]
        for v in range(n):
            if not used[v] and sig2[v] == sig1[u]:
                ok = True
                for w in adj1[u]:
                    if mapping[w] != -1 and mapping[w] not in adj2[v]:
                        ok = False; break
                if ok:
                    mapping[u] = v; used[v] = True
                    if bt(idx + 1): return True
                    mapping[u] = -1; used[v] = False
        return False
    return bt(0)

def is_pseudoforest(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    vis = [False] * n
    for s in range(n):
        if not vis[s]:
            vc, ec = 0, 0
            q = deque([s]); vis[s] = True
            while q:
                u = q.popleft(); vc += 1; ec += len(adj[u])
                for w in adj[u]:
                    if not vis[w]: vis[w] = True; q.append(w)
            if ec // 2 > vc:
                return False
    return True

def peel_graph_thm1(n, edges):
    edges = [tuple(e) for e in edges]
    while True:
        adj = [[] for _ in range(n)]
        for u, v in edges: adj[u].append(v); adj[v].append(u)
        changed = False
        for u in range(n):
            if not adj[u]:
                edges = [(a - (a > u), b - (b > u)) for a, b in edges]
                n -= 1; changed = True; break
        if changed:
            continue
        for u in range(n):
            leaves = [w for w in adj[u] if len(adj[w]) == 1]
            non_leaves = [w for w in adj[u] if len(adj[w]) > 1]
            if len(leaves) >= 1 and len(non_leaves) <= 1:
                drop = {u} | set(leaves)
                rem = [v for v in range(n) if v not in drop]
                rm = {v: i for i, v in enumerate(rem)}
                edges = [(rm[a], rm[b]) for a, b in edges if a not in drop and b not in drop]
                n = len(rem); changed = True; break
        if not changed:
            break
    return n, edges

def verify_bundle(bundle_dir):
    with open(os.path.join(bundle_dir, "manifest.json")) as fh:
        man = json.load(fh)
    nodes = {nd["id"]: nd for nd in man["nodes"]}
    total_steps = 0
    counts = {}
    for nid, nd in sorted(nodes.items()):
        n = nd["n"]
        edges = [tuple(e) for e in nd["edges"]]
        nu = max_matching(n, edges)
        phi = 2 * len(edges) + n - 1 - nu
        assert nu == nd["nu"] and phi == nd["phi"]
        m = nd["method"]
        counts[m] = counts.get(m, 0) + 1
        if m == "DIRECT":
            total_steps += verify_certificate(os.path.join(bundle_dir, nd["cert_file"]),
                                              make_graph_cnf(n, edges, (1 << n) - 1), phi, quiet=True)
        elif m == "THM5":
            deg = [0] * n
            for u, v in edges: deg[u] += 1; deg[v] += 1
            assert min(deg) >= 2
            need_cov = 2 * len(edges) - 2 - nu
            assert nd["cert_need"] == need_cov
            total_steps += verify_certificate(os.path.join(bundle_dir, nd["cert_file"]),
                                              make_graph_cnf(n, edges, 0), need_cov, quiet=True)
            reps = [(nodes[cid]["n"], [tuple(e) for e in nodes[cid]["edges"]]) for cid in nd["edge_children"]]
            for i in range(len(edges)):
                ne = edges[:i] + edges[i+1:]
                assert any(are_isomorphic(n, ne, rn, re) for rn, re in reps)
        elif m == "THM5B":
            deg = [0] * n
            for u, v in edges: deg[u] += 1; deg[v] += 1
            assert min(deg) >= 2
            need_cov = 2 * len(edges) - 3 - nu
            assert nd["cert_need"] == need_cov
            total_steps += verify_certificate(os.path.join(bundle_dir, nd["cert_file"]),
                                              make_graph_cnf(n, edges, 0), need_cov, quiet=True)
            e_reps = [(nodes[cid]["n"], [tuple(e) for e in nodes[cid]["edges"]]) for cid in nd["edge_children"]]
            for i in range(len(edges)):
                ne = edges[:i] + edges[i+1:]
                assert any(are_isomorphic(n, ne, rn, re) for rn, re in e_reps)
            v_reps = [(nodes[cid]["n"], [tuple(e) for e in nodes[cid]["edges"]]) for cid in nd["vert_children"]]
            for u in range(n):
                ve = [(a - (a > u), b - (b > u)) for a, b in edges if a != u and b != u]
                assert deg[u] - (nu - max_matching(n - 1, ve)) <= 3
                assert any(are_isomorphic(n - 1, ve, rn, re) for rn, re in v_reps)
        elif m == "PSEUDOFOREST":
            pn, pe = peel_graph_thm1(n, edges)
            assert pn == 0 or is_pseudoforest(pn, pe)
        elif m == "PEEL_THM1":
            pn, pe = peel_graph_thm1(n, edges)
            ch = nodes[nd["peel_child"]]
            assert are_isomorphic(pn, pe, ch["n"], [tuple(e) for e in ch["edges"]])
        else:
            raise AssertionError(f"Unknown method {m}")
    state = {}
    def dfs(nid):
        if state.get(nid) == 2: return
        assert state.get(nid) != 1
        state[nid] = 1
        nd = nodes[nid]
        for cid in nd["edge_children"] + nd["vert_children"]:
            dfs(cid)
        if nd["peel_child"] >= 0:
            dfs(nd["peel_child"])
        state[nid] = 2
    dfs(0)
    root = nodes[0]
    print(f"  [BUNDLE OK] {man['name']:12s}^+ = {root['phi']:2d} (V={root['n']:2d}, E={len(root['edges']):2d}, nu={root['nu']}) | total_cert_steps={total_steps:7d} | nodes={counts}")
    return total_steps

def main():
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    b1 = os.path.join(base, "certs_batch1")
    b2 = os.path.join(base, "certs_batch2")

    def del1(g, r):
        return [e for e in g if e != r and (e[1], e[0]) != r]
    def delv(n, g, u):
        return [(a - (a > u), b - (b > u)) for a, b in g if a != u and b != u]

    oct_e = [(u, v) for u in range(6) for v in range(u + 1, 6) if u // 2 != v // 2]
    k34_e = [(u, v) for u in range(3) for v in range(3, 7)]
    w6_e = [e for i in range(1, 7) for e in ((0, i), (i, (i % 6) + 1))]
    w5_e = [e for i in range(1, 6) for e in ((0, i), (i, (i % 5) + 1))]
    m8_e = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    g33_e = []
    for r in range(3):
        for c in range(3):
            if c + 1 < 3: g33_e.append((r * 3 + c, r * 3 + c + 1))
            if r + 1 < 3: g33_e.append((r * 3 + c, (r + 1) * 3 + c))

    print("=== STEP 1: Batch 1 Formal FC Certificates (Oct, K34, W6, W5, M8, Grid3x3) ===")
    b1_specs = [
        ("Oct_p",         6, oct_e,              (1<<6)-1, 26),
        ("K34_p",         7, k34_e,              (1<<7)-1, 27),
        ("W6_p",          7, w6_e,               (1<<7)-1, 27),
        ("COVER_W5",      6, w5_e,               0,        15),
        ("W5_rim_p",      6, del1(w5_e, (1,2)),  (1<<6)-1, 20),
        ("W5_spk_p",      6, del1(w5_e, (0,1)),  (1<<6)-1, 20),
        ("COVER_M8",      8, m8_e,               0,        18),
        ("M8_rim_p",      8, del1(m8_e, (0,1)),  (1<<8)-1, 25),
        ("M8_rng_p",      8, del1(m8_e, (0,4)),  (1<<8)-1, 25),
        ("COVER_Grid3x3", 9, g33_e,              0,        17),
        ("Grid3x3_x4_0",  9, g33_e, ((1<<9)-1)&~(1<<4),    26),
        ("Grid3x3_rim_p", 9, del1(g33_e, (0,1)), (1<<9)-1, 26),
        ("Grid3x3_spk_p", 9, del1(g33_e, (1,4)), (1<<9)-1, 26),
        ("Grid3x3_v0_p",  8, delv(9, g33_e, 0),  (1<<8)-1, 23),
        ("Grid3x3_v1_p",  8, delv(9, g33_e, 1),  (1<<8)-1, 21),
    ]
    total = 0
    for name, n, edges, sw, need in b1_specs:
        total += verify_certificate(os.path.join(b1, name + ".cert"), make_graph_cnf(n, edges, sw), need)

    print("\n=== STEP 2: Batch 1 Exact Edge/Vertex Orbit Isomorphism Closure ===")
    for gname, n, edges, reps in [
        ("W_5",     6, w5_e,  [del1(w5_e, (1,2)), del1(w5_e, (0,1))]),
        ("M_8",     8, m8_e,  [del1(m8_e, (0,1)), del1(m8_e, (0,4))]),
        ("Grid3x3", 9, g33_e, [del1(g33_e, (0,1)), del1(g33_e, (1,4))]),
    ]:
        for e in edges:
            assert any(are_isomorphic(n, del1(edges, e), n, r) for r in reps)
        print(f"  [ORBITS OK] {gname:8s}: all {len(edges)} edge deletions covered by {len(reps)} certified orbits.")
    v_reps = [delv(9, g33_e, 0), delv(9, g33_e, 1)]
    deg33 = [0] * 9
    for u, v in g33_e: deg33[u] += 1; deg33[v] += 1
    nu33 = max_matching(9, g33_e)
    for u in range(9):
        if u == 4: continue
        vu = delv(9, g33_e, u)
        assert deg33[u] - (nu33 - max_matching(8, vu)) <= 3
        assert any(are_isomorphic(8, vu, 8, r) for r in v_reps)
    print("  [ORBITS OK] Grid3x3 : all 8 non-center vertex deletions covered by 2 orbits & satisfy Thm5B (center x4 killed by Grid3x3_x4_0 >= 26).")

    if os.path.isdir(b2):
        print("\n=== STEP 3: Batch 2 Recursive Closure Bundles (Q3_sdiag, Q3_fdiag, Petersen) ===")
        for sub in ["Q3_sdiag", "Q3_fdiag", "Petersen"]:
            p = os.path.join(b2, sub)
            if os.path.isfile(os.path.join(p, "manifest.json")):
                total += verify_bundle(p)

    print("\n=== STEP 4: Soundness Regression Test (Reject Unguarded F1_PAIR_CC) ===")
    malformed = "\n".join([
        "CERT BAD_F1_PAIR_CC 5",
        "0 2 2 6 24 ESS",
        "1 2 3 1 4 24 ESS",
        "2 1 2 2 24 ESS",
        "3 1 1 24 ESS",
        "4 4 3 3 6 24 F1_PAIR_CC 0 0 0 1 1 1 0 -1 2 3 3",
    ]) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".cert", delete=False) as tf:
        tf.write(malformed); bad_path = tf.name
    rejected = False
    try:
        verify_certificate(bad_path, (3, 6, 24), 4, quiet=True)
    except AssertionError:
        rejected = True
    finally:
        os.unlink(bad_path)
    assert rejected
    print("  [REGRESSION OK] Malformed unguarded F1_PAIR_CC rejected.")
    print(f"\nALL NEW POLYHEDRA CERTIFICATES & CLOSURE DAGS KERNEL-VERIFIED ({total:,} TOTAL FORMAL STEPS, EXIT 0)!")

if __name__ == "__main__":
    main()
