#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verifier for Round-5 explicit UB circuits:
  - COVER(Q_3) 19-gate monotone UB (4,096 / 4,096 inputs)
  - Wagner M_8 19-gate monotone UB (4,096 / 4,096 inputs)
  - Bare K_{3,3} 14-gate monotone UB (512 / 512 inputs)
  - Bare Prism_3 14-gate monotone UB (512 / 512 inputs)
  - Two C_4 + Bridge 11-gate monotone UB < UB_match = 13 (512 / 512 inputs)
"""

def verify_monotone_ub(name, nv, edges, gates):
    ne = len(edges)
    clauses = [0] * nv
    for idx, (u, v) in enumerate(edges):
        clauses[u] |= 1 << idx
        clauses[v] |= 1 << idx
    tot = 1 << ne
    for x in range(tot):
        expected = all((x & cm) != 0 for cm in clauses)
        w = [((x >> i) & 1) != 0 for i in range(ne)]
        for op, a, b in gates:
            w.append((w[a] and w[b]) if op == "&" else (w[a] or w[b]))
        if w[-1] != expected:
            raise AssertionError(f"{name}: mismatch at assignment x={x:0{ne}b}: got {w[-1]}, expected {expected}")
    print(f"VERIFIED OK [UB {name}]: {len(gates)} monotone gates exact on all {tot}/{tot} inputs!")

def build_match_ub(nv, edges, matching_edge_indices):
    ne = len(edges)
    inc = [[] for _ in range(nv)]
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)
    gates = []
    def add_or_tree(wires):
        assert len(wires) >= 1
        cur = wires[0]
        for w in wires[1:]:
            gates.append(("|", cur, w))
            cur = ne + len(gates) - 1
        return cur
    covered = set()
    factors = []
    for ei in matching_edge_indices:
        u, v = edges[ei]
        assert u not in covered and v not in covered
        covered.add(u); covered.add(v)
        ou = [e for e in inc[u] if e != ei]
        ov = [e for e in inc[v] if e != ei]
        wu = add_or_tree(ou)
        wv = add_or_tree(ov)
        gates.append(("&", wu, wv))
        and_w = ne + len(gates) - 1
        gates.append(("|", ei, and_w))
        factors.append(ne + len(gates) - 1)
    for v in range(nv):
        if v not in covered:
            factors.append(add_or_tree(inc[v]))
    cur = factors[0]
    for f in factors[1:]:
        gates.append(("&", cur, f))
        cur = ne + len(gates) - 1
    return gates

def main():
    q3_e = []
    for u in range(8):
        for b in range(3):
            v = u ^ (1 << b)
            if u < v:
                q3_e.append((u, v))
    q3_m = [i for i, e in enumerate(q3_e) if e in {(0, 4), (1, 3), (2, 6), (5, 7)}]
    q3_g = build_match_ub(8, q3_e, q3_m)
    assert len(q3_g) == 19
    verify_monotone_ub("COVER(Q_3)", 8, q3_e, q3_g)

    wagner_e = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(0,4),(1,5),(2,6),(3,7)]
    wagner_g = build_match_ub(8, wagner_e, [0, 2, 4, 6])
    assert len(wagner_g) == 19
    verify_monotone_ub("Wagner_M8", 8, wagner_e, wagner_g)

    k33_e = [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]
    k33_g = build_match_ub(6, k33_e, [0, 4, 8])
    assert len(k33_g) == 14
    verify_monotone_ub("K_{3,3}_bare", 6, k33_e, k33_g)

    p3_e = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    p3_g = build_match_ub(6, p3_e, [6, 7, 8])
    assert len(p3_g) == 14
    verify_monotone_ub("Prism_3_bare", 6, p3_e, p3_g)

    c4b_e = [(0,1),(1,2),(2,3),(3,0), (4,5),(5,6),(6,7),(7,4), (0,4)]
    c4b_g = [
        ("&", 2, 8), ("|", 3, 9), ("&", 1, 10), ("&", 0, 2), ("|", 11, 12),
        ("&", 6, 8), ("|", 7, 14), ("&", 5, 15), ("&", 4, 6), ("|", 16, 17),
        ("&", 13, 18),
    ]
    assert len(c4b_g) == 11
    verify_monotone_ub("Two_C4_bridge", 8, c4b_e, c4b_g)

if __name__ == "__main__":
    main()
