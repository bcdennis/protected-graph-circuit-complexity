#!/usr/bin/env python3
"""Independent kernel verification for Batch 3 compact Theorem 5B certificates + K_4 . T base certificates."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_all_climber_certs import verify_certificate, make_graph_cnf, are_isomorphic

def max_matching(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    memo = {}
    def dp(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        u = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << u)
        best = dp(rest)
        nbrs = adj[u] & rest
        while nbrs:
            lb = nbrs & -nbrs
            v = lb.bit_length() - 1
            nbrs ^= lb
            val = 1 + dp(rest ^ (1 << v))
            if val > best:
                best = val
        memo[mask] = best
        return best
    return dp((1 << n) - 1)

def phi(n, edges):
    return 2 * len(edges) + n - 1 - max_matching(n, edges)

def deg(n, edges, u):
    return sum(1 for a, b in edges if a == u or b == u)

def main():
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    b3 = os.path.join(base, "certs_batch3")

    def del1(g, r):
        return [e for e in g if e != r and (e[1], e[0]) != r]
    def delv(n, g, u):
        return [(a - (a > u), b - (b > u)) for a, b in g if a != u and b != u]

    oct_e = [(u, v) for u in range(6) for v in range(u + 1, 6) if u // 2 != v // 2]
    w4_e  = [e for i in range(1, 5) for e in ((0, i), (i, (i % 4) + 1))]
    k34_e = [(u, v) for u in range(3) for v in range(3, 7)]
    k24_e = [(u, v) for u in range(2) for v in range(2, 6)]
    k33_e = [(u, v) for u in range(3) for v in range(3, 6)]
    w6_e  = [e for i in range(1, 7) for e in ((0, i), (i, (i % 6) + 1))]
    k4_e  = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    g34_e = []
    for r in range(3):
        for c in range(4):
            if c + 1 < 4: g34_e.append((r * 4 + c, r * 4 + c + 1))
            if r + 1 < 3: g34_e.append((r * 4 + c, (r + 1) * 4 + c))
    p5_e = [e for i in range(5) for e in ((i, (i + 1) % 5), (5 + i, 5 + (i + 1) % 5), (i, 5 + i))]

    print("=== BATCH 3: Compact Theorem 5B Polyhedra, K_4 + r*w_0 & Bonus COVER Certificates ===")
    # (name, n, edges, sw_mask, need, kind)
    # kind in {"FULL_PHI", "COVER_5B", "PIN_1", "COVER_BONUS"}
    specs = [
        ("COVER_Oct_5B",     6, oct_e,              0,                   18, "COVER_5B"),
        ("Oct_minus_e_p",    6, del1(oct_e, (0,2)), (1<<6)-1,            24, "FULL_PHI"),
        ("COVER_K34_5B",     7, k34_e,              0,                   18, "COVER_5B"),
        ("K34_minus_e_p",    7, del1(k34_e, (0,3)), (1<<7)-1,            25, "FULL_PHI"),
        ("K24_p",            6, k24_e,              (1<<6)-1,            19, "FULL_PHI"),
        ("COVER_W6_5B",      7, w6_e,               0,                   18, "COVER_5B"),
        ("W6_x0_0",          7, w6_e,               ((1<<7)-1)&~1,       25, "PIN_W6"),
        ("W6_rim_p",         7, del1(w6_e, (1,2)),  (1<<7)-1,            25, "FULL_PHI"),
        ("W6_spk_p",         7, del1(w6_e, (0,1)),  (1<<7)-1,            25, "FULL_PHI"),
        ("W6_v1_p",          6, delv(7, w6_e, 1),   (1<<6)-1,            20, "FULL_PHI"),
        ("COVER_Grid3x4_25",12, g34_e,              0,                   25, "COVER_BONUS"),
        ("COVER_Prism5",    10, p5_e,               0,                   23, "COVER_BONUS"),
    ]
    for r in range(1, 6):
        e = list(k4_e) + [(0, 4 + i) for i in range(r)]
        specs.append((f"K4_{r}w0_x0", 4 + r, e, ((1 << (4 + r)) - 1) & ~1, 12 + 3 * r, "PIN_1"))

    total = 0
    certified = {}
    for name, n, edges, sw, need, kind in specs:
        if kind == "FULL_PHI":
            assert need == phi(n, edges), f"{name}: need={need} != phi={phi(n, edges)}"
        elif kind == "COVER_5B":
            target = 2 * len(edges) - 3 - max_matching(n, edges)
            assert need >= target, f"{name}: need={need} < Thm5B target {target}"
        elif kind == "PIN_1":
            assert need == phi(n, edges) - 1, f"{name}: need={need} != phi-1={phi(n, edges)-1}"
        elif kind == "PIN_W6":
            assert need == phi(n, edges) - 2, f"{name}: need={need} != phi-2={phi(n, edges)-2}"
        p = os.path.join(b3, name + ".cert")
        assert os.path.isfile(p), f"Missing required certificate: {p}"
        total += verify_certificate(p, make_graph_cnf(n, edges, sw), need)
        certified[name] = need

    # Exact Theorem 5B edge-orbit, vertex-orbit, and numerical closure assertions:
    # 1. Octahedron (Phi = 26): all edges ~= Oct-e (24 >= 24), all vertices ~= W_4 (Phi=18, Milestone 2 W4_p.cert; d=4, 4+18=22 >= 26-4)
    phi_oct, nu_oct = phi(6, oct_e), max_matching(6, oct_e)
    assert phi_oct == 26 and certified["COVER_Oct_5B"] >= 2 * len(oct_e) - 3 - nu_oct
    for e in oct_e:
        assert are_isomorphic(6, del1(oct_e, e), 6, del1(oct_e, (0, 2)))
        assert certified["Oct_minus_e_p"] >= phi_oct - 2
    assert phi(5, w4_e) == 18
    for u in range(6):
        gv = delv(6, oct_e, u)
        assert are_isomorphic(5, gv, 5, w4_e)
        assert deg(6, oct_e, u) + phi(5, gv) >= phi_oct - 4
        assert deg(6, oct_e, u) - (nu_oct - max_matching(5, gv)) <= 3

    # 2. K_{3,4} (Phi = 27): all edges ~= K34-e (25 >= 25),
    #    3-side vertices (d=4) ~= K_{2,4} (certified K24_p >= 19 == Phi; 4+19=23 >= 27-4),
    #    4-side vertices (d=3) ~= K_{3,3} (Phi=20, Milestone 2 K33_p.cert; 3+20=23 >= 27-4).
    phi_k34, nu_k34 = phi(7, k34_e), max_matching(7, k34_e)
    assert phi_k34 == 27 and certified["COVER_K34_5B"] >= 2 * len(k34_e) - 3 - nu_k34
    for e in k34_e:
        assert are_isomorphic(7, del1(k34_e, e), 7, del1(k34_e, (0, 3)))
        assert certified["K34_minus_e_p"] >= phi_k34 - 2
    assert phi(6, k24_e) == 19 and certified["K24_p"] == 19
    assert phi(6, k33_e) == 20
    for u in range(7):
        gv = delv(7, k34_e, u)
        if u < 3:
            assert are_isomorphic(6, gv, 6, k24_e)
            lb_v = certified["K24_p"]
        else:
            assert are_isomorphic(6, gv, 6, k33_e)
            lb_v = phi(6, k33_e)
        assert deg(7, k34_e, u) + lb_v >= phi_k34 - 4
        assert deg(7, k34_e, u) - (nu_k34 - max_matching(6, gv)) <= 3

    # 3. W_6 (Phi = 27): Hybrid Thm 5/5B:
    #    all edges in {rim, spk} (25 >= 25), hub x_0 killed by W6_x0_0 >= 25 (Phi - 2),
    #    all 6 rim vertices (d=3) ~= W_6 - v_1 (certified W6_v1_p >= 20 == Phi; 3+20=23 >= 27-4).
    phi_w6, nu_w6 = phi(7, w6_e), max_matching(7, w6_e)
    assert phi_w6 == 27 and certified["COVER_W6_5B"] >= 2 * len(w6_e) - 3 - nu_w6
    assert certified["W6_x0_0"] >= phi_w6 - 2
    for e in w6_e:
        assert are_isomorphic(7, del1(w6_e, e), 7, del1(w6_e, (1, 2))) or are_isomorphic(7, del1(w6_e, e), 7, del1(w6_e, (0, 1)))
        assert certified["W6_rim_p"] >= phi_w6 - 2 and certified["W6_spk_p"] >= phi_w6 - 2
    for u in range(1, 7):
        gv = delv(7, w6_e, u)
        assert are_isomorphic(6, gv, 6, delv(7, w6_e, 1))
        assert deg(7, w6_e, u) + certified["W6_v1_p"] >= phi_w6 - 4
        assert deg(7, w6_e, u) - (nu_w6 - max_matching(6, gv)) <= 3

    print("  [ORBITS+THM5B OK] Compact Octahedron (26), K_{3,4} (27, K24_p=19), and W_6 (27) full edge & vertex orbits + exact Phi/Thm5B inequalities verified.")
    print(f"BATCH 3 VERIFICATION COMPLETE ({total:,} steps, EXIT 0).")

if __name__ == "__main__":
    main()
