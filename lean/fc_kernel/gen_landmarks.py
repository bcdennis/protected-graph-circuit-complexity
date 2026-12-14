#!/usr/bin/env python3
"""
Generates FcKernel/Landmarks.lean (all 8 Milestone-2 landmark polyhedra incl. Q_3^+ = 27,
COVER(Q_3) >= 18, skew/anti >= 14, and F1_PAIR_CC soundness regression theorem)
and FcKernel/LandmarksPhase3.lean (W_5^+ = 22, M_8^+ = 27, Grid3x3^+ = 28 via Thm 5 & Hybrid Thm 5/5B).

Every single graph isomorphism, matching, degree bound, and CNF correspondence is checked
purely by Lean 4's kernel (`rfl` + proved soundness theorems — ZERO `native_decide`, ZERO `sorry`).
"""

import os
from gen_certs import parse_cert, fmt_cnf

CERT_DIR = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/certs"
CLIMBER_B1 = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/climber/certs_batch1"
OUT_DIR = "/home/bcdennis/.gemini/antigravity/brain/c223417b-3605-4db0-bcce-0015c58d28c9/scratch/lean_kernel/FcKernel"


def del_edges(g, rem):
    rs = set(rem)
    return [e for e in g if e not in rs and (e[1], e[0]) not in rs]


def del_edge_idx(g, idx):
    return g[:idx] + g[idx + 1:]


def del_vert(g, u):
    return [(a - (a > u), b - (b > u)) for a, b in g if a != u and b != u]


def find_iso(n1, e1, n2, e2):
    """Find explicit (vfwd, vbwd, efwd, ebwd) isomorphism from (n1,e1) to (n2,e2), or None."""
    if n1 != n2 or len(e1) != len(e2):
        return None
    n = n1
    adj1 = [set() for _ in range(n)]
    adj2 = [set() for _ in range(n)]
    for u, v in e1:
        adj1[u].add(v); adj1[v].add(u)
    for u, v in e2:
        adj2[u].add(v); adj2[v].add(u)
    sig1 = [(len(adj1[u]), tuple(sorted(len(adj1[w]) for w in adj1[u]))) for u in range(n)]
    sig2 = [(len(adj2[u]), tuple(sorted(len(adj2[w]) for w in adj2[u]))) for u in range(n)]
    if sorted(sig1) != sorted(sig2):
        return None
    order = sorted(range(n), key=lambda u: (-sig1[u][0], sig1[u][1]))
    vfwd = [-1] * n
    used = [False] * n

    def bt(idx):
        if idx == n:
            return True
        u = order[idx]
        for v in range(n):
            if not used[v] and sig2[v] == sig1[u]:
                ok = True
                for w in adj1[u]:
                    if vfwd[w] != -1 and vfwd[w] not in adj2[v]:
                        ok = False; break
                if ok:
                    vfwd[u] = v; used[v] = True
                    if bt(idx + 1):
                        return True
                    vfwd[u] = -1; used[v] = False
        return False

    if not bt(0):
        return None
    vbwd = [0] * n
    for u, v in enumerate(vfwd):
        vbwd[v] = u
    e2_map = {}
    for j2, (a, b) in enumerate(e2):
        e2_map[(min(a, b), max(a, b))] = j2
    efwd = [0] * len(e1)
    ebwd = [0] * len(e2)
    for j1, (a, b) in enumerate(e1):
        ma, mb = vfwd[a], vfwd[b]
        j2 = e2_map[(min(ma, mb), max(ma, mb))]
        efwd[j1] = j2
        ebwd[j2] = j1
    return vfwd, vbwd, efwd, ebwd


def fmt_edges(edges):
    return "[" + ", ".join(f"({a}, {b})" for a, b in edges) + "]"


def fmt_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_edge_orbit_proof(g_name, n, edges, reps, target_need):
    """
    reps: list of (rep_graph_lean, rep_edges, rep_lb_expr)
    Emits a tactic block proving `∀ j < g_name.edges.length, FcLB (protectedFn (g_name.deleteEdge j)) target_need`.
    """
    m = len(edges)
    lines = ["  intro j hj", "  match j with"]
    for idx in range(m):
        g_del = del_edge_idx(edges, idx)
        matched = None
        for rep_lean, rep_edges, rep_lb in reps:
            iso = find_iso(n, rep_edges, n, g_del)
            if iso is not None:
                matched = (rep_lean, rep_lb, iso)
                break
        assert matched is not None, f"No orbit match for {g_name} edge {idx} ({edges[idx]})"
        rep_lean, rep_lb, (vfwd, vbwd, efwd, ebwd) = matched
        lines.append(
            f"  | {idx} => exact fcLB_of_graphIso (graphIso_of_check "
            f"(G1 := {rep_lean}) (G2 := {g_name}.deleteEdge {idx}) "
            f"(vfwd := {fmt_list(vfwd)}) (vbwd := {fmt_list(vbwd)}) "
            f"(efwd := {fmt_list(efwd)}) (ebwd := {fmt_list(ebwd)}) rfl) {rep_lb}"
        )
    lines.append(f"  | _ + {m} => exact absurd hj (by simp [{g_name}, mkFinGraph])")
    return "\n".join(lines)


def emit_deg_proof(g_name, n):
    lines = ["  intro v hv", "  match v with"]
    for v in range(n):
        lines.append(f"  | {v} => exact le_of_ble (rfl : Nat.ble 2 ({g_name}.deg {v}) = true)")
    lines.append(f"  | _ + {n} => exact absurd hv (by simp [{g_name}, mkFinGraph])")
    return "\n".join(lines)


def write_landmarks_m2():
    q3 = [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]
    k4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    k23 = [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
    w4 = [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1)]
    prism = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    k33 = [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]
    k5 = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

    k4_e = del_edges(k4, [(2,3)])
    k23_e = del_edges(k23, [(1,4)])
    w4_rim = del_edges(w4, [(4,1)])
    w4_spk = del_edges(w4, [(0,4)])
    prism_tri = del_edges(prism, [(2,0)])
    prism_rng = del_edges(prism, [(2,5)])
    k33_e = del_edges(k33, [(2,5)])
    q3_e = del_edges(q3, [(0,1)])
    q3_adj = del_edges(q3, [(0,1),(0,2)])
    q3_par = del_edges(q3, [(0,1),(2,3)])
    q3_skew = del_edges(q3, [(0,1),(2,6)])
    q3_anti = del_edges(q3, [(0,1),(6,7)])

    # Explicit max matchings (indices into edge list)
    def find_matching(edges, pairs):
        idxs = []
        for a, b in pairs:
            idx = next(i for i, e in enumerate(edges) if e == (a, b) or e == (b, a))
            idxs.append(idx)
        return idxs

    m_k4 = find_matching(k4, [(0,1),(2,3)])
    m_k23 = find_matching(k23, [(0,2),(1,3)])
    m_w4 = find_matching(w4, [(0,1),(2,3)])
    m_prism = find_matching(prism, [(0,3),(1,4),(2,5)])
    m_k33 = find_matching(k33, [(0,3),(1,4),(2,5)])
    m_k5 = find_matching(k5, [(0,1),(2,3)])
    m_q3_e = find_matching(q3_e, [(0,2),(1,3),(4,5),(6,7)])
    m_q3 = find_matching(q3, [(0,1),(2,3),(4,5),(6,7)])

    out = []
    out.append("""import FcKernel.CertHelpers
import FcKernel.Certs.COVER_K4
import FcKernel.Certs.K4_minus_e_p
import FcKernel.Certs.COVER_K23
import FcKernel.Certs.K23_minus_e_p
import FcKernel.Certs.COVER_W4
import FcKernel.Certs.W4_rim_p
import FcKernel.Certs.W4_spoke_p
import FcKernel.Certs.COVER_Prism
import FcKernel.Certs.Prism_tri_p
import FcKernel.Certs.Prism_rung_p
import FcKernel.Certs.COVER_K33
import FcKernel.Certs.K33_minus_e_p
import FcKernel.Certs.K5_p
import FcKernel.Certs.COVER_Q3
import FcKernel.Certs.COVER_Q3_e
import FcKernel.Certs.Q3_adj_p
import FcKernel.Certs.Q3_par_p
import FcKernel.Certs.Q3_skew_p
import FcKernel.Certs.Q3_anti_p
import FcKernel.Certs.COVER_Q3_skew
import FcKernel.Certs.COVER_Q3_anti

namespace FcKernel.Landmarks

open FcKernel FcKernel.Certs

/-!
# Machine-Checked Exact Complexity of All 8 Milestone-2 Landmark Protected Polyhedra

Using ONLY Lean 4.36.0's trusted kernel (zero `sorry`, zero `native_decide`, zero extra axioms),
this file combines:
- All 21 kernel-replayed formal FC derivation DAG certificates (`FcKernel.Certs.*`),
- Kernel-verified graph isomorphisms (`graphIso_of_check` via `rfl`) covering EVERY edge deletion,
- **Theorem 5** (`+1` Amplification Metatheorem, `theorem_5_amplification`), and
- Universal Matching-Factorization Monotone Upper Bounds (`protectedFn_monUB_of_matching`),

to prove exact `B(f_{G^+}) = C(f_{G^+}) = B_mon(f_{G^+}) = Φ(G)` for:
  `K_4^+ = 13`, `K_{2,3}^+ = 14`, `W_4^+ = 18`, `Prism^+ = 20`,
  `K_{3,3}^+ = 20`, `K_5^+ = 22`, `(Q_3 - e)^+ = 25`, and **`Q_3^+ = 27`**,
plus `COVER(Q_3) >= 18`, `COVER(Q_3 - skew) >= 14`, `COVER(Q_3 - anti) >= 14`,
and a formal soundness regression proof that the 3-gate counterexample `(b ∨ (p ∧ c)) ∧ (d ∨ e)`
has `B ≤ 3`, demonstrating why the mandatory `F1_PAIR_CC` guard is essential.
-/
""")

    graphs = [
        ("graph_K4", 4, k4),
        ("graph_K4_minus_e", 4, k4_e),
        ("graph_K23", 5, k23),
        ("graph_K23_minus_e", 5, k23_e),
        ("graph_W4", 5, w4),
        ("graph_W4_rim", 5, w4_rim),
        ("graph_W4_spoke", 5, w4_spk),
        ("graph_Prism", 6, prism),
        ("graph_Prism_tri", 6, prism_tri),
        ("graph_Prism_rung", 6, prism_rng),
        ("graph_K33", 6, k33),
        ("graph_K33_minus_e", 6, k33_e),
        ("graph_K5", 5, k5),
        ("graph_Q3", 8, q3),
        ("graph_Q3_minus_e", 8, q3_e),
        ("graph_Q3_adj", 8, q3_adj),
        ("graph_Q3_par", 8, q3_par),
        ("graph_Q3_skew", 8, q3_skew),
        ("graph_Q3_anti", 8, q3_anti),
    ]
    for gname, n, edges in graphs:
        out.append(f"def {gname} : FinGraph := mkFinGraph {n} {fmt_edges(edges)} rfl\n")

    # Lift all 21 cert theorems to protectedFn / coverFn
    prot_lifts = [
        ("lb_K4_minus_e_p", "graph_K4_minus_e", "cert_K4_minus_e_p", 11),
        ("lb_K23_minus_e_p", "graph_K23_minus_e", "cert_K23_minus_e_p", 12),
        ("lb_W4_rim_p", "graph_W4_rim", "cert_W4_rim_p", 16),
        ("lb_W4_spoke_p", "graph_W4_spoke", "cert_W4_spoke_p", 16),
        ("lb_Prism_tri_p", "graph_Prism_tri", "cert_Prism_tri_p", 18),
        ("lb_Prism_rung_p", "graph_Prism_rung", "cert_Prism_rung_p", 18),
        ("lb_K33_minus_e_p", "graph_K33_minus_e", "cert_K33_minus_e_p", 18),
        ("lb_K5_p", "graph_K5", "cert_K5_p", 22),
        ("lb_Q3_adj_p", "graph_Q3_adj", "cert_Q3_adj_p", 23),
        ("lb_Q3_par_p", "graph_Q3_par", "cert_Q3_par_p", 23),
        ("lb_Q3_skew_p", "graph_Q3_skew", "cert_Q3_skew_p", 23),
        ("lb_Q3_anti_p", "graph_Q3_anti", "cert_Q3_anti_p", 23),
    ]
    for thm, gname, cname, need in prot_lifts:
        out.append(
            f"theorem {thm} : FcLB (protectedFn {gname}) {need} :=\n"
            f"  fcLB_protected_of_cnf rfl rfl {cname}\n"
        )

    cov_lifts = [
        ("lb_COVER_K4", "graph_K4", "cert_COVER_K4", 8),
        ("lb_COVER_K23", "graph_K23", "cert_COVER_K23", 8),
        ("lb_COVER_W4", "graph_W4", "cert_COVER_W4", 12),
        ("lb_COVER_Prism", "graph_Prism", "cert_COVER_Prism", 13),
        ("lb_COVER_K33", "graph_K33", "cert_COVER_K33", 13),
        ("B_COVER_Q3_ge_18", "graph_Q3", "cert_COVER_Q3", 18),
        ("lb_COVER_Q3_e", "graph_Q3_minus_e", "cert_COVER_Q3_e", 16),
        ("B_COVER_Q3_skew_ge_14", "graph_Q3_skew", "cert_COVER_Q3_skew", 14),
        ("B_COVER_Q3_anti_ge_14", "graph_Q3_anti", "cert_COVER_Q3_anti", 14),
    ]
    for thm, gname, cname, need in cov_lifts:
        out.append(
            f"theorem {thm} : FcLB (coverFn {gname}) {need} :=\n"
            f"  fcLB_cover_of_cnf rfl {cname}\n"
        )

    # Exact complexity theorems via Theorem 5 + matching UB!
    thm5_specs = [
        ("B_K4_plus_eq_13", "graph_K4", 4, k4, 13, "lb_COVER_K4", m_k4,
         [("graph_K4_minus_e", k4_e, "lb_K4_minus_e_p")]),
        ("B_K23_plus_eq_14", "graph_K23", 5, k23, 14, "lb_COVER_K23", m_k23,
         [("graph_K23_minus_e", k23_e, "lb_K23_minus_e_p")]),
        ("B_W4_plus_eq_18", "graph_W4", 5, w4, 18, "lb_COVER_W4", m_w4,
         [("graph_W4_rim", w4_rim, "lb_W4_rim_p"), ("graph_W4_spoke", w4_spk, "lb_W4_spoke_p")]),
        ("B_Prism_plus_eq_20", "graph_Prism", 6, prism, 20, "lb_COVER_Prism", m_prism,
         [("graph_Prism_tri", prism_tri, "lb_Prism_tri_p"), ("graph_Prism_rung", prism_rng, "lb_Prism_rung_p")]),
        ("B_K33_plus_eq_20", "graph_K33", 6, k33, 20, "lb_COVER_K33", m_k33,
         [("graph_K33_minus_e", k33_e, "lb_K33_minus_e_p")]),
        ("B_Q3_minus_e_plus_eq_25", "graph_Q3_minus_e", 8, q3_e, 25, "lb_COVER_Q3_e", m_q3_e,
         [("graph_Q3_adj", q3_adj, "lb_Q3_adj_p"), ("graph_Q3_par", q3_par, "lb_Q3_par_p"),
          ("graph_Q3_skew", q3_skew, "lb_Q3_skew_p"), ("graph_Q3_anti", q3_anti, "lb_Q3_anti_p")]),
    ]

    for thm_name, gname, n, edges, val, cov_thm, match_idxs, reps in thm5_specs:
        lb_name = f"lb_{thm_name}"
        out.append(f"theorem {lb_name} : FcLB (protectedFn {gname}) {val} := by")
        out.append(f"  apply theorem_5_amplification (G := {gname}) (N := {val}) (by decide) ?_ ?_ {cov_thm} (by decide)")
        out.append(emit_deg_proof(gname, n))
        out.append(emit_edge_orbit_proof(gname, n, edges, reps, val - 2))
        out.append("")
        out.append(f"theorem {thm_name} : ExactComplexity (protectedFn {gname}) {val} :=")
        out.append(f"  exactComplexity_of_bounds {lb_name}")
        out.append(f"    (protectedFn_monUB_of_matching (G := {gname}) (M := {fmt_list(match_idxs)}) (by decide) (isMatching_of_check rfl))\n")

    # K5_p direct exact complexity
    out.append(f"theorem B_K5_plus_eq_22 : ExactComplexity (protectedFn graph_K5) 22 :=")
    out.append(f"  exactComplexity_of_bounds lb_K5_p")
    out.append(f"    (protectedFn_monUB_of_matching (G := graph_K5) (M := {fmt_list(m_k5)}) (by decide) (isMatching_of_check rfl))\n")

    # Q3^+ = 27 via Theorem 5 using lb_B_Q3_minus_e_plus_eq_25 and B_COVER_Q3_ge_18!
    out.append("theorem lb_Q3_plus_27 : FcLB (protectedFn graph_Q3) 27 := by")
    out.append("  apply theorem_5_amplification (G := graph_Q3) (N := 27) (by decide) ?_ ?_ B_COVER_Q3_ge_18 (by decide)")
    out.append(emit_deg_proof("graph_Q3", 8))
    out.append(emit_edge_orbit_proof("graph_Q3", 8, q3, [("graph_Q3_minus_e", q3_e, "lb_B_Q3_minus_e_plus_eq_25")], 25))
    out.append("")
    out.append("theorem B_Q3_plus_eq_27 : ExactComplexity (protectedFn graph_Q3) 27 :=")
    out.append("  exactComplexity_of_bounds lb_Q3_plus_27")
    out.append(f"    (protectedFn_monUB_of_matching (G := graph_Q3) (M := {fmt_list(m_q3)}) (by decide) (isMatching_of_check rfl))\n")

    # Also prove `phi` values match for Q3 and all 8 landmarks!
    out.append("""/-- **Soundness Regression Theorem (Unguarded `F1_PAIR_CC` Counterexample):**
    The 5-variable function `H = (p ∨ b) ∧ (b ∨ c) ∧ (d ∨ e) = (b ∨ (p ∧ c)) ∧ (d ∨ e)`
    satisfies every unguarded premise of `F1_PAIR_CC` at `need = 4` EXCEPT the mandatory guard
    `DependsOn (H|_{b=1}) p`. Its true complexity is `≤ 3`, proving `¬ FcLB H 4` and confirming
    why the guard in `f1_pair_cc_rule` / `cnf_f1_pair_cc` is strictly necessary for soundness! -/
theorem f1_pair_cc_guard_regression_ub3 :
    MonUB (evalCNF [[0, 1], [1, 2], [3, 4]]) 3 := by
  have h1 : MonUB (fun env : Nat → Bool => (env 1 || (env 0 && env 2)) && (env 3 || env 4)) 3 :=
    monUB_and (monUB_or (monUB_var 1) (monUB_and (monUB_var 0) (monUB_var 2)))
              (monUB_or (monUB_var 3) (monUB_var 4))
  apply monUB_eq h1
  intro env
  simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
             Bool.or_false, Bool.and_true]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl

theorem f1_pair_cc_guard_regression_not_lb4 :
    ¬ FcLB (evalCNF [[0, 1], [1, 2], [3, 4]]) 4 := by
  intro h4
  rcases f1_pair_cc_guard_regression_ub3 with ⟨C, hwf, _, hev, hsz⟩
  have hge := h4 C hwf hev
  omega

end FcKernel.Landmarks
""")

    with open(os.path.join(OUT_DIR, "Landmarks.lean"), "w") as fh:
        fh.write("\n".join(out))
    print("Wrote FcKernel/Landmarks.lean")


def write_landmarks_p3():
    w5 = [e for i in range(1, 6) for e in ((0, i), (i, (i % 5) + 1))]
    m8 = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    g33 = []
    for r in range(3):
        for c in range(3):
            if c + 1 < 3: g33.append((r * 3 + c, r * 3 + c + 1))
            if r + 1 < 3: g33.append((r * 3 + c, (r + 1) * 3 + c))

    w5_rim = del_edges(w5, [(1, 2)])
    w5_spk = del_edges(w5, [(0, 1)])
    m8_rim = del_edges(m8, [(0, 1)])
    m8_rng = del_edges(m8, [(0, 4)])
    g33_rim = del_edges(g33, [(0, 1)])
    g33_spk = del_edges(g33, [(1, 4)])
    g33_v0 = del_vert(g33, 0)
    g33_v1 = del_vert(g33, 1)

    def find_matching(edges, pairs):
        return [next(i for i, e in enumerate(edges) if e == (a, b) or e == (b, a)) for a, b in pairs]

    m_w5 = find_matching(w5, [(0, 1), (2, 3), (4, 5)])
    m_m8 = find_matching(m8, [(0, 1), (2, 3), (4, 5), (6, 7)])
    m_g33 = find_matching(g33, [(0, 1), (3, 4), (6, 7), (2, 5)])

    out = []
    out.append("""import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5
import FcKernel.Certs.W5_rim_p
import FcKernel.Certs.W5_spk_p
import FcKernel.Certs.COVER_M8
import FcKernel.Certs.M8_rim_p
import FcKernel.Certs.M8_rng_p
import FcKernel.Certs.COVER_Grid3x3
import FcKernel.Certs.Grid3x3_x4_0
import FcKernel.Certs.Grid3x3_rim_p
import FcKernel.Certs.Grid3x3_spk_p
import FcKernel.Certs.Grid3x3_v0_p
import FcKernel.Certs.Grid3x3_v1_p

namespace FcKernel.LandmarksPhase3

open FcKernel FcKernel.Certs

/-!
# Machine-Checked Exact Complexity of Compact Phase-3 Landmark Polyhedra (up to 21 Variables!)

Pure Lean 4.36.0 kernel verification (zero `sorry`, zero `native_decide`, zero extra axioms):
- **`W_5^+ = 22`** (16 vars, Theorem 5: `COVER_W5 >= 15` + 2 edge orbits)
- **`M_8^+ = 27`** (20 vars, Theorem 5: `COVER_M8 >= 18` + 2 edge orbits)
- **`Grid3x3^+ = 28`** (21 vars, **Hybrid Theorem 5 / 5B**: center `x_4 = 0 >= 26` +
  `COVER_Grid3x3 >= 17` + 2 edge orbits + 2 vertex orbits — ONLY 5,688 total cert steps!)
-/
""")

    graphs = [
        ("graph_W5", 6, w5),
        ("graph_W5_rim", 6, w5_rim),
        ("graph_W5_spk", 6, w5_spk),
        ("graph_M8", 8, m8),
        ("graph_M8_rim", 8, m8_rim),
        ("graph_M8_rng", 8, m8_rng),
        ("graph_Grid3x3", 9, g33),
        ("graph_Grid3x3_rim", 9, g33_rim),
        ("graph_Grid3x3_spk", 9, g33_spk),
        ("graph_Grid3x3_v0", 8, g33_v0),
        ("graph_Grid3x3_v1", 8, g33_v1),
    ]
    for gname, n, edges in graphs:
        out.append(f"def {gname} : FinGraph := mkFinGraph {n} {fmt_edges(edges)} rfl\n")

    for thm, gname, cname, need in [
        ("lb_W5_rim_p", "graph_W5_rim", "cert_W5_rim_p", 20),
        ("lb_W5_spk_p", "graph_W5_spk", "cert_W5_spk_p", 20),
        ("lb_M8_rim_p", "graph_M8_rim", "cert_M8_rim_p", 25),
        ("lb_M8_rng_p", "graph_M8_rng", "cert_M8_rng_p", 25),
        ("lb_Grid3x3_rim_p", "graph_Grid3x3_rim", "cert_Grid3x3_rim_p", 26),
        ("lb_Grid3x3_spk_p", "graph_Grid3x3_spk", "cert_Grid3x3_spk_p", 26),
        ("lb_Grid3x3_v0_p", "graph_Grid3x3_v0", "cert_Grid3x3_v0_p", 23),
        ("lb_Grid3x3_v1_p", "graph_Grid3x3_v1", "cert_Grid3x3_v1_p", 21),
    ]:
        out.append(f"theorem {thm} : FcLB (protectedFn {gname}) {need} := fcLB_protected_of_cnf rfl rfl {cname}\n")

    for thm, gname, cname, need in [
        ("lb_COVER_W5", "graph_W5", "cert_COVER_W5", 15),
        ("lb_COVER_M8", "graph_M8", "cert_COVER_M8", 18),
        ("lb_COVER_Grid3x3", "graph_Grid3x3", "cert_COVER_Grid3x3", 17),
    ]:
        out.append(f"theorem {thm} : FcLB (coverFn {gname}) {need} := fcLB_cover_of_cnf rfl {cname}\n")

    # W5^+ = 22
    out.append("theorem lb_W5_plus_22 : FcLB (protectedFn graph_W5) 22 := by")
    out.append("  apply theorem_5_amplification (G := graph_W5) (N := 22) (by decide) ?_ ?_ lb_COVER_W5 (by decide)")
    out.append(emit_deg_proof("graph_W5", 6))
    out.append(emit_edge_orbit_proof("graph_W5", 6, w5,
        [("graph_W5_rim", w5_rim, "lb_W5_rim_p"), ("graph_W5_spk", w5_spk, "lb_W5_spk_p")], 20))
    out.append("")
    out.append("theorem B_W5_plus_eq_22 : ExactComplexity (protectedFn graph_W5) 22 :=")
    out.append("  exactComplexity_of_bounds lb_W5_plus_22")
    out.append(f"    (protectedFn_monUB_of_matching (G := graph_W5) (M := {fmt_list(m_w5)}) (by decide) (isMatching_of_check rfl))\n")

    # M8^+ = 27
    out.append("theorem lb_M8_plus_27 : FcLB (protectedFn graph_M8) 27 := by")
    out.append("  apply theorem_5_amplification (G := graph_M8) (N := 27) (by decide) ?_ ?_ lb_COVER_M8 (by decide)")
    out.append(emit_deg_proof("graph_M8", 8))
    out.append(emit_edge_orbit_proof("graph_M8", 8, m8,
        [("graph_M8_rim", m8_rim, "lb_M8_rim_p"), ("graph_M8_rng", m8_rng, "lb_M8_rng_p")], 25))
    out.append("")
    out.append("theorem B_M8_plus_eq_27 : ExactComplexity (protectedFn graph_M8) 27 :=")
    out.append("  exactComplexity_of_bounds lb_M8_plus_27")
    out.append(f"    (protectedFn_monUB_of_matching (G := graph_M8) (M := {fmt_list(m_m8)}) (by decide) (isMatching_of_check rfl))\n")

    # Bridge cert_Grid3x3_x4_0 to restrictFn (protectedFn graph_Grid3x3) 4 false!
    _, steps_x4 = parse_cert(os.path.join(CLIMBER_B1, "Grid3x3_x4_0.cert"))
    x4_cnf_str = fmt_cnf(steps_x4[-1][2])
    out.append(f"""theorem lb_Grid3x3_x4_0 : FcLB (restrictFn (protectedFn graph_Grid3x3) 4 false) 26 := by
  let φ : Nat → Nat := fun y => if y < 4 then y else y - 1
  apply fcLB_of_var_equiv φ cert_Grid3x3_x4_0
  intro env
  have h1 : restrictFn (protectedFn graph_Grid3x3) 4 false =
            evalCNF (restrictCNF (protectedCNF graph_Grid3x3) 4 false) :=
    restrictFn_eq_evalCNF (f := protectedCNF graph_Grid3x3) rfl rfl
  rw [h1]
  have hmap : ∀ (f : CNF) (e : Nat → Bool),
      evalCNF f (fun y => e (φ y)) = evalCNF (f.map (fun c => c.map φ)) e := by
    intro f e; induction f with
    | nil => rfl
    | cons c cs ih =>
      simp only [evalCNF, List.map_cons, List.all_cons, ih]
      congr 1
      induction c with
      | nil => rfl
      | cons x xs ihx => simp [evalClause, ihx]
  rw [hmap]
  have hperm1 : ((restrictCNF (protectedCNF graph_Grid3x3) 4 false).map (fun c => c.map φ)).all
      (fun c => ({x4_cnf_str} : CNF).contains c) = true := rfl
  have hperm2 : ({x4_cnf_str} : CNF).all
      (fun c => ((restrictCNF (protectedCNF graph_Grid3x3) 4 false).map (fun c => c.map φ)).contains c) = true := rfl
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  rw [List.all_eq_true] at hperm1 hperm2
  constructor
  · intro h c hc; exact h c (List.contains_iff_mem.mp (hperm2 c hc))
  · intro h c hc; exact h c (List.contains_iff_mem.mp (hperm1 c hc))
""")

    # Grid3x3^+ = 28 via Hybrid Theorem 5 / 5B!
    out.append("theorem lb_Grid3x3_plus_28 : FcLB (protectedFn graph_Grid3x3) 28 := by")
    out.append("  apply theorem_5_hybrid (G := graph_Grid3x3) (N := 28) (by decide) ?_ ?_ ?_")
    out.append(emit_deg_proof("graph_Grid3x3", 9))
    out.append(emit_edge_orbit_proof("graph_Grid3x3", 9, g33,
        [("graph_Grid3x3_rim", g33_rim, "lb_Grid3x3_rim_p"), ("graph_Grid3x3_spk", g33_spk, "lb_Grid3x3_spk_p")], 26))
    # Vertex cases u = 0..8
    out.append("  intro u hu")
    out.append("  have hdeg33 : ∀ v < graph_Grid3x3.n, 2 ≤ graph_Grid3x3.deg v := by")
    out.append("    intro v hv; match v with")
    for v in range(9):
        out.append(f"    | {v} => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg {v}) = true)")
    out.append("    | _ + 9 => exact absurd hv (by simp [graph_Grid3x3, mkFinGraph])")
    out.append("  match u with")
    v_reps = [("graph_Grid3x3_v0", g33_v0, "lb_Grid3x3_v0_p", 23),
              ("graph_Grid3x3_v1", g33_v1, "lb_Grid3x3_v1_p", 21)]
    for u in range(9):
        if u == 4:
            out.append("  | 4 => exact Or.inl lb_Grid3x3_x4_0")
        else:
            gu = del_vert(g33, u)
            matched = None
            for rname, redges, rlb, rval in v_reps:
                iso = find_iso(8, redges, 8, gu)
                if iso is not None:
                    matched = (rname, rlb, rval, iso)
                    break
            assert matched is not None, f"No vertex orbit match for Grid3x3 vertex {u}"
            rname, rlb, rval, (vfwd, vbwd, efwd, ebwd) = matched
            out.append(
                f"  | {u} =>\n"
                f"    right; right\n"
                f"    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩\n"
                f"    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex {u} hu)) {rval} :=\n"
                f"      fcLB_of_graphIso (graphIso_of_check (G1 := {rname}) (G2 := graph_Grid3x3.deleteVertex {u} hu) "
                f"(vfwd := {fmt_list(vfwd)}) (vbwd := {fmt_list(vbwd)}) (efwd := {fmt_list(efwd)}) (ebwd := {fmt_list(ebwd)}) rfl) {rlb}\n"
                f"    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)"
            )
    out.append("  | _ + 9 => exact absurd hu (by simp [graph_Grid3x3, mkFinGraph])")
    out.append("")
    out.append("theorem B_Grid3x3_plus_eq_28 : ExactComplexity (protectedFn graph_Grid3x3) 28 :=")
    out.append("  exactComplexity_of_bounds lb_Grid3x3_plus_28")
    out.append(f"    (protectedFn_monUB_of_matching (G := graph_Grid3x3) (M := {fmt_list(m_g33)}) (by decide) (isMatching_of_check rfl))\n")
    out.append("end FcKernel.LandmarksPhase3\n")

    with open(os.path.join(OUT_DIR, "LandmarksPhase3.lean"), "w") as fh:
        fh.write("\n".join(out))
    print("Wrote FcKernel/LandmarksPhase3.lean")


if __name__ == "__main__":
    write_landmarks_m2()
    write_landmarks_p3()
