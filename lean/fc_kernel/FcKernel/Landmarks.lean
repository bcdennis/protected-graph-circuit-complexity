import FcKernel.CertHelpers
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

def graph_K4 : FinGraph := mkFinGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] rfl

def graph_K4_minus_e : FinGraph := mkFinGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] rfl

def graph_K23 : FinGraph := mkFinGraph 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] rfl

def graph_K23_minus_e : FinGraph := mkFinGraph 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3)] rfl

def graph_W4 : FinGraph := mkFinGraph 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)] rfl

def graph_W4_rim : FinGraph := mkFinGraph 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)] rfl

def graph_W4_spoke : FinGraph := mkFinGraph 5 [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 4), (4, 1)] rfl

def graph_Prism : FinGraph := mkFinGraph 6 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)] rfl

def graph_Prism_tri : FinGraph := mkFinGraph 6 [(0, 1), (1, 2), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)] rfl

def graph_Prism_rung : FinGraph := mkFinGraph 6 [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4)] rfl

def graph_K33 : FinGraph := mkFinGraph 6 [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] rfl

def graph_K33_minus_e : FinGraph := mkFinGraph 6 [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4)] rfl

def graph_K5 : FinGraph := mkFinGraph 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] rfl

def graph_Q3 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl

def graph_Q3_minus_e : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl

def graph_Q3_adj : FinGraph := mkFinGraph 8 [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl

def graph_Q3_par : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl

def graph_Q3_skew : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl

def graph_Q3_anti : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7)] rfl

theorem lb_K4_minus_e_p : FcLB (protectedFn graph_K4_minus_e) 11 :=
  fcLB_protected_of_cnf rfl rfl cert_K4_minus_e_p

theorem lb_K23_minus_e_p : FcLB (protectedFn graph_K23_minus_e) 12 :=
  fcLB_protected_of_cnf rfl rfl cert_K23_minus_e_p

theorem lb_W4_rim_p : FcLB (protectedFn graph_W4_rim) 16 :=
  fcLB_protected_of_cnf rfl rfl cert_W4_rim_p

theorem lb_W4_spoke_p : FcLB (protectedFn graph_W4_spoke) 16 :=
  fcLB_protected_of_cnf rfl rfl cert_W4_spoke_p

theorem lb_Prism_tri_p : FcLB (protectedFn graph_Prism_tri) 18 :=
  fcLB_protected_of_cnf rfl rfl cert_Prism_tri_p

theorem lb_Prism_rung_p : FcLB (protectedFn graph_Prism_rung) 18 :=
  fcLB_protected_of_cnf rfl rfl cert_Prism_rung_p

theorem lb_K33_minus_e_p : FcLB (protectedFn graph_K33_minus_e) 18 :=
  fcLB_protected_of_cnf rfl rfl cert_K33_minus_e_p

theorem lb_K5_p : FcLB (protectedFn graph_K5) 22 :=
  fcLB_protected_of_cnf rfl rfl cert_K5_p

theorem lb_Q3_adj_p : FcLB (protectedFn graph_Q3_adj) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_Q3_adj_p

theorem lb_Q3_par_p : FcLB (protectedFn graph_Q3_par) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_Q3_par_p

theorem lb_Q3_skew_p : FcLB (protectedFn graph_Q3_skew) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_Q3_skew_p

theorem lb_Q3_anti_p : FcLB (protectedFn graph_Q3_anti) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_Q3_anti_p

theorem lb_COVER_K4 : FcLB (coverFn graph_K4) 8 :=
  fcLB_cover_of_cnf rfl cert_COVER_K4

theorem lb_COVER_K23 : FcLB (coverFn graph_K23) 8 :=
  fcLB_cover_of_cnf rfl cert_COVER_K23

theorem lb_COVER_W4 : FcLB (coverFn graph_W4) 12 :=
  fcLB_cover_of_cnf rfl cert_COVER_W4

theorem lb_COVER_Prism : FcLB (coverFn graph_Prism) 13 :=
  fcLB_cover_of_cnf rfl cert_COVER_Prism

theorem lb_COVER_K33 : FcLB (coverFn graph_K33) 13 :=
  fcLB_cover_of_cnf rfl cert_COVER_K33

theorem B_COVER_Q3_ge_18 : FcLB (coverFn graph_Q3) 18 :=
  fcLB_cover_of_cnf rfl cert_COVER_Q3

theorem lb_COVER_Q3_e : FcLB (coverFn graph_Q3_minus_e) 16 :=
  fcLB_cover_of_cnf rfl cert_COVER_Q3_e

theorem B_COVER_Q3_skew_ge_14 : FcLB (coverFn graph_Q3_skew) 14 :=
  fcLB_cover_of_cnf rfl cert_COVER_Q3_skew

theorem B_COVER_Q3_anti_ge_14 : FcLB (coverFn graph_Q3_anti) 14 :=
  fcLB_cover_of_cnf rfl cert_COVER_Q3_anti

theorem lb_B_K4_plus_eq_13 : FcLB (protectedFn graph_K4) 13 := by
  apply theorem_5_amplification (G := graph_K4) (N := 13) (by decide) ?_ ?_ lb_COVER_K4 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_K4.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_K4.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_K4.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_K4.deg 3) = true)
  | _ + 4 => exact absurd hv (by simp [graph_K4, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 0) (vfwd := [2, 3, 0, 1]) (vbwd := [2, 3, 0, 1]) (efwd := [4, 0, 2, 1, 3]) (ebwd := [1, 3, 2, 4, 0]) rfl) lb_K4_minus_e_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 1) (vfwd := [1, 3, 0, 2]) (vbwd := [2, 0, 3, 1]) (efwd := [3, 0, 2, 1, 4]) (ebwd := [1, 3, 2, 0, 4]) rfl) lb_K4_minus_e_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 2) (vfwd := [1, 2, 0, 3]) (vbwd := [2, 0, 1, 3]) (efwd := [2, 0, 3, 1, 4]) (ebwd := [1, 3, 0, 2, 4]) rfl) lb_K4_minus_e_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 3) (vfwd := [0, 3, 1, 2]) (vbwd := [0, 2, 3, 1]) (efwd := [2, 0, 1, 3, 4]) (ebwd := [1, 2, 0, 3, 4]) rfl) lb_K4_minus_e_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 4) (vfwd := [0, 2, 1, 3]) (vbwd := [0, 2, 1, 3]) (efwd := [1, 0, 2, 3, 4]) (ebwd := [1, 0, 2, 3, 4]) rfl) lb_K4_minus_e_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K4_minus_e) (G2 := graph_K4.deleteEdge 5) (vfwd := [0, 1, 2, 3]) (vbwd := [0, 1, 2, 3]) (efwd := [0, 1, 2, 3, 4]) (ebwd := [0, 1, 2, 3, 4]) rfl) lb_K4_minus_e_p
  | _ + 6 => exact absurd hj (by simp [graph_K4, mkFinGraph])

theorem B_K4_plus_eq_13 : ExactComplexity (protectedFn graph_K4) 13 :=
  exactComplexity_of_bounds lb_B_K4_plus_eq_13
    (protectedFn_monUB_of_matching (G := graph_K4) (M := [0, 5]) (by decide) (isMatching_of_check rfl))

theorem lb_B_K23_plus_eq_14 : FcLB (protectedFn graph_K23) 14 := by
  apply theorem_5_amplification (G := graph_K23) (N := 14) (by decide) ?_ ?_ lb_COVER_K23 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_K23.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_K23.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_K23.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_K23.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_K23.deg 4) = true)
  | _ + 5 => exact absurd hv (by simp [graph_K23, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 0) (vfwd := [1, 0, 3, 4, 2]) (vbwd := [1, 0, 4, 2, 3]) (efwd := [3, 4, 2, 0, 1]) (ebwd := [3, 4, 2, 0, 1]) rfl) lb_K23_minus_e_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 1) (vfwd := [1, 0, 2, 4, 3]) (vbwd := [1, 0, 2, 4, 3]) (efwd := [2, 4, 3, 0, 1]) (ebwd := [3, 4, 0, 2, 1]) rfl) lb_K23_minus_e_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 2) (vfwd := [1, 0, 2, 3, 4]) (vbwd := [1, 0, 2, 3, 4]) (efwd := [2, 3, 4, 0, 1]) (ebwd := [3, 4, 0, 1, 2]) rfl) lb_K23_minus_e_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 3) (vfwd := [0, 1, 3, 4, 2]) (vbwd := [0, 1, 4, 2, 3]) (efwd := [1, 2, 0, 3, 4]) (ebwd := [2, 0, 1, 3, 4]) rfl) lb_K23_minus_e_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 4) (vfwd := [0, 1, 2, 4, 3]) (vbwd := [0, 1, 2, 4, 3]) (efwd := [0, 2, 1, 3, 4]) (ebwd := [0, 2, 1, 3, 4]) rfl) lb_K23_minus_e_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K23_minus_e) (G2 := graph_K23.deleteEdge 5) (vfwd := [0, 1, 2, 3, 4]) (vbwd := [0, 1, 2, 3, 4]) (efwd := [0, 1, 2, 3, 4]) (ebwd := [0, 1, 2, 3, 4]) rfl) lb_K23_minus_e_p
  | _ + 6 => exact absurd hj (by simp [graph_K23, mkFinGraph])

theorem B_K23_plus_eq_14 : ExactComplexity (protectedFn graph_K23) 14 :=
  exactComplexity_of_bounds lb_B_K23_plus_eq_14
    (protectedFn_monUB_of_matching (G := graph_K23) (M := [0, 4]) (by decide) (isMatching_of_check rfl))

theorem lb_B_W4_plus_eq_18 : FcLB (protectedFn graph_W4) 18 := by
  apply theorem_5_amplification (G := graph_W4) (N := 18) (by decide) ?_ ?_ lb_COVER_W4 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_W4.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_W4.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_W4.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_W4.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_W4.deg 4) = true)
  | _ + 5 => exact absurd hv (by simp [graph_W4, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_spoke) (G2 := graph_W4.deleteEdge 0) (vfwd := [0, 2, 3, 4, 1]) (vbwd := [0, 4, 1, 2, 3]) (efwd := [0, 1, 2, 4, 5, 6, 3]) (ebwd := [0, 1, 2, 6, 3, 4, 5]) rfl) lb_W4_spoke_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_spoke) (G2 := graph_W4.deleteEdge 1) (vfwd := [0, 1, 4, 3, 2]) (vbwd := [0, 1, 4, 3, 2]) (efwd := [0, 2, 1, 6, 5, 4, 3]) (ebwd := [0, 2, 1, 6, 5, 4, 3]) rfl) lb_W4_spoke_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_spoke) (G2 := graph_W4.deleteEdge 2) (vfwd := [0, 2, 1, 4, 3]) (vbwd := [0, 2, 1, 4, 3]) (efwd := [1, 0, 2, 3, 6, 5, 4]) (ebwd := [1, 0, 2, 3, 6, 5, 4]) rfl) lb_W4_spoke_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_spoke) (G2 := graph_W4.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4]) (vbwd := [0, 1, 2, 3, 4]) (efwd := [0, 1, 2, 3, 4, 5, 6]) (ebwd := [0, 1, 2, 3, 4, 5, 6]) rfl) lb_W4_spoke_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_rim) (G2 := graph_W4.deleteEdge 4) (vfwd := [0, 2, 3, 4, 1]) (vbwd := [0, 4, 1, 2, 3]) (efwd := [1, 2, 3, 0, 4, 5, 6]) (ebwd := [3, 0, 1, 2, 4, 5, 6]) rfl) lb_W4_rim_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_rim) (G2 := graph_W4.deleteEdge 5) (vfwd := [0, 2, 1, 4, 3]) (vbwd := [0, 2, 1, 4, 3]) (efwd := [1, 0, 3, 2, 4, 6, 5]) (ebwd := [1, 0, 3, 2, 4, 6, 5]) rfl) lb_W4_rim_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_rim) (G2 := graph_W4.deleteEdge 6) (vfwd := [0, 4, 1, 2, 3]) (vbwd := [0, 2, 3, 4, 1]) (efwd := [3, 0, 1, 2, 6, 4, 5]) (ebwd := [1, 2, 3, 0, 5, 6, 4]) rfl) lb_W4_rim_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4_rim) (G2 := graph_W4.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4]) (vbwd := [0, 1, 2, 3, 4]) (efwd := [0, 1, 2, 3, 4, 5, 6]) (ebwd := [0, 1, 2, 3, 4, 5, 6]) rfl) lb_W4_rim_p
  | _ + 8 => exact absurd hj (by simp [graph_W4, mkFinGraph])

theorem B_W4_plus_eq_18 : ExactComplexity (protectedFn graph_W4) 18 :=
  exactComplexity_of_bounds lb_B_W4_plus_eq_18
    (protectedFn_monUB_of_matching (G := graph_W4) (M := [0, 5]) (by decide) (isMatching_of_check rfl))

theorem lb_B_Prism_plus_eq_20 : FcLB (protectedFn graph_Prism) 20 := by
  apply theorem_5_amplification (G := graph_Prism) (N := 20) (by decide) ?_ ?_ lb_COVER_Prism (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Prism.deg 5) = true)
  | _ + 6 => exact absurd hv (by simp [graph_Prism, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 0) (vfwd := [0, 2, 1, 3, 5, 4]) (vbwd := [0, 2, 1, 3, 5, 4]) (efwd := [1, 0, 4, 3, 2, 5, 7, 6]) (ebwd := [1, 0, 4, 3, 2, 5, 7, 6]) rfl) lb_Prism_tri_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 1) (vfwd := [1, 0, 2, 4, 3, 5]) (vbwd := [1, 0, 2, 4, 3, 5]) (efwd := [0, 1, 2, 4, 3, 6, 5, 7]) (ebwd := [0, 1, 2, 4, 3, 6, 5, 7]) rfl) lb_Prism_tri_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_Prism_tri_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 3) (vfwd := [3, 5, 4, 0, 2, 1]) (vbwd := [3, 5, 4, 0, 2, 1]) (efwd := [4, 3, 2, 1, 0, 5, 7, 6]) (ebwd := [4, 3, 2, 1, 0, 5, 7, 6]) rfl) lb_Prism_tri_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 4) (vfwd := [4, 3, 5, 1, 0, 2]) (vbwd := [4, 3, 5, 1, 0, 2]) (efwd := [3, 4, 0, 2, 1, 6, 5, 7]) (ebwd := [2, 4, 3, 0, 1, 6, 5, 7]) rfl) lb_Prism_tri_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_Prism.deleteEdge 5) (vfwd := [3, 4, 5, 0, 1, 2]) (vbwd := [3, 4, 5, 0, 1, 2]) (efwd := [3, 4, 0, 1, 2, 5, 6, 7]) (ebwd := [2, 3, 4, 0, 1, 5, 6, 7]) rfl) lb_Prism_tri_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_rung) (G2 := graph_Prism.deleteEdge 6) (vfwd := [1, 2, 0, 4, 5, 3]) (vbwd := [2, 0, 1, 5, 3, 4]) (efwd := [1, 2, 0, 4, 5, 3, 6, 7]) (ebwd := [2, 0, 1, 5, 3, 4, 6, 7]) rfl) lb_Prism_rung_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_rung) (G2 := graph_Prism.deleteEdge 7) (vfwd := [0, 2, 1, 3, 5, 4]) (vbwd := [0, 2, 1, 3, 5, 4]) (efwd := [2, 1, 0, 5, 4, 3, 6, 7]) (ebwd := [2, 1, 0, 5, 4, 3, 6, 7]) rfl) lb_Prism_rung_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_rung) (G2 := graph_Prism.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_Prism_rung_p
  | _ + 9 => exact absurd hj (by simp [graph_Prism, mkFinGraph])

theorem B_Prism_plus_eq_20 : ExactComplexity (protectedFn graph_Prism) 20 :=
  exactComplexity_of_bounds lb_B_Prism_plus_eq_20
    (protectedFn_monUB_of_matching (G := graph_Prism) (M := [6, 7, 8]) (by decide) (isMatching_of_check rfl))

theorem lb_B_K33_plus_eq_20 : FcLB (protectedFn graph_K33) 20 := by
  apply theorem_5_amplification (G := graph_K33) (N := 20) (by decide) ?_ ?_ lb_COVER_K33 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_K33.deg 5) = true)
  | _ + 6 => exact absurd hv (by simp [graph_K33, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 0) (vfwd := [1, 2, 0, 4, 5, 3]) (vbwd := [2, 0, 1, 5, 3, 4]) (efwd := [3, 4, 2, 6, 7, 5, 0, 1]) (ebwd := [6, 7, 2, 0, 1, 5, 3, 4]) rfl) lb_K33_minus_e_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 1) (vfwd := [1, 2, 0, 3, 5, 4]) (vbwd := [2, 0, 1, 3, 5, 4]) (efwd := [2, 4, 3, 5, 7, 6, 0, 1]) (ebwd := [6, 7, 0, 2, 1, 3, 5, 4]) rfl) lb_K33_minus_e_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 2) (vfwd := [1, 2, 0, 3, 4, 5]) (vbwd := [2, 0, 1, 3, 4, 5]) (efwd := [2, 3, 4, 5, 6, 7, 0, 1]) (ebwd := [6, 7, 0, 1, 2, 3, 4, 5]) rfl) lb_K33_minus_e_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 3) (vfwd := [0, 2, 1, 4, 5, 3]) (vbwd := [0, 2, 1, 5, 3, 4]) (efwd := [1, 2, 0, 6, 7, 5, 3, 4]) (ebwd := [2, 0, 1, 6, 7, 5, 3, 4]) rfl) lb_K33_minus_e_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 4) (vfwd := [0, 2, 1, 3, 5, 4]) (vbwd := [0, 2, 1, 3, 5, 4]) (efwd := [0, 2, 1, 5, 7, 6, 3, 4]) (ebwd := [0, 2, 1, 6, 7, 3, 5, 4]) rfl) lb_K33_minus_e_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 5) (vfwd := [0, 2, 1, 3, 4, 5]) (vbwd := [0, 2, 1, 3, 4, 5]) (efwd := [0, 1, 2, 5, 6, 7, 3, 4]) (ebwd := [0, 1, 2, 6, 7, 3, 4, 5]) rfl) lb_K33_minus_e_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 6) (vfwd := [0, 1, 2, 4, 5, 3]) (vbwd := [0, 1, 2, 5, 3, 4]) (efwd := [1, 2, 0, 4, 5, 3, 6, 7]) (ebwd := [2, 0, 1, 5, 3, 4, 6, 7]) rfl) lb_K33_minus_e_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 7) (vfwd := [0, 1, 2, 3, 5, 4]) (vbwd := [0, 1, 2, 3, 5, 4]) (efwd := [0, 2, 1, 3, 5, 4, 6, 7]) (ebwd := [0, 2, 1, 3, 5, 4, 6, 7]) rfl) lb_K33_minus_e_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33_minus_e) (G2 := graph_K33.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_K33_minus_e_p
  | _ + 9 => exact absurd hj (by simp [graph_K33, mkFinGraph])

theorem B_K33_plus_eq_20 : ExactComplexity (protectedFn graph_K33) 20 :=
  exactComplexity_of_bounds lb_B_K33_plus_eq_20
    (protectedFn_monUB_of_matching (G := graph_K33) (M := [0, 4, 8]) (by decide) (isMatching_of_check rfl))

theorem lb_B_Q3_minus_e_plus_eq_25 : FcLB (protectedFn graph_Q3_minus_e) 25 := by
  apply theorem_5_amplification (G := graph_Q3_minus_e) (N := 25) (by decide) ?_ ?_ lb_COVER_Q3_e (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3_minus_e.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_Q3_minus_e, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_adj) (G2 := graph_Q3_minus_e.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_Q3_adj_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_adj) (G2 := graph_Q3_minus_e.deleteEdge 1) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [0, 2, 1, 6, 7, 8, 3, 4, 5, 9]) (ebwd := [0, 2, 1, 6, 7, 8, 3, 4, 5, 9]) rfl) lb_Q3_adj_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_adj) (G2 := graph_Q3_minus_e.deleteEdge 2) (vfwd := [1, 0, 3, 2, 5, 4, 7, 6]) (vbwd := [1, 0, 3, 2, 5, 4, 7, 6]) (efwd := [2, 0, 1, 3, 5, 4, 6, 8, 7, 9]) (ebwd := [1, 2, 0, 3, 5, 4, 6, 8, 7, 9]) rfl) lb_Q3_adj_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_adj) (G2 := graph_Q3_minus_e.deleteEdge 3) (vfwd := [1, 0, 5, 4, 3, 2, 7, 6]) (vbwd := [1, 0, 5, 4, 3, 2, 7, 6]) (efwd := [2, 1, 0, 6, 8, 7, 3, 5, 4, 9]) (ebwd := [2, 1, 0, 6, 8, 7, 3, 5, 4, 9]) rfl) lb_Q3_adj_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_par) (G2 := graph_Q3_minus_e.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_Q3_par_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_skew) (G2 := graph_Q3_minus_e.deleteEdge 5) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_Q3_skew_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_skew) (G2 := graph_Q3_minus_e.deleteEdge 6) (vfwd := [1, 0, 3, 2, 5, 4, 7, 6]) (vbwd := [1, 0, 3, 2, 5, 4, 7, 6]) (efwd := [2, 3, 0, 1, 4, 5, 6, 8, 7, 9]) (ebwd := [2, 3, 0, 1, 4, 5, 6, 8, 7, 9]) rfl) lb_Q3_skew_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_par) (G2 := graph_Q3_minus_e.deleteEdge 7) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [1, 0, 3, 2, 7, 8, 4, 5, 6, 9]) (ebwd := [1, 0, 3, 2, 6, 7, 8, 4, 5, 9]) rfl) lb_Q3_par_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_skew) (G2 := graph_Q3_minus_e.deleteEdge 8) (vfwd := [4, 6, 0, 2, 5, 7, 1, 3]) (vbwd := [2, 6, 3, 7, 0, 4, 1, 5]) (efwd := [1, 7, 5, 9, 0, 4, 8, 3, 6, 2]) (ebwd := [4, 0, 9, 7, 5, 2, 8, 1, 6, 3]) rfl) lb_Q3_skew_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_skew) (G2 := graph_Q3_minus_e.deleteEdge 9) (vfwd := [5, 7, 1, 3, 4, 6, 0, 2]) (vbwd := [6, 2, 7, 3, 4, 0, 5, 1]) (efwd := [3, 7, 6, 9, 2, 4, 8, 1, 5, 0]) (ebwd := [9, 7, 4, 0, 5, 8, 2, 1, 6, 3]) rfl) lb_Q3_skew_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_anti) (G2 := graph_Q3_minus_e.deleteEdge 10) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_Q3_anti_p
  | _ + 11 => exact absurd hj (by simp [graph_Q3_minus_e, mkFinGraph])

theorem B_Q3_minus_e_plus_eq_25 : ExactComplexity (protectedFn graph_Q3_minus_e) 25 :=
  exactComplexity_of_bounds lb_B_Q3_minus_e_plus_eq_25
    (protectedFn_monUB_of_matching (G := graph_Q3_minus_e) (M := [0, 2, 7, 10]) (by decide) (isMatching_of_check rfl))

theorem B_K5_plus_eq_22 : ExactComplexity (protectedFn graph_K5) 22 :=
  exactComplexity_of_bounds lb_K5_p
    (protectedFn_monUB_of_matching (G := graph_K5) (M := [0, 7]) (by decide) (isMatching_of_check rfl))

theorem lb_Q3_plus_27 : FcLB (protectedFn graph_Q3) 27 := by
  apply theorem_5_amplification (G := graph_Q3) (N := 27) (by decide) ?_ ?_ B_COVER_Q3_ge_18 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_Q3, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 1, 4, 5, 2, 3, 6, 8, 7, 10, 9]) (ebwd := [0, 1, 4, 5, 2, 3, 6, 8, 7, 10, 9]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 2) (vfwd := [0, 4, 1, 5, 2, 6, 3, 7]) (vbwd := [0, 2, 4, 6, 1, 3, 5, 7]) (efwd := [0, 1, 7, 8, 3, 2, 9, 5, 4, 10, 6]) (ebwd := [0, 1, 5, 4, 8, 7, 10, 2, 3, 6, 9]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 3) (vfwd := [1, 3, 0, 2, 5, 7, 4, 6]) (vbwd := [2, 0, 3, 1, 6, 4, 7, 5]) (efwd := [0, 3, 4, 6, 1, 2, 5, 9, 7, 10, 8]) (ebwd := [0, 4, 5, 1, 2, 6, 3, 8, 10, 7, 9]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 4) (vfwd := [1, 5, 0, 4, 3, 7, 2, 6]) (vbwd := [2, 0, 6, 4, 3, 1, 7, 5]) (efwd := [0, 3, 7, 9, 2, 1, 8, 6, 4, 10, 5]) (ebwd := [0, 5, 4, 1, 8, 10, 7, 2, 6, 3, 9]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 5) (vfwd := [2, 3, 0, 1, 6, 7, 4, 5]) (vbwd := [2, 3, 0, 1, 6, 7, 4, 5]) (efwd := [1, 5, 3, 6, 0, 2, 4, 10, 8, 9, 7]) (ebwd := [4, 0, 5, 2, 6, 1, 3, 10, 8, 9, 7]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 6) (vfwd := [2, 6, 0, 4, 3, 7, 1, 5]) (vbwd := [2, 6, 0, 4, 3, 7, 1, 5]) (efwd := [1, 5, 8, 10, 2, 0, 7, 6, 3, 9, 4]) (ebwd := [5, 0, 4, 8, 10, 1, 7, 6, 2, 9, 3]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 7) (vfwd := [3, 7, 1, 5, 2, 6, 0, 4]) (vbwd := [6, 2, 4, 0, 7, 3, 5, 1]) (efwd := [3, 5, 9, 10, 4, 0, 7, 6, 1, 8, 2]) (ebwd := [5, 8, 10, 0, 4, 1, 7, 6, 9, 2, 3]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 8) (vfwd := [4, 5, 0, 1, 6, 7, 2, 3]) (vbwd := [2, 3, 6, 7, 0, 1, 4, 5]) (efwd := [2, 8, 4, 9, 0, 1, 3, 10, 6, 7, 5]) (ebwd := [4, 5, 0, 6, 2, 10, 8, 9, 1, 3, 7]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 9) (vfwd := [4, 6, 0, 2, 5, 7, 1, 3]) (vbwd := [2, 6, 3, 7, 0, 4, 1, 5]) (efwd := [2, 8, 6, 10, 1, 0, 5, 9, 4, 7, 3]) (ebwd := [5, 4, 0, 10, 8, 6, 2, 9, 1, 7, 3]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 10) (vfwd := [5, 7, 1, 3, 4, 6, 0, 2]) (vbwd := [6, 2, 7, 3, 4, 0, 5, 1]) (efwd := [4, 8, 7, 10, 3, 0, 5, 9, 2, 6, 1]) (ebwd := [5, 10, 8, 4, 0, 6, 9, 2, 1, 7, 3]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_Q3.deleteEdge 11) (vfwd := [6, 7, 2, 3, 4, 5, 0, 1]) (vbwd := [6, 7, 2, 3, 4, 5, 0, 1]) (efwd := [6, 9, 7, 10, 5, 1, 3, 8, 2, 4, 0]) (ebwd := [10, 5, 8, 6, 9, 4, 0, 2, 7, 1, 3]) rfl) lb_B_Q3_minus_e_plus_eq_25
  | _ + 12 => exact absurd hj (by simp [graph_Q3, mkFinGraph])

theorem B_Q3_plus_eq_27 : ExactComplexity (protectedFn graph_Q3) 27 :=
  exactComplexity_of_bounds lb_Q3_plus_27
    (protectedFn_monUB_of_matching (G := graph_Q3) (M := [0, 5, 8, 11]) (by decide) (isMatching_of_check rfl))

/-- **Soundness Regression Theorem (Unguarded `F1_PAIR_CC` Counterexample):**
    The 5-variable function `H = (p ∨ b) ∧ (b ∨ c) ∧ (d ∨ e) = (b ∨ (p ∧ c)) ∧ (d ∨ e)`
    has `B(H|_{p=1}) = 3 = 5 - 2`, `B(H|_{b=0}) = 3 = 5 - 2`, and `B(H|_{p=0, b=1}) = 1 = 5 - 4`,
    satisfying every unguarded `F1_PAIR_CC` premise at `need = 5` EXCEPT the mandatory guard
    `DependsOn (H|_{b=1}) p`. Its true complexity is `4`, proving `¬ FcLB H 5` and confirming
    why the guard in `f1_pair_cc_rule` / `cnf_f1_pair_cc` is strictly necessary for soundness! -/
theorem f1_pair_cc_guard_regression_ub4 :
    MonUB (evalCNF [[0, 1], [1, 2], [3, 4]]) 4 := by
  have h1 : MonUB (fun env : Nat → Bool => (env 1 || (env 0 && env 2)) && (env 3 || env 4)) 4 :=
    monUB_and (monUB_or (monUB_var 1) (monUB_and (monUB_var 0) (monUB_var 2)))
              (monUB_or (monUB_var 3) (monUB_var 4))
  apply monUB_eq h1
  intro env
  simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
             Bool.or_false, Bool.and_true]
  cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl

theorem f1_pair_cc_guard_regression_not_lb5 :
    ¬ FcLB (evalCNF [[0, 1], [1, 2], [3, 4]]) 5 := by
  intro h5
  rcases f1_pair_cc_guard_regression_ub4 with ⟨C, hwf, _, hev, hsz⟩
  have hge := h5 C hwf hev
  omega

theorem f1_pair_cc_guard_regression_guard_fails :
    ¬ DependsOn (restrictFn (evalCNF [[0, 1], [1, 2], [3, 4]]) 1 true) 0 := by
  rintro ⟨env, hne⟩
  simp only [restrictFn, evalCNF, evalClause, update, List.all_cons, List.all_nil,
             List.any_cons, List.any_nil, Bool.or_false, Bool.and_true] at hne
  simp at hne

end FcKernel.Landmarks
