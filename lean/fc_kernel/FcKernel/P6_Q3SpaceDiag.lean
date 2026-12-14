import FcKernel.P4_Helpers
import FcKernel.Certs.P6A_Q3sdiag_n0_cov5b
import FcKernel.Certs.P6A_Q3sdiag_n1_cov5b
import FcKernel.Certs.P6A_Q3sdiag_n2_cov5b
import FcKernel.Certs.P6A_Q3sdiag_n3_cov
import FcKernel.Certs.P6A_Q3sdiag_n4_direct
import FcKernel.Certs.P6A_Q3sdiag_n5_direct
import FcKernel.Certs.P6A_Q3sdiag_n6_direct
import FcKernel.Certs.P6A_Q3sdiag_n7_direct
import FcKernel.Certs.P6A_Q3sdiag_n8_direct
import FcKernel.Certs.P6A_Q3sdiag_n9_direct
import FcKernel.Certs.P6A_Q3sdiag_n10_direct
import FcKernel.Certs.P6A_Q3sdiag_n11_direct
import FcKernel.Certs.P6A_Q3sdiag_n12_direct
import FcKernel.Certs.P6A_Q3sdiag_n13_direct
import FcKernel.Certs.P6A_Q3sdiag_n14_direct
import FcKernel.Certs.P6A_Q3sdiag_n15_direct
import FcKernel.Certs.P6A_Q3sdiag_n16_direct
import FcKernel.Certs.P6A_Q3sdiag_n17_direct
import FcKernel.Certs.P6A_Q3sdiag_n18_direct

namespace FcKernel.P6_Q3SpaceDiag

open FcKernel FcKernel.P4 FcKernel.Certs

/-!
# Phase 6A Deliverable 2: Pure-Kernel Exact Complexity of `(Q_3 + space diag)^+ = 29`

100% pure Lean 4.36.0 trusted-kernel verification (`Init`/`Std` only, standard Lean
foundations only, pure proof terms without kernel bypasses), proving the 17th exact protected
polyhedron:
  `B(f_{(Q_3 + space diag)^+}) = C(f_{(Q_3 + space diag)^+}) = B_mon(f_{(Q_3 + space diag)^+}) = 29`
via all 19 certificates of `Q3_sdiag` (67,173 original formal FC derivation steps compressed
losslessly via `cnf_relabel` to 2,971 steps), Theorem 5 (`node 3 = Q_3`), Theorem 5B (`nodes 0, 1, 2`),
and the matching-factorization monotone upper bound (`ν = 4`, `Φ = 8 + 26 - 4 - 1 = 29`).
-/

def graph_q0 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q1 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q2 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q3 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl
def graph_q4 : FinGraph := mkFinGraph 7 [(0, 2), (0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)] rfl
def graph_q5 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (0, 6)] rfl
def graph_q6 : FinGraph := mkFinGraph 8 [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q7 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q8 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q9 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q10 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (0, 7)] rfl
def graph_q11 : FinGraph := mkFinGraph 7 [(0, 3), (1, 2), (1, 4), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (0, 6)] rfl
def graph_q12 : FinGraph := mkFinGraph 7 [(0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6), (0, 6)] rfl
def graph_q13 : FinGraph := mkFinGraph 7 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6)] rfl
def graph_q14 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q15 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 5), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 7)] rfl
def graph_q16 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7), (0, 7)] rfl
def graph_q17 : FinGraph := mkFinGraph 7 [(0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)] rfl
def graph_q18 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 4), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (0, 6)] rfl

/-- The 3-cube plus one space diagonal `(0, 7)`: 8 vertices, 13 edges, `ν = 4`, `Φ = 29`. -/
abbrev graph_Q3_space_diag : FinGraph := graph_q0

theorem lb_q18 : FcLB (protectedFn graph_q18) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n18_direct

theorem lb_q17 : FcLB (protectedFn graph_q17) 19 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n17_direct

theorem lb_q16 : FcLB (protectedFn graph_q16) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n16_direct

theorem lb_q15 : FcLB (protectedFn graph_q15) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n15_direct

theorem lb_q14 : FcLB (protectedFn graph_q14) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n14_direct

theorem lb_q13 : FcLB (protectedFn graph_q13) 19 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n13_direct

theorem lb_q12 : FcLB (protectedFn graph_q12) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n12_direct

theorem lb_q11 : FcLB (protectedFn graph_q11) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n11_direct

theorem lb_q10 : FcLB (protectedFn graph_q10) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n10_direct

theorem lb_q9 : FcLB (protectedFn graph_q9) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n9_direct

theorem lb_q8 : FcLB (protectedFn graph_q8) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n8_direct

theorem lb_q7 : FcLB (protectedFn graph_q7) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n7_direct

theorem lb_q6 : FcLB (protectedFn graph_q6) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n6_direct

theorem lb_q5 : FcLB (protectedFn graph_q5) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n5_direct

theorem lb_q4 : FcLB (protectedFn graph_q4) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6A_Q3sdiag_n4_direct

theorem lb_cov_q3 : FcLB (coverFn graph_q3) 18 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6A_Q3sdiag_n3_cov

theorem lb_q3 : FcLB (protectedFn graph_q3) 27 := by
  apply theorem_5_amplification (G := graph_q3) (N := 27) (by decide) ?_ ?_ lb_cov_q3 (by decide)
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_q3.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_q3, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 0) (vfwd := [6, 1, 2, 3, 4, 5, 0, 7]) (vbwd := [6, 1, 2, 3, 4, 5, 0, 7]) (efwd := [5, 8, 2, 3, 4, 0, 6, 7, 1, 9, 10]) (ebwd := [5, 8, 2, 3, 4, 0, 6, 7, 1, 9, 10]) rfl) lb_q10
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 1) (vfwd := [5, 2, 1, 3, 4, 6, 0, 7]) (vbwd := [6, 2, 1, 3, 4, 0, 5, 7]) (efwd := [3, 7, 4, 5, 2, 0, 6, 8, 1, 10, 9]) (ebwd := [5, 8, 4, 0, 2, 3, 6, 1, 7, 10, 9]) rfl) lb_q10
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 2) (vfwd := [3, 4, 1, 5, 2, 6, 0, 7]) (vbwd := [6, 2, 4, 0, 1, 3, 5, 7]) (efwd := [2, 4, 7, 8, 3, 0, 9, 5, 1, 10, 6]) (ebwd := [5, 8, 0, 4, 1, 7, 10, 2, 3, 6, 9]) rfl) lb_q10
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 3) (vfwd := [4, 3, 0, 2, 5, 7, 1, 6]) (vbwd := [2, 6, 3, 1, 0, 4, 7, 5]) (efwd := [2, 7, 4, 6, 1, 0, 5, 9, 3, 10, 8]) (ebwd := [5, 4, 0, 8, 2, 6, 3, 1, 10, 7, 9]) rfl) lb_q10
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 4) (vfwd := [2, 5, 0, 4, 3, 7, 1, 6]) (vbwd := [2, 6, 0, 4, 3, 1, 7, 5]) (efwd := [1, 4, 7, 9, 2, 0, 8, 6, 3, 10, 5]) (ebwd := [5, 0, 4, 8, 1, 10, 7, 2, 6, 3, 9]) rfl) lb_q10
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 5) (vfwd := [4, 3, 0, 1, 6, 7, 2, 5]) (vbwd := [2, 3, 6, 1, 0, 7, 4, 5]) (efwd := [2, 8, 3, 6, 0, 1, 4, 10, 5, 9, 7]) (ebwd := [4, 5, 0, 2, 6, 8, 3, 10, 1, 9, 7]) rfl) lb_q10
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 6) (vfwd := [1, 6, 0, 4, 3, 7, 2, 5]) (vbwd := [2, 0, 6, 4, 3, 7, 1, 5]) (efwd := [0, 3, 8, 10, 2, 1, 7, 6, 5, 9, 4]) (ebwd := [0, 5, 4, 1, 10, 8, 7, 6, 2, 9, 3]) rfl) lb_q10
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 7) (vfwd := [0, 7, 1, 5, 2, 6, 3, 4]) (vbwd := [0, 2, 4, 6, 7, 3, 5, 1]) (efwd := [0, 1, 9, 10, 4, 3, 7, 6, 5, 8, 2]) (ebwd := [0, 1, 10, 5, 4, 8, 7, 6, 9, 2, 3]) rfl) lb_q10
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 8) (vfwd := [2, 5, 0, 1, 6, 7, 4, 3]) (vbwd := [2, 3, 0, 7, 6, 1, 4, 5]) (efwd := [1, 6, 4, 9, 0, 2, 3, 10, 8, 7, 5]) (ebwd := [4, 0, 5, 6, 2, 10, 1, 9, 8, 3, 7]) rfl) lb_q10
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 9) (vfwd := [1, 6, 0, 2, 5, 7, 4, 3]) (vbwd := [2, 0, 3, 7, 6, 4, 1, 5]) (efwd := [0, 4, 6, 10, 1, 2, 5, 9, 8, 7, 3]) (ebwd := [0, 4, 5, 10, 1, 6, 2, 9, 8, 7, 3]) rfl) lb_q10
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 10) (vfwd := [0, 7, 1, 3, 4, 6, 5, 2]) (vbwd := [0, 2, 7, 3, 4, 6, 5, 1]) (efwd := [0, 2, 7, 10, 3, 4, 5, 9, 8, 6, 1]) (ebwd := [0, 10, 1, 4, 5, 6, 9, 2, 8, 7, 3]) rfl) lb_q10
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q3.deleteEdge 11) (vfwd := [0, 7, 2, 3, 4, 5, 6, 1]) (vbwd := [0, 7, 2, 3, 4, 5, 6, 1]) (efwd := [1, 2, 7, 10, 5, 6, 3, 8, 9, 4, 0]) (ebwd := [10, 0, 1, 6, 9, 4, 5, 2, 7, 8, 3]) rfl) lb_q10
  | _ + 12 => exact absurd hj (by simp [graph_q3, mkFinGraph])

theorem lb_cov_q2 : FcLB (coverFn graph_q2) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6A_Q3sdiag_n2_cov5b

theorem lb_q2 : FcLB (protectedFn graph_q2) 27 := by
  apply theorem_5B_amplification (G := graph_q2) (N := 27) (by decide) ?_ ?_ lb_cov_q2 (by decide) ?_
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_q2.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_q2, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q2.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q7
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q8) (G2 := graph_q2.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 1, 3, 4, 2, 5, 7, 6, 9, 8, 10]) (ebwd := [0, 1, 4, 2, 3, 5, 7, 6, 9, 8, 10]) rfl) lb_q8
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q2.deleteEdge 2) (vfwd := [3, 1, 4, 5, 2, 0, 6, 7]) (vbwd := [5, 1, 4, 0, 2, 3, 6, 7]) (efwd := [3, 2, 0, 6, 7, 8, 1, 4, 10, 9, 5]) (ebwd := [2, 6, 1, 0, 7, 10, 3, 4, 5, 9, 8]) rfl) lb_q6
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q14) (G2 := graph_q2.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q14
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q14) (G2 := graph_q2.deleteEdge 4) (vfwd := [7, 3, 5, 1, 6, 2, 4, 0]) (vbwd := [7, 3, 5, 1, 6, 2, 4, 0]) (efwd := [5, 8, 9, 3, 6, 0, 4, 7, 1, 2, 10]) (ebwd := [5, 8, 9, 3, 6, 0, 4, 7, 1, 2, 10]) rfl) lb_q14
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q15) (G2 := graph_q2.deleteEdge 5) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q15
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q2.deleteEdge 6) (vfwd := [4, 3, 5, 1, 6, 2, 7, 0]) (vbwd := [7, 3, 5, 1, 0, 2, 4, 6]) (efwd := [6, 7, 4, 3, 8, 0, 5, 9, 1, 10, 2]) (ebwd := [5, 8, 10, 3, 2, 6, 0, 1, 4, 7, 9]) rfl) lb_q7
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q15) (G2 := graph_q2.deleteEdge 7) (vfwd := [0, 4, 1, 5, 2, 6, 3, 7]) (vbwd := [0, 2, 4, 6, 1, 3, 5, 7]) (efwd := [2, 0, 1, 7, 3, 8, 5, 4, 9, 6, 10]) (ebwd := [1, 2, 0, 4, 7, 6, 9, 3, 5, 8, 10]) rfl) lb_q15
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q16) (G2 := graph_q2.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q16
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q8) (G2 := graph_q2.deleteEdge 9) (vfwd := [2, 5, 3, 1, 6, 4, 7, 0]) (vbwd := [7, 3, 0, 2, 5, 1, 4, 6]) (efwd := [4, 5, 3, 7, 6, 0, 8, 9, 2, 10, 1]) (ebwd := [5, 10, 8, 2, 0, 1, 4, 3, 6, 7, 9]) rfl) lb_q8
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q2.deleteEdge 10) (vfwd := [1, 6, 3, 2, 5, 4, 7, 0]) (vbwd := [7, 0, 3, 2, 5, 4, 1, 6]) (efwd := [3, 5, 8, 4, 6, 1, 7, 9, 2, 10, 0]) (ebwd := [10, 5, 8, 0, 3, 1, 4, 6, 2, 7, 9]) rfl) lb_q6
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q2.deleteEdge 11) (vfwd := [4, 3, 0, 2, 5, 7, 1, 6]) (vbwd := [2, 6, 3, 1, 0, 4, 7, 5]) (efwd := [2, 7, 4, 6, 1, 0, 5, 9, 3, 10, 8]) (ebwd := [5, 4, 0, 8, 2, 6, 3, 1, 10, 7, 9]) rfl) lb_q10
  | _ + 12 => exact absurd hj (by simp [graph_q2, mkFinGraph])
  intro u hu; match u with
  | 0 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q2.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_q17, by decide⟩
  | 1 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q2.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q5, by decide⟩
  | 2 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q2.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q18, by decide⟩
  | 3 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q2.deleteVertex 3 hu) (vfwd := [3, 4, 1, 5, 2, 6, 0]) (vbwd := [6, 2, 4, 0, 1, 3, 5]) (efwd := [5, 6, 3, 7, 0, 4, 8, 1, 9, 2]) (ebwd := [4, 7, 9, 2, 5, 0, 1, 3, 6, 8]) rfl) lb_q5, by decide⟩
  | 4 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q2.deleteVertex 4 hu) (vfwd := [3, 1, 4, 2, 0, 5, 6]) (vbwd := [4, 1, 3, 0, 2, 5, 6]) (efwd := [3, 2, 0, 6, 1, 4, 8, 7, 5]) (ebwd := [2, 4, 1, 0, 5, 8, 3, 7, 6]) rfl) lb_q11, by decide⟩
  | 5 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q2.deleteVertex 5 hu) (vfwd := [2, 3, 1, 5, 6, 4, 0]) (vbwd := [6, 2, 0, 1, 5, 3, 4]) (efwd := [3, 4, 5, 0, 7, 6, 8, 2, 1]) (ebwd := [3, 8, 7, 0, 1, 2, 5, 4, 6]) rfl) lb_q18, by decide⟩
  | 6 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q2.deleteVertex 6 hu) (vfwd := [1, 3, 2, 5, 6, 4, 0]) (vbwd := [6, 0, 2, 1, 5, 3, 4]) (efwd := [3, 4, 5, 1, 7, 6, 8, 2, 0]) (ebwd := [8, 3, 7, 0, 1, 2, 5, 4, 6]) rfl) lb_q11, by decide⟩
  | 7 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q2.deleteVertex 7 hu) (vfwd := [3, 5, 1, 6, 2, 4, 0]) (vbwd := [6, 2, 4, 0, 5, 1, 3]) (efwd := [4, 3, 6, 0, 5, 7, 1, 2]) (ebwd := [3, 6, 7, 1, 0, 4, 2, 5]) rfl) lb_q17, by decide⟩
  | _ + 8 => exact absurd hu (by simp [graph_q2, mkFinGraph])

theorem lb_cov_q1 : FcLB (coverFn graph_q1) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6A_Q3sdiag_n1_cov5b

theorem lb_q1 : FcLB (protectedFn graph_q1) 27 := by
  apply theorem_5B_amplification (G := graph_q1) (N := 27) (by decide) ?_ ?_ lb_cov_q1 (by decide) ?_
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_q1.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_q1, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q1.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q6
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q1.deleteEdge 1) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 10]) (ebwd := [0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 10]) rfl) lb_q6
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q1.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q7
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q1.deleteEdge 3) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10]) (ebwd := [1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10]) rfl) lb_q7
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q8) (G2 := graph_q1.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q8
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q1.deleteEdge 5) (vfwd := [6, 2, 1, 3, 4, 0, 5, 7]) (vbwd := [5, 2, 1, 3, 4, 6, 0, 7]) (efwd := [7, 4, 0, 2, 3, 5, 1, 6, 10, 8, 9]) (ebwd := [2, 6, 3, 4, 1, 5, 7, 0, 9, 10, 8]) rfl) lb_q6
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q9) (G2 := graph_q1.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q9
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q8) (G2 := graph_q1.deleteEdge 7) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [1, 0, 3, 2, 7, 8, 4, 5, 6, 9, 10]) (ebwd := [1, 0, 3, 2, 6, 7, 8, 4, 5, 9, 10]) rfl) lb_q8
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q6) (G2 := graph_q1.deleteEdge 8) (vfwd := [6, 4, 1, 5, 2, 0, 3, 7]) (vbwd := [5, 2, 4, 6, 1, 3, 0, 7]) (efwd := [5, 7, 1, 3, 2, 8, 0, 4, 10, 6, 9]) (ebwd := [6, 2, 4, 3, 7, 0, 9, 1, 5, 10, 8]) rfl) lb_q6
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q9) (G2 := graph_q1.deleteEdge 9) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [1, 0, 3, 2, 7, 8, 4, 5, 6, 9, 10]) (ebwd := [1, 0, 3, 2, 6, 7, 8, 4, 5, 9, 10]) rfl) lb_q9
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q1.deleteEdge 10) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q10
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q1.deleteEdge 11) (vfwd := [6, 1, 2, 3, 4, 5, 0, 7]) (vbwd := [6, 1, 2, 3, 4, 5, 0, 7]) (efwd := [5, 8, 2, 3, 4, 0, 6, 7, 1, 9, 10]) (ebwd := [5, 8, 2, 3, 4, 0, 6, 7, 1, 9, 10]) rfl) lb_q10
  | _ + 12 => exact absurd hj (by simp [graph_q1, mkFinGraph])
  intro u hu; match u with
  | 0 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q1.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q4, by decide⟩
  | 1 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q1.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q5, by decide⟩
  | 2 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q1.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q11, by decide⟩
  | 3 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q12) (G2 := graph_q1.deleteVertex 3 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q12, by decide⟩
  | 4 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q1.deleteVertex 4 hu) (vfwd := [0, 1, 4, 2, 3, 5, 6]) (vbwd := [0, 1, 3, 4, 2, 5, 6]) (efwd := [0, 2, 1, 6, 3, 4, 5, 7, 8]) (ebwd := [0, 2, 1, 4, 5, 6, 3, 7, 8]) rfl) lb_q11, by decide⟩
  | 5 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q12) (G2 := graph_q1.deleteVertex 5 hu) (vfwd := [0, 1, 4, 2, 3, 5, 6]) (vbwd := [0, 1, 3, 4, 2, 5, 6]) (efwd := [1, 0, 2, 6, 3, 4, 5, 7, 8]) (ebwd := [1, 0, 2, 4, 5, 6, 3, 7, 8]) rfl) lb_q12, by decide⟩
  | 6 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q1.deleteVertex 6 hu) (vfwd := [2, 4, 0, 1, 3, 5, 6]) (vbwd := [2, 3, 0, 4, 1, 5, 6]) (efwd := [0, 4, 1, 6, 8, 2, 3, 5, 7]) (ebwd := [0, 2, 5, 6, 1, 7, 3, 8, 4]) rfl) lb_q4, by decide⟩
  | 7 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q13) (G2 := graph_q1.deleteVertex 7 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_q13, by decide⟩
  | _ + 8 => exact absurd hu (by simp [graph_q1, mkFinGraph])

theorem lb_cov_q0 : FcLB (coverFn graph_q0) 19 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6A_Q3sdiag_n0_cov5b

theorem lb_q0 : FcLB (protectedFn graph_q0) 29 := by
  apply theorem_5B_amplification (G := graph_q0) (N := 29) (by decide) ?_ ?_ lb_cov_q0 (by decide) ?_
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_q0.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_q0, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q1
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 1, 4, 5, 2, 3, 6, 8, 7, 10, 9, 11]) (ebwd := [0, 1, 4, 5, 2, 3, 6, 8, 7, 10, 9, 11]) rfl) lb_q1
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 2) (vfwd := [0, 4, 1, 5, 2, 6, 3, 7]) (vbwd := [0, 2, 4, 6, 1, 3, 5, 7]) (efwd := [0, 1, 7, 8, 3, 2, 9, 5, 4, 10, 6, 11]) (ebwd := [0, 1, 5, 4, 8, 7, 10, 2, 3, 6, 9, 11]) rfl) lb_q1
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q2
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 4) (vfwd := [0, 1, 4, 5, 2, 3, 6, 7]) (vbwd := [0, 1, 4, 5, 2, 3, 6, 7]) (efwd := [0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]) (ebwd := [0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11]) rfl) lb_q2
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 5) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 2, 5, 3, 4, 6, 8, 7, 10, 9, 11]) (ebwd := [1, 0, 2, 4, 5, 3, 6, 8, 7, 10, 9, 11]) rfl) lb_q2
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 6) (vfwd := [0, 2, 4, 6, 1, 3, 5, 7]) (vbwd := [0, 4, 1, 5, 2, 6, 3, 7]) (efwd := [1, 2, 0, 5, 8, 7, 10, 3, 4, 6, 9, 11]) (ebwd := [2, 0, 1, 7, 8, 3, 9, 5, 4, 10, 6, 11]) rfl) lb_q2
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 7) (vfwd := [4, 3, 5, 1, 6, 2, 7, 0]) (vbwd := [7, 3, 5, 1, 0, 2, 4, 6]) (efwd := [7, 8, 3, 5, 4, 9, 0, 6, 10, 1, 11, 2]) (ebwd := [6, 9, 11, 2, 4, 3, 7, 0, 1, 5, 8, 10]) rfl) lb_q1
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 8) (vfwd := [0, 4, 1, 5, 2, 6, 3, 7]) (vbwd := [0, 2, 4, 6, 1, 3, 5, 7]) (efwd := [2, 0, 1, 8, 4, 3, 9, 6, 5, 10, 7, 11]) (ebwd := [1, 2, 0, 5, 4, 8, 7, 10, 3, 6, 9, 11]) rfl) lb_q2
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 9) (vfwd := [0, 4, 2, 6, 1, 5, 3, 7]) (vbwd := [0, 4, 2, 6, 1, 5, 3, 7]) (efwd := [2, 1, 0, 8, 6, 5, 10, 4, 3, 9, 7, 11]) (ebwd := [2, 1, 0, 8, 7, 5, 4, 10, 3, 9, 6, 11]) rfl) lb_q2
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 10) (vfwd := [2, 5, 3, 1, 6, 4, 7, 0]) (vbwd := [7, 3, 0, 2, 5, 1, 4, 6]) (efwd := [5, 6, 4, 8, 3, 7, 0, 9, 10, 2, 11, 1]) (ebwd := [6, 11, 9, 4, 2, 0, 1, 5, 3, 7, 8, 10]) rfl) lb_q1
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 11) (vfwd := [1, 6, 3, 2, 5, 4, 7, 0]) (vbwd := [7, 0, 3, 2, 5, 4, 1, 6]) (efwd := [3, 4, 6, 9, 5, 7, 1, 8, 10, 2, 11, 0]) (ebwd := [11, 6, 9, 0, 1, 4, 2, 5, 7, 3, 8, 10]) rfl) lb_q1
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q3) (G2 := graph_q0.deleteEdge 12) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q3
  | _ + 13 => exact absurd hj (by simp [graph_q0, mkFinGraph])
  intro u hu; match u with
  | 0 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q4, by decide⟩
  | 1 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q5, by decide⟩
  | 2 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 5, 4, 6]) (vbwd := [0, 1, 2, 3, 5, 4, 6]) (efwd := [0, 1, 2, 3, 4, 6, 5, 8, 7, 9]) (ebwd := [0, 1, 2, 3, 4, 6, 5, 8, 7, 9]) rfl) lb_q5, by decide⟩
  | 3 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 3 hu) (vfwd := [3, 4, 1, 5, 2, 6, 0]) (vbwd := [6, 2, 4, 0, 1, 3, 5]) (efwd := [5, 6, 3, 7, 0, 4, 8, 1, 9, 2]) (ebwd := [4, 7, 9, 2, 5, 0, 1, 3, 6, 8]) rfl) lb_q5, by decide⟩
  | 4 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 4 hu) (vfwd := [0, 1, 4, 2, 5, 3, 6]) (vbwd := [0, 1, 3, 5, 2, 4, 6]) (efwd := [0, 1, 3, 2, 7, 5, 4, 8, 6, 9]) (ebwd := [0, 1, 3, 2, 6, 5, 8, 4, 7, 9]) rfl) lb_q5, by decide⟩
  | 5 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 5 hu) (vfwd := [2, 3, 1, 5, 4, 6, 0]) (vbwd := [6, 2, 0, 1, 4, 3, 5]) (efwd := [4, 5, 3, 6, 0, 7, 8, 2, 9, 1]) (ebwd := [4, 9, 7, 2, 0, 1, 3, 5, 6, 8]) rfl) lb_q5, by decide⟩
  | 6 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteVertex 6 hu) (vfwd := [1, 3, 2, 5, 4, 6, 0]) (vbwd := [6, 0, 2, 1, 4, 3, 5]) (efwd := [3, 4, 5, 6, 1, 7, 8, 2, 9, 0]) (ebwd := [9, 4, 7, 0, 1, 2, 3, 5, 6, 8]) rfl) lb_q5, by decide⟩
  | 7 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteVertex 7 hu) (vfwd := [3, 5, 1, 6, 2, 4, 0]) (vbwd := [6, 2, 4, 0, 5, 1, 3]) (efwd := [3, 5, 4, 7, 0, 6, 8, 1, 2]) (ebwd := [4, 7, 8, 0, 2, 1, 5, 3, 6]) rfl) lb_q4, by decide⟩
  | _ + 8 => exact absurd hu (by simp [graph_q0, mkFinGraph])

/-- Bare edge-cover lower bound `B(COVER(Q_3 + space diag)) ≥ 19`. -/
theorem B_COVER_Q3_space_diag_ge_19 : FcLB (coverFn graph_Q3_space_diag) 19 :=
  lb_cov_q0

/-- Full-`FC` lower bound `B((Q_3 + space diag)^+) ≥ 29`. -/
theorem B_Q3_space_diag_plus_ge_29 : FcLB (protectedFn graph_Q3_space_diag) 29 :=
  lb_q0

/-- Matching-factorization monotone upper bound `B_mon((Q_3 + space diag)^+) ≤ 29` (`ν = 4`). -/
theorem B_Q3_space_diag_plus_monUB_29 : MonUB (protectedFn graph_Q3_space_diag) 29 :=
  protectedFn_monUB_of_matching (G := graph_Q3_space_diag) (M := [0, 5, 8, 11]) (by decide) (isMatching_of_check rfl)

/-- **17th Exact Protected Polyhedron (`(Q_3 + space diag)^+ = 29`):**
    Exact simultaneous circuit complexity `B = C = B_mon = 29` in pure Lean 4. -/
theorem B_Q3_space_diag_plus_eq_29 : ExactComplexity (protectedFn graph_Q3_space_diag) 29 :=
  exactComplexity_of_bounds B_Q3_space_diag_plus_ge_29 B_Q3_space_diag_plus_monUB_29

end FcKernel.P6_Q3SpaceDiag
