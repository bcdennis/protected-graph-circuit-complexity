import FcKernel.P4_Helpers
import FcKernel.Landmarks
import FcKernel.Certs.P6B_Helpers
import FcKernel.Certs.P6B_Q3fdiag

namespace FcKernel.P6_Q3FaceDiag

open FcKernel FcKernel.P4 FcKernel.Certs FcKernel.Landmarks

/-!
# Phase 6B: Pure-Kernel Lean 4 Exact Complexity of `(Q_3 + face diag)^+ = 29` (18th/Final Exact Polyhedron)

100% pure Lean 4.36.0 kernel verification (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`,
ZERO `axiom`, ZERO `native_decide`, ZERO `ofReduceBool`/`trustCompiler`).

Combines:
- Unified order-reindexed pure-kernel FC derivation DAG (`21,236` unique steps across
  `327` balanced modules `FcKernel.Certs.P6B_Q3fdiag_c0..c326`, compressing 166,844 raw cert steps by 7.86x),
- Landmark reuse (`Q_3^+ = 27`, `(Q_3 - e)^+ = 25`, `Prism_tri^+ ≥ 18`) from `FcKernel.Landmarks`,
- Exact vertex-deletion peeling (`fcLB_of_deleteVertex`) for 7 degree-1-leaf nodes,
- Shared `PIN_1` edge restriction (`n7` from `n6` step `5592`),
- Theorems 5 (`+1` Amplification) and 5B (`+2` Amplification via Lemma P4),
- Matching 29-gate monotone upper bound (`ν = 4`, `2*13 + 8 - 1 - 4 = 29`) via `protectedFn_monUB_of_matching`.
-/

def graph_q0 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q1 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q2 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q3 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q4 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q5 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl
def graph_q6 : FinGraph := mkFinGraph 8 [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q7 : FinGraph := mkFinGraph 8 [(0, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q8 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q9 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q10 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q11 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q12 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q13 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q14 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7), (0, 3)] rfl
def graph_q15 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (6, 7), (0, 3)] rfl
def graph_q16 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (0, 3)] rfl
def graph_q17 : FinGraph := mkFinGraph 8 [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] rfl
def graph_q18 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q19 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q20 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q21 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (6, 7), (0, 3)] rfl
def graph_q22 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q23 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7), (0, 3)] rfl
def graph_q24 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7), (0, 3)] rfl
def graph_q25 : FinGraph := mkFinGraph 7 [(0, 2), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)] rfl
def graph_q26 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (0, 2)] rfl
def graph_q27 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 2), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (0, 2)] rfl
def graph_q28 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 5), (3, 6), (4, 6), (5, 6), (0, 3)] rfl
def graph_q29 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (2, 5), (3, 6), (4, 5), (5, 6), (0, 3)] rfl
def graph_q30 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 6), (4, 5), (5, 6), (0, 3)] rfl
def graph_q31 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (5, 7), (6, 7), (0, 3)] rfl
def graph_q32 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 6), (6, 7), (0, 3)] rfl
def graph_q33 : FinGraph := mkFinGraph 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 6), (5, 7), (0, 3)] rfl
def graph_q34 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 2), (1, 5), (2, 6), (3, 5), (4, 6), (5, 6), (0, 2)] rfl
def graph_q35 : FinGraph := mkFinGraph 7 [(0, 1), (0, 3), (1, 2), (1, 4), (2, 6), (3, 5), (4, 6), (5, 6), (0, 2)] rfl
def graph_q36 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 5), (4, 6), (5, 6)] rfl
def graph_q37 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6), (4, 6), (5, 6), (0, 3)] rfl
def graph_q38 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (3, 6), (5, 6), (0, 3)] rfl
def graph_q39 : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 6), (0, 3)] rfl

/-- The 8-vertex, 13-edge 3-cube plus one face diagonal `Q_3 + (0, 3)` (`ν = 4`, `Φ = 29`). -/
abbrev graph_Q3_face_diag : FinGraph := graph_q0

theorem lb_q17 : FcLB (protectedFn graph_q17) 25 :=
  fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3_minus_e) (G2 := graph_q17) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_B_Q3_minus_e_plus_eq_25

theorem lb_q5 : FcLB (protectedFn graph_q5) 27 :=
  fcLB_of_graphIso (graphIso_of_check (G1 := graph_Q3) (G2 := graph_q5) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_Q3_plus_27

theorem lb_q39 : FcLB (protectedFn graph_q39) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n39

theorem lb_q38 : FcLB (protectedFn graph_q38) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n38

theorem lb_q37 : FcLB (protectedFn graph_q37) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n37

theorem lb_q36 : FcLB (protectedFn graph_q36) 19 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n36

theorem lb_q35 : FcLB (protectedFn graph_q35) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n35

theorem lb_q33 : FcLB (protectedFn graph_q33) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n33

theorem lb_q30 : FcLB (protectedFn graph_q30) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n30

theorem lb_q29 : FcLB (protectedFn graph_q29) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n29

theorem lb_q28 : FcLB (protectedFn graph_q28) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n28

theorem lb_q27 : FcLB (protectedFn graph_q27) 21 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n27

theorem lb_q26 : FcLB (protectedFn graph_q26) 23 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n26

theorem lb_q25 : FcLB (protectedFn graph_q25) 19 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n25

theorem lb_q24 : FcLB (protectedFn graph_q24) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n24

theorem lb_q22 : FcLB (protectedFn graph_q22) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n22

theorem lb_q21 : FcLB (protectedFn graph_q21) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n21

theorem lb_q19 : FcLB (protectedFn graph_q19) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n19

theorem lb_q18 : FcLB (protectedFn graph_q18) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n18

theorem lb_q16 : FcLB (protectedFn graph_q16) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n16

theorem lb_q15 : FcLB (protectedFn graph_q15) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n15

theorem lb_q14 : FcLB (protectedFn graph_q14) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n14

theorem lb_q13 : FcLB (protectedFn graph_q13) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n13

theorem lb_q12 : FcLB (protectedFn graph_q12) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n12

theorem lb_q11 : FcLB (protectedFn graph_q11) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n11

theorem lb_q10 : FcLB (protectedFn graph_q10) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n10

theorem lb_q6 : FcLB (protectedFn graph_q6) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P6B_Q3fdiag_n6

theorem lb_q34 : FcLB (protectedFn graph_q34) 20 := by
  have hsub : FcLB (protectedFn (graph_q34.deleteVertex 4 (by decide))) 18 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_Prism_tri) (G2 := graph_q34.deleteVertex 4 (by decide)) (vfwd := [3, 4, 5, 0, 1, 2]) (vbwd := [3, 4, 5, 0, 1, 2]) (efwd := [5, 6, 0, 2, 7, 1, 3, 4]) (ebwd := [2, 5, 3, 6, 7, 0, 1, 4]) rfl) lb_Prism_tri_p
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q34) (u := 4) (by decide) (by decide) hsub) (by decide)

theorem lb_q32 : FcLB (protectedFn graph_q32) 25 := by
  have hsub : FcLB (protectedFn (graph_q32.deleteVertex 5 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q29) (G2 := graph_q32.deleteVertex 5 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q29
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q32) (u := 5) (by decide) (by decide) hsub) (by decide)

theorem lb_q31 : FcLB (protectedFn graph_q31) 25 := by
  have hsub : FcLB (protectedFn (graph_q31.deleteVertex 4 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q37) (G2 := graph_q31.deleteVertex 4 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q37
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q31) (u := 4) (by decide) (by decide) hsub) (by decide)

theorem lb_q23 : FcLB (protectedFn graph_q23) 25 := by
  have hsub : FcLB (protectedFn (graph_q23.deleteVertex 5 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q29) (G2 := graph_q23.deleteVertex 5 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q29
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q23) (u := 5) (by decide) (by decide) hsub) (by decide)

theorem lb_q20 : FcLB (protectedFn graph_q20) 25 := by
  have hsub : FcLB (protectedFn (graph_q20.deleteVertex 4 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q37) (G2 := graph_q20.deleteVertex 4 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q37
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q20) (u := 4) (by decide) (by decide) hsub) (by decide)

theorem lb_q9 : FcLB (protectedFn graph_q9) 25 := by
  have hsub : FcLB (protectedFn (graph_q9.deleteVertex 1 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q26) (G2 := graph_q9.deleteVertex 1 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q26
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q9) (u := 1) (by decide) (by decide) hsub) (by decide)

theorem lb_q8 : FcLB (protectedFn graph_q8) 25 := by
  have hsub : FcLB (protectedFn (graph_q8.deleteVertex 1 (by decide))) 23 :=
    fcLB_of_graphIso (graphIso_of_check (G1 := graph_q26) (G2 := graph_q8.deleteVertex 1 (by decide)) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q26
  exact fcLB_mono (fcLB_of_deleteVertex (G := graph_q8) (u := 1) (by decide) (by decide) hsub) (by decide)

theorem lb_q7 : FcLB (protectedFn graph_q7) 25 :=
  fcLB_protected_of_cnf rfl rfl
    (cnf_pin1 (f := [[0, 8, 18], [1, 9, 10], [4, 14, 15], [2, 8, 11, 12], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17], [3, 9, 11, 13, 18]]) (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) cert_P6B_Q3fdiag_n6_sub5592)

theorem lb_cov_q4 : FcLB (coverFn graph_q4) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6B_Q3fdiag_n4

theorem lb_q4 : FcLB (protectedFn graph_q4) 27 := by
  apply theorem_5B_amplification (G := graph_q4) (N := 27) (by decide) ?_ ?_ lb_cov_q4 (by decide) ?_
  intro v hv; match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_q4.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_q4, mkFinGraph])
  intro j hj; match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q13) (G2 := graph_q4.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q13
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q14) (G2 := graph_q4.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10]) (ebwd := [0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10]) rfl) lb_q14
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q20) (G2 := graph_q4.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q20
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q15) (G2 := graph_q4.deleteEdge 3) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [4, 6, 0, 3, 1, 5, 2, 8, 9, 7, 10]) (ebwd := [2, 4, 6, 3, 0, 5, 1, 9, 7, 8, 10]) rfl) lb_q15
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q23) (G2 := graph_q4.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q23
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q16) (G2 := graph_q4.deleteEdge 5) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [3, 6, 1, 5, 0, 4, 2, 9, 8, 7, 10]) (ebwd := [4, 2, 6, 0, 5, 3, 1, 9, 8, 7, 10]) rfl) lb_q16
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q24) (G2 := graph_q4.deleteEdge 6) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 10]) (ebwd := [1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 10]) rfl) lb_q24
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q21) (G2 := graph_q4.deleteEdge 7) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 5, 0, 4, 1, 6, 2, 8, 9, 7, 10]) (ebwd := [2, 4, 6, 0, 3, 1, 5, 9, 7, 8, 10]) rfl) lb_q21
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q31) (G2 := graph_q4.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q31
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q32) (G2 := graph_q4.deleteEdge 9) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q32
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q33) (G2 := graph_q4.deleteEdge 10) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q33
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q4.deleteEdge 11) (vfwd := [4, 5, 0, 1, 6, 7, 2, 3]) (vbwd := [2, 3, 6, 7, 0, 1, 4, 5]) (efwd := [2, 8, 4, 9, 0, 1, 3, 10, 6, 7, 5]) (ebwd := [4, 5, 0, 6, 2, 10, 8, 9, 1, 3, 7]) rfl) lb_q17
  | _ + 12 => exact absurd hj (by simp [graph_q4, mkFinGraph])
  intro u hu; match u with
  | 0 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q25) (G2 := graph_q4.deleteVertex 0 hu) (vfwd := [3, 1, 5, 0, 4, 2, 6]) (vbwd := [3, 1, 5, 0, 4, 2, 6]) (efwd := [5, 3, 2, 7, 1, 0, 6, 4]) (ebwd := [5, 4, 2, 1, 7, 0, 6, 3]) rfl) lb_q25, by decide⟩
  | 1 => exact ⟨20, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q34) (G2 := graph_q4.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q34, by decide⟩
  | 2 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q35) (G2 := graph_q4.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q35, by decide⟩
  | 3 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q36) (G2 := graph_q4.deleteVertex 3 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_q36, by decide⟩
  | 4 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q37) (G2 := graph_q4.deleteVertex 4 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q37, by decide⟩
  | 5 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q29) (G2 := graph_q4.deleteVertex 5 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q29, by decide⟩
  | 6 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q38) (G2 := graph_q4.deleteVertex 6 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q38, by decide⟩
  | 7 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q39) (G2 := graph_q4.deleteVertex 7 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q39, by decide⟩
  | _ + 8 => exact absurd hu (by simp [graph_q4, mkFinGraph])

theorem lb_cov_q3 : FcLB (coverFn graph_q3) 17 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6B_Q3fdiag_n3

theorem lb_q3 : FcLB (protectedFn graph_q3) 27 := by
  apply theorem_5B_amplification (G := graph_q3) (N := 27) (by decide) ?_ ?_ lb_cov_q3 (by decide) ?_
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
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q9) (G2 := graph_q3.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q9
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q3.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 1, 3, 4, 2, 5, 7, 6, 9, 8, 10]) (ebwd := [0, 1, 4, 2, 3, 5, 7, 6, 9, 8, 10]) rfl) lb_q11
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q3.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q18
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q9) (G2 := graph_q3.deleteEdge 3) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 5, 0, 1, 4, 2, 8, 9, 6, 7, 10]) (ebwd := [2, 3, 5, 0, 4, 1, 8, 9, 6, 7, 10]) rfl) lb_q9
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q3.deleteEdge 4) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [3, 5, 1, 4, 0, 2, 9, 8, 7, 6, 10]) (ebwd := [4, 2, 5, 0, 3, 1, 9, 8, 7, 6, 10]) rfl) lb_q11
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q22) (G2 := graph_q3.deleteEdge 5) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q22
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q3.deleteEdge 6) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 4, 0, 1, 5, 2, 8, 9, 6, 7, 10]) (ebwd := [2, 3, 5, 0, 1, 4, 8, 9, 6, 7, 10]) rfl) lb_q18
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q23) (G2 := graph_q3.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q23
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q24) (G2 := graph_q3.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q24
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q23) (G2 := graph_q3.deleteEdge 9) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 4, 6, 0, 1, 5, 2, 9, 7, 8, 10]) (ebwd := [3, 4, 6, 0, 1, 5, 2, 8, 9, 7, 10]) rfl) lb_q23
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q24) (G2 := graph_q3.deleteEdge 10) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 4, 6, 0, 1, 5, 2, 9, 7, 8, 10]) (ebwd := [3, 4, 6, 0, 1, 5, 2, 8, 9, 7, 10]) rfl) lb_q24
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q3.deleteEdge 11) (vfwd := [1, 5, 0, 4, 3, 7, 2, 6]) (vbwd := [2, 0, 6, 4, 3, 1, 7, 5]) (efwd := [0, 3, 7, 9, 2, 1, 8, 6, 4, 10, 5]) (ebwd := [0, 5, 4, 1, 8, 10, 7, 2, 6, 3, 9]) rfl) lb_q17
  | _ + 12 => exact absurd hj (by simp [graph_q3, mkFinGraph])
  intro u hu; match u with
  | 0 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q25) (G2 := graph_q3.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_q25, by decide⟩
  | 1 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q26) (G2 := graph_q3.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q26, by decide⟩
  | 2 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q27) (G2 := graph_q3.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q27, by decide⟩
  | 3 => exact ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q25) (G2 := graph_q3.deleteVertex 3 hu) (vfwd := [1, 2, 0, 6, 4, 5, 3]) (vbwd := [2, 0, 1, 6, 4, 5, 3]) (efwd := [0, 1, 3, 2, 6, 7, 4, 5]) (ebwd := [0, 1, 3, 2, 6, 7, 4, 5]) rfl) lb_q25, by decide⟩
  | 4 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q28) (G2 := graph_q3.deleteVertex 4 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q28, by decide⟩
  | 5 => exact ⟨23, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q29) (G2 := graph_q3.deleteVertex 5 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_q29, by decide⟩
  | 6 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q30) (G2 := graph_q3.deleteVertex 6 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_q30, by decide⟩
  | 7 => exact ⟨21, fcLB_of_graphIso (graphIso_of_check (G1 := graph_q28) (G2 := graph_q3.deleteVertex 7 hu) (vfwd := [3, 1, 2, 0, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 6, 4, 5]) (efwd := [3, 4, 0, 1, 5, 2, 6, 7, 8]) (ebwd := [2, 3, 5, 0, 1, 4, 6, 7, 8]) rfl) lb_q28, by decide⟩
  | _ + 8 => exact absurd hu (by simp [graph_q3, mkFinGraph])

theorem lb_cov_q2 : FcLB (coverFn graph_q2) 18 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6B_Q3fdiag_n2

theorem lb_q2 : FcLB (protectedFn graph_q2) 27 := by
  apply theorem_5_amplification (G := graph_q2) (N := 27) (by decide) ?_ ?_ lb_cov_q2 (by decide)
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
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q2.deleteEdge 1) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [0, 3, 4, 1, 2, 5, 7, 6, 9, 8, 10]) (ebwd := [0, 3, 4, 1, 2, 5, 7, 6, 9, 8, 10]) rfl) lb_q7
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q12) (G2 := graph_q2.deleteEdge 2) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 5, 0, 2, 1, 4, 8, 9, 6, 7, 10]) (ebwd := [2, 4, 3, 0, 5, 1, 8, 9, 6, 7, 10]) rfl) lb_q12
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q2.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q18
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q12) (G2 := graph_q2.deleteEdge 4) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [2, 5, 1, 4, 0, 3, 9, 8, 7, 6, 10]) (ebwd := [4, 2, 0, 5, 3, 1, 9, 8, 7, 6, 10]) rfl) lb_q12
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q18) (G2 := graph_q2.deleteEdge 5) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 4, 2, 3, 5, 7, 6, 9, 8, 10]) (ebwd := [1, 0, 3, 4, 2, 5, 7, 6, 9, 8, 10]) rfl) lb_q18
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q19) (G2 := graph_q2.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q19
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q20) (G2 := graph_q2.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q20
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q20) (G2 := graph_q2.deleteEdge 8) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 4, 5, 2, 3, 6, 7, 9, 8, 10]) (ebwd := [1, 0, 4, 5, 2, 3, 6, 7, 9, 8, 10]) rfl) lb_q20
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q21) (G2 := graph_q2.deleteEdge 9) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q21
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q21) (G2 := graph_q2.deleteEdge 10) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 4, 5, 2, 3, 6, 8, 7, 9, 10]) (ebwd := [1, 0, 4, 5, 2, 3, 6, 8, 7, 9, 10]) rfl) lb_q21
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q2.deleteEdge 11) (vfwd := [0, 4, 1, 5, 2, 6, 3, 7]) (vbwd := [0, 2, 4, 6, 1, 3, 5, 7]) (efwd := [0, 1, 7, 8, 3, 2, 9, 5, 4, 10, 6]) (ebwd := [0, 1, 5, 4, 8, 7, 10, 2, 3, 6, 9]) rfl) lb_q17
  | _ + 12 => exact absurd hj (by simp [graph_q2, mkFinGraph])

theorem lb_cov_q1 : FcLB (coverFn graph_q1) 18 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6B_Q3fdiag_n1

theorem lb_q1 : FcLB (protectedFn graph_q1) 27 := by
  apply theorem_5_amplification (G := graph_q1) (N := 27) (by decide) ?_ ?_ lb_cov_q1 (by decide)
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
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q7) (G2 := graph_q1.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q7
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q8) (G2 := graph_q1.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q8
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q9) (G2 := graph_q1.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q9
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q10) (G2 := graph_q1.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q10
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q11) (G2 := graph_q1.deleteEdge 5) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q11
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q12) (G2 := graph_q1.deleteEdge 6) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q12
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q13) (G2 := graph_q1.deleteEdge 7) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q13
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q14) (G2 := graph_q1.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q14
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q15) (G2 := graph_q1.deleteEdge 9) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q15
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q16) (G2 := graph_q1.deleteEdge 10) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q16
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q17) (G2 := graph_q1.deleteEdge 11) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_q17
  | _ + 12 => exact absurd hj (by simp [graph_q1, mkFinGraph])

theorem lb_cov_q0 : FcLB (coverFn graph_q0) 20 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P6B_Q3fdiag_n0

theorem lb_q0 : FcLB (protectedFn graph_q0) 29 := by
  apply theorem_5_amplification (G := graph_q0) (N := 29) (by decide) ?_ ?_ lb_cov_q0 (by decide)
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
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 2) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q2
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 3) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [4, 6, 0, 3, 1, 5, 2, 9, 10, 7, 8, 11]) (ebwd := [2, 4, 6, 3, 0, 5, 1, 9, 10, 7, 8, 11]) rfl) lb_q1
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q3) (G2 := graph_q0.deleteEdge 4) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q3
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q1) (G2 := graph_q0.deleteEdge 5) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [3, 6, 1, 5, 0, 4, 2, 10, 9, 8, 7, 11]) (ebwd := [4, 2, 6, 0, 5, 3, 1, 10, 9, 8, 7, 11]) rfl) lb_q1
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q3) (G2 := graph_q0.deleteEdge 6) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 2, 5, 3, 4, 6, 8, 7, 10, 9, 11]) (ebwd := [1, 0, 2, 4, 5, 3, 6, 8, 7, 10, 9, 11]) rfl) lb_q3
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q2) (G2 := graph_q0.deleteEdge 7) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 5, 0, 4, 1, 6, 2, 9, 10, 7, 8, 11]) (ebwd := [2, 4, 6, 0, 3, 1, 5, 9, 10, 7, 8, 11]) rfl) lb_q2
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q4
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteEdge 9) (vfwd := [0, 2, 1, 3, 4, 6, 5, 7]) (vbwd := [0, 2, 1, 3, 4, 6, 5, 7]) (efwd := [1, 0, 2, 5, 6, 3, 4, 7, 8, 10, 9, 11]) (ebwd := [1, 0, 2, 5, 6, 3, 4, 7, 8, 10, 9, 11]) rfl) lb_q4
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteEdge 10) (vfwd := [3, 1, 2, 0, 7, 5, 6, 4]) (vbwd := [3, 1, 2, 0, 7, 5, 6, 4]) (efwd := [3, 5, 7, 0, 4, 1, 6, 2, 10, 8, 9, 11]) (ebwd := [3, 5, 7, 0, 4, 1, 6, 2, 9, 10, 8, 11]) rfl) lb_q4
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q4) (G2 := graph_q0.deleteEdge 11) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [5, 3, 7, 1, 6, 0, 4, 2, 10, 9, 8, 11]) (ebwd := [5, 3, 7, 1, 6, 0, 4, 2, 10, 9, 8, 11]) rfl) lb_q4
  | 12 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_q5) (G2 := graph_q0.deleteEdge 12) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) rfl) lb_q5
  | _ + 13 => exact absurd hj (by simp [graph_q0, mkFinGraph])

/-- Bare cover lower bound `B(COVER(Q_3 + face diag)) ≥ 20`. -/
theorem B_COVER_Q3_face_diag_ge_20 : FcLB (coverFn graph_Q3_face_diag) 20 :=
  lb_cov_q0

/-- Full free-complement lower bound `B((Q_3 + face diag)^+) ≥ 29`. -/
theorem B_Q3_face_diag_plus_ge_29 : FcLB (protectedFn graph_Q3_face_diag) 29 :=
  lb_q0

/-- Monotone lower bound `B_mon((Q_3 + face diag)^+) ≥ 29`. -/
theorem B_mon_Q3_face_diag_plus_ge_29 : MonLB (protectedFn graph_Q3_face_diag) 29 :=
  fcLB_implies_monLB B_Q3_face_diag_plus_ge_29

/-- Matching 29-gate monotone upper bound via perfect matching `M = [(0,1), (2,3), (4,5), (6,7)]` (`ν = 4`). -/
theorem B_Q3_face_diag_plus_monUB_29 : MonUB (protectedFn graph_Q3_face_diag) 29 :=
  protectedFn_monUB_of_matching (G := graph_Q3_face_diag) (M := [0, 5, 8, 11]) (by decide) (isMatching_of_check rfl)

/-- **Exact Complexity of the 18th/Final Protected Polyhedron:**
    `B((Q_3 + face diag)^+) = C((Q_3 + face diag)^+) = B_mon((Q_3 + face diag)^+) = 29`! -/
theorem B_Q3_face_diag_plus_eq_29 : ExactComplexity (protectedFn graph_Q3_face_diag) 29 :=
  exactComplexity_of_bounds B_Q3_face_diag_plus_ge_29 B_Q3_face_diag_plus_monUB_29

end FcKernel.P6_Q3FaceDiag
