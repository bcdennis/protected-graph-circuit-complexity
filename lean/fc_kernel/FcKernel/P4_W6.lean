import FcKernel.P4_Helpers
import FcKernel.Certs.P4_COVER_W6_5B
import FcKernel.Certs.P4_W6_x0_0
import FcKernel.Certs.P4_W6_rim_p
import FcKernel.Certs.P4_W6_spk_p
import FcKernel.Certs.P4_W6_v1_p

namespace FcKernel.P4_W6

open FcKernel FcKernel.P4 FcKernel.Certs

/-!
# Milestone 3A: Pure-Kernel Lean 4 Exact Complexity of the 6-Wheel `W_6^+ = 27`

100% pure Lean 4.36.0 kernel verification (`Init`/`Std` only, ZERO `sorry`, ZERO `native_decide`,
ZERO extra axioms), via Hybrid Theorem 5 / 5B (`theorem_5_hybrid`):
- `COVER_W6_5B ≥ 18` (3,326 steps)
- Hub `x_0 = 0` killed directly by `W6_x0_0 ≥ 25 = 27 - 2` (18,310 steps)
- All 6 rim vertices `1..6` (`deg = 3`) isomorphic to `W_6 - v_1` (`W6_v1_p ≥ 20`, `3 + 20 = 23 = 27 - 4`, 2,612 steps)
- All 12 edges in `{rim, spoke}` orbits (`W6_rim_p ≥ 25` 32,218 steps, `W6_spk_p ≥ 25` 27,058 steps)
- Total: 83,524 formal FC derivation steps + matching upper bound `ν(W_6) = 3` (`Φ(W_6) = 27`).
-/

def graph_W6 : FinGraph := mkFinGraph 7 [(0, 1), (1, 2), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 6), (0, 6), (6, 1)] rfl

def graph_W6_rim : FinGraph := mkFinGraph 7 [(0, 1), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 6), (0, 6), (6, 1)] rfl

def graph_W6_spk : FinGraph := mkFinGraph 7 [(1, 2), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 6), (0, 6), (6, 1)] rfl

def graph_W6_v1 : FinGraph := mkFinGraph 6 [(0, 1), (1, 2), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5)] rfl

theorem lb_COVER_W6_5B : FcLB (coverFn graph_W6) 18 :=
  fcLB_cover_of_cnf_perm rfl rfl cert_P4_COVER_W6_5B

theorem lb_W6_rim_p : FcLB (protectedFn graph_W6_rim) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_W6_rim_p

theorem lb_W6_spk_p : FcLB (protectedFn graph_W6_spk) 25 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_W6_spk_p

theorem lb_W6_v1_p : FcLB (protectedFn graph_W6_v1) 20 :=
  fcLB_protected_of_cnf rfl rfl cert_P4_W6_v1_p

theorem lb_W6_x0_0 : FcLB (restrictFn (protectedFn graph_W6) 0 false) 25 :=
  fcLB_restrict_protected_of_cnf [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] rfl rfl rfl cert_P4_W6_x0_0

theorem lb_W6_plus_27 : FcLB (protectedFn graph_W6) 27 := by
  have hdegW6 : ∀ v < graph_W6.n, 2 ≤ graph_W6.deg v := by
    intro v hv
    match v with
    | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 0) = true)
    | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 1) = true)
    | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 2) = true)
    | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 3) = true)
    | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 4) = true)
    | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 5) = true)
    | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_W6.deg 6) = true)
    | _ + 7 => exact absurd hv (by simp [graph_W6, mkFinGraph])
  apply theorem_5_hybrid (G := graph_W6) (N := 27) (by decide) hdegW6 ?_ ?_
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_W6_spk_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_W6_rim_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 2) (vfwd := [0, 2, 1, 6, 5, 4, 3]) (vbwd := [0, 2, 1, 6, 5, 4, 3]) (efwd := [1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2]) (ebwd := [1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2]) rfl) lb_W6_spk_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 3) (vfwd := [0, 2, 3, 4, 5, 6, 1]) (vbwd := [0, 6, 1, 2, 3, 4, 5]) (efwd := [2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1]) (ebwd := [9, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_W6_rim_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 4) (vfwd := [0, 3, 2, 1, 6, 5, 4]) (vbwd := [0, 3, 2, 1, 6, 5, 4]) (efwd := [3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 4]) (ebwd := [3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 4]) rfl) lb_W6_spk_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 5) (vfwd := [0, 3, 4, 5, 6, 1, 2]) (vbwd := [0, 5, 6, 1, 2, 3, 4]) (efwd := [4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3]) (ebwd := [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6]) rfl) lb_W6_rim_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 6) (vfwd := [0, 4, 3, 2, 1, 6, 5]) (vbwd := [0, 4, 3, 2, 1, 6, 5]) (efwd := [5, 4, 3, 2, 1, 0, 10, 9, 8, 7, 6]) (ebwd := [5, 4, 3, 2, 1, 0, 10, 9, 8, 7, 6]) rfl) lb_W6_spk_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 7) (vfwd := [0, 4, 5, 6, 1, 2, 3]) (vbwd := [0, 4, 5, 6, 1, 2, 3]) (efwd := [6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5]) (ebwd := [5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4]) rfl) lb_W6_rim_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 8) (vfwd := [0, 5, 4, 3, 2, 1, 6]) (vbwd := [0, 5, 4, 3, 2, 1, 6]) (efwd := [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]) (ebwd := [7, 6, 5, 4, 3, 2, 1, 0, 10, 9, 8]) rfl) lb_W6_spk_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 9) (vfwd := [0, 5, 6, 1, 2, 3, 4]) (vbwd := [0, 3, 4, 5, 6, 1, 2]) (efwd := [8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]) rfl) lb_W6_rim_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_spk) (G2 := graph_W6.deleteEdge 10) (vfwd := [0, 6, 1, 2, 3, 4, 5]) (vbwd := [0, 2, 3, 4, 5, 6, 1]) (efwd := [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]) rfl) lb_W6_spk_p
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_rim) (G2 := graph_W6.deleteEdge 11) (vfwd := [0, 1, 6, 5, 4, 3, 2]) (vbwd := [0, 1, 6, 5, 4, 3, 2]) (efwd := [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) (ebwd := [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl) lb_W6_rim_p
  | _ + 12 => exact absurd hj (by simp [graph_W6, mkFinGraph])
  intro u hu
  match u with
  | 0 => exact Or.inl lb_W6_x0_0
  | 1 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 1 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 2 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 2 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 2 hu) (vfwd := [0, 1, 5, 4, 3, 2]) (vbwd := [0, 1, 5, 4, 3, 2]) (efwd := [0, 8, 7, 6, 5, 4, 3, 2, 1]) (ebwd := [0, 8, 7, 6, 5, 4, 3, 2, 1]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 3 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 3 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 3 hu) (vfwd := [0, 2, 1, 5, 4, 3]) (vbwd := [0, 2, 1, 5, 4, 3]) (efwd := [2, 1, 0, 8, 7, 6, 5, 4, 3]) (ebwd := [2, 1, 0, 8, 7, 6, 5, 4, 3]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 4 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 4 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 4 hu) (vfwd := [0, 3, 2, 1, 5, 4]) (vbwd := [0, 3, 2, 1, 5, 4]) (efwd := [4, 3, 2, 1, 0, 8, 7, 6, 5]) (ebwd := [4, 3, 2, 1, 0, 8, 7, 6, 5]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 5 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 5 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 5 hu) (vfwd := [0, 4, 3, 2, 1, 5]) (vbwd := [0, 4, 3, 2, 1, 5]) (efwd := [6, 5, 4, 3, 2, 1, 0, 8, 7]) (ebwd := [6, 5, 4, 3, 2, 1, 0, 8, 7]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 6 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdegW6 hu lb_COVER_W6_5B) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_W6.deleteVertex 6 hu)) 20 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_W6_v1) (G2 := graph_W6.deleteVertex 6 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_W6_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | _ + 7 => exact absurd hu (by simp [graph_W6, mkFinGraph])

theorem B_W6_plus_eq_27 : ExactComplexity (protectedFn graph_W6) 27 :=
  exactComplexity_of_bounds lb_W6_plus_27
    (protectedFn_monUB_of_matching (G := graph_W6) (M := [0, 3, 7]) (by decide) (isMatching_of_check rfl))

end FcKernel.P4_W6
