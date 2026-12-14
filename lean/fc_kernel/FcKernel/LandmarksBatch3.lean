import FcKernel.P4_Helpers
import FcKernel.Landmarks
import FcKernel.Certs.P4_COVER_Oct_5B
import FcKernel.Certs.P4_Oct_minus_e_p
import FcKernel.Certs.P4_COVER_K34_5B
import FcKernel.Certs.P4_K34_minus_e_p
import FcKernel.Certs.P4_K24_p

namespace FcKernel.LandmarksBatch3

open FcKernel FcKernel.P4 FcKernel.Certs FcKernel.Landmarks

/-!
# Milestone 2: Pure-Kernel Lean 4 Exact Complexity of Compact Theorem 5B Polyhedra

100% pure Lean 4.36.0 kernel verification (`Init`/`Std` only, ZERO `sorry`, ZERO `native_decide`,
ZERO extra axioms), combining Theorem 5B (`+2` Amplification via Lemma P4) with kernel-replayed
formal FC derivation certificates and Milestone 2 landmarks (`W_4^+ = 18`, `K_{3,3}^+ = 20`):

- **`Octahedron^+ = 26`** (18 vars, 6 vertices, 12 edges, `ν = 3`, `Φ = 26`):
  `COVER_Oct_5B ≥ 18` (10,329 steps) + `Oct_minus_e_p ≥ 24` (39,601 steps) + all vertex deletions `≅ W_4^+ = 18`!
- **`K_{3,4}^+ = 27`** (19 vars, 7 vertices, 12 edges, `ν = 3`, `Φ = 27`):
  `COVER_K34_5B ≥ 18` (3,304 steps) + `K34_minus_e_p ≥ 25` (43,020 steps) +
  `K_{2,4}^+ = 19` (5,017 steps, 3-side vertices) + `K_{3,3}^+ = 20` (4-side vertices)!
-/

def graph_Octahedron : FinGraph := mkFinGraph 6 [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] rfl

def graph_Oct_minus_e : FinGraph := mkFinGraph 6 [(0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] rfl

def graph_K34 : FinGraph := mkFinGraph 7 [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)] rfl

def graph_K34_minus_e : FinGraph := mkFinGraph 7 [(0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)] rfl

def graph_K24 : FinGraph := mkFinGraph 6 [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)] rfl

theorem lb_COVER_Oct_5B : FcLB (coverFn graph_Octahedron) 18 := fcLB_cover_of_cnf rfl cert_P4_COVER_Oct_5B

theorem lb_Oct_minus_e_p : FcLB (protectedFn graph_Oct_minus_e) 24 := fcLB_protected_of_cnf rfl rfl cert_P4_Oct_minus_e_p

theorem lb_COVER_K34_5B : FcLB (coverFn graph_K34) 18 := fcLB_cover_of_cnf rfl cert_P4_COVER_K34_5B

theorem lb_K34_minus_e_p : FcLB (protectedFn graph_K34_minus_e) 25 := fcLB_protected_of_cnf rfl rfl cert_P4_K34_minus_e_p

theorem lb_K24_p : FcLB (protectedFn graph_K24) 19 := fcLB_protected_of_cnf rfl rfl cert_P4_K24_p

theorem B_K24_plus_eq_19 : ExactComplexity (protectedFn graph_K24) 19 :=
  exactComplexity_of_bounds lb_K24_p
    (protectedFn_monUB_of_matching (G := graph_K24) (M := [0, 5]) (by decide) (isMatching_of_check rfl))

theorem lb_Octahedron_plus_26 : FcLB (protectedFn graph_Octahedron) 26 := by
  apply theorem_5B_amplification (G := graph_Octahedron) (N := 26) (by decide) ?_ ?_ lb_COVER_Oct_5B (by decide) ?_
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Octahedron.deg 5) = true)
  | _ + 6 => exact absurd hv (by simp [graph_Octahedron, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_Oct_minus_e_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 1) (vfwd := [0, 1, 3, 2, 4, 5]) (vbwd := [0, 1, 3, 2, 4, 5]) (efwd := [0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8]) (ebwd := [0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8]) rfl) lb_Oct_minus_e_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 2) (vfwd := [0, 1, 4, 5, 2, 3]) (vbwd := [0, 1, 4, 5, 2, 3]) (efwd := [2, 0, 1, 5, 6, 3, 4, 7, 9, 8, 10]) (ebwd := [1, 2, 0, 5, 6, 3, 4, 7, 9, 8, 10]) rfl) lb_Oct_minus_e_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 3) (vfwd := [0, 1, 5, 4, 2, 3]) (vbwd := [0, 1, 4, 5, 3, 2]) (efwd := [2, 0, 1, 6, 5, 3, 4, 8, 10, 7, 9]) (ebwd := [1, 2, 0, 5, 6, 4, 3, 9, 7, 10, 8]) rfl) lb_Oct_minus_e_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 4) (vfwd := [1, 0, 2, 3, 4, 5]) (vbwd := [1, 0, 2, 3, 4, 5]) (efwd := [4, 5, 6, 0, 1, 2, 3, 7, 8, 9, 10]) (ebwd := [3, 4, 5, 6, 0, 1, 2, 7, 8, 9, 10]) rfl) lb_Oct_minus_e_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 5) (vfwd := [1, 0, 3, 2, 4, 5]) (vbwd := [1, 0, 3, 2, 4, 5]) (efwd := [4, 5, 6, 1, 0, 2, 3, 9, 10, 7, 8]) (ebwd := [4, 3, 5, 6, 0, 1, 2, 9, 10, 7, 8]) rfl) lb_Oct_minus_e_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 6) (vfwd := [1, 0, 4, 5, 2, 3]) (vbwd := [1, 0, 4, 5, 2, 3]) (efwd := [6, 4, 5, 2, 3, 0, 1, 7, 9, 8, 10]) (ebwd := [5, 6, 3, 4, 1, 2, 0, 7, 9, 8, 10]) rfl) lb_Oct_minus_e_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 7) (vfwd := [1, 0, 5, 4, 2, 3]) (vbwd := [1, 0, 4, 5, 3, 2]) (efwd := [6, 4, 5, 3, 2, 0, 1, 8, 10, 7, 9]) (ebwd := [5, 6, 4, 3, 1, 2, 0, 9, 7, 10, 8]) rfl) lb_Oct_minus_e_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 8) (vfwd := [2, 3, 4, 5, 0, 1]) (vbwd := [4, 5, 0, 1, 2, 3]) (efwd := [8, 0, 4, 9, 10, 1, 5, 2, 6, 3, 7]) (ebwd := [1, 5, 7, 9, 2, 6, 8, 10, 0, 3, 4]) rfl) lb_Oct_minus_e_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 9) (vfwd := [2, 3, 5, 4, 0, 1]) (vbwd := [4, 5, 0, 1, 3, 2]) (efwd := [8, 0, 4, 10, 9, 1, 5, 3, 7, 2, 6]) (ebwd := [1, 5, 9, 7, 2, 6, 10, 8, 0, 4, 3]) rfl) lb_Oct_minus_e_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 10) (vfwd := [3, 2, 4, 5, 0, 1]) (vbwd := [4, 5, 1, 0, 2, 3]) (efwd := [10, 1, 5, 8, 9, 0, 4, 2, 6, 3, 7]) (ebwd := [5, 1, 7, 9, 6, 2, 8, 10, 3, 4, 0]) rfl) lb_Oct_minus_e_p
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Oct_minus_e) (G2 := graph_Octahedron.deleteEdge 11) (vfwd := [3, 2, 5, 4, 0, 1]) (vbwd := [4, 5, 1, 0, 3, 2]) (efwd := [10, 1, 5, 9, 8, 0, 4, 3, 7, 2, 6]) (ebwd := [5, 1, 9, 7, 6, 2, 10, 8, 4, 3, 0]) rfl) lb_Oct_minus_e_p
  | _ + 12 => exact absurd hj (by simp [graph_Octahedron, mkFinGraph])
  intro u hu
  match u with
  | 0 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 0 hu) (vfwd := [0, 1, 3, 2, 4]) (vbwd := [0, 1, 3, 2, 4]) (efwd := [0, 2, 1, 3, 4, 6, 7, 5]) (ebwd := [0, 2, 1, 3, 4, 7, 5, 6]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | 1 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 1 hu) (vfwd := [0, 1, 3, 2, 4]) (vbwd := [0, 1, 3, 2, 4]) (efwd := [0, 2, 1, 3, 4, 6, 7, 5]) (ebwd := [0, 2, 1, 3, 4, 7, 5, 6]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | 2 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 2 hu) (vfwd := [2, 0, 3, 1, 4]) (vbwd := [1, 3, 0, 2, 4]) (efwd := [0, 6, 3, 7, 1, 4, 5, 2]) (ebwd := [0, 4, 7, 2, 5, 6, 1, 3]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | 3 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 3 hu) (vfwd := [2, 0, 3, 1, 4]) (vbwd := [1, 3, 0, 2, 4]) (efwd := [0, 6, 3, 7, 1, 4, 5, 2]) (ebwd := [0, 4, 7, 2, 5, 6, 1, 3]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | 4 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 4 hu) (vfwd := [4, 0, 2, 1, 3]) (vbwd := [1, 3, 2, 4, 0]) (efwd := [2, 6, 5, 7, 0, 3, 4, 1]) (ebwd := [4, 7, 0, 5, 6, 2, 1, 3]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | 5 =>
    refine ⟨18, fcLB_of_graphIso (graphIso_of_check (G1 := graph_W4) (G2 := graph_Octahedron.deleteVertex 5 hu) (vfwd := [4, 0, 2, 1, 3]) (vbwd := [1, 3, 2, 4, 0]) (efwd := [2, 6, 5, 7, 0, 3, 4, 1]) (ebwd := [4, 7, 0, 5, 6, 2, 1, 3]) rfl) lb_B_W4_plus_eq_18, by decide⟩
  | _ + 6 => exact absurd hu (by simp [graph_Octahedron, mkFinGraph])

theorem B_Octahedron_plus_eq_26 : ExactComplexity (protectedFn graph_Octahedron) 26 :=
  exactComplexity_of_bounds lb_Octahedron_plus_26
    (protectedFn_monUB_of_matching (G := graph_Octahedron) (M := [0, 6, 11]) (by decide) (isMatching_of_check rfl))

theorem lb_K34_plus_27 : FcLB (protectedFn graph_K34) 27 := by
  apply theorem_5B_amplification (G := graph_K34) (N := 27) (by decide) ?_ ?_ lb_COVER_K34_5B (by decide) ?_
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_K34.deg 6) = true)
  | _ + 7 => exact absurd hv (by simp [graph_K34, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6]) (vbwd := [0, 1, 2, 3, 4, 5, 6]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_K34_minus_e_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 1) (vfwd := [0, 1, 2, 4, 3, 5, 6]) (vbwd := [0, 1, 2, 4, 3, 5, 6]) (efwd := [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]) (ebwd := [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]) rfl) lb_K34_minus_e_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 2) (vfwd := [0, 1, 2, 5, 3, 4, 6]) (vbwd := [0, 1, 2, 4, 5, 3, 6]) (efwd := [0, 1, 2, 5, 3, 4, 6, 9, 7, 8, 10]) (ebwd := [0, 1, 2, 4, 5, 3, 6, 8, 9, 7, 10]) rfl) lb_K34_minus_e_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 3) (vfwd := [0, 1, 2, 6, 3, 4, 5]) (vbwd := [0, 1, 2, 4, 5, 6, 3]) (efwd := [0, 1, 2, 6, 3, 4, 5, 10, 7, 8, 9]) (ebwd := [0, 1, 2, 4, 5, 6, 3, 8, 9, 10, 7]) rfl) lb_K34_minus_e_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 4) (vfwd := [1, 0, 2, 3, 4, 5, 6]) (vbwd := [1, 0, 2, 3, 4, 5, 6]) (efwd := [4, 5, 6, 0, 1, 2, 3, 7, 8, 9, 10]) (ebwd := [3, 4, 5, 6, 0, 1, 2, 7, 8, 9, 10]) rfl) lb_K34_minus_e_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 5) (vfwd := [1, 0, 2, 4, 3, 5, 6]) (vbwd := [1, 0, 2, 4, 3, 5, 6]) (efwd := [4, 5, 6, 1, 0, 2, 3, 8, 7, 9, 10]) (ebwd := [4, 3, 5, 6, 0, 1, 2, 8, 7, 9, 10]) rfl) lb_K34_minus_e_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 6) (vfwd := [1, 0, 2, 5, 3, 4, 6]) (vbwd := [1, 0, 2, 4, 5, 3, 6]) (efwd := [4, 5, 6, 2, 0, 1, 3, 9, 7, 8, 10]) (ebwd := [4, 5, 3, 6, 0, 1, 2, 8, 9, 7, 10]) rfl) lb_K34_minus_e_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 7) (vfwd := [1, 0, 2, 6, 3, 4, 5]) (vbwd := [1, 0, 2, 4, 5, 6, 3]) (efwd := [4, 5, 6, 3, 0, 1, 2, 10, 7, 8, 9]) (ebwd := [4, 5, 6, 3, 0, 1, 2, 8, 9, 10, 7]) rfl) lb_K34_minus_e_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 8) (vfwd := [2, 0, 1, 3, 4, 5, 6]) (vbwd := [1, 2, 0, 3, 4, 5, 6]) (efwd := [8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2]) rfl) lb_K34_minus_e_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 9) (vfwd := [2, 0, 1, 4, 3, 5, 6]) (vbwd := [1, 2, 0, 4, 3, 5, 6]) (efwd := [8, 9, 10, 1, 0, 2, 3, 5, 4, 6, 7]) (ebwd := [4, 3, 5, 6, 8, 7, 9, 10, 0, 1, 2]) rfl) lb_K34_minus_e_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 10) (vfwd := [2, 0, 1, 5, 3, 4, 6]) (vbwd := [1, 2, 0, 4, 5, 3, 6]) (efwd := [8, 9, 10, 2, 0, 1, 3, 6, 4, 5, 7]) (ebwd := [4, 5, 3, 6, 8, 9, 7, 10, 0, 1, 2]) rfl) lb_K34_minus_e_p
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_K34_minus_e) (G2 := graph_K34.deleteEdge 11) (vfwd := [2, 0, 1, 6, 3, 4, 5]) (vbwd := [1, 2, 0, 4, 5, 6, 3]) (efwd := [8, 9, 10, 3, 0, 1, 2, 7, 4, 5, 6]) (ebwd := [4, 5, 6, 3, 8, 9, 10, 7, 0, 1, 2]) rfl) lb_K34_minus_e_p
  | _ + 12 => exact absurd hj (by simp [graph_K34, mkFinGraph])
  intro u hu
  match u with
  | 0 =>
    refine ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K24) (G2 := graph_K34.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_K24_p, by decide⟩
  | 1 =>
    refine ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K24) (G2 := graph_K34.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_K24_p, by decide⟩
  | 2 =>
    refine ⟨19, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K24) (G2 := graph_K34.deleteVertex 2 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7]) rfl) lb_K24_p, by decide⟩
  | 3 =>
    refine ⟨20, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33) (G2 := graph_K34.deleteVertex 3 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_B_K33_plus_eq_20, by decide⟩
  | 4 =>
    refine ⟨20, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33) (G2 := graph_K34.deleteVertex 4 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_B_K33_plus_eq_20, by decide⟩
  | 5 =>
    refine ⟨20, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33) (G2 := graph_K34.deleteVertex 5 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_B_K33_plus_eq_20, by decide⟩
  | 6 =>
    refine ⟨20, fcLB_of_graphIso (graphIso_of_check (G1 := graph_K33) (G2 := graph_K34.deleteVertex 6 hu) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_B_K33_plus_eq_20, by decide⟩
  | _ + 7 => exact absurd hu (by simp [graph_K34, mkFinGraph])

theorem B_K34_plus_eq_27 : ExactComplexity (protectedFn graph_K34) 27 :=
  exactComplexity_of_bounds lb_K34_plus_27
    (protectedFn_monUB_of_matching (G := graph_K34) (M := [0, 5, 10]) (by decide) (isMatching_of_check rfl))

end FcKernel.LandmarksBatch3
