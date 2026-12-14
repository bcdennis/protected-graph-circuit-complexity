import FcKernel.CertHelpers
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

def graph_W5 : FinGraph := mkFinGraph 6 [(0, 1), (1, 2), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 1)] rfl

def graph_W5_rim : FinGraph := mkFinGraph 6 [(0, 1), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 1)] rfl

def graph_W5_spk : FinGraph := mkFinGraph 6 [(1, 2), (0, 2), (2, 3), (0, 3), (3, 4), (0, 4), (4, 5), (0, 5), (5, 1)] rfl

def graph_M8 : FinGraph := mkFinGraph 8 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 4), (1, 5), (2, 6), (3, 7)] rfl

def graph_M8_rim : FinGraph := mkFinGraph 8 [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 4), (1, 5), (2, 6), (3, 7)] rfl

def graph_M8_rng : FinGraph := mkFinGraph 8 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (1, 5), (2, 6), (3, 7)] rfl

def graph_Grid3x3 : FinGraph := mkFinGraph 9 [(0, 1), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)] rfl

def graph_Grid3x3_rim : FinGraph := mkFinGraph 9 [(0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)] rfl

def graph_Grid3x3_spk : FinGraph := mkFinGraph 9 [(0, 1), (0, 3), (1, 2), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)] rfl

def graph_Grid3x3_v0 : FinGraph := mkFinGraph 8 [(0, 1), (0, 3), (1, 4), (2, 3), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (6, 7)] rfl

def graph_Grid3x3_v1 : FinGraph := mkFinGraph 8 [(0, 2), (1, 4), (2, 3), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (6, 7)] rfl

theorem lb_W5_rim_p : FcLB (protectedFn graph_W5_rim) 20 := fcLB_protected_of_cnf rfl rfl cert_W5_rim_p

theorem lb_W5_spk_p : FcLB (protectedFn graph_W5_spk) 20 := fcLB_protected_of_cnf rfl rfl cert_W5_spk_p

theorem lb_M8_rim_p : FcLB (protectedFn graph_M8_rim) 25 := fcLB_protected_of_cnf rfl rfl cert_M8_rim_p

theorem lb_M8_rng_p : FcLB (protectedFn graph_M8_rng) 25 := fcLB_protected_of_cnf rfl rfl cert_M8_rng_p

theorem lb_Grid3x3_rim_p : FcLB (protectedFn graph_Grid3x3_rim) 26 := fcLB_protected_of_cnf rfl rfl cert_Grid3x3_rim_p

theorem lb_Grid3x3_spk_p : FcLB (protectedFn graph_Grid3x3_spk) 26 := fcLB_protected_of_cnf rfl rfl cert_Grid3x3_spk_p

theorem lb_Grid3x3_v0_p : FcLB (protectedFn graph_Grid3x3_v0) 23 := fcLB_protected_of_cnf rfl rfl cert_Grid3x3_v0_p

theorem lb_Grid3x3_v1_p : FcLB (protectedFn graph_Grid3x3_v1) 21 := fcLB_protected_of_cnf rfl rfl cert_Grid3x3_v1_p

theorem lb_COVER_W5 : FcLB (coverFn graph_W5) 15 := fcLB_cover_of_cnf rfl cert_COVER_W5

theorem lb_COVER_M8 : FcLB (coverFn graph_M8) 18 := fcLB_cover_of_cnf rfl cert_COVER_M8

theorem lb_COVER_Grid3x3 : FcLB (coverFn graph_Grid3x3) 17 := fcLB_cover_of_cnf rfl cert_COVER_Grid3x3

theorem lb_W5_plus_22 : FcLB (protectedFn graph_W5) 22 := by
  apply theorem_5_amplification (G := graph_W5) (N := 22) (by decide) ?_ ?_ lb_COVER_W5 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_W5.deg 5) = true)
  | _ + 6 => exact absurd hv (by simp [graph_W5, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_spk) (G2 := graph_W5.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_W5_spk_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_rim) (G2 := graph_W5.deleteEdge 1) (vfwd := [0, 1, 2, 3, 4, 5]) (vbwd := [0, 1, 2, 3, 4, 5]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_W5_rim_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_spk) (G2 := graph_W5.deleteEdge 2) (vfwd := [0, 2, 1, 5, 4, 3]) (vbwd := [0, 2, 1, 5, 4, 3]) (efwd := [1, 0, 8, 7, 6, 5, 4, 3, 2]) (ebwd := [1, 0, 8, 7, 6, 5, 4, 3, 2]) rfl) lb_W5_spk_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_rim) (G2 := graph_W5.deleteEdge 3) (vfwd := [0, 3, 2, 1, 5, 4]) (vbwd := [0, 3, 2, 1, 5, 4]) (efwd := [3, 2, 1, 0, 8, 7, 6, 5, 4]) (ebwd := [3, 2, 1, 0, 8, 7, 6, 5, 4]) rfl) lb_W5_rim_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_spk) (G2 := graph_W5.deleteEdge 4) (vfwd := [0, 3, 2, 1, 5, 4]) (vbwd := [0, 3, 2, 1, 5, 4]) (efwd := [3, 2, 1, 0, 8, 7, 6, 5, 4]) (ebwd := [3, 2, 1, 0, 8, 7, 6, 5, 4]) rfl) lb_W5_spk_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_rim) (G2 := graph_W5.deleteEdge 5) (vfwd := [0, 4, 3, 2, 1, 5]) (vbwd := [0, 4, 3, 2, 1, 5]) (efwd := [5, 4, 3, 2, 1, 0, 8, 7, 6]) (ebwd := [5, 4, 3, 2, 1, 0, 8, 7, 6]) rfl) lb_W5_rim_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_spk) (G2 := graph_W5.deleteEdge 6) (vfwd := [0, 4, 3, 2, 1, 5]) (vbwd := [0, 4, 3, 2, 1, 5]) (efwd := [5, 4, 3, 2, 1, 0, 8, 7, 6]) (ebwd := [5, 4, 3, 2, 1, 0, 8, 7, 6]) rfl) lb_W5_spk_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_rim) (G2 := graph_W5.deleteEdge 7) (vfwd := [0, 4, 5, 1, 2, 3]) (vbwd := [0, 3, 4, 5, 1, 2]) (efwd := [6, 7, 8, 0, 1, 2, 3, 4, 5]) (ebwd := [3, 4, 5, 6, 7, 8, 0, 1, 2]) rfl) lb_W5_rim_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_spk) (G2 := graph_W5.deleteEdge 8) (vfwd := [0, 5, 1, 2, 3, 4]) (vbwd := [0, 2, 3, 4, 5, 1]) (efwd := [8, 0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [1, 2, 3, 4, 5, 6, 7, 8, 0]) rfl) lb_W5_spk_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_W5_rim) (G2 := graph_W5.deleteEdge 9) (vfwd := [0, 5, 1, 2, 3, 4]) (vbwd := [0, 2, 3, 4, 5, 1]) (efwd := [8, 0, 1, 2, 3, 4, 5, 6, 7]) (ebwd := [1, 2, 3, 4, 5, 6, 7, 8, 0]) rfl) lb_W5_rim_p
  | _ + 10 => exact absurd hj (by simp [graph_W5, mkFinGraph])

theorem B_W5_plus_eq_22 : ExactComplexity (protectedFn graph_W5) 22 :=
  exactComplexity_of_bounds lb_W5_plus_22
    (protectedFn_monUB_of_matching (G := graph_W5) (M := [0, 3, 7]) (by decide) (isMatching_of_check rfl))

theorem lb_M8_plus_27 : FcLB (protectedFn graph_M8) 27 := by
  apply theorem_5_amplification (G := graph_M8) (N := 27) (by decide) ?_ ?_ lb_COVER_M8 (by decide)
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_M8.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_M8, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_M8_rim_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 1) (vfwd := [2, 1, 0, 7, 6, 5, 4, 3]) (vbwd := [2, 1, 0, 7, 6, 5, 4, 3]) (efwd := [0, 6, 5, 4, 3, 2, 1, 9, 8, 7, 10]) (ebwd := [0, 6, 5, 4, 3, 2, 1, 9, 8, 7, 10]) rfl) lb_M8_rim_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 2) (vfwd := [3, 2, 1, 0, 7, 6, 5, 4]) (vbwd := [3, 2, 1, 0, 7, 6, 5, 4]) (efwd := [1, 0, 6, 5, 4, 3, 2, 10, 9, 8, 7]) (ebwd := [1, 0, 6, 5, 4, 3, 2, 10, 9, 8, 7]) rfl) lb_M8_rim_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 3) (vfwd := [4, 3, 2, 1, 0, 7, 6, 5]) (vbwd := [4, 3, 2, 1, 0, 7, 6, 5]) (efwd := [2, 1, 0, 6, 5, 4, 3, 7, 10, 9, 8]) (ebwd := [2, 1, 0, 6, 5, 4, 3, 7, 10, 9, 8]) rfl) lb_M8_rim_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 4) (vfwd := [5, 4, 3, 2, 1, 0, 7, 6]) (vbwd := [5, 4, 3, 2, 1, 0, 7, 6]) (efwd := [3, 2, 1, 0, 6, 5, 4, 8, 7, 10, 9]) (ebwd := [3, 2, 1, 0, 6, 5, 4, 8, 7, 10, 9]) rfl) lb_M8_rim_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 5) (vfwd := [6, 5, 4, 3, 2, 1, 0, 7]) (vbwd := [6, 5, 4, 3, 2, 1, 0, 7]) (efwd := [4, 3, 2, 1, 0, 6, 5, 9, 8, 7, 10]) (ebwd := [4, 3, 2, 1, 0, 6, 5, 9, 8, 7, 10]) rfl) lb_M8_rim_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 6) (vfwd := [6, 7, 0, 1, 2, 3, 4, 5]) (vbwd := [2, 3, 4, 5, 6, 7, 0, 1]) (efwd := [6, 0, 1, 2, 3, 4, 5, 9, 10, 7, 8]) (ebwd := [1, 2, 3, 4, 5, 6, 0, 9, 10, 7, 8]) rfl) lb_M8_rim_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rim) (G2 := graph_M8.deleteEdge 7) (vfwd := [7, 0, 1, 2, 3, 4, 5, 6]) (vbwd := [1, 2, 3, 4, 5, 6, 7, 0]) (efwd := [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]) rfl) lb_M8_rim_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rng) (G2 := graph_M8.deleteEdge 8) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_M8_rng_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rng) (G2 := graph_M8.deleteEdge 9) (vfwd := [1, 0, 7, 6, 5, 4, 3, 2]) (vbwd := [1, 0, 7, 6, 5, 4, 3, 2]) (efwd := [0, 7, 6, 5, 4, 3, 2, 1, 8, 10, 9]) (ebwd := [0, 7, 6, 5, 4, 3, 2, 1, 8, 10, 9]) rfl) lb_M8_rng_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rng) (G2 := graph_M8.deleteEdge 10) (vfwd := [2, 1, 0, 7, 6, 5, 4, 3]) (vbwd := [2, 1, 0, 7, 6, 5, 4, 3]) (efwd := [1, 0, 7, 6, 5, 4, 3, 2, 9, 8, 10]) (ebwd := [1, 0, 7, 6, 5, 4, 3, 2, 9, 8, 10]) rfl) lb_M8_rng_p
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_M8_rng) (G2 := graph_M8.deleteEdge 11) (vfwd := [7, 0, 1, 2, 3, 4, 5, 6]) (vbwd := [1, 2, 3, 4, 5, 6, 7, 0]) (efwd := [7, 0, 1, 2, 3, 4, 5, 6, 8, 9, 10]) (ebwd := [1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10]) rfl) lb_M8_rng_p
  | _ + 12 => exact absurd hj (by simp [graph_M8, mkFinGraph])

theorem B_M8_plus_eq_27 : ExactComplexity (protectedFn graph_M8) 27 :=
  exactComplexity_of_bounds lb_M8_plus_27
    (protectedFn_monUB_of_matching (G := graph_M8) (M := [0, 2, 4, 6]) (by decide) (isMatching_of_check rfl))

theorem lb_Grid3x3_x4_0 : FcLB (restrictFn (protectedFn graph_Grid3x3) 4 false) 26 := by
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
      simp only [evalCNF, List.map_cons, List.all_cons]
      rw [← evalCNF, ← evalCNF, ih]
      congr 1
      induction c with
      | nil => rfl
      | cons x xs ihx =>
        simp only [evalClause, List.map_cons, List.any_cons]
        rw [← evalClause, ← evalClause, ihx]
  rw [hmap]
  have hperm1 : ((restrictCNF (protectedCNF graph_Grid3x3) 4 false).map (fun c => c.map φ)).all
      (fun c => ([[0, 8, 9], [2, 10, 12], [5, 14, 18], [7, 17, 19], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [6, 16, 18, 19], [11, 13, 15, 16]] : CNF).contains c) = true := rfl
  have hperm2 : ([[0, 8, 9], [2, 10, 12], [5, 14, 18], [7, 17, 19], [1, 8, 10, 11], [3, 9, 13, 14], [4, 12, 15, 17], [6, 16, 18, 19], [11, 13, 15, 16]] : CNF).all
      (fun c => ((restrictCNF (protectedCNF graph_Grid3x3) 4 false).map (fun c => c.map φ)).contains c) = true := rfl
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  rw [List.all_eq_true] at hperm1 hperm2
  constructor
  · intro h c hc; exact h c (List.contains_iff_mem.mp (hperm2 c hc))
  · intro h c hc; exact h c (List.contains_iff_mem.mp (hperm1 c hc))

theorem lb_Grid3x3_plus_28 : FcLB (protectedFn graph_Grid3x3) 28 := by
  apply theorem_5_hybrid (G := graph_Grid3x3) (N := 28) (by decide) ?_ ?_ ?_
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 7) = true)
  | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 8) = true)
  | _ + 9 => exact absurd hv (by simp [graph_Grid3x3, mkFinGraph])
  intro j hj
  match j with
  | 0 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 0) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_Grid3x3_rim_p
  | 1 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 1) (vfwd := [0, 3, 6, 1, 4, 7, 2, 5, 8]) (vbwd := [0, 3, 6, 1, 4, 7, 2, 5, 8]) (efwd := [0, 5, 4, 9, 2, 1, 7, 6, 10, 3, 8]) (ebwd := [0, 5, 4, 9, 2, 1, 7, 6, 10, 3, 8]) rfl) lb_Grid3x3_rim_p
  | 2 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 2) (vfwd := [2, 1, 0, 5, 4, 3, 8, 7, 6]) (vbwd := [2, 1, 0, 5, 4, 3, 8, 7, 6]) (efwd := [3, 0, 2, 1, 6, 8, 4, 7, 5, 10, 9]) (ebwd := [1, 3, 2, 0, 6, 8, 4, 7, 5, 10, 9]) rfl) lb_Grid3x3_rim_p
  | 3 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_spk) (G2 := graph_Grid3x3.deleteEdge 3) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) rfl) lb_Grid3x3_spk_p
  | 4 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 4) (vfwd := [2, 5, 8, 1, 4, 7, 0, 3, 6]) (vbwd := [6, 3, 0, 7, 4, 1, 8, 5, 2]) (efwd := [2, 8, 6, 10, 3, 0, 7, 4, 9, 1, 5]) (ebwd := [5, 9, 0, 4, 7, 10, 2, 6, 1, 8, 3]) rfl) lb_Grid3x3_rim_p
  | 5 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_spk) (G2 := graph_Grid3x3.deleteEdge 5) (vfwd := [0, 3, 6, 1, 4, 7, 2, 5, 8]) (vbwd := [0, 3, 6, 1, 4, 7, 2, 5, 8]) (efwd := [1, 0, 5, 9, 3, 2, 7, 6, 10, 4, 8]) (ebwd := [1, 0, 5, 4, 9, 2, 7, 6, 10, 3, 8]) rfl) lb_Grid3x3_spk_p
  | 6 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 6) (vfwd := [6, 3, 0, 7, 4, 1, 8, 5, 2]) (vbwd := [2, 5, 8, 1, 4, 7, 0, 3, 6]) (efwd := [9, 1, 5, 0, 7, 10, 3, 6, 2, 8, 4]) (ebwd := [3, 1, 8, 6, 10, 2, 7, 4, 9, 0, 5]) rfl) lb_Grid3x3_rim_p
  | 7 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_spk) (G2 := graph_Grid3x3.deleteEdge 7) (vfwd := [2, 5, 8, 1, 4, 7, 0, 3, 6]) (vbwd := [6, 3, 0, 7, 4, 1, 8, 5, 2]) (efwd := [4, 2, 8, 10, 3, 0, 7, 5, 9, 1, 6]) (ebwd := [5, 9, 1, 4, 0, 7, 10, 6, 2, 8, 3]) rfl) lb_Grid3x3_spk_p
  | 8 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_spk) (G2 := graph_Grid3x3.deleteEdge 8) (vfwd := [6, 7, 8, 3, 4, 5, 0, 1, 2]) (vbwd := [6, 7, 8, 3, 4, 5, 0, 1, 2]) (efwd := [9, 6, 10, 8, 5, 1, 7, 3, 4, 0, 2]) (ebwd := [9, 5, 10, 7, 8, 4, 1, 6, 3, 0, 2]) rfl) lb_Grid3x3_spk_p
  | 9 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 9) (vfwd := [8, 5, 2, 7, 4, 1, 6, 3, 0]) (vbwd := [8, 5, 2, 7, 4, 1, 6, 3, 0]) (efwd := [10, 4, 7, 2, 8, 9, 3, 5, 0, 6, 1]) (ebwd := [8, 10, 3, 6, 1, 7, 9, 2, 4, 5, 0]) rfl) lb_Grid3x3_rim_p
  | 10 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 10) (vfwd := [6, 7, 8, 3, 4, 5, 0, 1, 2]) (vbwd := [6, 7, 8, 3, 4, 5, 0, 1, 2]) (efwd := [6, 10, 8, 9, 5, 1, 7, 3, 4, 0, 2]) (ebwd := [9, 5, 10, 7, 8, 4, 0, 6, 2, 3, 1]) rfl) lb_Grid3x3_rim_p
  | 11 => exact fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_rim) (G2 := graph_Grid3x3.deleteEdge 11) (vfwd := [8, 7, 6, 5, 4, 3, 2, 1, 0]) (vbwd := [8, 7, 6, 5, 4, 3, 2, 1, 0]) (efwd := [9, 10, 8, 6, 7, 4, 5, 3, 1, 2, 0]) (ebwd := [10, 8, 9, 7, 5, 6, 3, 4, 2, 0, 1]) rfl) lb_Grid3x3_rim_p
  | _ + 12 => exact absurd hj (by simp [graph_Grid3x3, mkFinGraph])
  intro u hu
  have hdeg33 : ∀ v < graph_Grid3x3.n, 2 ≤ graph_Grid3x3.deg v := by
    intro v hv; match v with
    | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 0) = true)
    | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 1) = true)
    | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 2) = true)
    | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 3) = true)
    | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 4) = true)
    | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 5) = true)
    | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 6) = true)
    | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 7) = true)
    | 8 => exact le_of_ble (rfl : Nat.ble 2 (graph_Grid3x3.deg 8) = true)
    | _ + 9 => exact absurd hv (by simp [graph_Grid3x3, mkFinGraph])
  match u with
  | 0 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 0 hu)) 23 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v0) (G2 := graph_Grid3x3.deleteVertex 0 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) rfl) lb_Grid3x3_v0_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 1 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 1 hu)) 21 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v1) (G2 := graph_Grid3x3.deleteVertex 1 hu) (vfwd := [0, 1, 2, 3, 4, 5, 6, 7]) (vbwd := [0, 1, 2, 3, 4, 5, 6, 7]) (efwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (ebwd := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl) lb_Grid3x3_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 2 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 2 hu)) 23 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v0) (G2 := graph_Grid3x3.deleteVertex 2 hu) (vfwd := [1, 0, 4, 3, 2, 7, 6, 5]) (vbwd := [1, 0, 4, 3, 2, 7, 6, 5]) (efwd := [0, 2, 1, 5, 7, 3, 6, 4, 9, 8]) (ebwd := [0, 2, 1, 5, 7, 3, 6, 4, 9, 8]) rfl) lb_Grid3x3_v0_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 3 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 3 hu)) 21 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v1) (G2 := graph_Grid3x3.deleteVertex 3 hu) (vfwd := [0, 5, 1, 3, 6, 2, 4, 7]) (vbwd := [0, 2, 5, 3, 6, 1, 4, 7]) (efwd := [0, 7, 2, 1, 5, 4, 8, 3, 6]) (ebwd := [0, 3, 2, 7, 5, 4, 8, 1, 6]) rfl) lb_Grid3x3_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 4 => exact Or.inl lb_Grid3x3_x4_0
  | 5 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 5 hu)) 21 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v1) (G2 := graph_Grid3x3.deleteVertex 5 hu) (vfwd := [2, 7, 1, 4, 6, 0, 3, 5]) (vbwd := [5, 2, 0, 6, 3, 7, 4, 1]) (efwd := [2, 8, 3, 0, 6, 4, 7, 1, 5]) (ebwd := [3, 7, 0, 2, 5, 8, 4, 6, 1]) rfl) lb_Grid3x3_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 6 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 6 hu)) 23 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v0) (G2 := graph_Grid3x3.deleteVertex 6 hu) (vfwd := [3, 0, 6, 4, 1, 7, 5, 2]) (vbwd := [1, 4, 7, 0, 3, 6, 2, 5]) (efwd := [1, 5, 0, 7, 9, 3, 6, 2, 8, 4]) (ebwd := [2, 0, 7, 5, 9, 1, 6, 3, 8, 4]) rfl) lb_Grid3x3_v0_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 7 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 7 hu)) 21 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v1) (G2 := graph_Grid3x3.deleteVertex 7 hu) (vfwd := [6, 7, 3, 4, 5, 0, 1, 2]) (vbwd := [5, 6, 7, 2, 3, 4, 0, 1]) (efwd := [6, 8, 5, 1, 7, 3, 4, 0, 2]) (ebwd := [7, 3, 8, 5, 6, 2, 0, 4, 1]) rfl) lb_Grid3x3_v1_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | 8 =>
    right; right
    refine ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg33 hu lb_COVER_Grid3x3) (by decide), ?_⟩
    have hvu : FcLB (protectedFn (graph_Grid3x3.deleteVertex 8 hu)) 23 :=
      fcLB_of_graphIso (graphIso_of_check (G1 := graph_Grid3x3_v0) (G2 := graph_Grid3x3.deleteVertex 8 hu) (vfwd := [5, 2, 7, 4, 1, 6, 3, 0]) (vbwd := [7, 4, 1, 6, 3, 0, 5, 2]) (efwd := [4, 7, 2, 8, 9, 3, 5, 0, 6, 1]) (ebwd := [7, 9, 2, 5, 0, 6, 8, 1, 3, 4]) rfl) lb_Grid3x3_v0_p
    exact fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hvu) (by decide)
  | _ + 9 => exact absurd hu (by simp [graph_Grid3x3, mkFinGraph])

theorem B_Grid3x3_plus_eq_28 : ExactComplexity (protectedFn graph_Grid3x3) 28 :=
  exactComplexity_of_bounds lb_Grid3x3_plus_28
    (protectedFn_monUB_of_matching (G := graph_Grid3x3) (M := [0, 5, 10, 4]) (by decide) (isMatching_of_check rfl))

end FcKernel.LandmarksPhase3
