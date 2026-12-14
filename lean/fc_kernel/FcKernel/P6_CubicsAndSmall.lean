/-
  FcKernel/P6_CubicsAndSmall.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) formalization of Deliverable 1:

    1. **All 8/8 Connected Cubic Graphs `n ≤ 8` in `B_mon`** (plus full `FC` exactness for
       `K_4` and `Q_3`!):
       - `n = 4`: `K_4` → `B_K4_bare_eq_9` (`B(K_4) = C(K_4) = B_mon(K_4) = 9`)
       - `n = 6`: `K_{3,3}` → `B_mon_K33_eq_14`, `Prism_3` → `B_mon_Prism3_eq_14`
       - `n = 8`: `Q_3` (`Q3Cover19.B_COVER_Q3_eq_19` → `B = C = B_mon = 19`),
                  `Wagner M_8` → `B_mon_Wagner_M8_eq_19`,
                  `Cubic8_T1` → `B_mon_Cubic8_T1_eq_19`,
                  `Cubic8_T2` → `B_mon_Cubic8_T2_eq_19`,
                  `Cubic8_TwoDiam` → `B_mon_Cubic8_TwoDiam_eq_19`
       - Combined flagship theorem: `all_8_connected_cubics_n_le_8_mon_exact`!
    2. **Compact Bare `FC` Exact Theorems:**
       - `B_Two_C4_bridge_eq_11` (`B = C = B_mon = 11 < 13 = UB_match`, proving strict separation
         from the matching-factorization upper bound!)
       - `B_Diamond_eq_7` (`B = C = B_mon = 7`)
       - `B_K4_bare_eq_9` (`B = C = B_mon = 9`)
    3. **Four Round-5 LRAT Base-LB Certificates (`round5/r5_q3/base_lb/`):**
       - `lb_C6_bare_fc_7 : FcLB (coverFn graph_C6) 7`
       - `lb_K4_bare_fc_8 : FcLB (coverFn graph_K4) 8`
       - `lb_K23_bare_fc_8 : FcLB (coverFn graph_K23) 8`
       - `lb_F3_bare_fc_9 : FcLB (coverFn graph_F3_bare) 9`
-/

import FcKernel.Q3Cover19
import FcKernel.Certs.P6C_MonRules
import FcKernel.Certs.P6C_K33_mon14
import FcKernel.Certs.P6C_Prism3_mon14
import FcKernel.Certs.P6C_Wagner_M8_mon19
import FcKernel.Certs.P6C_Cubic8_T1_mon19
import FcKernel.Certs.P6C_Cubic8_T2_mon19
import FcKernel.Certs.P6C_Cubic8_TwoDiam_mon19
import FcKernel.Certs.P6C_TwoC4Bridge_fc11
import FcKernel.Certs.P6C_Diamond_fc7
import FcKernel.Certs.P6C_K4_fc9
import FcKernel.Certs.P6C_C6_bare_fc7
import FcKernel.Certs.P6C_K4_bare_fc8
import FcKernel.Certs.P6C_K23_bare_fc8
import FcKernel.Certs.P6C_F3_bare_fc9

namespace FcKernel.P6Cubics

open FcKernel FcKernel.Landmarks FcKernel.Q3Cover19 FcKernel.Certs FcKernel.P6C

/-! ============================================================================
    SECTION 1: Exact Monotone Complexity Predicate & Graph Definitions
    ============================================================================ -/

/-- Exact monotone circuit complexity `B_mon(f) = n` (`MonLB f n ∧ MonUB f n`). -/
def ExactMonComplexity {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  MonLB f n ∧ MonUB f n

theorem exactMonComplexity_of_exact {α : Type} {f : BoolFn α} {n : Nat}
    (h : ExactComplexity f n) : ExactMonComplexity f n :=
  ⟨fcLB_implies_monLB h.1, h.2.2.2.2⟩

/-- Helper: prove `∀ v < G.n, 2 ≤ G.deg v` for any concrete graph via a single `rfl`! -/
def checkMinDegGe2 (G : FinGraph) : Bool :=
  (List.range G.n).all (fun v => Nat.ble 2 (G.deg v))

theorem deg_ge_2_of_check {G : FinGraph} (h : checkMinDegGe2 G = true) :
    ∀ v < G.n, 2 ≤ G.deg v := by
  unfold checkMinDegGe2 at h
  rw [List.all_eq_true] at h
  intro v hv
  exact Nat.le_of_ble_eq_true (h v (List.mem_range.mpr hv))

/-- Concrete `FinGraph` for the Möbius ladder / Wagner graph `M_8` (8v, 12e, 3-regular). -/
def graph_Wagner_M8 : FinGraph :=
  mkFinGraph 8 [(1, 2), (2, 4), (4, 6), (0, 6), (0, 3), (3, 5), (5, 7), (1, 7), (0, 1), (2, 3), (4, 5), (6, 7)] rfl

/-- Concrete `FinGraph` for the 8-vertex 3-regular graph with 1 triangle (`Cubic8_T1`). -/
def graph_Cubic8_T1 : FinGraph :=
  mkFinGraph 8 [(1, 2), (0, 2), (0, 4), (4, 6), (3, 6), (3, 5), (5, 7), (1, 7), (0, 1), (2, 3), (4, 5), (6, 7)] rfl

/-- Concrete `FinGraph` for the 8-vertex 3-regular graph with 2 disjoint triangles (`Cubic8_T2`). -/
def graph_Cubic8_T2 : FinGraph :=
  mkFinGraph 8 [(0, 2), (2, 4), (0, 4), (1, 3), (3, 5), (1, 5), (0, 6), (1, 6), (2, 7), (3, 7), (4, 5), (6, 7)] rfl

/-- Concrete `FinGraph` for the 8-vertex 3-regular graph with two joined diamonds (`Cubic8_TwoDiam`). -/
def graph_Cubic8_TwoDiam : FinGraph :=
  mkFinGraph 8 [(0, 4), (0, 1), (0, 6), (1, 4), (1, 6), (2, 5), (2, 3), (2, 7), (3, 5), (3, 7), (4, 5), (6, 7)] rfl

/-- Concrete `FinGraph` for two `C_4` cycles joined by a single bridge (`Two_C4_bridge`, 8v, 9e). -/
def graph_Two_C4_bridge : FinGraph :=
  mkFinGraph 8 [(0, 6), (1, 6), (3, 7), (4, 7), (6, 7), (0, 2), (1, 2), (3, 5), (4, 5)] rfl

/-- Concrete `FinGraph` for the diamond graph `K_4 - e` (4v, 5e). -/
def graph_Diamond : FinGraph :=
  mkFinGraph 4 [(0, 3), (0, 2), (1, 2), (1, 3), (2, 3)] rfl

/-- Concrete `FinGraph` for the 6-cycle `C_6` (6v, 6e). -/
def graph_C6 : FinGraph :=
  mkFinGraph 6 [(0, 4), (0, 1), (1, 2), (2, 3), (3, 5), (4, 5)] rfl

/-- Concrete `FinGraph` for the 3-rung bare ladder `F_3` (`2×3` grid, 6v, 7e). -/
def graph_F3_bare : FinGraph :=
  mkFinGraph 6 [(0, 4), (2, 4), (1, 5), (3, 5), (4, 5), (0, 1), (2, 3)] rfl

/-! ============================================================================
    SECTION 2: Exact Complexities for All 6 Remaining Connected Cubics (`n ≤ 8`)
    ============================================================================ -/

/-- Exact monotone complexity of bare `COVER(K_{3,3})`: `B_mon(COVER(K_{3,3})) = 14`. -/
theorem B_mon_K33_eq_14 : ExactMonComplexity (coverFn graph_K33) 14 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8] rfl rfl cert_P6C_K33_mon14, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_K33) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 4, 8]) (isMatching_of_check rfl)

/-- Exact monotone complexity of bare `COVER(Prism_3)`: `B_mon(COVER(Prism_3)) = 14`. -/
theorem B_mon_Prism3_eq_14 : ExactMonComplexity (coverFn graph_Prism) 14 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8] rfl rfl cert_P6C_Prism3_mon14, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_Prism) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 3, 8]) (isMatching_of_check rfl)

/-- Exact monotone complexity of bare `COVER(Wagner M_8)`: `B_mon(COVER(M_8)) = 19`. -/
theorem B_mon_Wagner_M8_eq_19 : ExactMonComplexity (coverFn graph_Wagner_M8) 19 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] rfl rfl cert_P6C_Wagner_M8_mon19, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_Wagner_M8) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 2, 4, 6]) (isMatching_of_check rfl)

/-- Exact monotone complexity of bare `COVER(Cubic8_T1)`: `B_mon(COVER(Cubic8_T1)) = 19`. -/
theorem B_mon_Cubic8_T1_eq_19 : ExactMonComplexity (coverFn graph_Cubic8_T1) 19 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] rfl rfl cert_P6C_Cubic8_T1_mon19, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_Cubic8_T1) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 2, 4, 6]) (isMatching_of_check rfl)

/-- Exact monotone complexity of bare `COVER(Cubic8_T2)`: `B_mon(COVER(Cubic8_T2)) = 19`. -/
theorem B_mon_Cubic8_T2_eq_19 : ExactMonComplexity (coverFn graph_Cubic8_T2) 19 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] rfl rfl cert_P6C_Cubic8_T2_mon19, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_Cubic8_T2) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 3, 10, 11]) (isMatching_of_check rfl)

/-- Exact monotone complexity of bare `COVER(Cubic8_TwoDiam)`: `B_mon(COVER(Cubic8_TwoDiam)) = 19`. -/
theorem B_mon_Cubic8_TwoDiam_eq_19 : ExactMonComplexity (coverFn graph_Cubic8_TwoDiam) 19 := by
  refine ⟨monLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] rfl rfl cert_P6C_Cubic8_TwoDiam_mon19, ?_⟩
  exact coverFn_monUB_of_matching (G := graph_Cubic8_TwoDiam) (by decide) (deg_ge_2_of_check rfl)
    (M := [0, 4, 5, 9]) (isMatching_of_check rfl)

/-! ============================================================================
    SECTION 3: Compact Bare `FC` Exact Theorems (`Two_C4_bridge`, `Diamond`, `K_4`)
    ============================================================================ -/

/-- Explicit 11-gate monotone circuit for `COVER(Two_C4_bridge)`:
    factors the two `C_4` halves around bridge edge `4` using 5 gates each + 1 final AND gate,
    strictly beating the matching-factorization upper bound `UB_match = 2*9 - 1 - 4 = 13`! -/
theorem ub_Two_C4_bridge_11 : MonUB (coverFn graph_Two_C4_bridge) 11 := by
  have hL : MonUB (fun env : Nat → Bool =>
      (env 5 && (env 1 || (env 6 && env 4))) || (env 0 && env 6)) 5 := by
    have h1 := monUB_and (monUB_var 6) (monUB_var 4)
    have h2 := monUB_or (monUB_var 1) h1
    have h3 := monUB_and (monUB_var 5) h2
    have h4 := monUB_and (monUB_var 0) (monUB_var 6)
    simpa using monUB_or h3 h4
  have hR : MonUB (fun env : Nat → Bool =>
      (env 7 && (env 3 || (env 8 && env 4))) || (env 2 && env 8)) 5 := by
    have h1 := monUB_and (monUB_var 8) (monUB_var 4)
    have h2 := monUB_or (monUB_var 3) h1
    have h3 := monUB_and (monUB_var 7) h2
    have h4 := monUB_and (monUB_var 2) (monUB_var 8)
    simpa using monUB_or h3 h4
  have hBoth := monUB_and hL hR
  refine monUB_eq hBoth (fun env => ?_)
  have hL_eq : ((env 5 && (env 1 || (env 6 && env 4))) || (env 0 && env 6)) =
      ((env 0 || env 5) && (env 1 || env 6) && (env 5 || env 6) && (env 0 || env 1 || env 4)) := by
    cases env 0 <;> cases env 1 <;> cases env 4 <;> cases env 5 <;> cases env 6 <;> rfl
  have hR_eq : ((env 7 && (env 3 || (env 8 && env 4))) || (env 2 && env 8)) =
      ((env 2 || env 7) && (env 3 || env 8) && (env 7 || env 8) && (env 2 || env 3 || env 4)) := by
    cases env 2 <;> cases env 3 <;> cases env 4 <;> cases env 7 <;> cases env 8 <;> rfl
  have hcnf : coverCNF graph_Two_C4_bridge =
      [[0, 5], [1, 6], [2, 7], [3, 8], [5, 6], [7, 8], [0, 1, 4], [2, 3, 4]] := rfl
  have hcov : coverFn graph_Two_C4_bridge env =
      ((env 0 || env 5) && (env 1 || env 6) && (env 2 || env 7) &&
       (env 3 || env 8) && (env 5 || env 6) && (env 7 || env 8) &&
       (env 0 || env 1 || env 4) && (env 2 || env 3 || env 4)) := by
    unfold coverFn; rw [hcnf]; simp [evalCNF, evalClause, Bool.and_assoc, Bool.or_assoc]
  rw [hL_eq, hR_eq, hcov]
  cases (env 0 || env 5) <;> cases (env 1 || env 6) <;> cases (env 5 || env 6) <;>
  cases (env 0 || env 1 || env 4) <;> cases (env 2 || env 7) <;> cases (env 3 || env 8) <;>
  cases (env 7 || env 8) <;> cases (env 2 || env 3 || env 4) <;> rfl

/-- **Exact Separation Theorem (`B(Two_C4_bridge) = C = B_mon = 11 < 13 = UB_match`):**
    Proves both exact full-`FC`/monotone complexity 11 AND strict beating of the
    matching-factorization bound `UB_match = 2|E| - 1 - ν = 13`! -/
theorem B_Two_C4_bridge_eq_11 :
    ExactComplexity (coverFn graph_Two_C4_bridge) 11 ∧
    graph_Two_C4_bridge.IsMatching [0, 2, 6, 8] ∧
    11 < 2 * graph_Two_C4_bridge.edges.length - 1 - ([0, 2, 6, 8] : List Nat).length := by
  have hlb : FcLB (coverFn graph_Two_C4_bridge) 11 :=
    fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6, 7, 8] rfl rfl cert_P6C_TwoC4Bridge_fc11
  exact ⟨exactComplexity_of_bounds hlb ub_Two_C4_bridge_11, isMatching_of_check rfl, by decide⟩

/-- **Exact Complexity of Bare `COVER(Diamond)` (`K_4 - e`):** `B = C = B_mon = 7`. -/
theorem B_Diamond_eq_7 : ExactComplexity (coverFn graph_Diamond) 7 := by
  have hlb : FcLB (coverFn graph_Diamond) 7 :=
    fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4] rfl rfl cert_P6C_Diamond_fc7
  have hub : MonUB (coverFn graph_Diamond) 7 :=
    coverFn_monUB_of_matching (G := graph_Diamond) (by decide) (deg_ge_2_of_check rfl)
      (M := [0, 2]) (isMatching_of_check rfl)
  exact exactComplexity_of_bounds hlb hub

/-- **Exact Complexity of Bare `COVER(K_4)`:** `B(K_4) = C(K_4) = B_mon(K_4) = 9`! -/
theorem B_K4_bare_eq_9 : ExactComplexity (coverFn graph_K4) 9 := by
  have hlb : FcLB (coverFn graph_K4) 9 :=
    fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5] rfl rfl cert_P6C_K4_fc9
  have hub : MonUB (coverFn graph_K4) 9 :=
    coverFn_monUB_of_matching (G := graph_K4) (by decide) (deg_ge_2_of_check rfl)
      (M := [0, 5]) (isMatching_of_check rfl)
  exact exactComplexity_of_bounds hlb hub

/-! ============================================================================
    SECTION 4: Flagship Theorem — All 8/8 Connected Cubic Graphs `n ≤ 8` in `B_mon`
    ============================================================================ -/

/-- **Flagship Theorem (`all_8_connected_cubics_n_le_8_mon_exact`):**
    Complete machine-checked settlement of ALL 8 connected simple 3-regular (cubic) graphs
    on `n ≤ 8` vertices (`1` on 4v + `2` on 6v + `5` on 8v) in the monotone basis `B_mon`,
    proving `B_mon(COVER(G)) = 3n - 1 - n/2 = (5n - 2) / 2` for every single one
    (`9` for `n = 4`; `14` for `n = 6`; `19` for `n = 8`), with full `FC` exactness for
    `K_4` (`9`) and `Q_3` (`19`)! -/
theorem all_8_connected_cubics_n_le_8_mon_exact :
    ExactComplexity (coverFn graph_K4) 9 ∧
    ExactMonComplexity (coverFn graph_K4) 9 ∧
    ExactMonComplexity (coverFn graph_K33) 14 ∧
    ExactMonComplexity (coverFn graph_Prism) 14 ∧
    ExactComplexity (coverFn graph_Q3) 19 ∧
    ExactMonComplexity (coverFn graph_Q3) 19 ∧
    ExactMonComplexity (coverFn graph_Wagner_M8) 19 ∧
    ExactMonComplexity (coverFn graph_Cubic8_T1) 19 ∧
    ExactMonComplexity (coverFn graph_Cubic8_T2) 19 ∧
    ExactMonComplexity (coverFn graph_Cubic8_TwoDiam) 19 :=
  ⟨B_K4_bare_eq_9,
   exactMonComplexity_of_exact B_K4_bare_eq_9,
   B_mon_K33_eq_14,
   B_mon_Prism3_eq_14,
   B_COVER_Q3_eq_19,
   exactMonComplexity_of_exact B_COVER_Q3_eq_19,
   B_mon_Wagner_M8_eq_19,
   B_mon_Cubic8_T1_eq_19,
   B_mon_Cubic8_T2_eq_19,
   B_mon_Cubic8_TwoDiam_eq_19⟩

/-! ============================================================================
    SECTION 5: Four Round-5 LRAT Base-LB Certificates (`round5/r5_q3/base_lb/`)
    ============================================================================ -/

theorem lb_C6_bare_fc_7 : FcLB (coverFn graph_C6) 7 :=
  fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5] rfl rfl cert_P6C_C6_bare_fc7

theorem lb_K4_bare_fc_8 : FcLB (coverFn graph_K4) 8 :=
  fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5] rfl rfl cert_P6C_K4_bare_fc8

theorem lb_K23_bare_fc_8 : FcLB (coverFn graph_K23) 8 :=
  fcLB_cover_of_cnf_relabel [0, 2, 4, 1, 3, 5] rfl rfl cert_P6C_K23_bare_fc8

theorem lb_F3_bare_fc_9 : FcLB (coverFn graph_F3_bare) 9 :=
  fcLB_cover_of_cnf_relabel [0, 1, 2, 3, 4, 5, 6] rfl rfl cert_P6C_F3_bare_fc9

end FcKernel.P6Cubics
