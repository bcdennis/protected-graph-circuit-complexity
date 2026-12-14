import FcKernel.P4_Helpers
import FcKernel.Landmarks
import FcKernel.StarAttach
import FcKernel.Certs.P4_f3_fc_16
import FcKernel.Certs.P4_q3_fc_18
import FcKernel.Certs.P4_COVER_Grid3x4_25
import FcKernel.Certs.P4_COVER_Prism5
import FcKernel.Certs.P4_K4_1w0_x0
import FcKernel.Certs.P4_K4_2w0_x0
import FcKernel.Certs.P4_K4_3w0_x0

namespace FcKernel.PriorCerts

open FcKernel FcKernel.P4 FcKernel.Certs FcKernel.Landmarks

/-!
# Milestone 1: Pure-Kernel Lean 4 Replay of Compact Prior-Track & Batch 3 Bonus Certificates

100% pure Lean 4.36.0 kernel verification (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`,
ZERO `axiom`, ZERO `native_decide` / `Lean.ofReduceBool`):

## Part 1: `r34-circuit-bounds` Prior-Track Certificates
1. **`universal_theorem_u`** — Exact 10-node replay of `universal_theorem_u.jsonl`
   (Universal Rung-Extension Theorem: `B((r ∨ e0 ∨ t) ∧ (r ∨ e1 ∨ b) ∧ T(t, b)) ≥ B0 + 7`)
   using ONLY `pin1_add` and `split2_add` from `FcKernel.Rules`!
2. **`B_F3_eq_16`** — Pure-kernel replay of `f3_fc_16.jsonl` (211 decls; all 6 `F1_PAIR_CC`
   steps verified to satisfy the mandatory soundness guard!) + matching UB → exact
   `B(F_3) = C(F_3) = B_mon(F_3) = 16`.
3. **`B_COVER_Q3_ge_18_r34`** & **`B_mon_COVER_Q3_ge_18_r34`** — Pure-kernel replay of
   `q3_fc_18.jsonl` (286 decls; all 15 `F1_PAIR_CC` steps verified guarded!), strictly
   subsuming the monotone-only 277-decl `q3_mon_18.jsonl` via `fcLB_implies_monLB`.

## Part 2: Batch 3 Compact Bonus Certificates (`scratch/climber/certs_batch3/`)
4. **`B_COVER_Grid3x4_ge_25`** (`COVER_Grid3x4_25.cert`, 5,490 steps)
5. **`B_COVER_Prism5_ge_23`** (`COVER_Prism5.cert`, 21,890 steps)
6. **`B_K4_1w0_x0_ge_15`**, **`B_K4_2w0_x0_ge_18`**, **`B_K4_3w0_x0_ge_21`**
   (`K4_1w0_x0.cert`, `K4_2w0_x0.cert`, `K4_3w0_x0.cert`, 15,171 total steps) — stated
   directly on `restrictFn (protectedFn (attachLeaves graph_K4 0 _ r)) 0 false`!
-/

/-! ## Part 1A: Universal Theorem U (10-Node Replay of `universal_theorem_u.jsonl`) -/

/-- Exact 10-node machine-checked replay of `universal_theorem_u.jsonl`:
    for any monotone tail function `T` independent of rung variables `{0, 1, 2}` with
    distinguished boundary variables `t = 3`, `b = 4`, if
    - `(H1)` `B(T|_{t=0,b=0}) ≥ B0` (and `T|_{t=0,b=0}` is non-constant, `T|_{t=0}` depends on `b`),
    - `(H2)` `B((r ∨ t) ∧ T|_{b=0}) ≥ B0 + 3`,
    - `(H3)` `B((r ∨ b) ∧ T|_{t=0}) ≥ B0 + 2`,
    then attaching one full ladder rung yields `B((r ∨ e0 ∨ t) ∧ (r ∨ e1 ∨ b) ∧ T) ≥ B0 + 7`. -/
theorem universal_theorem_u (T : BoolFn Nat) (B0 : Nat)
    (hIndep : ∀ v ∈ ([0, 1, 2] : List Nat), ¬ DependsOn T v)
    (hMono : ∀ e1 e2 : Nat → Bool, (∀ v, e1 v = true → e2 v = true) → T e1 = true → T e2 = true)
    (hT00_nc : NonConst (restrictFn (restrictFn T 3 false) 4 false))
    (hDep_b : DependsOn (restrictFn T 3 false) 4)
    (hT00 : FcLB (restrictFn (restrictFn T 3 false) 4 false) B0)
    (hPendT : FcLB (fun env => (env 0 || env 3) && restrictFn T 4 false env) (B0 + 3))
    (hPendB : FcLB (fun env => (env 0 || env 4) && restrictFn T 3 false env) (B0 + 2)) :
    FcLB (fun env => (env 0 || env 1 || env 3) && (env 0 || env 2 || env 4) && T env) (B0 + 7) := by
  have hT0 : ∀ env a, T (update env 0 a) = T env :=
    fun env a => not_dependsOn_eq (hIndep 0 (by simp)) env a
  have hT1 : ∀ env a, T (update env 1 a) = T env :=
    fun env a => not_dependsOn_eq (hIndep 1 (by simp)) env a
  have hT2 : ∀ env a, T (update env 2 a) = T env :=
    fun env a => not_dependsOn_eq (hIndep 2 (by simp)) env a
  -- Extract a witness environment `eSat` with `T(3=false, 4=false) = true`
  have hSat : ∃ e : Nat → Bool, T (update (update e 4 false) 3 false) = true := by
    rcases hT00_nc with ⟨e1, e2, hne⟩
    cases h1 : restrictFn (restrictFn T 3 false) 4 false e1 with
    | true => exact ⟨e1, h1⟩
    | false =>
      cases h2 : restrictFn (restrictFn T 3 false) 4 false e2 with
      | true => exact ⟨e2, h2⟩
      | false => exact absurd (h1.trans h2.symm) hne
  rcases hSat with ⟨e0, he0⟩
  -- Canonical satisfying env `eBase` with `0,1,2,3,4` all false and `T eBase = true`
  let eBase : Nat → Bool :=
    update (update (update (update (update e0 4 false) 3 false) 0 false) 1 false) 2 false
  have hT_eBase : T eBase = true := by
    dsimp [eBase]
    rw [hT2, hT1, hT0]
    exact he0
  have hT_ge_eBase : ∀ env : Nat → Bool, (∀ v, eBase v = true → env v = true) → T env = true :=
    fun env hle => hMono eBase env hle hT_eBase
  have hle_upd : ∀ (env : Nat → Bool) (k : Nat) (b : Bool),
      eBase k = false → (∀ v, eBase v = true → env v = true) →
      ∀ v, eBase v = true → update env k b v = true := by
    intro env k b hk hle v hv
    by_cases hvk : v = k
    · subst hvk; rw [hk] at hv; cases hv
    · simp [update, hvk]; exact hle v hv
  have heB0 : eBase 0 = false := by simp [eBase, update]
  have heB1 : eBase 1 = false := by simp [eBase, update]
  have heB2 : eBase 2 = false := by simp [eBase, update]
  have heB3 : eBase 3 = false := by simp [eBase, update]
  have heB4 : eBase 4 = false := by simp [eBase, update]
  have hle_refl : ∀ v, eBase v = true → eBase v = true := fun _ h => h

  -- Node 0 (`BASE_TAIL`): T(0, 0) ≥ B0
  let f0 : BoolFn Nat := restrictFn (restrictFn T 3 false) 4 false
  have u_node_0 : FcLB f0 B0 := hT00

  -- Node 1 (`REDUCE_BND_DUP`, v=4 → Node 0): T(0, b) ≥ B0 + 1
  let f1 : BoolFn Nat := restrictFn T 3 false
  have u_node_1 : FcLB f1 (B0 + 1) :=
    pin1_add hDep_b hT00_nc u_node_0

  -- Node 2 (`REDUCE_UNIT`, v=0 → Node 1): r ∧ T(0, b) ≥ B0 + 2
  let f2 : BoolFn Nat := fun env => env 0 && f1 env
  have hf2_r1 : restrictFn f2 0 true = f1 := by
    funext env
    simp only [restrictFn, f2, f1, update_same, Bool.true_and]
    rw [update_comm env (by decide : (0 : Nat) ≠ 3) true false, hT0]
  have hDep_f2_0 : DependsOn f2 0 := by
    refine ⟨eBase, ?_⟩
    have hT_f : f1 (update eBase 0 false) = true := by
      simp only [f1, restrictFn]
      exact hT_ge_eBase _ (hle_upd _ 3 false heB3 (hle_upd _ 0 false heB0 hle_refl))
    have hT_t : f1 (update eBase 0 true) = true := by
      simp only [f1, restrictFn]
      exact hT_ge_eBase _ (hle_upd _ 3 false heB3 (hle_upd _ 0 true heB0 hle_refl))
    simp [f2, update_same, hT_f, hT_t]
  have u_node_2 : FcLB f2 (B0 + 2) :=
    pin1_add hDep_f2_0 (by rw [hf2_r1]; exact dependsOn_nonConst hDep_b) (by rw [hf2_r1]; exact u_node_1)

  -- Node 3 (`BASE_PEND_B`): (r ∨ b) ∧ T(0, b) ≥ B0 + 2
  let f3 : BoolFn Nat := fun env => (env 0 || env 4) && f1 env
  have u_node_3 : FcLB f3 (B0 + 2) := hPendB
  have hnc_f3 : NonConst f3 := by
    refine ⟨eBase, update eBase 0 true, ?_⟩
    have h0 : f3 eBase = false := by simp [f3, heB0, heB4]
    have h1 : f3 (update eBase 0 true) = true := by
      have hT_t : f1 (update eBase 0 true) = true := by
        simp only [f1, restrictFn]
        exact hT_ge_eBase _ (hle_upd _ 3 false heB3 (hle_upd _ 0 true heB0 hle_refl))
      simp [f3, update_same, hT_t]
    rw [h0, h1]; simp

  -- Node 4 (`FANOUT_2_SPLIT`, v=1 → c0=Node 2, c1=Node 3): (r ∨ e0) ∧ (r ∨ b) ∧ T(0, b) ≥ B0 + 4
  let f4 : BoolFn Nat := fun env => (env 0 || env 1) && (env 0 || env 4) && f1 env
  have hf4_r0 : restrictFn f4 1 false = f2 := by
    funext env
    simp only [restrictFn, f4, f2, f1, update_same, update_other env (by decide : (0 : Nat) ≠ 1),
               update_other env (by decide : (4 : Nat) ≠ 1)]
    rw [update_comm env (by decide : (1 : Nat) ≠ 3) false false, hT1]
    cases env 0 <;> cases env 4 <;> cases T (update env 3 false) <;> rfl
  have hf4_r1 : restrictFn f4 1 true = f3 := by
    funext env
    simp only [restrictFn, f4, f3, f1, update_same, update_other env (by decide : (0 : Nat) ≠ 1),
               update_other env (by decide : (4 : Nat) ≠ 1)]
    rw [update_comm env (by decide : (1 : Nat) ≠ 3) true false, hT1]
    cases env 0 <;> cases env 4 <;> cases T (update env 3 false) <;> rfl
  have hDep_f4_1 : DependsOn f4 1 := by
    refine ⟨update eBase 4 true, ?_⟩
    have hT_t : f1 (update (update eBase 4 true) 1 true) = true := by
      simp only [f1, restrictFn]
      exact hT_ge_eBase _ (hle_upd _ 3 false heB3 (hle_upd _ 1 true heB1 (hle_upd _ 4 true heB4 hle_refl)))
    simp [f4, update, heB0, hT_t]
  have u_node_4 : FcLB f4 (B0 + 4) := by
    have h := split2_add hDep_f4_1
      (by rw [hf4_r0]; exact dependsOn_nonConst hDep_f2_0)
      (by rw [hf4_r1]; exact hnc_f3)
      (by rw [hf4_r0]; exact u_node_2)
      (by rw [hf4_r1]; exact u_node_3)
    exact fcLB_mono h (by omega)

  -- Node 5 (`PIN_1`, v=3, val=0 → Node 4): (r ∨ b) ∧ (r ∨ e0 ∨ t) ∧ T(t, b) ≥ B0 + 5
  let f5 : BoolFn Nat := fun env => (env 0 || env 4) && (env 0 || env 1 || env 3) && T env
  have hf5_r0 : restrictFn f5 3 false = f4 := by
    funext env
    simp only [restrictFn, f5, f4, f1, update_same,
               update_other env (by decide : (0 : Nat) ≠ 3),
               update_other env (by decide : (1 : Nat) ≠ 3),
               update_other env (by decide : (4 : Nat) ≠ 3)]
    cases env 0 <;> cases env 1 <;> cases env 4 <;> cases T (update env 3 false) <;> rfl
  have hDep_f5_3 : DependsOn f5 3 := by
    refine ⟨update eBase 4 true, ?_⟩
    have hT_t : T (update (update eBase 4 true) 3 true) = true :=
      hT_ge_eBase _ (hle_upd _ 3 true heB3 (hle_upd _ 4 true heB4 hle_refl))
    simp [f5, update, heB0, heB1, hT_t]
  have u_node_5 : FcLB f5 (B0 + 5) := by
    have h := pin1_add hDep_f5_3
      (by rw [hf5_r0]; exact dependsOn_nonConst hDep_f4_1)
      (by rw [hf5_r0]; exact u_node_4)
    exact fcLB_mono h (by omega)

  -- Node 6 (`BASE_PEND_T`): (r ∨ t) ∧ T(t, 0) ≥ B0 + 3
  let f6 : BoolFn Nat := fun env => (env 0 || env 3) && restrictFn T 4 false env
  have u_node_6 : FcLB f6 (B0 + 3) := hPendT
  have hnc_f6 : NonConst f6 := by
    refine ⟨eBase, update eBase 0 true, ?_⟩
    have h0 : f6 eBase = false := by simp [f6, heB0, heB3]
    have h1 : f6 (update eBase 0 true) = true := by
      have hT_t : restrictFn T 4 false (update eBase 0 true) = true :=
        hT_ge_eBase _ (hle_upd _ 4 false heB4 (hle_upd _ 0 true heB0 hle_refl))
      simp [f6, update_same, hT_t]
    rw [h0, h1]; simp

  -- Node 7 (`REDUCE_DUP`, v=1 → Node 6): (r ∨ e0 ∨ t) ∧ T(t, 0) ≥ B0 + 4
  let f7 : BoolFn Nat := fun env => (env 0 || env 1 || env 3) && restrictFn T 4 false env
  have hf7_r0 : restrictFn f7 1 false = f6 := by
    funext env
    simp only [restrictFn, f7, f6, update_same,
               update_other env (by decide : (0 : Nat) ≠ 1),
               update_other env (by decide : (3 : Nat) ≠ 1)]
    rw [update_comm env (by decide : (1 : Nat) ≠ 4) false false, hT1]
    cases env 0 <;> cases env 3 <;> cases T (update env 4 false) <;> rfl
  have hDep_f7_1 : DependsOn f7 1 := by
    refine ⟨eBase, ?_⟩
    have hT_t : restrictFn T 4 false (update eBase 1 true) = true :=
      hT_ge_eBase _ (hle_upd _ 4 false heB4 (hle_upd _ 1 true heB1 hle_refl))
    simp [f7, update, heB0, heB3, hT_t]
  have u_node_7 : FcLB f7 (B0 + 4) := by
    have h := pin1_add hDep_f7_1 (by rw [hf7_r0]; exact hnc_f6) (by rw [hf7_r0]; exact u_node_6)
    exact fcLB_mono h (by omega)

  -- Node 8 (`REDUCE_BND_DUP`, v=4 → Node 7): (r ∨ e0 ∨ t) ∧ T(t, b) ≥ B0 + 5
  let f8 : BoolFn Nat := fun env => (env 0 || env 1 || env 3) && T env
  have hf8_r0 : restrictFn f8 4 false = f7 := by
    funext env
    simp only [restrictFn, f8, f7,
               update_other env (by decide : (0 : Nat) ≠ 4),
               update_other env (by decide : (1 : Nat) ≠ 4),
               update_other env (by decide : (3 : Nat) ≠ 4)]
  have hDep_f8_4 : DependsOn f8 4 := by
    rcases hDep_b with ⟨eb, hne⟩
    refine ⟨update (update eb 3 false) 0 true, ?_⟩
    simp only [f8, update, show (0 : Nat) ≠ 4 by decide, ite_false, ite_true, Bool.true_or, Bool.true_and]
    rw [update_comm (update eb 3 false) (by decide : (0 : Nat) ≠ 4) true false, hT0]
    rw [update_comm (update eb 3 false) (by decide : (0 : Nat) ≠ 4) true true, hT0]
    simp only [restrictFn] at hne
    rw [update_comm eb (by decide : (3 : Nat) ≠ 4) false false,
        update_comm eb (by decide : (3 : Nat) ≠ 4) false true]
    exact hne
  have u_node_8 : FcLB f8 (B0 + 5) := by
    have h := pin1_add hDep_f8_4
      (by rw [hf8_r0]; exact dependsOn_nonConst hDep_f7_1)
      (by rw [hf8_r0]; exact u_node_7)
    exact fcLB_mono h (by omega)

  -- Node 9 (ROOT, `FANOUT_2_SPLIT`, v=2 → c0=Node 5, c1=Node 8): (r ∨ e0 ∨ t) ∧ (r ∨ e1 ∨ b) ∧ T(t, b) ≥ B0 + 7
  let f9 : BoolFn Nat := fun env => (env 0 || env 1 || env 3) && (env 0 || env 2 || env 4) && T env
  have hf9_r0 : restrictFn f9 2 false = f5 := by
    funext env
    simp only [restrictFn, f9, f5, update_same,
               update_other env (by decide : (0 : Nat) ≠ 2),
               update_other env (by decide : (1 : Nat) ≠ 2),
               update_other env (by decide : (3 : Nat) ≠ 2),
               update_other env (by decide : (4 : Nat) ≠ 2), hT2]
    cases env 0 <;> cases env 1 <;> cases env 3 <;> cases env 4 <;> cases T env <;> rfl
  have hf9_r1 : restrictFn f9 2 true = f8 := by
    funext env
    simp only [restrictFn, f9, f8, update_same,
               update_other env (by decide : (0 : Nat) ≠ 2),
               update_other env (by decide : (1 : Nat) ≠ 2),
               update_other env (by decide : (3 : Nat) ≠ 2),
               update_other env (by decide : (4 : Nat) ≠ 2), hT2]
    cases env 0 <;> cases env 1 <;> cases env 3 <;> cases env 4 <;> cases T env <;> rfl
  have hDep_f9_2 : DependsOn f9 2 := by
    refine ⟨update eBase 1 true, ?_⟩
    have hT_t : T (update (update eBase 1 true) 2 true) = true :=
      hT_ge_eBase _ (hle_upd _ 2 true heB2 (hle_upd _ 1 true heB1 hle_refl))
    simp [f9, update, heB0, heB3, heB4, hT_t]
  have u_node_9 : FcLB f9 (B0 + 7) := by
    have h := split2_add hDep_f9_2
      (by rw [hf9_r0]; exact dependsOn_nonConst hDep_f5_3)
      (by rw [hf9_r1]; exact dependsOn_nonConst hDep_f8_4)
      (by rw [hf9_r0]; exact u_node_5)
      (by rw [hf9_r1]; exact u_node_8)
    exact fcLB_mono h (by omega)
  exact u_node_9

/-! ## Part 1B: `r34-circuit-bounds` Concrete JSONL Replays (`f3_fc_16`, `q3_fc_18`) -/

/-- The 2×3 ladder graph `F_3 = L_3` (6 vertices, 7 edges, `ν = 3`, `Φ = 16`). -/
def graph_F3 : FinGraph :=
  mkFinGraph 6 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (4, 5)] rfl

theorem B_F3_ge_16 : FcLB (protectedFn graph_F3) 16 :=
  fcLB_protected_of_cnf_relabel [7, 9, 0, 1, 8, 10, 11, 2, 4, 6, 3, 5, 12] rfl rfl cert_P4_f3_fc_16

/-- Exact complexity `B(F_3) = C(F_3) = B_mon(F_3) = 16` via pure-kernel replay of `f3_fc_16.jsonl`. -/
theorem B_F3_eq_16 : ExactComplexity (protectedFn graph_F3) 16 :=
  exactComplexity_of_bounds B_F3_ge_16
    (protectedFn_monUB_of_matching (G := graph_F3) (M := [0, 3, 6]) (by decide) (isMatching_of_check rfl))

/-- Independent pure-kernel replay of the compact 286-decl `q3_fc_18.jsonl` certificate. -/
theorem B_COVER_Q3_ge_18_r34 : FcLB (coverFn graph_Q3) 18 :=
  fcLB_cover_of_cnf rfl cert_P4_q3_fc_18

/-- Monotone consequence (`q3_mon_18.jsonl` bound `B_mon(COVER(Q_3)) ≥ 18`, strictly subsumed by FC). -/
theorem B_mon_COVER_Q3_ge_18_r34 : MonLB (coverFn graph_Q3) 18 :=
  fcLB_implies_monLB B_COVER_Q3_ge_18_r34

/-! ## Part 2: Batch 3 Compact Bonus Certificates (`COVER_Grid3x4`, `COVER_Prism5`, `K_4 + r w_0 |_{x_0=0}`) -/

/-- The `3 × 4` grid graph `Grid3x4` (12 vertices, 17 edges, `ν = 6`). -/
def graph_Grid3x4 : FinGraph :=
  mkFinGraph 12
    [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (2, 6), (3, 7),
     (4, 5), (4, 8), (5, 6), (5, 9), (6, 7), (6, 10), (7, 11),
     (8, 9), (9, 10), (10, 11)] rfl

/-- The 5-prism graph `Prism5 = C_5 □ K_2` (10 vertices, 15 edges, `ν = 5`). -/
def graph_Prism5 : FinGraph :=
  mkFinGraph 10
    [(0, 1), (5, 6), (0, 5), (1, 2), (6, 7), (1, 6), (2, 3), (7, 8), (2, 7),
     (3, 4), (8, 9), (3, 8), (4, 0), (9, 5), (4, 9)] rfl

theorem B_COVER_Grid3x4_ge_25 : FcLB (coverFn graph_Grid3x4) 25 :=
  fcLB_cover_of_cnf rfl cert_P4_COVER_Grid3x4_25

theorem B_COVER_Prism5_ge_23 : FcLB (coverFn graph_Prism5) 23 :=
  fcLB_cover_of_cnf rfl cert_P4_COVER_Prism5

/-- `K_4 + 1` leaf attached at hub `0`, restricted at `x_0 = 0`: `B ≥ 15 = Φ - 1` (1,186 steps). -/
theorem B_K4_1w0_x0_ge_15 :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 1)) 0 false) 15 :=
  fcLB_restrict_protected_of_cnf [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] rfl rfl rfl cert_P4_K4_1w0_x0

/-- `K_4 + 2` leaves attached at hub `0`, restricted at `x_0 = 0`: `B ≥ 18 = Φ - 1` (3,548 steps). -/
theorem B_K4_2w0_x0_ge_18 :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 2)) 0 false) 18 :=
  fcLB_restrict_protected_of_cnf [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] rfl rfl rfl cert_P4_K4_2w0_x0

/-- `K_4 + 3` leaves attached at hub `0`, restricted at `x_0 = 0`: `B ≥ 21 = Φ - 1` (10,437 steps). -/
theorem B_K4_3w0_x0_ge_21 :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 3)) 0 false) 21 :=
  fcLB_restrict_protected_of_cnf [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] rfl rfl rfl cert_P4_K4_3w0_x0

end FcKernel.PriorCerts
