/-
  FcLadder/Ladder/Lemma3.lean

  Lemma 3 (the `FC` Ladder Pendant Theorem): for `k = j + 2 ≥ 2`,
  `B(F_{k-1}) ≥ 7k - 12`, `B(P_{k-1}) ≥ 7k - 9`, `B(F_k|_{x_{v_k}=0}) ≥ 7k - 6`,
  and `B(F_k) ≥ 7k - 5` imply `B(P_k) ≥ 7k - 2`.

  Includes the reusable structural circuit lemmas:
    - `f1_pair_chain_of_budget3`: a fanout-1 pair `(v1, v2)` with budget `≤ 3`
      forces `fo(g1) = fo(g2) = 1` and a direct edge between `g1` and `g2`.
    - `extract_pendant_circuit`: Steps 2–3 of Lemma 3 (extracting minimum `C_R`
      and live wire `A` matching `A_spec` on `R = true`).
    - `no_matching_wire_circuit`: Steps 4–5 of Lemma 3 (contradicting the
      existence of `(C_R, A)` via the 6 witness vectors).

  Zero sorry, zero extra axioms.
-/
import FcLadder.Ladder.Lemma1

namespace FcLadder

open FcKernel

/-! ### Reusable Circuit Structural Helpers -/

private theorem bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_neg_of_xor_true {a b : Bool} (h : xor a b = true) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem bool_val_of_xor_not_true {a b : Bool} (h : xor a (!b) = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem wire_lt_mono {α : Type} {w : Wire α} {m n : Nat} (h : w.lt m) (hle : m ≤ n) :
    w.lt n := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j => exact Nat.lt_of_lt_of_le h hle

private theorem sumNat_two_elems {f : Nat → Nat} {n a b : Nat}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    f a + f b ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases ham : a = m
    · subst ham
      have := sumNat_ge_of_elem (f := f) (by omega : b < a)
      omega
    · by_cases hbm : b = m
      · subst hbm
        have := sumNat_ge_of_elem (f := f) (by omega : a < b)
        omega
      · have := ih (by omega) (by omega)
        omega

/-- Evaluating a gate at the non-controlling value of one of its variable inputs
    collapses the gate directly to its other input literal. -/
private theorem evalGate_nonctrl_var {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {g : Nat} (hg : g < C.size) {v : α}
    (huse : (C.gate g).usesWire (.var v))
    (hdis : (C.gate g).lhs.wire ≠ (C.gate g).rhs.wire) :
    let other : Lit α := if (C.gate g).lhs.wire = .var v then (C.gate g).rhs else (C.gate g).lhs
    other.wire.lt g ∧ other.wire ≠ .var v ∧
    ∀ env, env v = !((C.gate g).ctrlOfWire (.var v)) →
      C.evalGate env g = C.evalLit env other := by
  have ⟨hl_lt, hr_lt⟩ := hwf.1 g hg
  by_cases hl : (C.gate g).lhs.wire = .var v
  · refine ⟨by simp [hl, hr_lt], by simp [hl]; intro h; exact hdis (by rw [hl, h]), ?_⟩
    intro env hv
    simp only [hl, ite_true]
    rw [Circuit.evalGate_eq hwf env hg]
    have hc : (C.gate g).ctrlOfWire (.var v) = ctrlOfLit (C.gate g).op (C.gate g).lhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hl, Circuit.evalWire, hv]
    cases hop : (C.gate g).op <;> cases hln : (C.gate g).lhs.neg <;>
      cases hval : xor (C.evalWire env (C.gate g).rhs.wire) (C.gate g).rhs.neg <;>
      simp_all [ctrlOfLit, GateOp.ctrlVal, GateOp.eval]
  · have hr : (C.gate g).rhs.wire = .var v := by
      rcases huse with h | h
      · exact (hl h).elim
      · exact h
    refine ⟨by simp [hl, hl_lt], by simp [hl], ?_⟩
    intro env hv
    simp only [hl, ite_false]
    rw [Circuit.evalGate_eq hwf env hg]
    have hc : (C.gate g).ctrlOfWire (.var v) = ctrlOfLit (C.gate g).op (C.gate g).rhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hr, Circuit.evalWire, hv]
    cases hop : (C.gate g).op <;> cases hrn : (C.gate g).rhs.neg <;>
      cases hval : xor (C.evalWire env (C.gate g).lhs.wire) (C.gate g).lhs.neg <;>
      simp_all [ctrlOfLit, GateOp.ctrlVal, GateOp.eval]

/-- Evaluating a gate at the controlling value of one of its variable inputs
    produces `op.ctrlVal`. -/
private theorem evalGate_ctrl_var {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {g : Nat} (hg : g < C.size) {v : α}
    (huse : (C.gate g).usesWire (.var v)) (env : α → Bool)
    (hv : env v = (C.gate g).ctrlOfWire (.var v)) :
    C.evalGate env g = (C.gate g).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hg]
  by_cases hl : (C.gate g).lhs.wire = .var v
  · have hc : (C.gate g).ctrlOfWire (.var v) = ctrlOfLit (C.gate g).op (C.gate g).lhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hl, Circuit.evalWire, hv, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_left _ _
  · have hr : (C.gate g).rhs.wire = .var v := by
      rcases huse with h | h
      · exact (hl h).elim
      · exact h
    have hc : (C.gate g).ctrlOfWire (.var v) = ctrlOfLit (C.gate g).op (C.gate g).rhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hr, Circuit.evalWire, hv, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_right _ _

/-- Evaluating a gate at the controlling value of a gate input produces `op.ctrlVal`. -/
private theorem evalGate_ctrl_gate {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {g g0 : Nat} (hg : g < C.size)
    (huse : (C.gate g).usesWire (.gate g0)) (env : α → Bool)
    (hv : C.evalGate env g0 = (C.gate g).ctrlOfWire (.gate g0)) :
    C.evalGate env g = (C.gate g).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hg]
  by_cases hl : (C.gate g).lhs.wire = .gate g0
  · have hc : (C.gate g).ctrlOfWire (.gate g0) = ctrlOfLit (C.gate g).op (C.gate g).lhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hl, Circuit.evalWire, hv, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_left _ _
  · have hr : (C.gate g).rhs.wire = .gate g0 := by
      rcases huse with h | h
      · exact (hl h).elim
      · exact h
    have hc : (C.gate g).ctrlOfWire (.gate g0) = ctrlOfLit (C.gate g).op (C.gate g).rhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hv
    simp only [Circuit.evalLit, hr, Circuit.evalWire, hv, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_right _ _

/-- If `v` only enters `g` (and no gate `< g`), then every gate `< g` and every wire `.lt g`
    not equal to `.var v` evaluates identically when `v` is updated. -/
private theorem evalGate_indep_lt {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {v : α} {g : Nat}
    (honly : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g)
    (env : α → Bool) (c : Bool) :
    ∀ i < g, i < C.size → C.evalGate (update env v c) i = C.evalGate env i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hig hi
    rw [Circuit.evalGate_eq hwf _ hi, Circuit.evalGate_eq hwf _ hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hnv : ¬ (C.gate i).usesWire (.var v) := fun hu => by have := honly i hi hu; omega
    have hW : ∀ (w : Wire α), w.lt i → w ≠ .var v →
        C.evalWire (update env v c) w = C.evalWire env w := by
      intro w hw hnw
      cases w with
      | const _ => rfl
      | var y =>
        have hyv : y ≠ v := fun h => hnw (by rw [h])
        simp [Circuit.evalWire, update_other env hyv]
      | gate j => exact ih j hw (Nat.lt_trans hw hig) (Nat.lt_trans hw hi)
    simp only [Circuit.evalLit,
      hW _ hl (fun h => hnv (Or.inl h)),
      hW _ hr (fun h => hnv (Or.inr h))]

private theorem evalLit_indep_lt {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {v : α} {g : Nat} (hg : g < C.size)
    (honly : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g)
    {l : Lit α} (hlt : l.wire.lt g) (hne : l.wire ≠ .var v) (env : α → Bool) (c : Bool) :
    C.evalLit (update env v c) l = C.evalLit env l := by
  cases hw : l.wire with
  | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
  | var y =>
    have hyv : y ≠ v := fun h => hne (by rw [hw, h])
    simp [Circuit.evalLit, Circuit.evalWire, hw, update_other env hyv]
  | gate j =>
    rw [hw] at hlt
    simp only [Circuit.evalLit, Circuit.evalWire, hw]
    rw [evalGate_indep_lt hwf honly env c j hlt (Nat.lt_trans hlt hg)]

/-- If `e1` and `e2` agree on all variables except `v`, `v` only enters `g`, and
    `C.evalGate e1 g = C.evalGate e2 g`, then all gates `< C.size` agree on `e1, e2`. -/
private theorem evalGate_eq_of_unique_gate_eq {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {v : α} {g : Nat}
    (honly : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ v → e1 y = e2 y)
    (hg_eq : C.evalGate e1 g = C.evalGate e2 g) :
    ∀ i < C.size, C.evalGate e1 i = C.evalGate e2 i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases hig : i = g
    · subst hig; exact hg_eq
    · rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have hnv : ¬ (C.gate i).usesWire (.var v) := fun hu => hig (honly i hi hu)
      have hW : ∀ (w : Wire α), w.lt i → w ≠ .var v → C.evalWire e1 w = C.evalWire e2 w := by
        intro w hw hnw
        cases w with
        | const _ => rfl
        | var y =>
          have hyv : y ≠ v := fun h => hnw (by rw [h])
          simp [Circuit.evalWire, hagree y hyv]
        | gate j => exact ih j hw (Nat.lt_trans hw hi)
      simp only [Circuit.evalLit,
        hW _ hl (fun h => hnv (Or.inl h)),
        hW _ hr (fun h => hnv (Or.inr h))]

/-- Chain version: if `v` only enters `g1`, `g1` only enters `g2`, and
    `C.evalGate e1 g2 = C.evalGate e2 g2`, then all gates `i ≠ g1` agree on `e1, e2`. -/
private theorem evalGate_eq_of_chain_eq {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {v : α} {g1 g2 : Nat}
    (honly_v : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g1)
    (honly_g1 : ∀ j < C.size, (C.gate j).usesWire (.gate g1) → j = g2)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ v → e1 y = e2 y)
    (hg2_eq : C.evalGate e1 g2 = C.evalGate e2 g2) :
    ∀ i < C.size, i ≠ g1 → C.evalGate e1 i = C.evalGate e2 i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hig1
    by_cases hig2 : i = g2
    · subst hig2; exact hg2_eq
    · rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have hnv : ¬ (C.gate i).usesWire (.var v) := fun hu => hig1 (honly_v i hi hu)
      have hng1 : ¬ (C.gate i).usesWire (.gate g1) := fun hu => hig2 (honly_g1 i hi hu)
      have hW : ∀ (w : Wire α), w.lt i → w ≠ .var v → w ≠ .gate g1 →
          C.evalWire e1 w = C.evalWire e2 w := by
        intro w hw hnw1 hnw2
        cases w with
        | const _ => rfl
        | var y =>
          have hyv : y ≠ v := fun h => hnw1 (by rw [h])
          simp [Circuit.evalWire, hagree y hyv]
        | gate j =>
          have hj1 : j ≠ g1 := fun h => hnw2 (by rw [h])
          exact ih j hw (Nat.lt_trans hw hi) hj1
      simp only [Circuit.evalLit,
        hW _ hl (fun h => hnv (Or.inl h)) (fun h => hng1 (Or.inl h)),
        hW _ hr (fun h => hnv (Or.inr h)) (fun h => hng1 (Or.inr h))]

/-- **Unified Budget-3 Fanout-1 Pair Chain Lemma** (used in BOTH Step 2 and Step 5 of Lemma 3!):
    In a minimum circuit `C` with `C.size ≤ m + 3`, if `v1 ≠ v2` each have fanout 1 into distinct
    gates `g1 ≠ g2` with controlling values `a1, a2`, and restricting `(v1 = a1, v2 = a2)` leaves
    a non-constant function of complexity `≥ m`, then `C.size = m + 3`, both `g1, g2` have
    fanout 1 and are not output wires, AND one of `g1, g2` directly feeds the other! -/
theorem f1_pair_chain_of_budget3 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    {g1 g2 : Nat} (hg1 : g1 < C.size) (hg2 : g2 < C.size) (hgne : g1 ≠ g2)
    (hfo1 : fanout C (.var v1) = 1) (huse1 : (C.gate g1).usesWire (.var v1))
    (hctrl1 : (C.gate g1).ctrlOfWire (.var v1) = a1)
    (hfo2 : fanout C (.var v2) = 1) (huse2 : (C.gate g2).usesWire (.var v2))
    (hctrl2 : (C.gate g2).ctrlOfWire (.var v2) = a2)
    {m : Nat} (hnc : NonConst (restrictPartial f (assign2 v1 a1 v2 a2)))
    (hlb : FcLB (restrictPartial f (assign2 v1 a1 v2 a2)) m)
    (hsz : C.size ≤ m + 3) :
    C.size = m + 3 ∧
    fanout C (.gate g1) = 1 ∧ C.out.wire ≠ .gate g1 ∧
    fanout C (.gate g2) = 1 ∧ C.out.wire ≠ .gate g2 ∧
    ((g1 < g2 ∧ (C.gate g2).usesWire (.gate g1)) ∨
     (g2 < g1 ∧ (C.gate g1).usesWire (.gate g2))) := by
  let σ := assign2 v1 a1 v2 a2
  have hcg1 : constUnder C σ g1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg1 huse1 (by simp [σ, assign2, hctrl1])
  have hcg2 : constUnder C σ g2 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg2 huse2 (by simp [σ, assign2, hctrl2, Ne.symm hvne])
  have hwc := master_wire_count_lb hmin σ hnc [v1, v2] (by simp [hvne])
    (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [σ, assign2, Ne.symm hvne]) hlb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfo1, hfo2] at hwc
  rcases exists_min_true (countTrue_pos_of_true hg1 hcg1) with ⟨k0, hk0, hck0, hmin_k0⟩
  have hsl0 : 1 ≤ slackUnder C σ k0 :=
    min_constUnder_slack_pos hmin σ hk0 hmin_k0
      (no_gate_uses_both_of_f1_pair hg1 hg2 hgne hfo1 huse1 hfo2 huse2 hk0 a1 a2)
  have hsum_sl0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hk0
  simp only [hck0, ite_true] at hsum_sl0
  have hsz_eq : C.size = m + 3 := by omega
  have hfo_one : ∀ u < C.size, constUnder C σ u = true → fanout C (.gate u) = 1 := by
    intro u hu hcu
    have hpos := constUnder_fanout_pos hmin σ hnc hu hcu
    have hge := sumNat_ge_of_elem
      (f := fun k => if constUnder C σ k then fanout C (.gate k) - 1 else 0) hu
    simp only [hcu, ite_true] at hge
    omega
  have hsl_zero : ∀ u < C.size, constUnder C σ u = true → u ≠ k0 → slackUnder C σ u = 0 := by
    intro u hu hcu hne
    have htwo := sumNat_two_elems
      (f := fun k => if constUnder C σ k then slackUnder C σ k else 0) hu hk0 hne
    simp only [hcu, hck0, ite_true] at htwo
    omega
  have hsl0_eq : slackUnder C σ k0 = 1 := by omega
  -- Identify `k0 ∈ {g1, g2}`
  have hk0_mem : k0 = g1 ∨ k0 = g2 := by
    have hin1 : inConst C σ k0 = 1 := by unfold slackUnder at hsl0_eq; omega
    have hex : wireConstUnder C σ (C.gate k0).lhs.wire = true ∨
               wireConstUnder C σ (C.gate k0).rhs.wire = true := by
      unfold inConst at hin1
      cases hl : wireConstUnder C σ (C.gate k0).lhs.wire <;>
      cases hr : wireConstUnder C σ (C.gate k0).rhs.wire <;> simp_all
    have hfrom : ∀ (w : Wire α), w.lt k0 → (C.gate k0).usesWire w →
        wireConstUnder C σ w = true → k0 = g1 ∨ k0 = g2 := by
      intro w hlt huse hwcw
      cases w with
      | const b =>
        rcases huse with hl | hr
        · exact (min_no_const_lhs hmin hk0 b hl).elim
        · exact (min_no_const_rhs hmin hk0 b hr).elim
      | gate j =>
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwcw
        have := hmin_k0 j hlt
        simp_all
      | var x =>
        simp only [wireConstUnder] at hwcw
        by_cases h1 : x = v1
        · subst h1; left
          exact unique_consumer_of_fanout_le_one (by omega) hk0 hg1 huse huse1
        · by_cases h2 : x = v2
          · subst h2; right
            exact unique_consumer_of_fanout_le_one (by omega) hk0 hg2 huse huse2
          · simp [σ, assign2, h1, h2] at hwcw
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 k0 hk0
    rcases hex with hl | hr
    · exact hfrom _ hl_lt (Or.inl rfl) hl
    · exact hfrom _ hr_lt (Or.inr rfl) hr
  -- Smallest gate `k1 > k0` in `constUnder C σ`
  let P2 : Nat → Bool := fun i => decide (k0 < i) && constUnder C σ i
  have hP2_pos : 0 < countTrue P2 C.size := by
    rcases hk0_mem with hk1' | hk2'
    · have hlt : k0 < g2 := by
        apply Classical.byContradiction; intro hge
        have hlt2 : g2 < k0 := by omega
        have := hmin_k0 g2 hlt2; simp_all
      exact countTrue_pos_of_true hg2 (by simp [P2, hlt, hcg2])
    · have hlt : k0 < g1 := by
        apply Classical.byContradiction; intro hge
        have hlt1 : g1 < k0 := by omega
        have := hmin_k0 g1 hlt1; simp_all
      exact countTrue_pos_of_true hg1 (by simp [P2, hlt, hcg1])
  rcases exists_min_true hP2_pos with ⟨k1, hk1, hP2k1, hmin_k1⟩
  simp only [P2, Bool.and_eq_true, decide_eq_true_eq] at hP2k1
  rcases hP2k1 with ⟨hk01, hck1⟩
  have hin2 : inConst C σ k1 = 2 := by
    have hs := hsl_zero k1 hk1 hck1 (by omega)
    have hle : inConst C σ k1 ≤ 2 := by unfold inConst; split <;> split <;> omega
    unfold slackUnder at hs; omega
  have hwl : wireConstUnder C σ (C.gate k1).lhs.wire = true := by
    unfold inConst at hin2
    cases hl : wireConstUnder C σ (C.gate k1).lhs.wire
    · simp only [hl, Bool.false_eq_true, ite_false] at hin2
      split at hin2 <;> omega
    · rfl
  have hwr : wireConstUnder C σ (C.gate k1).rhs.wire = true := by
    unfold inConst at hin2
    cases hr : wireConstUnder C σ (C.gate k1).rhs.wire
    · simp only [hr, Bool.false_eq_true, ite_false] at hin2
      split at hin2 <;> omega
    · rfl
  have hclass : ∀ (w : Wire α), w.lt k1 → (C.gate k1).usesWire w →
      wireConstUnder C σ w = true → w = .gate k0 ∨ w = .var v1 ∨ w = .var v2 := by
    intro w hlt huse hwcw
    cases w with
    | const b =>
      rcases huse with hl | hr
      · exact (min_no_const_lhs hmin hk1 b hl).elim
      · exact (min_no_const_rhs hmin hk1 b hr).elim
    | gate j =>
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwcw
      have hj_ge : k0 ≤ j := Classical.byContradiction fun hlt' => by
        have := hmin_k0 j (by omega); simp_all
      have hj_le : j ≤ k0 := Classical.byContradiction fun hgt' => by
        have := hmin_k1 j hlt
        simp [P2, show k0 < j by omega, hwcw.2] at this
      left; congr 1; omega
    | var x =>
      simp only [wireConstUnder] at hwcw
      by_cases h1 : x = v1
      · subst h1; exact Or.inr (Or.inl rfl)
      · by_cases h2 : x = v2
        · subst h2; exact Or.inr (Or.inr rfl)
        · simp [σ, assign2, h1, h2] at hwcw
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 k1 hk1
  have hcl := hclass _ hl_lt (Or.inl rfl) hwl
  have hcr := hclass _ hr_lt (Or.inr rfl) hwr
  have hdis := min_distinct_inputs hmin hk1
  refine ⟨hsz_eq, hfo_one g1 hg1 hcg1, constUnder_not_out hmin.2.1 σ hnc hcg1,
          hfo_one g2 hg2 hcg2, constUnder_not_out hmin.2.1 σ hnc hcg2, ?_⟩
  rcases hk0_mem with rfl | rfl
  · left
    have hnv1 : ∀ w, (C.gate k1).usesWire w → w ≠ .var v1 := by
      intro w huse heq; subst heq
      have := unique_consumer_of_fanout_le_one (by omega) hk1 hg1 huse huse1; omega
    have hnl1 := hnv1 _ (Or.inl rfl)
    have hnr1 := hnv1 _ (Or.inr rfl)
    rcases hcl with hl0 | hl1 | hl2
    · rcases hcr with hr0 | hr1 | hr2
      · exact (hdis (by rw [hl0, hr0])).elim
      · exact (hnr1 hr1).elim
      · have hk1g2 : k1 = g2 := unique_consumer_of_fanout_le_one (by omega) hk1 hg2 (Or.inr hr2) huse2
        subst hk1g2; exact ⟨hk01, Or.inl hl0⟩
    · exact (hnl1 hl1).elim
    · rcases hcr with hr0 | hr1 | hr2
      · have hk1g2 : k1 = g2 := unique_consumer_of_fanout_le_one (by omega) hk1 hg2 (Or.inl hl2) huse2
        subst hk1g2; exact ⟨hk01, Or.inr hr0⟩
      · exact (hnr1 hr1).elim
      · exact (hdis (by rw [hl2, hr2])).elim
  · right
    have hnv2 : ∀ w, (C.gate k1).usesWire w → w ≠ .var v2 := by
      intro w huse heq; subst heq
      have := unique_consumer_of_fanout_le_one (by omega) hk1 hg2 huse huse2; omega
    have hnl2 := hnv2 _ (Or.inl rfl)
    have hnr2 := hnv2 _ (Or.inr rfl)
    rcases hcl with hl0 | hl1 | hl2
    · rcases hcr with hr0 | hr1 | hr2
      · exact (hdis (by rw [hl0, hr0])).elim
      · have hk1g1 : k1 = g1 := unique_consumer_of_fanout_le_one (by omega) hk1 hg1 (Or.inr hr1) huse1
        subst hk1g1; exact ⟨hk01, Or.inl hl0⟩
      · exact (hnr2 hr2).elim
    · rcases hcr with hr0 | hr1 | hr2
      · have hk1g1 : k1 = g1 := unique_consumer_of_fanout_le_one (by omega) hk1 hg1 (Or.inl hl1) huse1
        subst hk1g1; exact ⟨hk01, Or.inr hr0⟩
      · exact (hdis (by rw [hl1, hr1])).elim
      · exact (hnr2 hr2).elim
    · exact (hnl2 hl2).elim

/-! ### Steps 2–3: Extract Minimum `C_R` and Wire `A` -/

/-- Any gate with a constant input wire evaluates to an earlier literal. -/
private theorem reducible_of_const_input {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size)
    (hconst : (∃ b, (C.gate k).lhs.wire = .const b) ∨ (∃ b, (C.gate k).rhs.wire = .const b)) :
    ∃ r : Lit α, r.wire.lt k ∧ ∀ env, C.evalGate env k = C.evalLit env r := by
  have ⟨hl_lt, hr_lt⟩ := hwf.1 k hk
  rcases hconst with ⟨b, hl⟩ | ⟨b, hr⟩
  · cases hctrl : (xor b (C.gate k).lhs.neg == (C.gate k).op.ctrlVal)
    · refine ⟨(C.gate k).rhs, hr_lt, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hk]
      simp only [Circuit.evalLit, hl, Circuit.evalWire]
      cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
    · refine ⟨Lit.const (C.gate k).op.ctrlVal, trivial, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hk, Circuit.evalLit_const]
      simp only [Circuit.evalLit, hl, Circuit.evalWire]
      cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
  · cases hctrl : (xor b (C.gate k).rhs.neg == (C.gate k).op.ctrlVal)
    · refine ⟨(C.gate k).lhs, hl_lt, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hk]
      simp only [Circuit.evalLit, hr, Circuit.evalWire]
      cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
    · refine ⟨Lit.const (C.gate k).op.ctrlVal, trivial, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hk, Circuit.evalLit_const]
      simp only [Circuit.evalLit, hr, Circuit.evalWire]
      cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]

theorem extract_pendant_circuit {α : Type} [DecidableEq α]
    {H R : BoolFn α} {A_spec : BoolFn α} {p b : α} (hpne : p ≠ b) {B0 : Nat} (hB0 : 2 ≤ B0)
    (hdep_p : DependsOn H p) (hdep_b : DependsOn H b)
    (hnc_p1 : NonConst (restrictFn H p true)) (hlb_p1 : FcLB (restrictFn H p true) B0)
    (hnc_b0 : NonConst (restrictFn H b false)) (hlb_b0 : FcLB (restrictFn H b false) B0)
    (hdep_p0_b : DependsOn (restrictFn H p false) b)
    (hH_b1 : restrictFn H b true = R)
    (hH_p0b1 : restrictPartial H (assign2 p false b true) = R)
    (hnc_R : NonConst R) (hlb_R : FcLB R (B0 - 2))
    (hspec_t : ∀ env, R env = true → A_spec env = true →
      H (update (update env b false) p true) ≠ H (update (update env b false) p false))
    (hspec_f : ∀ env, R env = true → A_spec env = false →
      H (update (update env p true) b false) ≠ H (update (update env p true) b true))
    (hnot : ¬ FcLB H (B0 + 2)) :
    ∃ (C_R : Circuit α) (A : Lit α),
      IsMinCircuit C_R R ∧ C_R.size = B0 - 2 ∧ A.wire.lt C_R.size ∧
      ∀ env, R env = true → C_R.evalLit env A = A_spec env := by
  rcases exists_min_circuit hnot with ⟨C1, hmin, hsz_lt⟩
  rcases fanout1_of_restrict_lb hmin hsz_lt (a := false) hdep_p
    (by simpa using hnc_p1) (by simpa using hlb_p1) with
    ⟨gp, hgp, hfop, hno_op, huse_p, hctrl_p⟩
  rcases fanout1_of_restrict_lb hmin hsz_lt (a := true) hdep_b
    (by simpa using hnc_b0) (by simpa using hlb_b0) with
    ⟨gb, hgb, hfob, hno_ob, huse_b, hctrl_b⟩
  have hgp_ne_gb : gp ≠ gb :=
    f1_pair_gates_ne hmin hsz_lt hpne hgp hgb hfop hno_op huse_p hctrl_p
      hfob hno_ob huse_b hctrl_b (Or.inl (Or.inl hdep_p0_b))
  have hchain := f1_pair_chain_of_budget3 hmin hpne hgp hgb hgp_ne_gb
    hfop huse_p hctrl_p hfob huse_b hctrl_b (m := B0 - 2)
    (by rw [hH_p0b1]; exact hnc_R) (by rw [hH_p0b1]; exact hlb_R) (by omega)
  rcases hchain with ⟨hsz_eq, hfo_gp, hno_ogp, hfo_gb, hno_ogb, hord⟩
  have honly_p : ∀ j < C1.size, (C1.gate j).usesWire (.var p) → j = gp :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgp hu huse_p
  have honly_b : ∀ j < C1.size, (C1.gate j).usesWire (.var b) → j = gb :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgb hu huse_b
  -- Rule out `gb < gp ∧ gp uses gb` via `not_dependsOn_of_chain_const`
  have ⟨hgp_lt_gb, hgb_uses_gp⟩ : gp < gb ∧ (C1.gate gb).usesWire (.gate gp) := by
    rcases hord with h | ⟨hgb_lt_gp, hgp_uses_gb⟩
    · exact h
    · exfalso
      have honly_gb : ∀ j < C1.size, (C1.gate j).usesWire (.gate gb) → j = gp :=
        fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgp hu hgp_uses_gb
      have hcgp : constUnder C1 (assign1 p false) gp = true :=
        constUnder_of_ctrl_var hmin.1 (assign1 p false) hgp huse_p (by simp [assign1, hctrl_p])
      have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 p false)
        honly_b hno_ob honly_gb hno_ogb hcgp
      rw [hmin.2.1, restrictPartial_assign1] at hnd
      exact hnd hdep_p0_b
  have honly_gp : ∀ j < C1.size, (C1.gate j).usesWire (.gate gp) → j = gb :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgb hu hgb_uses_gp
  -- Controlling value of `gate gp` at `gb` must be `! (C1.gate gp).op.ctrlVal`
  have hgb_ctrl_gp : (C1.gate gb).ctrlOfWire (.gate gp) = !((C1.gate gp).op.ctrlVal) := by
    apply Classical.byContradiction
    intro hne
    have heq : (C1.gate gb).ctrlOfWire (.gate gp) = (C1.gate gp).op.ctrlVal :=
      bool_eq_of_ne_not hne
    have hcgb : constUnder C1 (assign1 p false) gb = true := by
      rw [constUnder_iff]
      refine ⟨(C1.gate gb).op.ctrlVal, fun env => ?_⟩
      apply evalGate_ctrl_gate hmin.1 hgb hgb_uses_gp
      rw [heq]
      exact evalGate_ctrl_var hmin.1 hgp huse_p _ (by simp [applyPartial, assign1, hctrl_p])
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 p false) hgb honly_b hno_ob hcgb
    rw [hmin.2.1, restrictPartial_assign1] at hnd
    exact hnd hdep_p0_b
  -- Extract other input `A_lit` of `gp` and its specification on `R env = true`
  have hAlit_props := evalGate_nonctrl_var hmin.1 hgp huse_p (min_distinct_inputs hmin hgp)
  let A_lit : Lit α := if (C1.gate gp).lhs.wire = .var p then (C1.gate gp).rhs else (C1.gate gp).lhs
  have hA_lt_gp : A_lit.wire.lt gp := hAlit_props.1
  have hA_ne_p : A_lit.wire ≠ .var p := hAlit_props.2.1
  have hA_ne_b : A_lit.wire ≠ .var b := by
    intro hbA
    have : (C1.gate gp).usesWire (.var b) := by
      by_cases hl : (C1.gate gp).lhs.wire = .var p
      · simp only [A_lit, hl, ite_true] at hbA; exact Or.inr hbA
      · simp only [A_lit, hl, ite_false] at hbA; exact Or.inl hbA
    exact hgp_ne_gb (honly_b gp hgp this)
  have hA_eval_p1 : ∀ env, env p = true → C1.evalGate env gp = C1.evalLit env A_lit :=
    fun env hp1 => hAlit_props.2.2 env (by rw [hctrl_p]; exact hp1)
  let cp : Bool := (C1.gate gp).op.ctrlVal
  let A : Lit α := ⟨A_lit.wire, xor A_lit.neg cp⟩
  have hA_indep_p : ∀ env c, C1.evalLit (update env p c) A_lit = C1.evalLit env A_lit :=
    fun env c => evalLit_indep_lt hmin.1 hgp honly_p hA_lt_gp hA_ne_p env c
  have hA_indep_b : ∀ env c, C1.evalLit (update env b c) A_lit = C1.evalLit env A_lit :=
    fun env c => evalLit_indep_lt hmin.1 hgb honly_b
      (wire_lt_mono hA_lt_gp (Nat.le_of_lt hgp_lt_gb)) hA_ne_b env c
  have hA_spec : ∀ env, R env = true → C1.evalLit env A = A_spec env := by
    intro env hR
    have hA_eq : C1.evalLit env A = xor (C1.evalLit env A_lit) cp := by
      simp only [Circuit.evalLit, A]
      cases C1.evalWire env A_lit.wire <;> cases A_lit.neg <;> cases cp <;> rfl
    rw [hA_eq]
    cases hs : A_spec env
    · -- `A_spec env = false` -> `C1.evalLit env A_lit = cp`
      have hne := hspec_f env hR hs
      have hval : C1.evalLit env A_lit = cp := by
        apply Classical.byContradiction
        intro hne_cp
        have hncp : C1.evalLit env A_lit = !cp := bool_eq_not_of_ne hne_cp
        let e0 := update (update env p true) b false
        let e1 := update (update env p true) b true
        have hgb_eq : C1.evalGate e0 gb = C1.evalGate e1 gb := by
          have h0 : C1.evalGate e0 gb = (C1.gate gb).op.ctrlVal := by
            apply evalGate_ctrl_gate hmin.1 hgb hgb_uses_gp
            rw [hgb_ctrl_gp, hA_eval_p1 e0 (by simp [e0, update, hpne])]
            rw [hA_indep_b, hA_indep_p]; exact hncp
          have h1 : C1.evalGate e1 gb = (C1.gate gb).op.ctrlVal :=
            evalGate_ctrl_var hmin.1 hgb huse_b e1 (by simp [e1, update, hctrl_b])
          rw [h0, h1]
        have hall := evalGate_eq_of_unique_gate_eq hmin.1 honly_b
          (fun y hy => by simp [e0, e1, update, hy]) hgb_eq
        apply hne
        rw [← hmin.2.1]
        simp only [Circuit.eval, Circuit.evalLit]
        have hwf2 := hmin.1.2
        cases ho : C1.out.wire with
        | const _ => rfl
        | var y =>
          have hyb : y ≠ b := fun h => hno_ob (by rw [ho, h])
          simp [Circuit.evalWire, update, hyb]
        | gate j =>
          rw [ho] at hwf2; simp only [Circuit.evalWire]; rw [hall j hwf2]
      rw [hval]; cases cp <;> rfl
    · -- `A_spec env = true` -> `C1.evalLit env A_lit = !cp`
      have hne := hspec_t env hR hs
      have hval : C1.evalLit env A_lit = !cp := by
        apply Classical.byContradiction
        intro hne_ncp
        have hcp : C1.evalLit env A_lit = cp := bool_eq_of_ne_not hne_ncp
        let e1 := update (update env b false) p true
        let e0 := update (update env b false) p false
        have hgp_eq : C1.evalGate e1 gp = C1.evalGate e0 gp := by
          have h1 : C1.evalGate e1 gp = cp := by
            rw [hA_eval_p1 e1 (by simp [e1, update]), hA_indep_p, hA_indep_b]; exact hcp
          have h0 : C1.evalGate e0 gp = cp :=
            evalGate_ctrl_var hmin.1 hgp huse_p e0 (by simp [e0, update, hctrl_p])
          rw [h1, h0]
        have hall := evalGate_eq_of_unique_gate_eq hmin.1 honly_p
          (fun y hy => by simp [e1, e0, update, hy]) hgp_eq
        apply hne
        rw [← hmin.2.1]
        simp only [Circuit.eval, Circuit.evalLit]
        have hwf2 := hmin.1.2
        cases ho : C1.out.wire with
        | const _ => rfl
        | var y =>
          have hyp : y ≠ p := fun h => hno_op (by rw [ho, h])
          simp [Circuit.evalWire, update, hyp]
        | gate j =>
          rw [ho] at hwf2; simp only [Circuit.evalWire]; rw [hall j hwf2]
      rw [hval]; cases cp <;> rfl
  -- Step 3: Find unique successor `sb > gb` of `gb`, and compress `C1|_{b=1}` by deleting `gb`, `gp`, `sb`
  rcases min_gate_live hmin hgb with ho | ⟨sb, hgb_lt_sb, hsb_lt, hsb_uses_gb⟩
  · exact (hno_ogb ho).elim
  let D0 := C1.substPartial (assign1 b true)
  have hD0wf : D0.WellFormed := C1.substPartial_wf hmin.1 (assign1 b true)
  have hD0ev : D0.eval = R := by
    rw [C1.substPartial_eval hmin.1 (assign1 b true), hmin.2.1, restrictPartial_assign1, hH_b1]
  let cb := (C1.gate gb).op.ctrlVal
  have hD0_gb : ∀ env, D0.evalGate env gb = D0.evalLit env (Lit.const cb) := by
    intro env
    rw [C1.substPartial_evalGate hmin.1 (assign1 b true) env gb hgb, Circuit.evalLit_const]
    exact evalGate_ctrl_var hmin.1 hgb huse_b _ (by simp [applyPartial, assign1, hctrl_b])
  -- 3a. Delete `gb` (constant `cb`) -> `D1`
  let D1 := inlineGate D0 gb (Lit.const cb)
  have hD1wf : D1.WellFormed := inlineGate_wf hD0wf hgb (r := Lit.const cb) trivial
  have hD1ev : D1.eval = R := by rw [inlineGate_eval hD0wf hgb (r := Lit.const cb) trivial hD0_gb, hD0ev]
  have hD1sz : D1.size = C1.size - 1 := rfl
  have hgp_D1 : gp < D1.size := by omega
  have hD1_gp_unused_g : ∀ j < D1.size, ¬ (D1.gate j).usesWire (.gate gp) := by
    intro j hj huse
    have hsu_lt : shiftUp gb j < C1.size := by simp only [shiftUp]; split <;> omega
    have hsu_ne : shiftUp gb j ≠ gb := by simp only [shiftUp]; split <;> omega
    have hnot_C1 : ¬ (C1.gate (shiftUp gb j)).usesWire (.gate gp) :=
      fun h => hsu_ne (honly_gp _ hsu_lt h)
    have haux : ∀ (l : Lit α), (inlineLit gb (Lit.const cb) (l.substPartial (assign1 b true))).wire = .gate gp →
        l.wire = .gate gp := by
      intro l hl
      cases hw : l.wire with
      | const _ => simp [Lit.substPartial, Wire.substPartial, inlineLit, hw] at hl
      | var x =>
        simp only [Lit.substPartial, Wire.substPartial, hw] at hl
        cases hx : assign1 b true x <;> simp [hx, inlineLit] at hl
      | gate m =>
        simp only [Lit.substPartial, Wire.substPartial, hw, inlineLit] at hl
        split at hl
        · simp [Lit.const, Lit.flip] at hl
        · next hne =>
          have hsd := Wire.gate.inj hl
          have : m = gp := by unfold shiftDown at hsd; split at hsd <;> omega
          rw [this]
    rcases huse with hl | hr
    · exact hnot_C1 (Or.inl (haux _ hl))
    · exact hnot_C1 (Or.inr (haux _ hr))
  have hD1_gp_unused_o : D1.out.wire ≠ .gate gp := by
    intro ho
    have haux : C1.out.wire = .gate gp := by
      cases hw : C1.out.wire with
      | const _ => simp [D1, D0, inlineGate, Circuit.substPartial, Lit.substPartial, Wire.substPartial, inlineLit, hw] at ho
      | var x =>
        simp only [D1, D0, inlineGate, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw] at ho
        cases hx : assign1 b true x <;> simp [hx, inlineLit] at ho
      | gate m =>
        simp only [D1, D0, inlineGate, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw, inlineLit] at ho
        split at ho
        · simp [Lit.const, Lit.flip] at ho
        · next hne =>
          have hsd := Wire.gate.inj ho
          have : m = gp := by unfold shiftDown at hsd; split at hsd <;> omega
          rw [this]
    exact hno_ogp haux
  -- 3b. Delete unused `gp` -> `D2`
  let D2 := inlineGate D1 gp (Lit.const false)
  have hD2wf : D2.WellFormed := inlineGate_wf hD1wf hgp_D1 (r := Lit.const false) trivial
  have hD2ev : D2.eval = R := by
    rw [inlineGate_eval_unused hD1wf hgp_D1 hD1_gp_unused_g hD1_gp_unused_o, hD1ev]
  have hD2sz : D2.size = C1.size - 2 := by simp only [D2, D1, D0, inlineGate, Circuit.substPartial]; omega
  -- 3c. Gate `sb2 := sb - 2` in `D2` still has a `.const` input -> delete it -> `C_R`
  let sb2 := sb - 2
  have hsb2_lt : sb2 < D2.size := by omega
  have hsb2_const : (∃ c, (D2.gate sb2).lhs.wire = .const c) ∨ (∃ c, (D2.gate sb2).rhs.wire = .const c) := by
    have hsu1 : shiftUp gp sb2 = sb - 1 := by simp only [shiftUp, sb2]; split <;> omega
    have hsu2 : shiftUp gb (sb - 1) = sb := by simp only [shiftUp]; split <;> omega
    have hgate : D2.gate sb2 =
        ⟨(C1.gate sb).op,
         inlineLit gp (Lit.const false) (inlineLit gb (Lit.const cb) ((C1.gate sb).lhs.substPartial (assign1 b true))),
         inlineLit gp (Lit.const false) (inlineLit gb (Lit.const cb) ((C1.gate sb).rhs.substPartial (assign1 b true)))⟩ := by
      simp only [D2, D1, D0, inlineGate, Circuit.substPartial, Gate.substPartial, hsu1, hsu2]
    rw [hgate]
    rcases hsb_uses_gb with hl | hr
    · left; refine ⟨cb, ?_⟩
      simp [Lit.substPartial, Wire.substPartial, hl, inlineLit, Lit.const, Lit.flip]
    · right; refine ⟨cb, ?_⟩
      simp [Lit.substPartial, Wire.substPartial, hr, inlineLit, Lit.const, Lit.flip]
  rcases reducible_of_const_input hD2wf hsb2_lt hsb2_const with ⟨r_sb2, hr_lt, hr_eq⟩
  let C_R := inlineGate D2 sb2 r_sb2
  have hCRwf : C_R.WellFormed := inlineGate_wf hD2wf hsb2_lt hr_lt
  have hCRev : C_R.eval = R := by rw [inlineGate_eval hD2wf hsb2_lt hr_lt hr_eq, hD2ev]
  have hCRsz : C_R.size = B0 - 2 := by simp only [C_R, inlineGate]; omega
  have hCRmin : IsMinCircuit C_R R :=
    ⟨hCRwf, hCRev, fun C' hwf' hev' => by rw [hCRsz]; exact hlb_R C' hwf' hev'⟩
  have hA_lt_CR : A.wire.lt C_R.size := by
    have : gp ≤ C_R.size := by omega
    exact wire_lt_mono hA_lt_gp this
  -- Show `C_R.evalLit env A = C1.evalLit env A` for every `env`!
  have hA_pres : ∀ env, C_R.evalLit env A = C1.evalLit env A := by
    intro env
    simp only [Circuit.evalLit, A]
    congr 1
    cases hw : A_lit.wire with
    | const _ => rfl
    | var _ => rfl
    | gate a =>
      rw [hw] at hA_lt_gp
      have ha_gp : a < gp := hA_lt_gp
      have ha_sb2 : a < sb2 := by omega
      have ha_gb : a < gb := by omega
      have hsu_sb2 : shiftUp sb2 a = a := by simp [shiftUp, ha_sb2]
      have hsu_gp : shiftUp gp a = a := by simp [shiftUp, ha_gp]
      have hsu_gb : shiftUp gb a = a := by simp [shiftUp, ha_gb]
      simp only [Circuit.evalWire]
      rw [inlineGate_evalGate hD2wf hsb2_lt hr_lt env (hr_eq env) a (by omega), hsu_sb2,
          inlineGate_evalGate_unused hD1wf hgp_D1 hD1_gp_unused_g env a (by omega), hsu_gp,
          inlineGate_evalGate hD0wf hgb (r := Lit.const cb) trivial env (hD0_gb env) a
            (by simp only [D0, Circuit.substPartial]; omega), hsu_gb,
          C1.substPartial_evalGate hmin.1 (assign1 b true) env a (by omega)]
      have hupd : applyPartial (assign1 b true) env = update env b true := by
        funext y; by_cases h : y = b <;> simp [applyPartial, assign1, update, h]
      rw [hupd]
      exact evalGate_indep_lt hmin.1 honly_b env true a ha_gb (by omega)
  exact ⟨C_R, A, hCRmin, hCRsz, hA_lt_CR, fun env hR => by rw [hA_pres env]; exact hA_spec env hR⟩

/-! ### Steps 4–5: Contradict `(C_R, A)` via the 6 Witness Vectors -/

theorem no_matching_wire_circuit {V : Type} [DecidableEq V]
    {R A_spec : BoolFn V} {rk xuk : V} (hne_rx : rk ≠ xuk)
    {C_R : Circuit V} {A : Lit V} {M : Nat} (hM : 3 ≤ M)
    (hmin : IsMinCircuit C_R R) (hsz : C_R.size = M) (hA_lt : A.wire.lt C_R.size)
    (hA_spec : ∀ env, R env = true → C_R.evalLit env A = A_spec env)
    (hdep_rk : DependsOn R rk) (hdep_xuk : DependsOn R xuk)
    (hnc_r0 : NonConst (restrictFn R rk false)) (hlb_r0 : FcLB (restrictFn R rk false) (M - 1))
    (hnc_r1 : NonConst (restrictFn R rk true)) (hlb_r1 : FcLB (restrictFn R rk true) (M - 3))
    (hind_r1 : ∀ c, restrictPartial R (assign2 rk true xuk c) = restrictFn R rk true)
    -- Witness vectors `α, β, β', z2', z3', γ`
    (α β β' z2' z3' γ : V → Bool)
    (hα_rx : α rk = false ∧ α xuk = true)
    (hα_R : R α = true ∧ R (update α rk true) = true)
    (hα_A : A_spec α = false ∧ A_spec (update α rk true) = true)
    (hβ_rx : β rk = false ∧ β xuk = false)
    (hβ_R : R β = false ∧ R (update β rk true) = true)
    (hβ'_eq : β' = update β xuk true)
    (hβ'_R : R β' = true ∧ R (update β' rk true) = true)
    (hβ'_A : A_spec β' = false ∧ A_spec (update β' rk true) = true)
    (hz2_rx : z2' rk = false)
    (hz2_R : R z2' = false ∧ R (update z2' rk true) = true)
    (hz3_eq : z3' = update z2' xuk true)
    (hz3_R : R z3' = true ∧ A_spec z3' = true)
    (hγ_rx : γ rk = false ∧ γ xuk = false)
    (hγ_R : R γ = true ∧ R (update γ rk true) = true)
    (hγ_A : A_spec γ = false ∧ A_spec (update γ rk true) = true) : False := by
  -- Step 4a: `fo(rk) = 1` into `q1` with `ctrl(q1, rk) = true`
  rcases fanout1_of_restrict_lb hmin (need := M + 1) (by omega) hdep_rk
    (a := true) (by simpa using hnc_r0) (by simpa using hlb_r0) with
    ⟨q1, hq1, hfo_rk, hno_ork, huse_rk, hctrl_rk⟩
  have honly_rk : ∀ j < C_R.size, (C_R.gate j).usesWire (.var rk) → j = q1 :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hq1 hu huse_rk
  have hW1_props := evalGate_nonctrl_var hmin.1 hq1 huse_rk (min_distinct_inputs hmin hq1)
  let W1 : Lit V := if (C_R.gate q1).lhs.wire = .var rk then (C_R.gate q1).rhs else (C_R.gate q1).lhs
  have hW1_lt : W1.wire.lt q1 := hW1_props.1
  have hW1_ne_rk : W1.wire ≠ .var rk := hW1_props.2.1
  let cq1 : Bool := (C_R.gate q1).op.ctrlVal
  have hq1_r0 : ∀ env, env rk = false → C_R.evalGate env q1 = C_R.evalLit env W1 :=
    fun env hr0 => hW1_props.2.2 env (by rw [hctrl_rk]; exact hr0)
  have hq1_r1 : ∀ env, env rk = true → C_R.evalGate env q1 = cq1 :=
    fun env hr1 => evalGate_ctrl_var hmin.1 hq1 huse_rk env (by rw [hctrl_rk]; exact hr1)
  -- Helper: if flipping `rk` from `false` to `true` flips either `R` or `A`, then `W1(env) = !cq1`
  have hW1_of_R_flip : ∀ env, env rk = false → R env ≠ R (update env rk true) →
      C_R.evalLit env W1 = !cq1 := by
    intro env hr0 hne
    apply Classical.byContradiction; intro hne'
    have hcq : C_R.evalLit env W1 = cq1 := bool_eq_of_ne_not hne'
    have hq1_eq : C_R.evalGate env q1 = C_R.evalGate (update env rk true) q1 := by
      rw [hq1_r0 env hr0, hcq, hq1_r1 _ (by simp [update])]
    have hall := evalGate_eq_of_unique_gate_eq hmin.1 honly_rk
      (fun y hy => by simp [update, hy]) hq1_eq
    apply hne; rw [← hmin.2.1]; simp only [Circuit.eval, Circuit.evalLit]
    have hwf2 := hmin.1.2
    cases ho : C_R.out.wire with
    | const _ => rfl
    | var y => have hy : y ≠ rk := fun h => hno_ork (by rw [ho, h]); simp [Circuit.evalWire, update, hy]
    | gate j => rw [ho] at hwf2; simp only [Circuit.evalWire]; rw [hall j hwf2]
  have hA_ne_rk : A.wire ≠ .var rk := by
    intro h
    have h1 := hA_spec α hα_R.1
    have h2 := hA_spec z3' hz3_R.1
    have hz3_rk : z3' rk = false := by rw [hz3_eq, update_other z2' hne_rx, hz2_rx]
    simp only [Circuit.evalLit, h, Circuit.evalWire, hα_rx.1, hz3_rk, hα_A.1, hz3_R.2] at h1 h2
    have := h1.symm.trans h2; cases this
  have hW1_of_A_flip : ∀ env, env rk = false →
      R env = true → R (update env rk true) = true →
      A_spec env ≠ A_spec (update env rk true) →
      C_R.evalLit env W1 = !cq1 := by
    intro env hr0 hR0 hR1 hne
    apply Classical.byContradiction; intro hne'
    have hcq : C_R.evalLit env W1 = cq1 := bool_eq_of_ne_not hne'
    have hq1_eq : C_R.evalGate env q1 = C_R.evalGate (update env rk true) q1 := by
      rw [hq1_r0 env hr0, hcq, hq1_r1 _ (by simp [update])]
    have hall := evalGate_eq_of_unique_gate_eq hmin.1 honly_rk
      (fun y hy => by simp [update, hy]) hq1_eq
    apply hne; rw [← hA_spec env hR0, ← hA_spec _ hR1]
    simp only [Circuit.evalLit]
    cases hw : A.wire with
    | const _ => rfl
    | var y =>
      have hy : y ≠ rk := fun h => hA_ne_rk (by rw [hw, h])
      simp [Circuit.evalWire, update, hy]
    | gate j =>
      rw [hw] at hA_lt; simp only [Circuit.evalWire]; rw [hall j hA_lt]
  have hW1_α : C_R.evalLit α W1 = !cq1 :=
    hW1_of_A_flip α hα_rx.1 hα_R.1 hα_R.2 (by rw [hα_A.1, hα_A.2]; decide)
  have hW1_β : C_R.evalLit β W1 = !cq1 :=
    hW1_of_R_flip β hβ_rx.1 (by rw [hβ_R.1, hβ_R.2]; decide)
  have hW1_β' : C_R.evalLit β' W1 = !cq1 :=
    hW1_of_A_flip β' (by rw [hβ'_eq, update_other β hne_rx, hβ_rx.1]) hβ'_R.1 hβ'_R.2
      (by rw [hβ'_A.1, hβ'_A.2]; decide)
  have hW1_z2 : C_R.evalLit z2' W1 = !cq1 :=
    hW1_of_R_flip z2' hz2_rx (by rw [hz2_R.1, hz2_R.2]; decide)
  -- `q1` does NOT use `xuk`
  have hW1_ne_xuk : W1.wire ≠ .var xuk := by
    intro h
    have h1 := hW1_α; have h2 := hW1_β
    simp only [Circuit.evalLit, h, Circuit.evalWire, hα_rx.2, hβ_rx.2] at h1 h2
    have h12 := h1.trans h2.symm
    cases W1.neg <;> simp at h12
  have hq1_not_xuk : ¬ (C_R.gate q1).usesWire (.var xuk) := by
    intro hu
    by_cases hl : (C_R.gate q1).lhs.wire = .var rk
    · rcases hu with h | h
      · exact hne_rx (Wire.var.inj (hl.symm.trans h))
      · exact hW1_ne_xuk (by simp only [W1, hl, ite_true]; exact h)
    · have hr : (C_R.gate q1).rhs.wire = .var rk := by rcases huse_rk with h | h; exact (hl h).elim; exact h
      rcases hu with h | h
      · exact hW1_ne_xuk (by simp only [W1, hl, ite_false]; exact h)
      · exact hne_rx (Wire.var.inj (hr.symm.trans h))
  -- Step 5a: Prove `fo(xuk) = 1` into some `qx ≠ q1` via `master_wire_count_lb` on `σ0 = (rk=1, xuk=0)`!
  have hno_ox : C_R.out.wire ≠ .var xuk := min_out_ne_var hmin (by omega) xuk
  have hex_qx : ∃ qx < C_R.size, (C_R.gate qx).usesWire (.var xuk) :=
    Classical.byContradiction fun hno =>
      not_dependsOn_of_not_used hmin.1 (fun j hj hu => hno ⟨j, hj, hu⟩) hno_ox
        (by rw [hmin.2.1]; exact hdep_xuk)
  rcases hex_qx with ⟨qx, hqx, huse_x⟩
  have hfo_x_ge1 : 1 ≤ fanout C_R (.var xuk) := fanout_pos_of_uses hqx huse_x
  have hfo_x_eq1 : fanout C_R (.var xuk) = 1 := by
    let σ0 := assign2 rk true xuk false
    have hcg1 : constUnder C_R σ0 q1 = true :=
      constUnder_of_ctrl_var hmin.1 σ0 hq1 huse_rk (by simp [σ0, assign2, hctrl_rk])
    rcases exists_min_true (countTrue_pos_of_true hq1 hcg1) with ⟨k0, hk0, hck0, hmin_k0⟩
    have hno_both : ¬ ((∃ x, (C_R.gate k0).lhs.wire = .var x ∧ (σ0 x).isSome) ∧
                       (∃ y, (C_R.gate k0).rhs.wire = .var y ∧ (σ0 y).isSome)) := by
      rintro ⟨⟨x, hxl, hsx⟩, ⟨y, hyr, hsy⟩⟩
      have hx : x = rk ∨ x = xuk := by
        by_cases h1 : x = rk; exact Or.inl h1
        by_cases h2 : x = xuk; exact Or.inr h2
        simp [σ0, assign2, h1, h2] at hsx
      have hy : y = rk ∨ y = xuk := by
        by_cases h1 : y = rk; exact Or.inl h1
        by_cases h2 : y = xuk; exact Or.inr h2
        simp [σ0, assign2, h1, h2] at hsy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact min_distinct_inputs hmin hk0 (by rw [hxl, hyr])
      · have heq := honly_rk k0 hk0 (Or.inl hxl); subst heq; exact hq1_not_xuk (Or.inr hyr)
      · have heq := honly_rk k0 hk0 (Or.inr hyr); subst heq; exact hq1_not_xuk (Or.inl hxl)
      · exact min_distinct_inputs hmin hk0 (by rw [hxl, hyr])
    have hsl0 := min_constUnder_slack_pos hmin σ0 hk0 hmin_k0 hno_both
    have hsum_sl := sumNat_ge_of_elem
      (f := fun u => if constUnder C_R σ0 u then slackUnder C_R σ0 u else 0) hk0
    simp only [hck0, ite_true] at hsum_sl
    have hwc := master_wire_count_lb hmin σ0
      (by rw [hind_r1 false]; exact hnc_r1) [rk, xuk] (by simp [hne_rx])
      (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [σ0, assign2, Ne.symm hne_rx])
      (by rw [hind_r1 false]; exact hlb_r1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfo_rk] at hwc
    omega
  have honly_x : ∀ j < C_R.size, (C_R.gate j).usesWire (.var xuk) → j = qx :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hqx hu huse_x
  have hq1_ne_qx : q1 ≠ qx := fun h => hq1_not_xuk (h ▸ huse_x)
  -- Step 5b: Apply `f1_pair_chain_of_budget3` with `(rk = true, xuk = cx)`!
  let cx := (C_R.gate qx).ctrlOfWire (.var xuk)
  have hchain := f1_pair_chain_of_budget3 hmin hne_rx hq1 hqx hq1_ne_qx
    hfo_rk huse_rk hctrl_rk hfo_x_eq1 huse_x rfl
    (by rw [hind_r1 cx]; exact hnc_r1) (by rw [hind_r1 cx]; exact hlb_r1) (by omega)
  rcases hchain with ⟨_, hfo_q1, hno_oq1, hfo_qx, hno_oqx, hord⟩
  rcases hord with ⟨hq1_lt_qx, hqx_uses_q1⟩ | ⟨hqx_lt_q1, hq1_uses_qx⟩
  · -- Case 1: `q1 < qx`, `qx` uses `q1`, `fo(q1) = 1` into `qx`, `fo(xuk) = 1` into `qx`
    have honly_q1 : ∀ j < C_R.size, (C_R.gate j).usesWire (.gate q1) → j = qx :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hqx hu hqx_uses_q1
    by_cases hAq1 : A.wire = .gate q1
    · -- Subcase `A.wire = .gate q1`: `A.neg = !cq1` from `α ∪ {rk=1}`, then `z3'` forces `W1(z3') = cq1`,
      -- contradicting `W1(z2') = !cq1` because `W1.wire.lt q1 < qx` is independent of `xuk`!
      have hA_neg : A.neg = !cq1 := by
        have h := hA_spec (update α rk true) hα_R.2
        rw [hα_A.2] at h
        simp only [Circuit.evalLit, hAq1, Circuit.evalWire] at h
        rw [hq1_r1 _ (by simp [update])] at h
        exact bool_neg_of_xor_true h
      have hW1_z3 : C_R.evalLit z3' W1 = cq1 := by
        have h := hA_spec z3' hz3_R.1
        rw [hz3_R.2] at h
        have hz3_rk : z3' rk = false := by rw [hz3_eq, update_other z2' hne_rx, hz2_rx]
        simp only [Circuit.evalLit, hAq1, Circuit.evalWire] at h
        rw [hq1_r0 z3' hz3_rk, hA_neg] at h
        exact bool_val_of_xor_not_true h
      have hW1_eq : C_R.evalLit z3' W1 = C_R.evalLit z2' W1 := by
        rw [hz3_eq]
        exact evalLit_indep_lt hmin.1 hqx honly_x
          (wire_lt_mono hW1_lt (Nat.le_of_lt hq1_lt_qx)) hW1_ne_xuk z2' true
      rw [hW1_z3, hW1_z2] at hW1_eq
      cases cq1 <;> simp at hW1_eq
    · -- Subcase `A.wire ≠ .gate q1`: barrier at `qx` kills `α` (if `cx = true`) or `γ` (if `cx = false`)!
      have hbarrier : ∀ env, env xuk = cx → R env = true → R (update env rk true) = true →
          A_spec env = A_spec (update env rk true) := by
        intro env hxc hR0 hR1
        have hqx_eq : C_R.evalGate env qx = C_R.evalGate (update env rk true) qx := by
          have h0 := evalGate_ctrl_var hmin.1 hqx huse_x env hxc
          have h1 := evalGate_ctrl_var hmin.1 hqx huse_x (update env rk true)
            (by rw [update_other env (Ne.symm hne_rx), hxc])
          rw [h0, h1]
        have hall := evalGate_eq_of_chain_eq hmin.1 honly_rk honly_q1
          (fun y hy => by simp [update, hy]) hqx_eq
        rw [← hA_spec env hR0, ← hA_spec _ hR1]
        simp only [Circuit.evalLit]
        cases hw : A.wire with
        | const _ => rfl
        | var y =>
          have hy : y ≠ rk := fun h => hA_ne_rk (by rw [hw, h])
          simp [Circuit.evalWire, update, hy]
        | gate j =>
          rw [hw] at hA_lt
          have hj1 : j ≠ q1 := fun h => hAq1 (by rw [hw, h])
          simp only [Circuit.evalWire]
          rw [hall j hA_lt hj1]
      cases hcx : cx
      · have := hbarrier γ (by rw [hγ_rx.2, hcx]) hγ_R.1 hγ_R.2
        rw [hγ_A.1, hγ_A.2] at this; cases this
      · have := hbarrier α (by rw [hα_rx.2, hcx]) hα_R.1 hα_R.2
        rw [hα_A.1, hα_A.2] at this; cases this
  · -- Case 2: `qx < q1`, `q1` uses `qx`, `fo(qx) = 1` into `q1` -> `β` vs `β'` contradiction!
    have honly_qx : ∀ j < C_R.size, (C_R.gate j).usesWire (.gate qx) → j = q1 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hq1 hu hq1_uses_qx
    have hq1_eq : C_R.evalGate β q1 = C_R.evalGate β' q1 := by
      have hβ'_rk : β' rk = false := by rw [hβ'_eq, update_other β hne_rx, hβ_rx.1]
      rw [hq1_r0 β hβ_rx.1, hq1_r0 β' hβ'_rk, hW1_β, hW1_β']
    have hall := evalGate_eq_of_chain_eq hmin.1 honly_x honly_qx
      (fun y hy => by rw [hβ'_eq, update_other β hy]) hq1_eq
    have hReq : R β = R β' := by
      rw [← hmin.2.1]; simp only [Circuit.eval, Circuit.evalLit]
      have hwf2 := hmin.1.2
      cases ho : C_R.out.wire with
      | const _ => rfl
      | var y =>
        have hy : y ≠ xuk := fun h => hno_ox (by rw [ho, h])
        simp [Circuit.evalWire, hβ'_eq, update_other β hy]
      | gate j =>
        rw [ho] at hwf2
        have hjx : j ≠ qx := fun h => hno_oqx (by rw [ho, h])
        simp only [Circuit.evalWire]
        rw [hall j hwf2 hjx]
    rw [hβ_R.1, hβ'_R.1] at hReq
    cases hReq

/-! ### Lemma 3 (`B(P_{j+2}) ≥ 7*(j+2) - 2 = 7*j + 12`) -/

theorem lemma3_step (j : Nat)
    (hF : FcLB (Fk (j + 1)) (7 * j + 2))
    (hP : FcLB (Pk (j + 1)) (7 * j + 5))
    (hFk0 : FcLB (restrictFn (Fk (j + 2)) (.xv (j + 2)) false) (7 * j + 8))
    (hFk : FcLB (Fk (j + 2)) (7 * j + 9)) :
    FcLB (Pk (j + 2)) (7 * j + 12) := by
  have Lind : ∀ (x : LV) (c : Bool) (env : LV → Bool) (eu ev : Bool), ¬ inL (j + 1) x →
      L (j + 1) (update env x c) eu ev = L (j + 1) env eu ev :=
    fun x c env eu ev h => L_update_indep (j + 1) env x c eu ev h
  have L_envS : ∀ (eu ev : Bool), L (j + 1) envS eu ev = true :=
    fun eu ev => L_true (j + 1) envS eu ev (fun i _ _ => envS_sw i)
  let Re : BoolFn LV := fun env =>
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) &&
    (env (.xu (j + 2)) || env (.r (j + 2)) || env (.t (j + 1)))
  let He : BoolFn LV := fun env =>
    Re env && (env (.r (j + 2)) || env (.b (j + 1)) || env .ep) && (env .xp || env .ep)
  let A_spec : BoolFn LV := fun env => env (.r (j + 2)) || env (.b (j + 1))
  -- Exact identity `restrictFn (Pk (j + 2)) (.xv (j + 2)) false = He`
  have hH_eq : restrictFn (Pk (j + 2)) (.xv (j + 2)) false = He := by
    funext env
    simp only [restrictFn, Pk, He, Re]
    rw [L_succ (j + 1)]
    simp only [tv, bv]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  -- Step 1: Bounds on `He` and `Re`
  have hHp1 : restrictFn He .xp true = fun env =>
      Re env && (env (.r (j + 2)) || env (.b (j + 1)) || env .ep) := by
    funext env; simp only [restrictFn, He, Re]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hHb0 : restrictFn He .ep false = fun env =>
      Re env && (env (.r (j + 2)) || env (.b (j + 1))) && env .xp := by
    funext env; simp only [restrictFn, He, Re]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hHb1 : restrictFn He .ep true = Re := by
    funext env; simp only [restrictFn, He, Re]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hHp0 : restrictFn He .xp false = fun env => Re env && env .ep := by
    funext env; simp only [restrictFn, He]
    have hR : Re (update env .xp false) = Re env := by
      simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
    rw [hR]
    simp only [update, ite_true, reduceCtorEq, ite_false]
    cases Re env <;> cases env (.r (j + 2)) <;> cases env (.b (j + 1)) <;> cases env .ep <;> rfl
  have hHp0b1 : restrictPartial He (assign2 .xp false .ep true) = Re := by
    rw [restrictPartial_assign2 He (by decide), hHp0]
    funext env; simp only [restrictFn, Re]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hlb_p1 : FcLB (restrictFn He .xp true) (7 * j + 9) := by
    rw [hHp1]
    refine fcLB_of_mapVars (fun v => if v = .ep then .xv (j + 2) else v) ?_ hFk
    intro env
    simp only [Fk, Re, ite_true, reduceCtorEq, ite_false]
    rw [L_succ (j + 1)]
    simp only [tv, bv]
    rw [L_congr (j + 1) _ env _ _ (fun v hv => by
      have : v ≠ .ep := by intro h; subst h; simp [inL] at hv
      simp [this])]
    cases L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) <;>
      cases env (.xu (j + 2)) <;> cases env (.r (j + 2)) <;>
      cases env (.t (j + 1)) <;> cases env (.b (j + 1)) <;> cases env (.xv (j + 2)) <;> rfl
  have hlb_b0 : FcLB (restrictFn He .ep false) (7 * j + 9) := by
    rw [hHb0]
    have hFk0_eq : restrictFn (fun env => Re env && (env (.r (j + 2)) || env (.b (j + 1))) && env .xp) .xp true =
        restrictFn (Fk (j + 2)) (.xv (j + 2)) false := by
      funext env; simp only [restrictFn, Fk, Re]
      rw [L_succ (j + 1)]; simp only [tv, bv]
      rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update]
    refine pin1_add (x := .xp) (a := true) ?_ ?_ (by rw [hFk0_eq]; exact hFk0)
    · refine ⟨update envS (.r (j + 2)) true, ?_⟩
      simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
        Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · rw [hFk0_eq]
      refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
      · simp only [restrictFn, Fk]; rw [L_succ (j + 1)]; simp only [tv, bv]
        rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · simp only [restrictFn, Fk]; rw [L_succ (j + 1)]; simp only [tv, bv]
        rw [Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
  -- `FcLB (restrictFn Re (.r (j+2)) false) (7*j + 6)` and `FcLB Re (7*j + 7)`
  let R_r0 : BoolFn LV := fun env =>
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) && (env (.xu (j + 2)) || env (.t (j + 1)))
  let R_r0b0 : BoolFn LV := fun env =>
    L (j + 1) env (env (.t (j + 1))) false && (env (.xu (j + 2)) || env (.t (j + 1)))
  have hRr0_eq : restrictFn Re (.r (j + 2)) false = R_r0 := by
    funext env; simp only [restrictFn, Re, R_r0]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hRr0b0_eq : restrictFn R_r0 (.b (j + 1)) false = R_r0b0 := by
    funext env; simp only [restrictFn, R_r0, R_r0b0]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hlb_r0b0 : FcLB R_r0b0 (7 * j + 5) := by
    refine fcLB_of_mapVars
      (fun v => if v = .t (j + 1) then .ep else if v = .xu (j + 2) then .xp else refl v) ?_ hP
    intro env
    simp only [R_r0b0, Pk, ite_true, reduceCtorEq, ite_false]
    rw [L_congr (j + 1) _ (fun v => env (refl v)) _ _ (fun v hv => by
      have h1 : v ≠ .t (j + 1) := by intro h; subst h; simp [inL] at hv <;> omega
      have h2 : v ≠ .xu (j + 2) := by intro h; subst h; simp [inL] at hv <;> omega
      simp [h1, h2]), L_refl]
  have hnc_r0b0 : NonConst R_r0b0 := by
    refine nonConst_of_vals envS (update envS (.xu (j + 2)) false) ?_ ?_
    · simp [R_r0b0, envS, L_envS]
    · simp only [R_r0b0]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
  have hlb_Rr0 : FcLB (restrictFn Re (.r (j + 2)) false) (7 * j + 6) := by
    rw [hRr0_eq]
    refine pin1_add (x := .b (j + 1)) (a := false) ?_ (by rw [hRr0b0_eq]; exact hnc_r0b0)
      (by rw [hRr0b0_eq]; exact hlb_r0b0)
    refine ⟨update envS (.xv (j + 1)) false, ?_⟩
    simp only [R_r0]
    rw [L_succ j, L_succ j,
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
    cases j <;> simp [tv, bv, update, envS]
  have hnc_Rr0 : NonConst (restrictFn Re (.r (j + 2)) false) := by
    rw [hRr0_eq]
    refine nonConst_of_vals envS (update envS (.xu (j + 2)) false) ?_ ?_
    · simp [R_r0, envS, L_envS]
    · simp only [R_r0]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
  have hdep_Re_r : DependsOn Re (.r (j + 2)) := by
    refine ⟨update envS (.xu (j + 2)) false, ?_⟩
    simp only [Re]
    rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
      Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
    simp [update, envS, L_envS]
  have hlb_R : FcLB Re (7 * j + 7) := pin1_add hdep_Re_r hnc_Rr0 hlb_Rr0
  have hnc_R : NonConst Re := by
    refine nonConst_of_vals envS (update envS (.xu (j + 2)) false) ?_ ?_
    · simp [Re, envS, L_envS]
    · simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
  -- `FcLB (restrictFn Re (.r (j+2)) true) (7*j + 4)`
  let R_r1 : BoolFn LV := fun env => L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1)))
  let R_r1t0 : BoolFn LV := fun env => L (j + 1) env false (env (.b (j + 1)))
  have hRr1_eq : restrictFn Re (.r (j + 2)) true = R_r1 := by
    funext env; simp only [restrictFn, Re, R_r1]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hRr1t0_eq : restrictFn R_r1 (.t (j + 1)) false = R_r1t0 := by
    funext env; simp only [restrictFn, R_r1, R_r1t0]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hRr1t0b0_eq : restrictFn R_r1t0 (.b (j + 1)) false = Fk (j + 1) := by
    funext env; simp only [restrictFn, R_r1t0, Fk]
    rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
  have hnc_Fk1 : NonConst (Fk (j + 1)) := by
    refine nonConst_of_vals envS (update envS (.xv (j + 1)) false) ?_ ?_
    · simp [Fk, L_envS]
    · simp only [Fk]; rw [L_succ j,
        L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
  have hlb_Rr1t0 : FcLB R_r1t0 (7 * j + 3) := by
    refine pin1_add (x := .b (j + 1)) (a := false) ?_ (by rw [hRr1t0b0_eq]; exact hnc_Fk1)
      (by rw [hRr1t0b0_eq]; exact hF)
    refine ⟨update envS (.xv (j + 1)) false, ?_⟩
    simp only [R_r1t0]
    rw [L_succ j, L_succ j,
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
    cases j <;> simp [tv, bv, update, envS]
  have hnc_Rr1t0 : NonConst R_r1t0 := by
    refine nonConst_of_vals envS (update envS (.xv (j + 1)) false) ?_ ?_
    · simp [R_r1t0, L_envS]
    · simp only [R_r1t0]; rw [L_succ j,
        L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
  have hlb_Rr1 : FcLB (restrictFn Re (.r (j + 2)) true) (7 * j + 4) := by
    rw [hRr1_eq]
    refine pin1_add (x := .t (j + 1)) (a := false) ?_ (by rw [hRr1t0_eq]; exact hnc_Rr1t0)
      (by rw [hRr1t0_eq]; exact hlb_Rr1t0)
    refine ⟨update envS (.xu (j + 1)) false, ?_⟩
    simp only [R_r1]
    rw [L_succ j, L_succ j,
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
    cases j <;> simp [tv, bv, update, envS]
  have hnc_Rr1 : NonConst (restrictFn Re (.r (j + 2)) true) := by
    rw [hRr1_eq]
    refine nonConst_of_vals envS (update envS (.xu (j + 1)) false) ?_ ?_
    · simp [R_r1, L_envS]
    · simp only [R_r1]; rw [L_succ j,
        L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
  -- Prove `FcLB He (7 * j + 11)` by combining `extract_pendant_circuit` and `no_matching_wire_circuit`
  have hlb_He : FcLB He (7 * j + 11) := by
    apply Classical.byContradiction
    intro hnot
    have hRe_ind_p : ∀ env c, Re (update env .xp c) = Re env := by
      intro env c; simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
    have hRe_ind_b : ∀ env c, Re (update env .ep c) = Re env := by
      intro env c; simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update]
    have ⟨C_R, A, hCRmin, hCRsz, hA_lt, hA_spec⟩ :=
      extract_pendant_circuit (H := He) (R := Re) (A_spec := A_spec) (p := .xp) (b := .ep)
        (by decide) (B0 := 7 * j + 9) (by omega)
        (by refine ⟨update envS (.r (j + 2)) true, ?_⟩
            simp only [He, Re]
            rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
              Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
            simp [update, envS, L_envS])
        (by refine ⟨envS, ?_⟩
            simp only [He, Re]
            rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
            simp [update, envS, L_envS])
        (by rw [hHp1]
            refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
            · simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
            · simp [Re, envS, L_envS])
        hlb_p1
        (by rw [hHb0]
            refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
            · simp only [Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
            · simp [Re, envS, L_envS])
        hlb_b0
        (by rw [hHp0]; refine ⟨envS, ?_⟩
            dsimp only; rw [hRe_ind_b, hRe_ind_b]; simp [Re, update, envS, L_envS])
        hHb1 hHp0b1 hnc_R (by simpa using hlb_R)
        (fun env hR hAt => by
          simp only [He, hRe_ind_p, hRe_ind_b, hR, update, ite_true, reduceCtorEq, ite_false]
          simp only [A_spec] at hAt; simp [hAt])
        (fun env hR hAf => by
          simp only [He, hRe_ind_b, hRe_ind_p, hR, update, ite_true, reduceCtorEq, ite_false]
          simp only [A_spec, Bool.or_eq_false_iff] at hAf; simp [hAf.1, hAf.2])
        hnot
    -- Now invoke `no_matching_wire_circuit` with our 6 explicit witness assignments!
    let α : LV → Bool := envS
    let β : LV → Bool := update envS (.xu (j + 2)) false
    let β' : LV → Bool := update β (.xu (j + 2)) true
    let z2' : LV → Bool := update β (.b (j + 1)) true
    let z3' : LV → Bool := update z2' (.xu (j + 2)) true
    let γ : LV → Bool := update β (.t (j + 1)) true
    have hRe_ind_x : ∀ env c, L (j + 1) (update env (.xu (j + 2)) c) = L (j + 1) env := by
      intro env c; funext eu ev; exact Lind _ _ _ _ _ (by simp [inL])
    have hRe_ind_r : ∀ env c, L (j + 1) (update env (.r (j + 2)) c) = L (j + 1) env := by
      intro env c; funext eu ev; exact Lind _ _ _ _ _ (by simp [inL])
    have hRe_ind_b1 : ∀ env c, L (j + 1) (update env (.b (j + 1)) c) = L (j + 1) env := by
      intro env c; funext eu ev; exact Lind _ _ _ _ _ (by simp [inL])
    have hRe_ind_t1 : ∀ env c, L (j + 1) (update env (.t (j + 1)) c) = L (j + 1) env := by
      intro env c; funext eu ev; exact Lind _ _ _ _ _ (by simp [inL])
    exact no_matching_wire_circuit (R := Re) (A_spec := A_spec)
      (rk := .r (j + 2)) (xuk := .xu (j + 2)) (by simp)
      (M := 7 * j + 7) (by omega) hCRmin (by omega) hA_lt hA_spec
      hdep_Re_r
      (by refine ⟨envS, ?_⟩
          simp only [Re, hRe_ind_x]; simp [update, envS, L_envS])
      hnc_Rr0 (by simpa using hlb_Rr0)
      hnc_Rr1 (by simpa using hlb_Rr1)
      (fun c => by
        rw [restrictPartial_assign2 Re (by simp), hRr1_eq]
        funext env; simp only [restrictFn, R_r1, hRe_ind_x]; simp [update])
      α β β' z2' z3' γ
      (by simp [α, envS])
      (by constructor
          · simp [Re, α, envS, L_envS]
          · simp [Re, α, hRe_ind_r, update, envS, L_envS])
      (by simp [A_spec, α, update, envS])
      (by simp [β, update, envS])
      (by constructor
          · simp [Re, β, hRe_ind_x, update, envS, L_envS]
          · simp [Re, β, hRe_ind_r, hRe_ind_x, update, envS, L_envS])
      rfl
      (by constructor
          · simp [Re, β', β, hRe_ind_x, update, envS, L_envS]
          · simp [Re, β', β, hRe_ind_r, hRe_ind_x, update, envS, L_envS])
      (by simp [A_spec, β', β, update, envS])
      (by simp [z2', β, update, envS])
      (by constructor
          · simp [Re, z2', β, hRe_ind_b1, hRe_ind_x, update, envS, L_envS]
          · simp [Re, z2', β, hRe_ind_r, hRe_ind_b1, hRe_ind_x, update, envS, L_envS])
      rfl
      (by constructor
          · simp [Re, z3', z2', β, hRe_ind_x, hRe_ind_b1, update, envS, L_envS]
          · simp [A_spec, z3', z2', β, update, envS])
      (by simp [γ, β, update, envS])
      (by constructor
          · simp [Re, γ, β, hRe_ind_t1, hRe_ind_x, update, envS, L_envS]
          · simp [Re, γ, β, hRe_ind_r, hRe_ind_t1, hRe_ind_x, update, envS, L_envS])
      (by simp [A_spec, γ, β, update, envS])
  -- Finally, `PIN_1(x_{v_k} = false)` on `Pk (j + 2)` gives `7 * j + 12`!
  refine pin1_add (x := .xv (j + 2)) (a := false) ?_ ?_ (by rw [hH_eq]; exact hlb_He)
  · refine ⟨envS, ?_⟩
    simp only [Pk]
    rw [L_succ (j + 1), L_succ (j + 1)]
    simp only [tv, bv]
    rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
    simp [update, envS, L_envS]
  · rw [hH_eq]
    refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
    · simp only [He, Re]; rw [Lind _ _ _ _ _ (by simp [inL])]; simp [update, envS, L_envS]
    · simp [He, Re, envS, L_envS]

end FcLadder
