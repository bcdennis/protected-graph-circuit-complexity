/-
  FcLadder/AllKLadders.lean

  Complete machine-checked proof of Colin Kupitz's all-`k` ladder & single-pendant theorem:
    ∀ k ≥ 1,
      B(F_k) = C(F_k) = B_mon(F_k) = 7 * k - 5  ∧
      B(P_k) = C(P_k) = B_mon(P_k) = 7 * k - 2

  Zero sorry, zero extra axioms, zero native_decide.
-/
import FcLadder.Ladder.Lemma3

namespace FcLadder

open FcKernel
open Classical

/-! ### Exact Circuit Complexity Functions `B`, `C_size`, `B_mon` -/

/-- Minimum free-complement binary De Morgan (`FC` / `U_2`) circuit size `B(f)`. -/
noncomputable def B {α : Type} (f : BoolFn α) : Nat :=
  if h : ∃ n, FcUB f n then Classical.choose (exists_min_nat h) else 0

/-- Minimum counted De Morgan (`AND`/`OR`/`NOT`) circuit size `C(f)`. -/
noncomputable def C_size {α : Type} (f : BoolFn α) : Nat :=
  if h : ∃ n, DmUB f n then Classical.choose (exists_min_nat h) else 0

/-- Minimum monotone (`AND`/`OR`) circuit size `B_mon(f)`. -/
noncomputable def B_mon {α : Type} (f : BoolFn α) : Nat :=
  if h : ∃ n, MonUB f n then Classical.choose (exists_min_nat h) else 0

theorem B_eq_of_bounds {α : Type} {f : BoolFn α} {n : Nat}
    (hlb : FcLB f n) (hub : FcUB f n) : B f = n := by
  have hex : ∃ m, FcUB f m := ⟨n, hub⟩
  simp only [B, hex, dite_true]
  have hspec := Classical.choose_spec (exists_min_nat hex)
  rcases hspec.1 with ⟨C, hwf, hev, hsz⟩
  have hge := hlb C hwf hev
  have hle := hspec.2 n hub
  omega

theorem C_size_eq_of_bounds {α : Type} {f : BoolFn α} {n : Nat}
    (hlb : DmLB f n) (hub : DmUB f n) : C_size f = n := by
  have hex : ∃ m, DmUB f m := ⟨n, hub⟩
  simp only [C_size, hex, dite_true]
  have hspec := Classical.choose_spec (exists_min_nat hex)
  rcases hspec.1 with ⟨D, hwf, hev, hsz⟩
  have hge := hlb D hwf hev
  have hle := hspec.2 n hub
  omega

theorem B_mon_eq_of_bounds {α : Type} {f : BoolFn α} {n : Nat}
    (hlb : FcLB f n) (hub : MonUB f n) : B_mon f = n := by
  have hex : ∃ m, MonUB f m := ⟨n, hub⟩
  simp only [B_mon, hex, dite_true]
  have hspec := Classical.choose_spec (exists_min_nat hex)
  rcases hspec.1 with ⟨C, hwf, _, hev, hsz⟩
  have hge := hlb C hwf hev
  have hle := hspec.2 n hub
  omega

theorem exact_eq_of_exactComplexity {α : Type} {f : BoolFn α} {n : Nat}
    (h : ExactComplexity f n) :
    B f = n ∧ C_size f = n ∧ B_mon f = n :=
  ⟨B_eq_of_bounds h.1 h.2.1, C_size_eq_of_bounds h.2.2.1 h.2.2.2.1,
   B_mon_eq_of_bounds h.1 h.2.2.2.2⟩

/-! ### Monotone Circuit Composition Combinators -/

private def shiftWire {α : Type} (d : Nat) : Wire α → Wire α
  | .const b => .const b
  | .var x => .var x
  | .gate j => .gate (j + d)

private def shiftLit {α : Type} (d : Nat) (l : Lit α) : Lit α :=
  ⟨shiftWire d l.wire, l.neg⟩

private theorem shiftWire_lt_of_le {α : Type} {d n k : Nat} {w : Wire α}
    (h : w.lt n) (hle : n + d ≤ k) : (shiftWire d w).lt k := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j =>
    have : j < n := h
    show j + d < k
    omega

/-- Combine two monotone circuits with a binary `GateOp` (`and` or `or`), costing `C1.size + C2.size + 1`. -/
def combineMon {α : Type} (op : GateOp) (C1 C2 : Circuit α) : Circuit α :=
  { size := C1.size + C2.size + 1
    gate := fun i =>
      if i < C1.size then C1.gate i
      else if i < C1.size + C2.size then
        let g := C2.gate (i - C1.size)
        ⟨g.op, shiftLit C1.size g.lhs, shiftLit C1.size g.rhs⟩
      else
        ⟨op, C1.out, shiftLit C1.size C2.out⟩
    out := ⟨.gate (C1.size + C2.size), false⟩ }

theorem combineMon_wf {α : Type} (op : GateOp) {C1 C2 : Circuit α}
    (hwf1 : C1.WellFormed) (hwf2 : C2.WellFormed) :
    (combineMon op C1 C2).WellFormed := by
  refine ⟨fun i hi => ?_, Nat.lt_succ_self _⟩
  show (if i < C1.size then C1.gate i
    else if i < C1.size + C2.size then
      let g := C2.gate (i - C1.size)
      ⟨g.op, shiftLit C1.size g.lhs, shiftLit C1.size g.rhs⟩
    else
      ⟨op, C1.out, shiftLit C1.size C2.out⟩).lt i
  by_cases h1 : i < C1.size
  · simp only [h1, ite_true]; exact hwf1.1 i h1
  · simp only [h1, ite_false]
    by_cases h2 : i < C1.size + C2.size
    · simp only [h2, ite_true]
      have ⟨hl, hr⟩ := hwf2.1 (i - C1.size) (by omega)
      exact ⟨shiftWire_lt_of_le hl (by omega), shiftWire_lt_of_le hr (by omega)⟩
    · simp only [h2, ite_false]
      have hi_eq : i = C1.size + C2.size := by simp only [combineMon] at hi; omega
      subst hi_eq
      have hlt1 : C1.out.wire.lt (C1.size + C2.size) := by
        cases hw : C1.out.wire with
        | const _ => trivial
        | var _ => trivial
        | gate j => have := hwf1.2; rw [hw] at this; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
      have hlt2 : (shiftWire C1.size C2.out.wire).lt (C1.size + C2.size) :=
        shiftWire_lt_of_le hwf2.2 (by omega)
      exact ⟨hlt1, hlt2⟩

theorem combineMon_isMonotone {α : Type} (op : GateOp) {C1 C2 : Circuit α}
    (hm1 : C1.IsMonotone) (hm2 : C2.IsMonotone) :
    (combineMon op C1 C2).IsMonotone := by
  refine ⟨fun i hi => ?_, rfl⟩
  simp only [combineMon] at hi ⊢
  by_cases h1 : i < C1.size
  · simp only [h1, ite_true]; exact hm1.1 i h1
  · simp only [h1, ite_false]
    by_cases h2 : i < C1.size + C2.size
    · simp only [h2, ite_true, shiftLit]
      exact hm2.1 (i - C1.size) (by omega)
    · simp only [h2, ite_false, shiftLit]
      exact ⟨hm1.2, hm2.2⟩

theorem combineMon_evalGate_left {α : Type} (op : GateOp) {C1 C2 : Circuit α}
    (hwf1 : C1.WellFormed) (hwf2 : C2.WellFormed) (env : α → Bool) :
    ∀ i < C1.size, (combineMon op C1 C2).evalGate env i = C1.evalGate env i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [Circuit.evalGate_eq (combineMon_wf op hwf1 hwf2) env (by simp only [combineMon]; omega),
        Circuit.evalGate_eq hwf1 env hi]
    have hgate : (combineMon op C1 C2).gate i = C1.gate i := by simp [combineMon, hi]
    rw [hgate]
    have ⟨hl, hr⟩ := hwf1.1 i hi
    have hL : ∀ (l : Lit α), l.wire.lt i → (combineMon op C1 C2).evalLit env l = C1.evalLit env l := by
      intro l hlt
      cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    rw [hL _ hl, hL _ hr]

theorem combineMon_evalGate_right {α : Type} (op : GateOp) {C1 C2 : Circuit α}
    (hwf1 : C1.WellFormed) (hwf2 : C2.WellFormed) (env : α → Bool) :
    ∀ j < C2.size, (combineMon op C1 C2).evalGate env (j + C1.size) = C2.evalGate env j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    rw [Circuit.evalGate_eq (combineMon_wf op hwf1 hwf2) env (by simp only [combineMon]; omega),
        Circuit.evalGate_eq hwf2 env hj]
    have h1 : ¬ (j + C1.size < C1.size) := by omega
    have h2 : j + C1.size < C1.size + C2.size := by omega
    have hsub : j + C1.size - C1.size = j := by omega
    have hgate : (combineMon op C1 C2).gate (j + C1.size) =
        ⟨(C2.gate j).op, shiftLit C1.size (C2.gate j).lhs, shiftLit C1.size (C2.gate j).rhs⟩ := by
      simp only [combineMon, h1, ite_false, h2, ite_true, hsub]
    rw [hgate]
    have ⟨hl, hr⟩ := hwf2.1 j hj
    have hL : ∀ (l : Lit α), l.wire.lt j →
        (combineMon op C1 C2).evalLit env (shiftLit C1.size l) = C2.evalLit env l := by
      intro l hlt
      cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
      | var _ => simp [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
      | gate m =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
        rw [ih m hlt (Nat.lt_trans hlt hj)]
    rw [hL _ hl, hL _ hr]

theorem combineMon_eval {α : Type} (op : GateOp) {C1 C2 : Circuit α}
    (hwf1 : C1.WellFormed) (hwf2 : C2.WellFormed) (env : α → Bool) :
    (combineMon op C1 C2).eval env = op.eval (C1.eval env) (C2.eval env) := by
  simp only [Circuit.eval, Circuit.evalLit]
  have hout : (combineMon op C1 C2).out = ⟨.gate (C1.size + C2.size), false⟩ := rfl
  rw [hout]
  simp only [Circuit.evalWire, Bool.xor_false]
  rw [Circuit.evalGate_eq (combineMon_wf op hwf1 hwf2) env (by simp only [combineMon]; omega)]
  have h1 : ¬ (C1.size + C2.size < C1.size) := by omega
  have h2 : ¬ (C1.size + C2.size < C1.size + C2.size) := by omega
  have hgate : (combineMon op C1 C2).gate (C1.size + C2.size) =
      ⟨op, C1.out, shiftLit C1.size C2.out⟩ := by
    simp only [combineMon, h1, ite_false, h2]
  rw [hgate]
  have hL1 : (combineMon op C1 C2).evalLit env C1.out = C1.evalLit env C1.out := by
    cases hw : C1.out.wire with
    | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | var _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | gate m =>
      have hm := hwf1.2; rw [hw] at hm
      simp only [Circuit.evalLit, Circuit.evalWire, hw]
      rw [combineMon_evalGate_left op hwf1 hwf2 env m hm]
  have hL2 : (combineMon op C1 C2).evalLit env (shiftLit C1.size C2.out) = C2.evalLit env C2.out := by
    cases hw : C2.out.wire with
    | const _ => simp [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
    | var _ => simp [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
    | gate m =>
      have hm := hwf2.2; rw [hw] at hm
      simp only [Circuit.evalLit, Circuit.evalWire, shiftLit, shiftWire, hw]
      rw [combineMon_evalGate_right op hwf1 hwf2 env m hm]
  rw [hL1, hL2]
  rfl

theorem monUB_var {α : Type} (x : α) : MonUB (fun env : α → Bool => env x) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, Lit.const false, Lit.const false⟩, ⟨.var x, false⟩⟩,
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, trivial⟩,
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_const {α : Type} (b : Bool) : MonUB (fun _ : α → Bool => b) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, Lit.const false, Lit.const false⟩, ⟨.const b, false⟩⟩,
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, trivial⟩,
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_and {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env && g env) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hm1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hm2, hev2, hsz2⟩
  refine ⟨combineMon .and C1 C2, combineMon_wf .and hwf1 hwf2,
    combineMon_isMonotone .and hm1 hm2, ?_, ?_⟩
  · funext env; rw [combineMon_eval .and hwf1 hwf2 env, hev1, hev2]; rfl
  · simp only [combineMon]; omega

theorem monUB_or {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env || g env) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hm1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hm2, hev2, hsz2⟩
  refine ⟨combineMon .or C1 C2, combineMon_wf .or hwf1 hwf2,
    combineMon_isMonotone .or hm1 hm2, ?_, ?_⟩
  · funext env; rw [combineMon_eval .or hwf1 hwf2 env, hev1, hev2]; rfl
  · simp only [combineMon]; omega

theorem monUB_congr {α : Type} {f g : BoolFn α} {n : Nat}
    (heq : ∀ env, f env = g env) (h : MonUB f n) : MonUB g n := by
  have : f = g := funext heq
  rw [← this]; exact h

theorem monUB_mono {α : Type} {f : BoolFn α} {m n : Nat}
    (h : MonUB f m) (hmn : m ≤ n) : MonUB f n := by
  rcases h with ⟨C, hwf, hm, hev, hsz⟩
  exact ⟨C, hwf, hm, hev, Nat.le_trans hsz hmn⟩

/-! ### Matching-Factorization Monotone Upper Bounds for `F_k` and `P_k` -/

private def evalOpt (o : Option (BoolFn LV)) (env : LV → Bool) : Bool :=
  match o with
  | none => false
  | some g => g env

private def costOpt (c : Nat) : Option (BoolFn LV) → Nat
  | none => 0
  | some _ => c + 1

private theorem monUB_orOpt {f : BoolFn LV} {cf cg : Nat} (hf : MonUB f cf)
    (o : Option (BoolFn LV)) (ho : ∀ g, o = some g → MonUB g cg) :
    MonUB (fun env => f env || evalOpt o env) (cf + costOpt cg o) := by
  cases o with
  | none =>
    exact monUB_congr (fun env => by simp [evalOpt]) (monUB_mono hf (by simp [costOpt]))
  | some g =>
    exact monUB_congr (fun env => rfl) (monUB_mono (monUB_or hf (ho g rfl)) (by simp [costOpt]; omega))

/-- Monotone matching-factorization upper bound for `L (j + 1)` with optional extra corner disjuncts. -/
theorem L_monUB (j : Nat) (eu ev : Option (BoolFn LV)) (cu cv : Nat)
    (hu : ∀ g, eu = some g → MonUB g cu) (hv : ∀ g, ev = some g → MonUB g cv) :
    MonUB (fun env => L (j + 1) env (evalOpt eu env) (evalOpt ev env))
      (7 * j + 2 + costOpt cu eu + costOpt cv ev) := by
  induction j generalizing eu ev cu cv with
  | zero =>
    have hA := monUB_orOpt (monUB_var (.xu 1)) eu hu
    have hB := monUB_orOpt (monUB_var (.xv 1)) ev hv
    have hR := monUB_or (monUB_var (.r 1)) (monUB_and hA hB)
    refine monUB_congr (fun env => ?_) (monUB_mono hR (by omega))
    simp only [L, tv, bv]
    cases env (.r 1) <;> cases env (.xu 1) <;> cases env (.xv 1) <;>
      cases evalOpt eu env <;> cases evalOpt ev env <;> rfl
  | succ j ih =>
    have hprev := ih (some (fun env => env (LV.t (j + 1)))) (some (fun env => env (LV.b (j + 1)))) 0 0
      (fun g hg => by cases hg; exact monUB_var (LV.t (j + 1)))
      (fun g hg => by cases hg; exact monUB_var (LV.b (j + 1)))
    have hTop := monUB_orOpt (monUB_or (monUB_var (LV.xu (j + 2))) (monUB_var (LV.t (j + 1)))) eu hu
    have hBot := monUB_orOpt (monUB_or (monUB_var (LV.xv (j + 2))) (monUB_var (LV.b (j + 1)))) ev hv
    have hRung := monUB_or (monUB_var (LV.r (j + 2))) (monUB_and hTop hBot)
    have hAll := monUB_and hprev hRung
    refine monUB_congr (fun env => ?_) (monUB_mono hAll (by simp only [costOpt]; omega))
    rw [L_succ (j + 1)]
    simp only [tv, bv, evalOpt]
    cases L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) <;>
      cases env (.r (j + 2)) <;> cases env (.xu (j + 2)) <;> cases env (.xv (j + 2)) <;>
      cases env (.t (j + 1)) <;> cases env (.b (j + 1)) <;>
      cases evalOpt eu env <;> cases evalOpt ev env <;> rfl

theorem Fk_monUB (k : Nat) (hk : 1 ≤ k) : MonUB (Fk k) (7 * k - 5) := by
  cases k with
  | zero => omega
  | succ j =>
    have h := L_monUB j none none 0 0 (fun _ h => by cases h) (fun _ h => by cases h)
    refine monUB_congr (fun env => by simp [Fk, evalOpt]) (monUB_mono h (by simp [costOpt]; omega))

theorem Pk_monUB (k : Nat) (hk : 1 ≤ k) : MonUB (Pk k) (7 * k - 2) := by
  cases k with
  | zero => omega
  | succ j =>
    have hL := L_monUB j none (some (fun env => env LV.ep)) 0 0
      (fun _ h => by cases h) (fun g hg => by cases hg; exact monUB_var LV.ep)
    have hP := monUB_and hL (monUB_or (monUB_var LV.xp) (monUB_var LV.ep))
    refine monUB_congr (fun env => by simp [Pk, evalOpt]) (monUB_mono hP (by simp [costOpt]; omega))

/-! ### Main Theorem: Simultaneous Induction Closure for All `k ≥ 1` -/

theorem all_k_ladder_lb (j : Nat) :
    FcLB (Fk (j + 1)) (7 * j + 2) ∧
    FcLB (Pk (j + 1)) (7 * j + 5) ∧
    FcLB (Kk (j + 1)) (7 * j + 6) := by
  induction j with
  | zero => exact ⟨F1_lb, P1_lb, K1_lb⟩
  | succ j ih =>
    rcases ih with ⟨hF, hP, hK⟩
    have ⟨hFk0, hFk⟩ := lemma2 j hK hP
    have hPk := lemma3_step j hF hP hFk0 hFk
    have hKk := lemma1_step j hF hP
    exact ⟨hFk, hPk, hKk⟩

/-- **Milestone 1 Main Theorem (All-`k` Protected Ladder & Single-Pendant Exact Complexity):**
    For every integer `k ≥ 1`, simultaneously in free-complement De Morgan (`FC` / `U_2`),
    counted De Morgan (`C`), and monotone (`B_mon`) circuits:
      `B(F_k) = C(F_k) = B_mon(F_k) = 7 * k - 5`  and
      `B(P_k) = C(P_k) = B_mon(P_k) = 7 * k - 2`. -/
theorem all_k_ladders_exact (k : Nat) (hk : 1 ≤ k) :
    ExactComplexity (Fk k) (7 * k - 5) ∧ ExactComplexity (Pk k) (7 * k - 2) := by
  cases k with
  | zero => omega
  | succ j =>
    rcases all_k_ladder_lb j with ⟨hF, hP, _⟩
    have hF' : FcLB (Fk (j + 1)) (7 * (j + 1) - 5) := by
      have : 7 * (j + 1) - 5 = 7 * j + 2 := by omega
      rw [this]; exact hF
    have hP' : FcLB (Pk (j + 1)) (7 * (j + 1) - 2) := by
      have : 7 * (j + 1) - 2 = 7 * j + 5 := by omega
      rw [this]; exact hP
    exact ⟨exactComplexity_of_bounds hF' (Fk_monUB (j + 1) hk),
           exactComplexity_of_bounds hP' (Pk_monUB (j + 1) hk)⟩

/-- Direct numeric equality formulation of the all-`k` ladder & pendant theorem. -/
theorem all_k_ladders_exact_eq (k : Nat) (hk : 1 ≤ k) :
    (B (Fk k) = 7 * k - 5 ∧ C_size (Fk k) = 7 * k - 5 ∧ B_mon (Fk k) = 7 * k - 5) ∧
    (B (Pk k) = 7 * k - 2 ∧ C_size (Pk k) = 7 * k - 2 ∧ B_mon (Pk k) = 7 * k - 2) := by
  rcases all_k_ladders_exact k hk with ⟨hF, hP⟩
  exact ⟨exact_eq_of_exactComplexity hF, exact_eq_of_exactComplexity hP⟩

end FcLadder
