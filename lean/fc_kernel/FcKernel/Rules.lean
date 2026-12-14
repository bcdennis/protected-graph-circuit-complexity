/-
  FcKernel/Rules.lean
  Complete first-principles soundness proofs (ZERO sorry, ZERO extra axioms) for:
    - PIN_1, SPLIT_2, ESS, NON_RO (general read-once De Morgan theorem)
    - F1_PAIR_NN, F1_PAIR_CN, F1_PAIR_NC, F1_PAIR_CC (with mandatory soundness guard!)
    - FIRST_GATE (ALL 9 kill modes km1..km9!)
    - Lemma P1 (Disjoint Clause & Disjoint K2^+)
    - Lemma P2 (General 3-Cofactor First-Gate Fanout Lemma)
    - Lemma P3 (Fanout-2 First-Gate >= 3 Gate Elimination)
-/

import FcKernel.WireCount

namespace FcKernel

open Classical

/-! ### Small General Helpers -/

theorem nodup_singleton {α : Type} (x : α) : [x].Nodup := by simp

theorem min_out_is_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) :
    ∃ o < C.size, C.out.wire = .gate o := by
  have hwf2 := hmin.1.2
  cases ho : C.out.wire with
  | gate o => rw [ho] at hwf2; exact ⟨o, hwf2, rfl⟩
  | const b =>
    let C0 : Circuit α := ⟨0, C.gate, C.out⟩
    have hwf0 : C0.WellFormed := ⟨fun i hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
    have hev0 : C0.eval = f := by
      funext env; rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0]
    have hle := hmin.2.2 C0 hwf0 hev0
    simp only [C0] at hle; omega
  | var y =>
    let C0 : Circuit α := ⟨0, C.gate, C.out⟩
    have hwf0 : C0.WellFormed := ⟨fun i hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
    have hev0 : C0.eval = f := by
      funext env; rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0]
    have hle := hmin.2.2 C0 hwf0 hev0
    simp only [C0] at hle; omega

theorem min_out_ne_var {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) (x : α) :
    C.out.wire ≠ .var x := by
  rcases min_out_is_gate hmin hpos with ⟨_, _, ho⟩
  rw [ho]; simp

theorem list_sum_ge_len {α : Type} (xs : List α) (g : α → Nat) (h : ∀ x ∈ xs, 1 ≤ g x) :
    xs.length ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    omega

theorem list_sum_ge_len_succ {α : Type} (xs : List α) (g : α → Nat)
    (h : ∀ x ∈ xs, 1 ≤ g x) {x : α} (hx : x ∈ xs) (hx2 : 2 ≤ g x) :
    xs.length + 1 ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at hx
  | cons a r ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxr
    · have hrest := list_sum_ge_len r g (fun z hz => h z (List.mem_cons_of_mem _ hz))
      omega
    · have ha := h a (List.mem_cons_self ..)
      have hr := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hxr
      omega

theorem sumNat_skip_one (o n : Nat) :
    sumNat (fun u => if u = o then 0 else 1) n = if o < n then n - 1 else n := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    by_cases hom : m = o
    · subst hom
      have h1 : ¬ (m < m) := Nat.lt_irrefl m
      have h2 : m < m + 1 := Nat.lt_succ_self m
      simp [h1, h2]
    · by_cases hlt : o < m
      · have hlt' : o < m + 1 := Nat.lt_succ_of_lt hlt
        simp only [hom, ite_false, hlt, ite_true, hlt']
        omega
      · have hlt' : ¬ (o < m + 1) := by omega
        simp only [hom, ite_false, hlt, hlt']

/-! ### Helper Partial Assignments & Gate Controlling Values -/

def assign1 {α : Type} [DecidableEq α] (x : α) (a : Bool) : α → Option Bool :=
  fun y => if y = x then some a else none

def assign2 {α : Type} [DecidableEq α] (x : α) (a : Bool) (y : α) (b : Bool) : α → Option Bool :=
  fun z => if z = x then some a else if z = y then some b else none

theorem restrictPartial_assign1 {α : Type} [DecidableEq α] (f : BoolFn α) (x : α) (a : Bool) :
    restrictPartial f (assign1 x a) = restrictFn f x a := by
  funext env
  simp only [restrictPartial, restrictFn]
  congr 1
  funext z
  by_cases hz : z = x <;> simp [applyPartial, assign1, update, hz]

theorem restrictPartial_assign2 {α : Type} [DecidableEq α] (f : BoolFn α) {x y : α} (hxy : x ≠ y)
    (a b : Bool) :
    restrictPartial f (assign2 x a y b) = restrictFn (restrictFn f x a) y b := by
  funext env
  simp only [restrictPartial, restrictFn]
  congr 1
  funext z
  by_cases hzx : z = x
  · subst hzx; simp [applyPartial, assign2, update]
  · by_cases hzy : z = y
    · subst hzy; simp [applyPartial, assign2, update, hzx]
    · simp [applyPartial, assign2, update, hzx, hzy]

/-- Controlling value of wire `w` at gate `g` (assuming `g.usesWire w`). -/
def Gate.ctrlOfWire {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Bool :=
  if g.lhs.wire = w then ctrlOfLit g.op g.lhs else ctrlOfLit g.op g.rhs

theorem constUnder_of_ctrl_var {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x))
    (hσ : σ x = some ((C.gate i).ctrlOfWire (.var x))) :
    constUnder C σ i = true := by
  rw [constUnder_iff]
  refine ⟨(C.gate i).op.ctrlVal, fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf _ hi]
  by_cases hl : (C.gate i).lhs.wire = .var x
  · have hc : (C.gate i).ctrlOfWire (.var x) = ctrlOfLit (C.gate i).op (C.gate i).lhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hσ
    simp only [Circuit.evalLit, hl, Circuit.evalWire, applyPartial, hσ, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_left _ _
  · have hr : (C.gate i).rhs.wire = .var x := by
      rcases huse with h | h
      · exact (hl h).elim
      · exact h
    have hc : (C.gate i).ctrlOfWire (.var x) = ctrlOfLit (C.gate i).op (C.gate i).rhs := by
      simp [Gate.ctrlOfWire, hl]
    rw [hc] at hσ
    simp only [Circuit.evalLit, hr, Circuit.evalWire, applyPartial, hσ, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_right _ _

/-- If `g` is the unique gate using `.var x` (`fo(x) = 1`), `C.out.wire ≠ .var x`,
    and `constUnder C σ g = true`, then `restrictPartial C.eval σ` does not depend on `x`. -/
theorem not_dependsOn_of_unique_gate_const {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) {x : α}
    {g : Nat} (hg : g < C.size)
    (honly : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g)
    (hno_out : C.out.wire ≠ .var x)
    (hconst : constUnder C σ g = true) :
    ¬ DependsOn (restrictPartial C.eval σ) x := by
  rw [constUnder_iff] at hconst
  rcases hconst with ⟨b, hb⟩
  rintro ⟨env, hne⟩
  let e0 := applyPartial σ (update env x false)
  let e1 := applyPartial σ (update env x true)
  have hgate_eq : ∀ i < C.size, C.evalGate e0 i = C.evalGate e1 i := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      by_cases hig : i = g
      · subst hig
        exact (hb (update env x false)).trans (hb (update env x true)).symm
      · rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi]
        have ⟨hl, hr⟩ := hwf.1 i hi
        have hnx : ¬ (C.gate i).usesWire (.var x) := fun hu => hig (honly i hi hu)
        have hW : ∀ (w : Wire α), w.lt i → w ≠ .var x → C.evalWire e0 w = C.evalWire e1 w := by
          intro w hw hnw
          cases w with
          | const c => rfl
          | var y =>
            have hyx : y ≠ x := fun h => hnw (by rw [h])
            simp [Circuit.evalWire, e0, e1, applyPartial, update_other env hyx]
          | gate j => exact ih j hw (Nat.lt_trans hw hi)
        simp only [Circuit.evalLit,
          hW _ hl (fun h => hnx (Or.inl h)),
          hW _ hr (fun h => hnx (Or.inr h))]
  apply hne
  simp only [restrictPartial, Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const c => rfl
  | var y =>
    have hyx : y ≠ x := fun h => hno_out (by rw [ho, h])
    simp [Circuit.evalWire, applyPartial, update_other env hyx]
  | gate j =>
    rw [ho] at hwf2
    simp only [Circuit.evalWire]
    exact congrArg (fun v => xor v C.out.neg) (hgate_eq j hwf2)

/-- If gate `g1` has `fo(g1) = 1` into unique consumer `g2`, `C.out.wire ≠ .gate g1`,
    and `g1` is the unique gate using `var x` (`C.out.wire ≠ .var x`), AND `g2` is constant under `σ`,
    then `restrictPartial C.eval σ` does not depend on `x`! -/
theorem not_dependsOn_of_chain_const {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) {x : α}
    {g1 g2 : Nat}
    (honly_x : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g1)
    (hno_out_x : C.out.wire ≠ .var x)
    (honly_g1 : ∀ j < C.size, (C.gate j).usesWire (.gate g1) → j = g2)
    (hno_out_g1 : C.out.wire ≠ .gate g1)
    (hconst2 : constUnder C σ g2 = true) :
    ¬ DependsOn (restrictPartial C.eval σ) x := by
  rw [constUnder_iff] at hconst2
  rcases hconst2 with ⟨b, hb⟩
  rintro ⟨env, hne⟩
  let e0 := applyPartial σ (update env x false)
  let e1 := applyPartial σ (update env x true)
  have hgate_eq : ∀ i < C.size, i ≠ g1 → C.evalGate e0 i = C.evalGate e1 i := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hig1
      by_cases hig2 : i = g2
      · subst hig2
        exact (hb (update env x false)).trans (hb (update env x true)).symm
      · rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi]
        have ⟨hl, hr⟩ := hwf.1 i hi
        have hnx : ¬ (C.gate i).usesWire (.var x) := fun hu => hig1 (honly_x i hi hu)
        have hng1 : ¬ (C.gate i).usesWire (.gate g1) := fun hu => hig2 (honly_g1 i hi hu)
        have hW : ∀ (w : Wire α), w.lt i → w ≠ .var x → w ≠ .gate g1 →
            C.evalWire e0 w = C.evalWire e1 w := by
          intro w hw hnw1 hnw2
          cases w with
          | const c => rfl
          | var y =>
            have hyx : y ≠ x := fun h => hnw1 (by rw [h])
            simp [Circuit.evalWire, e0, e1, applyPartial, update_other env hyx]
          | gate j =>
            have hjg1 : j ≠ g1 := fun h => hnw2 (by rw [h])
            exact ih j hw (Nat.lt_trans hw hi) hjg1
        simp only [Circuit.evalLit,
          hW _ hl (fun h => hnx (Or.inl h)) (fun h => hng1 (Or.inl h)),
          hW _ hr (fun h => hnx (Or.inr h)) (fun h => hng1 (Or.inr h))]
  apply hne
  simp only [restrictPartial, Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const c => rfl
  | var y =>
    have hyx : y ≠ x := fun h => hno_out_x (by rw [ho, h])
    simp [Circuit.evalWire, applyPartial, update_other env hyx]
  | gate j =>
    rw [ho] at hwf2
    have hjg1 : j ≠ g1 := fun h => hno_out_g1 (by rw [ho, h])
    simp only [Circuit.evalWire]
    exact congrArg (fun v => xor v C.out.neg) (hgate_eq j hwf2 hjg1)

/-! ### Rule 1: `PIN_1` -/

theorem pin1_rule {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {a : Bool} {need : Nat}
    (hdep : DependsOn f x)
    (hnc : NonConst (restrictFn f x a))
    (hsub : FcLB (restrictFn f x a) (need - 1)) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨a, hnc⟩ with ⟨g, hg, huse⟩
  have hfo : 1 ≤ fanout C (.var x) := fanout_pos_of_uses hg huse
  have hwc := master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc)
    [x] (nodup_singleton x)
    (fun y hy => by simp at hy; subst hy; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hsub)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

theorem pin1_add {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {a : Bool} {m : Nat}
    (hdep : DependsOn f x) (hnc : NonConst (restrictFn f x a))
    (hsub : FcLB (restrictFn f x a) m) :
    FcLB f (m + 1) :=
  pin1_rule hdep hnc (by simpa using hsub)

/-! ### Helper: Minimum element of `constUnder` has `slackUnder ≥ 1` -/

theorem min_constUnder_slack_pos {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool) {k : Nat} (hk : k < C.size)
    (hmin_k : ∀ j < k, constUnder C σ j = false)
    (hno_both_var : ¬ ((∃ x, (C.gate k).lhs.wire = .var x ∧ (σ x).isSome) ∧
                       (∃ y, (C.gate k).rhs.wire = .var y ∧ (σ y).isSome))) :
    1 ≤ slackUnder C σ k := by
  have h_not_both : ¬ (wireConstUnder C σ (C.gate k).lhs.wire = true ∧
                       wireConstUnder C σ (C.gate k).rhs.wire = true) := by
    rintro ⟨hl, hr⟩
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 k hk
    cases hwl : (C.gate k).lhs.wire with
    | const b => exact min_no_const_lhs hmin hk b hwl
    | gate j =>
      rw [hwl] at hl hl_lt
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hl
      have := hmin_k j hl_lt
      simp_all
    | var x =>
      cases hwr : (C.gate k).rhs.wire with
      | const b => exact min_no_const_rhs hmin hk b hwr
      | gate j =>
        rw [hwr] at hr hr_lt
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hr
        have := hmin_k j hr_lt
        simp_all
      | var y =>
        rw [hwl] at hl; rw [hwr] at hr
        exact hno_both_var ⟨⟨x, hwl, hl⟩, ⟨y, hwr, hr⟩⟩
  unfold slackUnder inConst
  cases hl : wireConstUnder C σ (C.gate k).lhs.wire <;>
  cases hr : wireConstUnder C σ (C.gate k).rhs.wire
  · simp
  · simp
  · simp
  · exact (h_not_both ⟨hl, hr⟩).elim

theorem min_constUnder_slack_pos_assign1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (x : α) (a : Bool) {k : Nat} (hk : k < C.size)
    (hmin_k : ∀ j < k, constUnder C (assign1 x a) j = false) :
    1 ≤ slackUnder C (assign1 x a) k := by
  apply min_constUnder_slack_pos hmin (assign1 x a) hk hmin_k
  rintro ⟨⟨x1, h1, hs1⟩, ⟨x2, h2, hs2⟩⟩
  have hx1 : x1 = x := by unfold assign1 at hs1; split at hs1 <;> simp_all
  have hx2 : x2 = x := by unfold assign1 at hs2; split at hs2 <;> simp_all
  subst hx1; subst hx2
  exact min_distinct_inputs hmin hk (by rw [h1, h2])

/-! ### Rule 2: `SPLIT_2` -/

theorem split2_rule {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {need : Nat}
    (hdep : DependsOn f x)
    (hnc0 : NonConst (restrictFn f x false))
    (hnc1 : NonConst (restrictFn f x true))
    (h0 : FcLB (restrictFn f x false) (need - 2))
    (h1 : FcLB (restrictFn f x true) (need - 2)) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨false, hnc0⟩ with ⟨g, hg, huse⟩
  by_cases hfo2 : 2 ≤ fanout C (.var x)
  · have hwc := master_wire_count_lb hmin (assign1 x false)
      (by rw [restrictPartial_assign1]; exact hnc0)
      [x] (nodup_singleton x)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact h0)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  · have hfo1 : 1 ≤ fanout C (.var x) := fanout_pos_of_uses hg huse
    let c := (C.gate g).ctrlOfWire (.var x)
    have hnc_c : NonConst (restrictFn f x c) := by
      cases hc : c
      · exact hnc0
      · exact hnc1
    have hlb_c : FcLB (restrictFn f x c) (need - 2) := by
      cases hc : c
      · exact h0
      · exact h1
    have hcg : constUnder C (assign1 x c) g = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x c) hg huse (by simp [assign1, c])
    have hpos : 0 < countTrue (constUnder C (assign1 x c)) C.size :=
      countTrue_pos_of_true hg hcg
    rcases exists_min_true hpos with ⟨k, hk, hck, hmin_k⟩
    have hslack : 1 ≤ slackUnder C (assign1 x c) k :=
      min_constUnder_slack_pos_assign1 hmin x c hk hmin_k
    have hsum_slack : 1 ≤ sumNat (fun u => if constUnder C (assign1 x c) u then slackUnder C (assign1 x c) u else 0) C.size := by
      have hge := sumNat_ge_of_elem
        (f := fun u => if constUnder C (assign1 x c) u then slackUnder C (assign1 x c) u else 0) hk
      simp only [hck, ite_true] at hge
      omega
    have hwc := master_wire_count_lb hmin (assign1 x c)
      (by rw [restrictPartial_assign1]; exact hnc_c)
      [x] (nodup_singleton x)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb_c)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega

theorem split2_add {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {m : Nat}
    (hdep : DependsOn f x)
    (hnc0 : NonConst (restrictFn f x false))
    (hnc1 : NonConst (restrictFn f x true))
    (h0 : FcLB (restrictFn f x false) m)
    (h1 : FcLB (restrictFn f x true) m) :
    FcLB f (m + 2) :=
  split2_rule hdep hnc0 hnc1 (by simpa using h0) (by simpa using h1)

/-! ### Rules 3 & 4: `ESS` and `NON_RO` (General Read-Once De Morgan Formula Theorem!) -/

inductive DMFormula (α : Type) where
  | var (x : α) (neg : Bool)
  | op  (op : GateOp) (lhs rhs : DMFormula α) (neg : Bool)
deriving DecidableEq, Repr

def DMFormula.eval {α : Type} (env : α → Bool) : DMFormula α → Bool
  | .var x neg => xor (env x) neg
  | .op g l r neg => xor (g.eval (l.eval env) (r.eval env)) neg

def DMFormula.vars {α : Type} : DMFormula α → List α
  | .var x _ => [x]
  | .op _ l r _ => l.vars ++ r.vars

def DMFormula.flip {α : Type} : DMFormula α → Bool → DMFormula α
  | .var x b, n => .var x (xor b n)
  | .op g l r b, n => .op g l r (xor b n)

theorem DMFormula.eval_flip {α : Type} (env : α → Bool) (T : DMFormula α) (n : Bool) :
    (T.flip n).eval env = xor (T.eval env) n := by
  cases T with
  | var x b => simp only [DMFormula.flip, DMFormula.eval]; cases env x <;> cases b <;> cases n <;> rfl
  | op g l r b =>
    simp only [DMFormula.flip, DMFormula.eval]
    cases g.eval (l.eval env) (r.eval env) <;> cases b <;> cases n <;> rfl

theorem DMFormula.vars_flip {α : Type} (T : DMFormula α) (n : Bool) :
    (T.flip n).vars = T.vars := by
  cases T with
  | var _ _ => rfl
  | op _ _ _ _ => rfl

/-- `IsReadOnce f vars` means `f` is computed by a read-once De Morgan formula whose variables
    appear at most once (`T.vars.Nodup`) and all belong to `vars`. -/
def IsReadOnce {α : Type} (f : BoolFn α) (vars : List α) : Prop :=
  ∃ T : DMFormula α, (∀ env, T.eval env = f env) ∧ T.vars.Nodup ∧ ∀ x ∈ T.vars, x ∈ vars

def Circuit.gateToFormula {α : Type} (C : Circuit α) (i : Nat) : Option (DMFormula α) :=
  let g := C.gate i
  let fl : Option (DMFormula α) :=
    match g.lhs.wire with
    | .const _ => none
    | .var x   => some (.var x g.lhs.neg)
    | .gate j  =>
      if _h : j < i then
        match C.gateToFormula j with
        | some T => some (T.flip g.lhs.neg)
        | none => none
      else none
  let fr : Option (DMFormula α) :=
    match g.rhs.wire with
    | .const _ => none
    | .var x   => some (.var x g.rhs.neg)
    | .gate j  =>
      if _h : j < i then
        match C.gateToFormula j with
        | some T => some (T.flip g.rhs.neg)
        | none => none
      else none
  match fl, fr with
  | some tl, some tr => some (.op g.op tl tr false)
  | _, _ => none
termination_by i

theorem min_gateToFormula_some {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) :
    ∀ i < C.size, ∃ T : DMFormula α,
      C.gateToFormula i = some T ∧ (∀ env, T.eval env = C.evalGate env i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
    have hlit : ∀ (l : Lit α), l.wire.lt i → (∀ b, l.wire ≠ .const b) →
        ∃ T : DMFormula α,
          (match l.wire with
           | .const _ => none
           | .var x   => some (DMFormula.var x l.neg)
           | .gate j  =>
             if _h : j < i then
               match C.gateToFormula j with
               | some Tj => some (Tj.flip l.neg)
               | none => none
             else none) = some T ∧
          (∀ env, T.eval env = C.evalLit env l) := by
      intro l hlt hnc
      cases hw : l.wire with
      | const b => exact (hnc b hw).elim
      | var x =>
        refine ⟨.var x l.neg, rfl, fun env => ?_⟩
        simp [DMFormula.eval, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt
        have hj : j < i := hlt
        rcases ih j hj (Nat.lt_trans hj hi) with ⟨Tj, hTj_eq, hTj_ev⟩
        refine ⟨Tj.flip l.neg, ?_, ?_⟩
        · simp only [hj, dite_true, hTj_eq]
        · intro env
          rw [DMFormula.eval_flip, hTj_ev env]
          simp [Circuit.evalLit, Circuit.evalWire, hw]
    rcases hlit (C.gate i).lhs hl_lt (fun b => min_no_const_lhs hmin hi b) with ⟨Tl, hTl_eq, hTl_ev⟩
    rcases hlit (C.gate i).rhs hr_lt (fun b => min_no_const_rhs hmin hi b) with ⟨Tr, hTr_eq, hTr_ev⟩
    refine ⟨.op (C.gate i).op Tl Tr false, ?_, ?_⟩
    · rw [Circuit.gateToFormula]
      simp only [hTl_eq, hTr_eq]
    · intro env
      rw [Circuit.evalGate_eq hmin.1 env hi]
      simp only [DMFormula.eval, Bool.xor_false, hTl_ev env, hTr_ev env]

/-- Directed path from gate `u` to gate `v` in `C` (`u ≤ v`). -/
inductive GatePath {α : Type} (C : Circuit α) : Nat → Nat → Prop
  | refl (u : Nat) : GatePath C u u
  | step {u v w : Nat} (huv : u < v) (huse : (C.gate v).usesWire (.gate u))
      (h : GatePath C v w) : GatePath C u w

theorem GatePath.trans {α : Type} {C : Circuit α} {u v w : Nat}
    (h1 : GatePath C u v) (h2 : GatePath C v w) : GatePath C u w := by
  induction h1 with
  | refl _ => exact h2
  | step huv huse _ ih => exact GatePath.step huv huse (ih h2)

theorem GatePath.le {α : Type} {C : Circuit α} {u v : Nat} (h : GatePath C u v) : u ≤ v := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step huv _ _ ih => omega

theorem gatePath_linear {α : Type} [DecidableEq α] {C : Circuit α}
    (hfo : ∀ g < C.size, fanout C (.gate g) ≤ 1) :
    ∀ k, ∀ u p q, C.size - u = k → u < C.size → p < C.size → q < C.size →
      GatePath C u p → GatePath C u q →
      GatePath C p q ∨ GatePath C q p := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro u p q hk hu hp hq hup huq
    cases hup with
    | refl _ => exact Or.inl huq
    | @step _ v1 _ huv1 huse1 hv1p =>
      cases huq with
      | refl _ => exact Or.inr (GatePath.step huv1 huse1 hv1p)
      | @step _ v2 _ huv2 huse2 hv2q =>
        have hv1_lt : v1 < C.size := Nat.lt_of_le_of_lt hv1p.le hp
        have hv2_lt : v2 < C.size := Nat.lt_of_le_of_lt hv2q.le hq
        have hv_eq : v1 = v2 := unique_consumer_of_fanout_le_one (hfo u hu) hv1_lt hv2_lt huse1 huse2
        subst hv_eq
        exact ih (C.size - v1) (by omega) v1 p q rfl hv1_lt hp hq hv1p hv2q

theorem mem_gateToFormula_path {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) :
    ∀ i < C.size, ∀ T : DMFormula α, C.gateToFormula i = some T →
      ∀ x ∈ T.vars, ∃ g ≤ i, (C.gate g).usesWire (.var x) ∧ GatePath C g i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi T hT x hx
    rw [Circuit.gateToFormula] at hT
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
    have hlit : ∀ (l : Lit α) (Tl : DMFormula α), l.wire.lt i →
        (match l.wire with
         | .const _ => none
         | .var y   => some (DMFormula.var y l.neg)
         | .gate j  =>
           if _h : j < i then
             match C.gateToFormula j with
             | some Tj => some (Tj.flip l.neg)
             | none => none
           else none) = some Tl →
        (C.gate i).usesWire l.wire →
        x ∈ Tl.vars → ∃ g ≤ i, (C.gate g).usesWire (.var x) ∧ GatePath C g i := by
      intro l Tl hlt hEq huse hxT
      cases hw : l.wire with
      | const _ => simp [hw] at hEq
      | var y =>
        simp only [hw, Option.some.injEq] at hEq
        subst hEq
        simp only [DMFormula.vars, List.mem_singleton] at hxT
        subst hxT
        rw [hw] at huse
        exact ⟨i, Nat.le_refl i, huse, GatePath.refl i⟩
      | gate j =>
        rw [hw] at hlt huse
        have hj : j < i := hlt
        simp only [hw, hj, dite_true] at hEq
        cases hgj : C.gateToFormula j with
        | none => simp [hgj] at hEq
        | some Tj =>
          rw [hgj] at hEq
          simp only [Option.some.injEq] at hEq
          subst hEq
          rw [DMFormula.vars_flip] at hxT
          rcases ih j hj (Nat.lt_trans hj hi) Tj hgj x hxT with ⟨g, hgj_le, huse_g, hgp⟩
          exact ⟨g, Nat.le_trans hgj_le (Nat.le_of_lt hj), huse_g,
                 hgp.trans (GatePath.step hj huse (GatePath.refl i))⟩
    split at hT
    · next Tl Tr hTl hTr =>
      simp only [Option.some.injEq] at hT
      subst hT
      simp only [DMFormula.vars, List.mem_append] at hx
      rcases hx with hxl | hxr
      · exact hlit (C.gate i).lhs Tl hl_lt hTl (Or.inl rfl) hxl
      · exact hlit (C.gate i).rhs Tr hr_lt hTr (Or.inr rfl) hxr
    · cases hT

theorem gateToFormula_nodup_of_fo1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f)
    (hfo_g : ∀ u < C.size, fanout C (.gate u) ≤ 1)
    (hfo_v : ∀ x, fanout C (.var x) ≤ 1) :
    ∀ i < C.size, ∀ T : DMFormula α, C.gateToFormula i = some T → T.vars.Nodup := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi T hT
    rw [Circuit.gateToFormula] at hT
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
    have hdis := min_distinct_inputs hmin hi
    split at hT
    · next Tl Tr hTl hTr =>
      simp only [Option.some.injEq] at hT
      subst hT
      simp only [DMFormula.vars]
      have hsub_nd : ∀ (l : Lit α) (Ts : DMFormula α), l.wire.lt i →
          (match l.wire with
           | .const _ => none
           | .var y   => some (DMFormula.var y l.neg)
           | .gate j  =>
             if _h : j < i then
               match C.gateToFormula j with
               | some Tj => some (Tj.flip l.neg)
               | none => none
             else none) = some Ts → Ts.vars.Nodup := by
        intro l Ts hlt hEq
        cases hw : l.wire with
        | const _ => simp [hw] at hEq
        | var y =>
          simp only [hw, Option.some.injEq] at hEq; subst hEq
          exact nodup_singleton y
        | gate j =>
          rw [hw] at hlt
          have hj : j < i := hlt
          simp only [hw, hj, dite_true] at hEq
          cases hgj : C.gateToFormula j with
          | none => simp [hgj] at hEq
          | some Tj =>
            rw [hgj] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
            rw [DMFormula.vars_flip]
            exact ih j hj (Nat.lt_trans hj hi) Tj hgj
      have hndL := hsub_nd (C.gate i).lhs Tl hl_lt hTl
      have hndR := hsub_nd (C.gate i).rhs Tr hr_lt hTr
      rw [List.nodup_append]
      refine ⟨hndL, hndR, fun x hxl y hyr hxy => ?_⟩
      subst hxy
      have hextr : ∀ (l : Lit α) (Ts : DMFormula α), l.wire.lt i →
          (match l.wire with
           | .const _ => none
           | .var z   => some (DMFormula.var z l.neg)
           | .gate j  =>
             if _h : j < i then
               match C.gateToFormula j with
               | some Tj => some (Tj.flip l.neg)
               | none => none
             else none) = some Ts →
          x ∈ Ts.vars →
          (l.wire = .var x) ∨ (∃ j < i, l.wire = .gate j ∧ ∃ g ≤ j, (C.gate g).usesWire (.var x) ∧ GatePath C g j) := by
        intro l Ts hlt hEq hxTs
        cases hw : l.wire with
        | const _ => simp [hw] at hEq
        | var z =>
          simp only [hw, Option.some.injEq] at hEq; subst hEq
          simp only [DMFormula.vars, List.mem_singleton] at hxTs; subst hxTs
          exact Or.inl rfl
        | gate j =>
          rw [hw] at hlt
          have hj : j < i := hlt
          simp only [hw, hj, dite_true] at hEq
          cases hgj : C.gateToFormula j with
          | none => simp [hgj] at hEq
          | some Tj =>
            rw [hgj] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
            rw [DMFormula.vars_flip] at hxTs
            exact Or.inr ⟨j, hj, rfl, mem_gateToFormula_path hmin j (Nat.lt_trans hj hi) Tj hgj x hxTs⟩
      rcases hextr (C.gate i).lhs Tl hl_lt hTl hxl with hLvar | ⟨jl, hjl, hLgate, gl, hgl_le, huse_gl, hpl⟩ <;>
      rcases hextr (C.gate i).rhs Tr hr_lt hTr hyr with hRvar | ⟨jr, hjr, hRgate, gr, hgr_le, huse_gr, hpr⟩
      · exact hdis (by rw [hLvar, hRvar])
      · have hgr_lt : gr < i := Nat.lt_of_le_of_lt hgr_le hjr
        have heq := unique_consumer_of_fanout_le_one (hfo_v x) (Nat.lt_trans hgr_lt hi) hi huse_gr (Or.inl hLvar)
        omega
      · have hgl_lt : gl < i := Nat.lt_of_le_of_lt hgl_le hjl
        have heq := unique_consumer_of_fanout_le_one (hfo_v x) (Nat.lt_trans hgl_lt hi) hi huse_gl (Or.inr hRvar)
        omega
      · have hgl_lt : gl < C.size := Nat.lt_trans (Nat.lt_of_le_of_lt hgl_le hjl) hi
        have hgr_lt : gr < C.size := Nat.lt_trans (Nat.lt_of_le_of_lt hgr_le hjr) hi
        have hgeq : gl = gr := unique_consumer_of_fanout_le_one (hfo_v x) hgl_lt hgr_lt huse_gl huse_gr
        subst hgeq
        have hne : jl ≠ jr := fun h => hdis (by rw [hLgate, hRgate, h])
        have hlin := gatePath_linear hfo_g (C.size - gl) gl jl jr rfl hgl_lt (Nat.lt_trans hjl hi) (Nat.lt_trans hjr hi) hpl hpr
        rcases hlin with hlr | hrl
        · cases hlr with
          | refl _ => exact hne rfl
          | @step _ v _ hjlv huse_v hvr =>
            have hv_lt : v < i := Nat.lt_of_le_of_lt hvr.le hjr
            have heq := unique_consumer_of_fanout_le_one (hfo_g jl (Nat.lt_trans hjl hi))
              (Nat.lt_trans hv_lt hi) hi huse_v (Or.inl hLgate)
            omega
        · cases hrl with
          | refl _ => exact hne rfl
          | @step _ v _ hjrv huse_v hvl =>
            have hv_lt : v < i := Nat.lt_of_le_of_lt hvl.le hjl
            have heq := unique_consumer_of_fanout_le_one (hfo_g jr (Nat.lt_trans hjr hi))
              (Nat.lt_trans hv_lt hi) hi huse_v (Or.inr hRgate)
            omega
    · cases hT

theorem total_fanout_le_two_size {α : Type} [DecidableEq α] (C : Circuit α)
    (vars : List α) (hnd : vars.Nodup) :
    (vars.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => fanout C (.gate u)) C.size ≤ 2 * C.size := by
  unfold fanout
  rw [list_sum_map_sumNat, sumNat_swap, ← sumNat_add]
  have h2 : 2 * C.size = sumNat (fun _ => 2) C.size := by
    induction C.size with
    | zero => rfl
    | succ n ih => simp [sumNat]; omega
  rw [h2]
  apply sumNat_le
  intro i hi
  unfold slotUses
  rw [list_sum_map_add]
  have hS : sumNat (fun u => (if (C.gate i).lhs.wire = .gate u then 1 else 0) +
                             (if (C.gate i).rhs.wire = .gate u then 1 else 0)) C.size =
            sumNat (fun u => if (C.gate i).lhs.wire = .gate u then 1 else 0) C.size +
            sumNat (fun u => if (C.gate i).rhs.wire = .gate u then 1 else 0) C.size :=
    sumNat_add _ _ C.size
  rw [hS]
  have hslot : ∀ w : Wire α,
      (vars.map (fun x => if w = .var x then 1 else 0)).sum +
      sumNat (fun u => if w = .gate u then 1 else 0) C.size ≤ 1 := by
    intro w
    cases w with
    | const b =>
      have h1 : (vars.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)) = vars.map (fun _ => 0) := by simp
      have h2 : (fun u => if (Wire.const b : Wire α) = .gate u then 1 else 0) = fun _ => 0 := by funext u; simp
      rw [h1, list_sum_map_zero, h2, sumNat_zero]; omega
    | var y =>
      have h1 : (vars.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)) = vars.map (fun x => if y = x then 1 else 0) := by
        congr 1; funext x; simp
      have h2 : (fun u => if (Wire.var y : Wire α) = .gate u then 1 else 0) = fun _ => 0 := by funext u; simp
      rw [h1, list_sum_eq_one_of_mem_nodup hnd, h2, sumNat_zero]; split <;> omega
    | gate k =>
      have h1 : (vars.map (fun x => if (Wire.gate k : Wire α) = .var x then 1 else 0)) = vars.map (fun _ => 0) := by simp
      have h2 : sumNat (fun u => if (Wire.gate k : Wire α) = .gate u then 1 else 0) C.size =
                sumNat (fun u => if (fun _ => true) u then (if k = u then 1 else 0) else 0) C.size := by
        congr 1; funext u; simp
      rw [h1, list_sum_map_zero, h2, sumNat_indicator_eq]; split <;> omega
  have hl := hslot (C.gate i).lhs.wire
  have hr := hslot (C.gate i).rhs.wire
  omega

/-- **Rule 3 (`ESS`):** `FcLB f (vars.length - 1)` for any nodup list of essential variables. -/
theorem ess_rule {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (hnd : vars.Nodup) (hess : ∀ x ∈ vars, DependsOn f x) :
    FcLB f (vars.length - 1) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  cases hC : C.size with
  | zero =>
    have hle1 : vars.length ≤ 1 := by
      cases hvars : vars with
      | nil => simp
      | cons x1 rest =>
        cases rest with
        | nil => simp
        | cons x2 tail =>
          exfalso
          rw [hvars] at hnd hess
          have hne : x1 ≠ x2 := by
            rw [List.nodup_cons] at hnd
            intro h; subst h; exact hnd.1 (List.mem_cons_self ..)
          have hno_g : ∀ y, ∀ j < C.size, ¬ (C.gate j).usesWire (.var y) := by
            intro y j hj; omega
          have hwf2 := hmin.1.2
          cases ho : C.out.wire with
          | const b =>
            exact not_dependsOn_of_not_used hmin.1 (hno_g x1) (by rw [ho]; simp)
              (by rw [hmin.2.1]; exact hess x1 (List.mem_cons_self ..))
          | var y =>
            by_cases h1 : x1 = y
            · subst h1
              have hne_o : C.out.wire ≠ .var x2 := by rw [ho]; intro h; exact hne (Wire.var.inj h)
              exact not_dependsOn_of_not_used hmin.1 (hno_g x2) hne_o
                (by rw [hmin.2.1]; exact hess x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            · have hne_o : C.out.wire ≠ .var x1 := by rw [ho]; intro h; exact h1 (Wire.var.inj h).symm
              exact not_dependsOn_of_not_used hmin.1 (hno_g x1) hne_o
                (by rw [hmin.2.1]; exact hess x1 (List.mem_cons_self ..))
          | gate j =>
            rw [ho, hC] at hwf2
            exact Nat.not_lt_zero j hwf2
    omega
  | succ s =>
    have hpos : 0 < C.size := by omega
    rcases min_out_is_gate hmin hpos with ⟨o, ho_lt, ho_eq⟩
    have hvar_fo : ∀ x ∈ vars, 1 ≤ fanout C (.var x) := by
      intro x hx
      have hne_o : C.out.wire ≠ .var x := by rw [ho_eq]; simp
      have hex : ∃ j < C.size, (C.gate j).usesWire (.var x) :=
        Classical.byContradiction fun hno =>
          not_dependsOn_of_not_used hmin.1 (fun j hj hu => hno ⟨j, hj, hu⟩) hne_o
            (by rw [hmin.2.1]; exact hess x hx)
      rcases hex with ⟨j, hj, hu⟩
      exact fanout_pos_of_uses hj hu
    have hvar_sum : vars.length ≤ (vars.map (fun x => fanout C (.var x))).sum :=
      list_sum_ge_len vars (fun x => fanout C (.var x)) hvar_fo
    have hgate_sum : C.size - 1 ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
      have haux : sumNat (fun u => if u = o then 0 else 1) C.size ≤
                  sumNat (fun u => fanout C (.gate u)) C.size := by
        apply sumNat_le; intro u hu
        by_cases huo : u = o
        · simp [huo]
        · simp only [huo, ite_false]
          rcases min_gate_live hmin hu with ho' | ⟨j, _, hj, huse⟩
          · rw [ho_eq] at ho'; exact (huo (Wire.gate.inj ho').symm).elim
          · exact fanout_pos_of_uses hj huse
      rw [sumNat_skip_one o C.size] at haux
      simp only [ho_lt, ite_true] at haux
      exact haux
    have htot := total_fanout_le_two_size C vars hnd
    omega

/-- **Rule 4 (`NON_RO`):** If `f` has no read-once De Morgan formula on `vars`, then `FcLB f vars.length`. -/
theorem non_ro_rule {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (hnd : vars.Nodup) (hess : ∀ x ∈ vars, DependsOn f x)
    (hnro : ¬ IsReadOnce f vars) :
    FcLB f vars.length := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hge := ess_rule hnd hess C hmin.1 hmin.2.1
  cases hvars : vars with
  | nil => simp [hvars] at hsz
  | cons v0 vrest =>
    rw [hvars] at hsz hge hnd hess hnro
    have hsz_eq : C.size + 1 = (v0 :: vrest).length := by simp at hsz hge ⊢; omega
    cases hC : C.size with
    | zero =>
      have hvrest : vrest = [] := by
        simp only [hC, List.length_cons] at hsz_eq
        have hlen : vrest.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero hlen
      subst hvrest
      have hwf2 := hmin.1.2
      cases ho : C.out.wire with
      | gate j => rw [ho, hC] at hwf2; exact Nat.not_lt_zero j hwf2
      | const b =>
        exact not_dependsOn_of_not_used hmin.1 (fun j hj => by omega) (by rw [ho]; simp)
          (by rw [hmin.2.1]; exact hess v0 (List.mem_cons_self ..))
      | var y =>
        have hyv : y = v0 := Classical.byContradiction fun hne =>
          not_dependsOn_of_not_used hmin.1 (fun j hj => by omega)
            (by rw [ho]; intro h; exact hne (Wire.var.inj h))
            (by rw [hmin.2.1]; exact hess v0 (List.mem_cons_self ..))
        subst hyv
        apply hnro
        refine ⟨.var y C.out.neg, fun env => ?_, nodup_singleton y, fun z hz => ?_⟩
        · rw [← hmin.2.1]; simp [DMFormula.eval, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire]
        · simp only [DMFormula.vars, List.mem_singleton] at hz; simp [hz]
    | succ s =>
      have hpos : 0 < C.size := by omega
      rcases min_out_is_gate hmin hpos with ⟨o, ho_lt, ho_eq⟩
      let V := v0 :: vrest
      have hV_len : V.length = C.size + 1 := hsz_eq.symm
      have hvar_fo : ∀ x ∈ V, 1 ≤ fanout C (.var x) := by
        intro x hx
        have hne_o : C.out.wire ≠ .var x := by rw [ho_eq]; simp
        have hex : ∃ j < C.size, (C.gate j).usesWire (.var x) :=
          Classical.byContradiction fun hno =>
            not_dependsOn_of_not_used hmin.1 (fun j hj hu => hno ⟨j, hj, hu⟩) hne_o (by rw [hmin.2.1]; exact hess x hx)
        rcases hex with ⟨j, hj, hu⟩
        exact fanout_pos_of_uses hj hu
      have hgate_fo : ∀ u < C.size, u ≠ o → 1 ≤ fanout C (.gate u) := by
        intro u hu huo
        rcases min_gate_live hmin hu with ho' | ⟨j, _, hj, huse⟩
        · rw [ho_eq] at ho'; exact (huo (Wire.gate.inj ho').symm).elim
        · exact fanout_pos_of_uses hj huse
      have htot := total_fanout_le_two_size C V hnd
      have hvar_sum : V.length ≤ (V.map (fun x => fanout C (.var x))).sum :=
        list_sum_ge_len V (fun x => fanout C (.var x)) hvar_fo
      have hgate_sum : C.size - 1 ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
        have h1 : sumNat (fun u => if u = o then 0 else 1) C.size ≤
                  sumNat (fun u => fanout C (.gate u)) C.size := by
          apply sumNat_le; intro u hu
          by_cases huo : u = o
          · simp [huo]
          · simp [huo]; exact hgate_fo u hu huo
        rw [sumNat_skip_one o C.size] at h1
        simp only [ho_lt, ite_true] at h1
        exact h1
      have hV_eq : (V.map (fun x => fanout C (.var x))).sum = V.length := by omega
      have hG_eq : sumNat (fun u => fanout C (.gate u)) C.size = C.size - 1 := by omega
      -- Deduce `∀ u < C.size, fanout C (.gate u) ≤ 1`
      have hfo_g : ∀ u < C.size, fanout C (.gate u) ≤ 1 := by
        intro u hu
        apply Classical.byContradiction
        intro hgt
        have hge2 : 2 ≤ fanout C (.gate u) := by omega
        have hdiff : ∀ n, u < n → n ≤ C.size →
            sumNat (fun k => if k = o then 0 else 1) n + 1 ≤ sumNat (fun k => fanout C (.gate k)) n := by
          intro n
          induction n with
          | zero => omega
          | succ m ih =>
            intro hum hm
            simp only [sumNat]
            by_cases hmu : u = m
            · subst hmu
              have hrest : sumNat (fun k => if k = o then 0 else 1) u ≤ sumNat (fun k => fanout C (.gate k)) u := by
                apply sumNat_le; intro k hk
                by_cases hko : k = o
                · simp [hko]
                · simp [hko]; exact hgate_fo k (by omega) hko
              by_cases huo : u = o
              · subst huo; simp only [ite_true] at hrest ⊢; omega
              · simp only [huo, ite_false] at hrest ⊢; omega
            · have h1 := ih (by omega) (by omega)
              by_cases hmo : m = o
              · simp only [hmo, ite_true] at h1 ⊢; omega
              · have h2 := hgate_fo m (by omega) hmo
                simp only [hmo, ite_false] at h1 ⊢; omega
        have hbig := hdiff C.size hu (Nat.le_refl _)
        rw [sumNat_skip_one o C.size] at hbig
        simp only [ho_lt, ite_true] at hbig
        omega
      -- Deduce `∀ x ∈ V, fanout C (.var x) ≤ 1` and `∀ y ∉ V, fanout C (.var y) = 0`
      have hfo_inV : ∀ x ∈ V, fanout C (.var x) ≤ 1 := by
        intro x hx
        apply Classical.byContradiction
        intro hgt
        have hbig := list_sum_ge_len_succ V (fun z => fanout C (.var z)) hvar_fo hx (by omega)
        omega
      have hfo_notV : ∀ y, y ∉ V → fanout C (.var y) = 0 := by
        intro y hy
        apply Classical.byContradiction
        intro hne
        have hpos_y : 1 ≤ fanout C (.var y) := by omega
        have hnd' : (y :: V).Nodup := List.nodup_cons.mpr ⟨hy, hnd⟩
        have htot' := total_fanout_le_two_size C (y :: V) hnd'
        simp only [List.map_cons, List.sum_cons] at htot'
        omega
      have hfo_all : ∀ x, fanout C (.var x) ≤ 1 := by
        intro x
        by_cases hx : x ∈ V
        · exact hfo_inV x hx
        · rw [hfo_notV x hx]; omega
      rcases min_gateToFormula_some hmin o ho_lt with ⟨To, hTo_eq, hTo_ev⟩
      have hnd_To : To.vars.Nodup := gateToFormula_nodup_of_fo1 hmin hfo_g hfo_all o ho_lt To hTo_eq
      let T := To.flip C.out.neg
      apply hnro
      refine ⟨T, fun env => ?_, ?_, ?_⟩
      · rw [DMFormula.eval_flip, hTo_ev env, ← hmin.2.1]
        simp [Circuit.eval, Circuit.evalLit, ho_eq, Circuit.evalWire]
      · rw [DMFormula.vars_flip]; exact hnd_To
      · intro x hx
        rw [DMFormula.vars_flip] at hx
        rcases mem_gateToFormula_path hmin o ho_lt To hTo_eq x hx with ⟨g, hgo, huse_g, _⟩
        have hpos_x := fanout_pos_of_uses (Nat.lt_of_le_of_lt hgo ho_lt) huse_g
        exact Classical.byContradiction fun hnotin => by have := hfo_notV x hnotin; omega

/-! ### Rules 5–8: `F1_PAIR_NN`, `F1_PAIR_CN`, `F1_PAIR_NC`, `F1_PAIR_CC` -/

theorem fanout1_of_restrict_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need)
    {v : α} {a : Bool}
    (hdep : DependsOn f v)
    (hnc : NonConst (restrictFn f v (!a)))
    (hlb : FcLB (restrictFn f v (!a)) (need - 2)) :
    ∃ g < C.size,
      fanout C (.var v) = 1 ∧
      C.out.wire ≠ .var v ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a := by
  rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨!a, hnc⟩ with ⟨g, hg, huse⟩
  have hfo_ge1 : 1 ≤ fanout C (.var v) := fanout_pos_of_uses hg huse
  have hwc := master_wire_count_lb hmin (assign1 v (!a))
    (by rw [restrictPartial_assign1]; exact hnc)
    [v] (nodup_singleton v)
    (fun y hy => by simp at hy; subst hy; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo1 : fanout C (.var v) = 1 := by omega
  have hno_out : C.out.wire ≠ .var v := by
    intro ho
    rcases hnc with ⟨e1, e2, hne⟩
    apply hne
    simp only [restrictFn, ← hmin.2.1, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_same]
  have hctrl : (C.gate g).ctrlOfWire (.var v) = a := by
    apply Classical.byContradiction
    intro hne
    have hca : (C.gate g).ctrlOfWire (.var v) = !a := by
      cases h : (C.gate g).ctrlOfWire (.var v) <;> cases a <;> simp_all
    have hcg : constUnder C (assign1 v (!a)) g = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v (!a)) hg huse (by simp [assign1, hca])
    rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin v (!a) hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v (!a)) u then slackUnder C (assign1 v (!a)) u else 0) hk
    simp only [hck, ite_true] at hsum
    omega
  exact ⟨g, hg, hfo1, hno_out, huse, hctrl⟩

def F1ShareKilled {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (v1 : α) (a1 : Bool) (v2 : α) (a2 : Bool) : Prop :=
  let fc1 := restrictFn f v1 a1
  let fc2 := restrictFn f v2 a2
  let fnn := restrictFn (restrictFn f v1 (!a1)) v2 (!a2)
  (DependsOn fc1 v2 ∨ DependsOn fc2 v1 ∨ fc1 ≠ fc2) ∨
  (NonConst fc1 ∧ FcLB fc1 (need - 2)) ∨
  (NonConst fnn ∧ FcLB fnn (need - 1))

theorem f1_pair_gates_ne {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need)
    {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    {g1 g2 : Nat} (hg1 : g1 < C.size) (hg2 : g2 < C.size)
    (hfo1 : fanout C (.var v1) = 1) (hno_o1 : C.out.wire ≠ .var v1)
    (huse1 : (C.gate g1).usesWire (.var v1)) (hctrl1 : (C.gate g1).ctrlOfWire (.var v1) = a1)
    (hfo2 : fanout C (.var v2) = 1) (hno_o2 : C.out.wire ≠ .var v2)
    (huse2 : (C.gate g2).usesWire (.var v2)) (hctrl2 : (C.gate g2).ctrlOfWire (.var v2) = a2)
    (hkill : F1ShareKilled f need v1 a1 v2 a2) :
    g1 ≠ g2 := by
  intro heq
  subst g2
  rcases hkill with hnot_share | ⟨hnc1, hlb1⟩ | ⟨hncnn, hlbnn⟩
  · have honly1 : ∀ j < C.size, (C.gate j).usesWire (.var v1) → j = g1 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu huse1
    have honly2 : ∀ j < C.size, (C.gate j).usesWire (.var v2) → j = g1 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu huse2
    have hcg1 : constUnder C (assign1 v1 a1) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 huse1 (by simp [assign1, hctrl1])
    have hcg2 : constUnder C (assign1 v2 a2) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg1 huse2 (by simp [assign1, hctrl2])
    have hnd1 : ¬ DependsOn (restrictFn f v1 a1) v2 := by
      rw [← hmin.2.1, ← restrictPartial_assign1]
      exact not_dependsOn_of_unique_gate_const hmin.1 (assign1 v1 a1) hg1 honly2 hno_o2 hcg1
    have hnd2 : ¬ DependsOn (restrictFn f v2 a2) v1 := by
      rw [← hmin.2.1, ← restrictPartial_assign1]
      exact not_dependsOn_of_unique_gate_const hmin.1 (assign1 v2 a2) hg1 honly1 hno_o1 hcg2
    have hfc_eq : restrictFn f v1 a1 = restrictFn f v2 a2 := by
      funext env
      rw [← hmin.2.1]
      simp only [restrictFn]
      let e1 := update env v1 a1
      let e2 := update env v2 a2
      have hgate_eq : ∀ i < C.size, C.evalGate e1 i = C.evalGate e2 i := by
        intro i
        induction i using Nat.strongRecOn with
        | _ i ih =>
          intro hi
          by_cases hig : i = g1
          · subst i
            have hc1 : C.evalGate e1 g1 = (C.gate g1).op.ctrlVal := by
              rw [Circuit.evalGate_eq hmin.1 e1 hg1]
              by_cases hl : (C.gate g1).lhs.wire = .var v1
              · have hc : ctrlOfLit (C.gate g1).op (C.gate g1).lhs = a1 := by
                  simp [Gate.ctrlOfWire, hl] at hctrl1; exact hctrl1
                simp only [Circuit.evalLit, hl, Circuit.evalWire, e1, update_same, ← hc, evalLit_ctrlOfLit]
                exact GateOp.eval_ctrl_left _ _
              · have hr : (C.gate g1).rhs.wire = .var v1 := by rcases huse1 with h | h; exact (hl h).elim; exact h
                have hc : ctrlOfLit (C.gate g1).op (C.gate g1).rhs = a1 := by
                  simp [Gate.ctrlOfWire, hl] at hctrl1; exact hctrl1
                simp only [Circuit.evalLit, hr, Circuit.evalWire, e1, update_same, ← hc, evalLit_ctrlOfLit]
                exact GateOp.eval_ctrl_right _ _
            have hc2 : C.evalGate e2 g1 = (C.gate g1).op.ctrlVal := by
              rw [Circuit.evalGate_eq hmin.1 e2 hg1]
              by_cases hl : (C.gate g1).lhs.wire = .var v2
              · have hc : ctrlOfLit (C.gate g1).op (C.gate g1).lhs = a2 := by
                  simp [Gate.ctrlOfWire, hl] at hctrl2; exact hctrl2
                simp only [Circuit.evalLit, hl, Circuit.evalWire, e2, update_same, ← hc, evalLit_ctrlOfLit]
                exact GateOp.eval_ctrl_left _ _
              · have hr : (C.gate g1).rhs.wire = .var v2 := by rcases huse2 with h | h; exact (hl h).elim; exact h
                have hc : ctrlOfLit (C.gate g1).op (C.gate g1).rhs = a2 := by
                  simp [Gate.ctrlOfWire, hl] at hctrl2; exact hctrl2
                simp only [Circuit.evalLit, hr, Circuit.evalWire, e2, update_same, ← hc, evalLit_ctrlOfLit]
                exact GateOp.eval_ctrl_right _ _
            rw [hc1, hc2]
          · rw [Circuit.evalGate_eq hmin.1 e1 hi, Circuit.evalGate_eq hmin.1 e2 hi]
            have ⟨hl, hr⟩ := hmin.1.1 i hi
            have hnv1 : ¬ (C.gate i).usesWire (.var v1) := fun hu => hig (honly1 i hi hu)
            have hnv2 : ¬ (C.gate i).usesWire (.var v2) := fun hu => hig (honly2 i hi hu)
            have hW : ∀ (w : Wire α), w.lt i → w ≠ .var v1 → w ≠ .var v2 →
                C.evalWire e1 w = C.evalWire e2 w := by
              intro w hw hn1 hn2
              cases w with
              | const c => rfl
              | var y =>
                have h1 : y ≠ v1 := fun h => hn1 (by rw [h])
                have h2 : y ≠ v2 := fun h => hn2 (by rw [h])
                simp [Circuit.evalWire, e1, e2, update_other env h1, update_other env h2]
              | gate j => exact ih j hw (Nat.lt_trans hw hi)
            simp only [Circuit.evalLit,
              hW _ hl (fun h => hnv1 (Or.inl h)) (fun h => hnv2 (Or.inl h)),
              hW _ hr (fun h => hnv1 (Or.inr h)) (fun h => hnv2 (Or.inr h))]
      simp only [Circuit.eval, Circuit.evalLit]
      have hwf2 := hmin.1.2
      cases ho : C.out.wire with
      | const c => rfl
      | var y =>
        have h1 : y ≠ v1 := fun h => hno_o1 (by rw [ho, h])
        have h2 : y ≠ v2 := fun h => hno_o2 (by rw [ho, h])
        simp [Circuit.evalWire, update_other env h1, update_other env h2]
      | gate j =>
        rw [ho] at hwf2
        simp only [Circuit.evalWire]
        exact congrArg (fun v => xor v C.out.neg) (hgate_eq j hwf2)
    rcases hnot_share with h | h | h
    · exact hnd1 h
    · exact hnd2 h
    · exact h hfc_eq
  · have hcg : constUnder C (assign1 v1 a1) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 huse1 (by simp [assign1, hctrl1])
    rcases exists_min_true (countTrue_pos_of_true hg1 hcg) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin v1 a1 hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v1 a1) u then slackUnder C (assign1 v1 a1) u else 0) hk
    simp only [hck, ite_true] at hsum
    have hwc := master_wire_count_lb hmin (assign1 v1 a1)
      (by rw [restrictPartial_assign1]; exact hnc1)
      [v1] (nodup_singleton v1)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  · have hwc := master_wire_count_lb hmin (assign2 v1 (!a1) v2 (!a2))
      (by rw [restrictPartial_assign2 f hvne]; exact hncnn)
      [v1, v2] (by simp [hvne])
      (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [assign2, Ne.symm hvne])
      (by rw [restrictPartial_assign2 f hvne]; exact hlbnn)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega

theorem no_gate_uses_both_of_f1_pair {α : Type} [DecidableEq α] {C : Circuit α}
    {v1 v2 : α} {g1 g2 : Nat} (hg1 : g1 < C.size) (hg2 : g2 < C.size) (hne : g1 ≠ g2)
    (hfo1 : fanout C (.var v1) = 1) (huse1 : (C.gate g1).usesWire (.var v1))
    (hfo2 : fanout C (.var v2) = 1) (huse2 : (C.gate g2).usesWire (.var v2))
    {k : Nat} (hk : k < C.size) (a1 a2 : Bool) :
    ¬ ((∃ x, (C.gate k).lhs.wire = .var x ∧ (assign2 v1 a1 v2 a2 x).isSome) ∧
       (∃ y, (C.gate k).rhs.wire = .var y ∧ (assign2 v1 a1 v2 a2 y).isSome)) := by
  rintro ⟨⟨x, hxl, hsx⟩, ⟨y, hyr, hsy⟩⟩
  have hxv : x = v1 ∨ x = v2 := by
    by_cases h1 : x = v1
    · exact Or.inl h1
    · by_cases h2 : x = v2
      · exact Or.inr h2
      · simp [assign2, h1, h2] at hsx
  have hyv : y = v1 ∨ y = v2 := by
    by_cases h1 : y = v1
    · exact Or.inl h1
    · by_cases h2 : y = v2
      · exact Or.inr h2
      · simp [assign2, h1, h2] at hsy
  rcases hxv with hx1 | hx2 <;> rcases hyv with hy1 | hy2
  · rw [hx1] at hxl; rw [hy1] at hyr
    have h2 : 2 ≤ slotUses (C.gate k) (.var v1) := by unfold slotUses; simp [hxl, hyr]
    have hle := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) (.var v1)) hk
    unfold fanout at hfo1; omega
  · rw [hx1] at hxl; rw [hy2] at hyr
    have h1 := unique_consumer_of_fanout_le_one (by omega : fanout C (.var v1) ≤ 1) hk hg1 (Or.inl hxl) huse1
    have h2 := unique_consumer_of_fanout_le_one (by omega : fanout C (.var v2) ≤ 1) hk hg2 (Or.inr hyr) huse2
    omega
  · rw [hx2] at hxl; rw [hy1] at hyr
    have h1 := unique_consumer_of_fanout_le_one (by omega : fanout C (.var v2) ≤ 1) hk hg2 (Or.inl hxl) huse2
    have h2 := unique_consumer_of_fanout_le_one (by omega : fanout C (.var v1) ≤ 1) hk hg1 (Or.inr hyr) huse1
    omega
  · rw [hx2] at hxl; rw [hy2] at hyr
    have h2 : 2 ≤ slotUses (C.gate k) (.var v2) := by unfold slotUses; simp [hxl, hyr]
    have hle := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) (.var v2)) hk
    unfold fanout at hfo2; omega

/-- **Rule 5: `F1_PAIR_NN`** -/
theorem f1_pair_nn_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc_n1 : NonConst (restrictFn f v1 (!a1))) (hpr1 : FcLB (restrictFn f v1 (!a1)) (need - 2))
    (hnc_n2 : NonConst (restrictFn f v2 (!a2))) (hpr2 : FcLB (restrictFn f v2 (!a2)) (need - 2))
    (_hshare : F1ShareKilled f need v1 a1 v2 a2)
    (hnc_nn : NonConst (restrictFn (restrictFn f v1 (!a1)) v2 (!a2)))
    (hnn : FcLB (restrictFn (restrictFn f v1 (!a1)) v2 (!a2)) (need - 2)) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep1 hnc_n1 hpr1 with ⟨g1, hg1, hfo1, _, _, _⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep2 hnc_n2 hpr2 with ⟨g2, hg2, hfo2, _, _, _⟩
  have hwc := master_wire_count_lb hmin (assign2 v1 (!a1) v2 (!a2))
    (by rw [restrictPartial_assign2 f hvne]; exact hnc_nn)
    [v1, v2] (by simp [hvne])
    (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [assign2, Ne.symm hvne])
    (by rw [restrictPartial_assign2 f hvne]; exact hnn)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-- **Rule 6: `F1_PAIR_CN`** -/
theorem f1_pair_cn_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc_n1 : NonConst (restrictFn f v1 (!a1))) (hpr1 : FcLB (restrictFn f v1 (!a1)) (need - 2))
    (hnc_n2 : NonConst (restrictFn f v2 (!a2))) (hpr2 : FcLB (restrictFn f v2 (!a2)) (need - 2))
    (hshare : F1ShareKilled f need v1 a1 v2 a2)
    (hnc_cn : NonConst (restrictFn (restrictFn f v1 a1) v2 (!a2)))
    (hcn : FcLB (restrictFn (restrictFn f v1 a1) v2 (!a2)) (need - 3)) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep1 hnc_n1 hpr1 with ⟨g1, hg1, hfo1, hno1, huse1, hctrl1⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep2 hnc_n2 hpr2 with ⟨g2, hg2, hfo2, hno2, huse2, hctrl2⟩
  have hgne := f1_pair_gates_ne hmin hsz hvne hg1 hg2 hfo1 hno1 huse1 hctrl1 hfo2 hno2 huse2 hctrl2 hshare
  let σ := assign2 v1 a1 v2 (!a2)
  have hcg1 : constUnder C σ g1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg1 huse1 (by simp [σ, assign2, hctrl1])
  rcases exists_min_true (countTrue_pos_of_true hg1 hcg1) with ⟨k, hk, hck, hmin_k⟩
  have hsl := min_constUnder_slack_pos hmin σ hk hmin_k
    (no_gate_uses_both_of_f1_pair hg1 hg2 hgne hfo1 huse1 hfo2 huse2 hk a1 (!a2))
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hk
  simp only [hck, ite_true] at hsum
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign2 f hvne]; exact hnc_cn)
    [v1, v2] (by simp [hvne])
    (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [σ, assign2, Ne.symm hvne])
    (by rw [restrictPartial_assign2 f hvne]; exact hcn)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-- **Rule 7: `F1_PAIR_NC`** -/
theorem f1_pair_nc_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc_n1 : NonConst (restrictFn f v1 (!a1))) (hpr1 : FcLB (restrictFn f v1 (!a1)) (need - 2))
    (hnc_n2 : NonConst (restrictFn f v2 (!a2))) (hpr2 : FcLB (restrictFn f v2 (!a2)) (need - 2))
    (hshare : F1ShareKilled f need v1 a1 v2 a2)
    (hnc_nc : NonConst (restrictFn (restrictFn f v1 (!a1)) v2 a2))
    (hnc_lb : FcLB (restrictFn (restrictFn f v1 (!a1)) v2 a2) (need - 3)) :
    FcLB f need := by
  have hshare' : F1ShareKilled f need v2 a2 v1 a1 := by
    rcases hshare with (h1 | h2 | h3) | ⟨hnc, hlb⟩ | ⟨hnc, hlb⟩
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr (Or.inr h3.symm))
    · by_cases heq : restrictFn f v1 a1 = restrictFn f v2 a2
      · rw [heq] at hnc hlb; exact Or.inr (Or.inl ⟨hnc, hlb⟩)
      · exact Or.inl (Or.inr (Or.inr (Ne.symm heq)))
    · rw [restrictFn_comm f hvne] at hnc hlb
      exact Or.inr (Or.inr ⟨hnc, hlb⟩)
  rw [restrictFn_comm f hvne] at hnc_nc hnc_lb
  exact f1_pair_cn_rule (Ne.symm hvne) hdep2 hdep1 hnc_n2 hpr2 hnc_n1 hpr1 hshare' hnc_nc hnc_lb

/-- **Rule 8: `F1_PAIR_CC` (WITH MANDATORY SOUNDNESS GUARD `DependsOn fc1 v2 ∧ DependsOn fc2 v1`)!** -/
theorem f1_pair_cc_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    {v1 v2 : α} (hvne : v1 ≠ v2) {a1 a2 : Bool}
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc_n1 : NonConst (restrictFn f v1 (!a1))) (hpr1 : FcLB (restrictFn f v1 (!a1)) (need - 2))
    (hnc_n2 : NonConst (restrictFn f v2 (!a2))) (hpr2 : FcLB (restrictFn f v2 (!a2)) (need - 2))
    (hguard1 : DependsOn (restrictFn f v1 a1) v2)
    (hguard2 : DependsOn (restrictFn f v2 a2) v1)
    (hnc_c1 : NonConst (restrictFn f v1 a1)) (hc1 : FcLB (restrictFn f v1 a1) (need - 3))
    (hnc_c2 : NonConst (restrictFn f v2 a2)) (hc2 : FcLB (restrictFn f v2 a2) (need - 3))
    (hnc_cc : NonConst (restrictFn (restrictFn f v1 a1) v2 a2))
    (hcc : FcLB (restrictFn (restrictFn f v1 a1) v2 a2) (need - 4)) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep1 hnc_n1 hpr1 with ⟨g1, hg1, hfo1, hno1, huse1, hctrl1⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep2 hnc_n2 hpr2 with ⟨g2, hg2, hfo2, hno2, huse2, hctrl2⟩
  have hshare : F1ShareKilled f need v1 a1 v2 a2 := Or.inl (Or.inl hguard1)
  have hgne := f1_pair_gates_ne hmin hsz hvne hg1 hg2 hfo1 hno1 huse1 hctrl1 hfo2 hno2 huse2 hctrl2 hshare
  have hfo_g1 : fanout C (.gate g1) = 1 := by
    have hcg1 : constUnder C (assign1 v1 a1) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 huse1 (by simp [assign1, hctrl1])
    have hpos1 := constUnder_fanout_pos hmin (assign1 v1 a1)
      (by rw [restrictPartial_assign1]; exact hnc_c1) hg1 hcg1
    rcases exists_min_true (countTrue_pos_of_true hg1 hcg1) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin v1 a1 hk hmin_k
    have hsum_sl := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v1 a1) u then slackUnder C (assign1 v1 a1) u else 0) hk
    simp only [hck, ite_true] at hsum_sl
    have hsum_fo := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v1 a1) u then fanout C (.gate u) - 1 else 0) hg1
    simp only [hcg1, ite_true] at hsum_fo
    have hwc := master_wire_count_lb hmin (assign1 v1 a1)
      (by rw [restrictPartial_assign1]; exact hnc_c1)
      [v1] (nodup_singleton v1)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hc1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  have hfo_g2 : fanout C (.gate g2) = 1 := by
    have hcg2 : constUnder C (assign1 v2 a2) g2 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg2 huse2 (by simp [assign1, hctrl2])
    have hpos2 := constUnder_fanout_pos hmin (assign1 v2 a2)
      (by rw [restrictPartial_assign1]; exact hnc_c2) hg2 hcg2
    rcases exists_min_true (countTrue_pos_of_true hg2 hcg2) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin v2 a2 hk hmin_k
    have hsum_sl := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v2 a2) u then slackUnder C (assign1 v2 a2) u else 0) hk
    simp only [hck, ite_true] at hsum_sl
    have hsum_fo := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v2 a2) u then fanout C (.gate u) - 1 else 0) hg2
    simp only [hcg2, ite_true] at hsum_fo
    have hwc := master_wire_count_lb hmin (assign1 v2 a2)
      (by rw [restrictPartial_assign1]; exact hnc_c2)
      [v2] (nodup_singleton v2)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hc2)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  have hnot_12 : ¬ (C.gate g2).usesWire (.gate g1) := by
    intro h12
    have hcg1_c1 : constUnder C (assign1 v1 a1) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 huse1 (by simp [assign1, hctrl1])
    have hno_og1 : C.out.wire ≠ .gate g1 :=
      constUnder_not_out hmin.2.1 (assign1 v1 a1) (by rw [restrictPartial_assign1]; exact hnc_c1) hcg1_c1
    have hcg2_c2 : constUnder C (assign1 v2 a2) g2 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg2 huse2 (by simp [assign1, hctrl2])
    have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 v2 a2)
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu huse1) hno1
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg2 hu h12) hno_og1 hcg2_c2
    rw [hmin.2.1, restrictPartial_assign1] at hnd
    exact hnd hguard2
  have hnot_21 : ¬ (C.gate g1).usesWire (.gate g2) := by
    intro h21
    have hcg2_c2 : constUnder C (assign1 v2 a2) g2 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg2 huse2 (by simp [assign1, hctrl2])
    have hno_og2 : C.out.wire ≠ .gate g2 :=
      constUnder_not_out hmin.2.1 (assign1 v2 a2) (by rw [restrictPartial_assign1]; exact hnc_c2) hcg2_c2
    have hcg1_c1 : constUnder C (assign1 v1 a1) g1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 huse1 (by simp [assign1, hctrl1])
    have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 v1 a1)
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg2 hu huse2) hno2
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu h21) hno_og2 hcg1_c1
    rw [hmin.2.1, restrictPartial_assign1] at hnd
    exact hnd hguard1
  let σ := assign2 v1 a1 v2 a2
  have hcg1 : constUnder C σ g1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg1 huse1 (by simp [σ, assign2, hctrl1])
  have hcg2 : constUnder C σ g2 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg2 huse2 (by simp [σ, assign2, Ne.symm hvne, hctrl2])
  rcases exists_min_true (countTrue_pos_of_true hg1 hcg1) with ⟨m1, hm1, hcm1, hmin1⟩
  have hno_both := fun {k} (hk : k < C.size) =>
    no_gate_uses_both_of_f1_pair hg1 hg2 hgne hfo1 huse1 hfo2 huse2 hk
  have hsl1 := min_constUnder_slack_pos hmin σ hm1 hmin1 (hno_both hm1 a1 a2)
  have hsum_slack2 : 2 ≤ sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size := by
    by_cases hm1_g : m1 = g1 ∨ m1 = g2
    · let S' : Nat → Bool := fun i => constUnder C σ i && !(i == m1)
      have hS'_pos : 0 < countTrue S' C.size := by
        rcases hm1_g with rfl | rfl
        · exact countTrue_pos_of_true hg2 (by simp [S', hcg2, Ne.symm hgne])
        · exact countTrue_pos_of_true hg1 (by simp [S', hcg1, hgne])
      rcases exists_min_true hS'_pos with ⟨m2, hm2, hS'm2, hmin2⟩
      simp only [S', Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hS'm2
      have hm12 : m1 < m2 := by
        have hnotlt : ¬ (m2 < m1) := fun h => by have := hmin1 m2 h; simp_all
        omega
      have hsl2 : 1 ≤ slackUnder C σ m2 := by
        apply Classical.byContradiction
        intro hnot
        have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m2).lhs.wire = true ∧
                            wireConstUnder C σ (C.gate m2).rhs.wire = true := by
          unfold slackUnder inConst at hnot
          cases hl : wireConstUnder C σ (C.gate m2).lhs.wire <;>
          cases hr : wireConstUnder C σ (C.gate m2).rhs.wire <;> simp_all
        have hmem_small : ∀ w : Wire α, w.lt m2 → wireConstUnder C σ w = true →
            (∀ b, w ≠ .const b) → w = .gate m1 ∨ w = .var v1 ∨ w = .var v2 := by
          intro w hw hwc hnc
          cases w with
          | const b => exact (hnc b rfl).elim
          | var z =>
            by_cases hz1 : z = v1
            · exact Or.inr (Or.inl (by rw [hz1]))
            · by_cases hz2 : z = v2
              · exact Or.inr (Or.inr (by rw [hz2]))
              · simp [wireConstUnder, σ, assign2, hz1, hz2] at hwc
          | gate j =>
            have hjm2 : j < m2 := hw
            simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc
            by_cases hjm1 : j = m1
            · exact Or.inl (by rw [hjm1])
            · have := hmin2 j hjm2
              simp [S', hwc.2, hjm1] at this
        have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m2 hm2
        have hdis := min_distinct_inputs hmin hm2
        have hL := hmem_small _ hl_lt hl_c (fun b => min_no_const_lhs hmin hm2 b)
        have hR := hmem_small _ hr_lt hr_c (fun b => min_no_const_rhs hmin hm2 b)
        have hcase_mv : ∀ (v : α), (C.gate m2).usesWire (.gate m1) → (C.gate m2).usesWire (.var v) →
            (v = v1 ∨ v = v2) → False := by
          intro v hum1 huv hv
          rcases hv with rfl | rfl
          · have hm2_g1 := unique_consumer_of_fanout_le_one (by omega) hm2 hg1 huv huse1
            subst hm2_g1
            rcases hm1_g with rfl | rfl
            · exact hS'm2.2 rfl
            · exact hnot_21 hum1
          · have hm2_g2 := unique_consumer_of_fanout_le_one (by omega) hm2 hg2 huv huse2
            subst hm2_g2
            rcases hm1_g with rfl | rfl
            · exact hnot_12 hum1
            · exact hS'm2.2 rfl
        rcases hL with hL1 | hL2 | hL3 <;> rcases hR with hR1 | hR2 | hR3
        · exact hdis (by rw [hL1, hR1])
        · exact hcase_mv v1 (Or.inl hL1) (Or.inr hR2) (Or.inl rfl)
        · exact hcase_mv v2 (Or.inl hL1) (Or.inr hR3) (Or.inr rfl)
        · exact hcase_mv v1 (Or.inr hR1) (Or.inl hL2) (Or.inl rfl)
        · exact hdis (by rw [hL2, hR2])
        · exact hno_both hm2 a1 a2 ⟨⟨v1, hL2, by simp [assign2]⟩, ⟨v2, hR3, by simp [assign2, Ne.symm hvne]⟩⟩
        · exact hcase_mv v2 (Or.inr hR1) (Or.inl hL3) (Or.inr rfl)
        · exact hno_both hm2 a1 a2 ⟨⟨v2, hL3, by simp [assign2, Ne.symm hvne]⟩, ⟨v1, hR2, by simp [assign2]⟩⟩
        · exact hdis (by rw [hL3, hR3])
      have htwo : ∀ n, m1 < n → m2 < n →
          (if constUnder C σ m1 then slackUnder C σ m1 else 0) +
          (if constUnder C σ m2 then slackUnder C σ m2 else 0) ≤
          sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) n := by
        intro n
        induction n with
        | zero => omega
        | succ t iht =>
          intro h1t h2t
          simp only [sumNat]
          by_cases h2eq : m2 = t
          · subst h2eq
            have := sumNat_ge_of_elem (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm12
            omega
          · have := iht (by omega) (by omega); omega
      have := htwo C.size hm1 hm2
      simp only [hcm1, hS'm2.1, ite_true] at this
      omega
    · have hm1_ne1 : m1 ≠ g1 := fun h => hm1_g (Or.inl h)
      have hm1_ne2 : m1 ≠ g2 := fun h => hm1_g (Or.inr h)
      have hnw : ∀ w : Wire α, w.lt m1 → (C.gate m1).usesWire w → (∀ b, w ≠ .const b) →
          wireConstUnder C σ w = false := by
        intro w hw huse hnc
        cases w with
        | const b => exact (hnc b rfl).elim
        | gate j =>
          have hjm1 : j < m1 := hw
          simp [wireConstUnder, hmin1 j hjm1]
        | var z =>
          simp only [wireConstUnder, σ, assign2]
          by_cases hz1 : z = v1
          · subst hz1
            exact (hm1_ne1 (unique_consumer_of_fanout_le_one (by omega) hm1 hg1 huse huse1)).elim
          · by_cases hz2 : z = v2
            · subst hz2
              exact (hm1_ne2 (unique_consumer_of_fanout_le_one (by omega) hm1 hg2 huse huse2)).elim
            · simp [hz1, hz2]
      have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m1 hm1
      have hnl := hnw _ hl_lt (Or.inl rfl) (fun b => min_no_const_lhs hmin hm1 b)
      have hnr := hnw _ hr_lt (Or.inr rfl) (fun b => min_no_const_rhs hmin hm1 b)
      have hsl2 : slackUnder C σ m1 = 2 := by simp [slackUnder, inConst, hnl, hnr]
      have hge := sumNat_ge_of_elem
        (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm1
      simp only [hcm1, hsl2, ite_true] at hge
      omega
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign2 f hvne]; exact hnc_cc)
    [v1, v2] (by simp [hvne])
    (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [σ, assign2, Ne.symm hvne])
    (by rw [restrictPartial_assign2 f hvne]; exact hcc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-! ### Rule 9: `FIRST_GATE` (ALL 9 KILL MODES `km1`..`km9`!) + Lemma P3 -/

theorem gate0_fo_ge_two {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {x y : α} {b : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdep : DependsOn (restrictFn f y b) x) :
    2 ≤ fanout C (.var x) := by
  have hfo1 : 1 ≤ fanout C (.var x) := fanout_pos_of_uses hpos huse_x
  apply Classical.byContradiction
  intro hnot
  have hle1 : fanout C (.var x) ≤ 1 := by omega
  have hno_out : C.out.wire ≠ .var x := min_out_ne_var hmin hpos x
  have hcg0 : constUnder C (assign1 y b) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 y b) hpos huse_y (by simp [assign1, hctrl_y])
  have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 y b) hpos
    (fun j hj hu => unique_consumer_of_fanout_le_one hle1 hj hpos hu huse_x)
    hno_out hcg0
  rw [hmin.2.1, restrictPartial_assign1] at hnd
  exact hnd hdep

theorem gate0_ctrl_elim {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {x : α} {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a)
    (hnc : NonConst (restrictFn f x a)) {m : Nat}
    (hlb : FcLB (restrictFn f x a) m) :
    m + fanout C (.var x) + 1 ≤ C.size := by
  have hcg0 : constUnder C (assign1 x a) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x a) hpos huse_x (by simp [assign1, hctrl_x])
  have hsl0 : 1 ≤ slackUnder C (assign1 x a) 0 :=
    min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C (assign1 x a) u then slackUnder C (assign1 x a) u else 0) hpos
  simp only [hcg0, ite_true] at hsum
  have hwc := master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

theorem gate0_fo2_second_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x : α} {a : Bool}
    (huse0 : (C.gate 0).usesWire (.var x)) (_hctrl0 : (C.gate 0).ctrlOfWire (.var x) = a)
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (need - 3)) :
    ∃ h : Nat, 0 < h ∧ h < C.size ∧
      fanout C (.var x) = 2 ∧
      (C.gate h).usesWire (.var x) ∧
      (C.gate h).ctrlOfWire (.var x) = a ∧
      ∀ j < C.size, (C.gate j).usesWire (.var x) → j = 0 ∨ j = h := by
  have hwc := master_wire_count_lb hmin (assign1 x (!a))
    (by rw [restrictPartial_assign1]; exact hnc_nc)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_nc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo_eq2 : fanout C (.var x) = 2 := by omega
  have hex_h : ∃ h, 0 < h ∧ h < C.size ∧ (C.gate h).usesWire (.var x) := by
    apply Classical.byContradiction
    intro hno
    have hfo_le1 : fanout C (.var x) ≤ 1 := by
      unfold fanout
      have haux : ∀ n, 1 ≤ n → n ≤ C.size →
          sumNat (fun i => slotUses (C.gate i) (.var x)) n = slotUses (C.gate 0) (.var x) := by
        intro n
        induction n with
        | zero => omega
        | succ m ih =>
          intro h1 hm
          cases m with
          | zero => simp [sumNat]
          | succ m' =>
            have hnu : ¬ (C.gate (m' + 1)).usesWire (.var x) := fun hu => hno ⟨m' + 1, by omega, by omega, hu⟩
            have hs0 : slotUses (C.gate (m' + 1)) (.var x) = 0 := by
              rw [slotUses_min hmin (by omega)]; simp [hnu]
            show sumNat (fun i => slotUses (C.gate i) (.var x)) (m' + 1) + slotUses (C.gate (m' + 1)) (.var x) =
                 slotUses (C.gate 0) (.var x)
            rw [ih (by omega) (by omega), hs0, Nat.add_zero]
      rw [haux C.size hpos (Nat.le_refl _), slotUses_min hmin hpos]
      split <;> omega
    omega
  rcases hex_h with ⟨h, hh0, hh_lt, huse_h⟩
  have honly : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = 0 ∨ j = h := by
    intro j hj huse_j
    apply Classical.byContradiction
    intro hneither
    have hj0 : j ≠ 0 := fun e => hneither (Or.inl e)
    have hjh : j ≠ h := fun e => hneither (Or.inr e)
    have hge3 : 3 ≤ fanout C (.var x) := by
      unfold fanout
      have h2_sum : ∀ p q n, 0 < p → p < n → q = 0 →
          slotUses (C.gate 0) (.var x) + slotUses (C.gate p) (.var x) ≤
          sumNat (fun i => slotUses (C.gate i) (.var x)) n := by
        intro p _ n hp0 hpn _
        induction n with
        | zero => omega
        | succ r ihr =>
          simp only [sumNat]
          by_cases hrp : r = p
          · subst hrp
            have := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) (.var x)) hp0
            omega
          · have := ihr (by omega); omega
      have h3 : ∀ n, 0 < n → h < n → j < n →
          slotUses (C.gate 0) (.var x) + slotUses (C.gate h) (.var x) + slotUses (C.gate j) (.var x) ≤
          sumNat (fun i => slotUses (C.gate i) (.var x)) n := by
        intro n
        induction n with
        | zero => omega
        | succ m ih =>
          intro h0m hhm hjm
          simp only [sumNat]
          by_cases hmh : m = h
          · subst hmh
            have := h2_sum j 0 m (by omega) (by omega) rfl
            omega
          · by_cases hmj : m = j
            · subst hmj
              have := h2_sum h 0 m hh0 (by omega) rfl
              omega
            · have := ih (by omega) (by omega) (by omega)
              omega
      have h1 := h3 C.size hpos hh_lt hj
      rw [slotUses_min hmin hpos, slotUses_min hmin hh_lt, slotUses_min hmin hj] at h1
      simp only [huse0, huse_h, huse_j, ite_true] at h1
      omega
    omega
  have hctrl_h : (C.gate h).ctrlOfWire (.var x) = a := by
    apply Classical.byContradiction
    intro hne
    have hca : (C.gate h).ctrlOfWire (.var x) = !a := by
      cases hc : (C.gate h).ctrlOfWire (.var x) <;> cases a <;> simp_all
    have hch : constUnder C (assign1 x (!a)) h = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x (!a)) hh_lt huse_h (by simp [assign1, hca])
    rcases exists_min_true (countTrue_pos_of_true hh_lt hch) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin x (!a) hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x (!a)) u then slackUnder C (assign1 x (!a)) u else 0) hk
    simp only [hck, ite_true] at hsum
    omega
  exact ⟨h, hh0, hh_lt, hfo_eq2, huse_h, hctrl_h, honly⟩

theorem same_vars_same_ctrl_eq_or_neg {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {i j : Nat} (hi : i < C.size) (hj : j < C.size)
    {w1 w2 : Wire α} (hwne : w1 ≠ w2)
    (hi1 : (C.gate i).usesWire w1) (hi2 : (C.gate i).usesWire w2)
    (hj1 : (C.gate j).usesWire w1) (hj2 : (C.gate j).usesWire w2)
    (hc1 : (C.gate i).ctrlOfWire w1 = (C.gate j).ctrlOfWire w1)
    (hc2 : (C.gate i).ctrlOfWire w2 = (C.gate j).ctrlOfWire w2) :
    ∃ neg : Bool, ∀ env, C.evalGate env j = xor (C.evalGate env i) neg := by
  have horient : ∀ (g : Gate α), g.usesWire w1 → g.usesWire w2 →
      ∃ n1 n2 : Bool,
        g.ctrlOfWire w1 = xor g.op.ctrlVal n1 ∧
        g.ctrlOfWire w2 = xor g.op.ctrlVal n2 ∧
        ∀ env, g.op.eval (C.evalLit env g.lhs) (C.evalLit env g.rhs) =
               g.op.eval (xor (C.evalWire env w1) n1) (xor (C.evalWire env w2) n2) := by
    intro g h1 h2
    rcases h1 with hl1 | hr1
    · rcases h2 with hl2 | hr2
      · exact (hwne (by rw [← hl1, hl2])).elim
      · refine ⟨g.lhs.neg, g.rhs.neg, ?_, ?_, fun env => ?_⟩
        · simp [Gate.ctrlOfWire, hl1, ctrlOfLit]
        · simp [Gate.ctrlOfWire, hl1, hwne, ctrlOfLit]
        · simp [Circuit.evalLit, hl1, hr2]
    · rcases h2 with hl2 | hr2
      · refine ⟨g.rhs.neg, g.lhs.neg, ?_, ?_, fun env => ?_⟩
        · simp [Gate.ctrlOfWire, hl2, hwne.symm, ctrlOfLit]
        · simp [Gate.ctrlOfWire, hl2, ctrlOfLit]
        · simp only [Circuit.evalLit, hr1, hl2]
          cases g.op <;> cases xor (C.evalWire env w1) g.rhs.neg <;> cases xor (C.evalWire env w2) g.lhs.neg <;> rfl
      · exact (hwne (by rw [← hr1, hr2])).elim
  rcases horient (C.gate i) hi1 hi2 with ⟨ni1, ni2, hci1, hci2, hevi⟩
  rcases horient (C.gate j) hj1 hj2 with ⟨nj1, nj2, hcj1, hcj2, hevj⟩
  rw [hci1, hcj1] at hc1
  rw [hci2, hcj2] at hc2
  refine ⟨(C.gate i).op != (C.gate j).op, fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf env hi, Circuit.evalGate_eq hwf env hj, hevi env, hevj env]
  cases hopi : (C.gate i).op <;> cases hopj : (C.gate j).op <;>
  cases ni1 <;> cases ni2 <;> cases nj1 <;> cases nj2 <;>
  simp [hopi, hopj, GateOp.ctrlVal] at hc1 hc2 <;>
  cases C.evalWire env w1 <;> cases C.evalWire env w2 <;> rfl

inductive FirstGateKill {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (x y : α) (a b : Bool) : Prop
  | km1 (dx : Nat) (hdx : dx = 1 ∨ (dx = 2 ∧ DependsOn (restrictFn f y b) x))
        (hnc : NonConst (restrictFn f x a)) (hlb : FcLB (restrictFn f x a) (need - (dx + 1)))
  | km2 (dy : Nat) (hdy : dy = 1 ∨ (dy = 2 ∧ DependsOn (restrictFn f x a) y))
        (hnc : NonConst (restrictFn f y b)) (hlb : FcLB (restrictFn f y b) (need - (dy + 1)))
  | km3 (hdx : DependsOn (restrictFn f y b) x)
        (hnc : NonConst (restrictFn f x (!a))) (hlb : FcLB (restrictFn f x (!a)) (need - 2))
  | km4 (hdy : DependsOn (restrictFn f x a) y)
        (hnc : NonConst (restrictFn f y (!b))) (hlb : FcLB (restrictFn f y (!b)) (need - 2))
  | km5 (hdx : DependsOn (restrictFn f y b) x)
        (hnc_c : NonConst (restrictFn f x a)) (hlb_c : FcLB (restrictFn f x a) (need - 4))
        (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (need - 3))
  | km6 (hdy : DependsOn (restrictFn f x a) y)
        (hnc_c : NonConst (restrictFn f y b)) (hlb_c : FcLB (restrictFn f y b) (need - 4))
        (hnc_nc : NonConst (restrictFn f y (!b))) (hlb_nc : FcLB (restrictFn f y (!b)) (need - 3))
  | km7 (hdx : DependsOn (restrictFn f y b) x) (hdy : DependsOn (restrictFn f x a) y)
        (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
        (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
        (hnc_ab : NonConst (restrictFn (restrictFn f x a) y (!b)))
        (hlb_ab : FcLB (restrictFn (restrictFn f x a) y (!b)) (need - 5))
  | km8 (hdx : DependsOn (restrictFn f y b) x) (hdy : DependsOn (restrictFn f x a) y)
        (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
        (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
        (hnc_ba : NonConst (restrictFn (restrictFn f x (!a)) y b))
        (hlb_ba : FcLB (restrictFn (restrictFn f x (!a)) y b) (need - 5))
  | km9 (dx dy : Nat)
        (hdx : dx = 1 ∨ (dx = 2 ∧ DependsOn (restrictFn f y b) x))
        (hdy : dy = 1 ∨ (dy = 2 ∧ DependsOn (restrictFn f x a) y))
        (cv dv : Bool)
        (hnc : NonConst (restrictFn (restrictFn f x cv) y dv))
        (hlb : FcLB (restrictFn (restrictFn f x cv) y dv) (need - (dx + dy)))

theorem firstGate_km5_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a) (hctrl_y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x)
    (hnc_c : NonConst (restrictFn f x a)) (hlb_c : FcLB (restrictFn f x a) (need - 4))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (need - 3)) :
    False := by
  have hfo2 := gate0_fo_ge_two hmin hpos huse_x huse_y hctrl_y hdx
  rcases gate0_fo2_second_gate hmin hsz hpos huse_x hctrl_x hfo2 hnc_nc hlb_nc
    with ⟨h, hh0, hh_lt, hfo_eq2, huse_h, hctrl_h, _⟩
  let σ := assign1 x a
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos huse_x (by simp [σ, assign1, hctrl_x])
  have hcgh : constUnder C σ h = true :=
    constUnder_of_ctrl_var hmin.1 σ hh_lt huse_h (by simp [σ, assign1, hctrl_h])
  have hsl0 : 1 ≤ slackUnder C σ 0 :=
    min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign1]; exact hnc_c)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [σ, assign1])
    (by rw [restrictPartial_assign1]; exact hlb_c)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo0_pos := constUnder_fanout_pos hmin σ (by rw [restrictPartial_assign1]; exact hnc_c) hpos hcg0
  have hsum_fo0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) hpos
  simp only [hcg0, ite_true] at hsum_fo0
  have hsum_sl0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hpos
  simp only [hcg0, ite_true] at hsum_sl0
  have hfo0_eq1 : fanout C (.gate 0) = 1 := by omega
  let S' : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hS'h : S' h = true := by
    have hh_ne0 : (h == 0) = false := beq_false_of_ne (Nat.ne_of_gt hh0)
    simp [S', hcgh, hh_ne0]
  rcases exists_min_true (countTrue_pos_of_true hh_lt hS'h) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hS'm_c : constUnder C σ m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hS'm_ne0 : m ≠ 0 := by
    have h1 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1
  have hm0 : 0 < m := by omega
  have hslm_zero : slackUnder C σ m = 0 := by
    apply Classical.byContradiction
    intro hne
    have hslm : 1 ≤ slackUnder C σ m := by omega
    have htwo : ∀ n, 0 < n → m < n →
        (if constUnder C σ 0 then slackUnder C σ 0 else 0) +
        (if constUnder C σ m then slackUnder C σ m else 0) ≤
        sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) n := by
      intro n; induction n with
      | zero => omega
      | succ t iht =>
        intro h0t hmt; simp only [sumNat]
        by_cases hteq : m = t
        · subst hteq
          have := sumNat_ge_of_elem (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm0
          omega
        · have := iht (by omega) (by omega); omega
    have := htwo C.size hpos hm_lt
    simp only [hcg0, hS'm_c, ite_true] at this
    omega
  have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m).lhs.wire = true ∧
                      wireConstUnder C σ (C.gate m).rhs.wire = true := by
    unfold slackUnder inConst at hslm_zero
    cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
    cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
  have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
      w = .gate 0 ∨ w = .var x := by
    intro w hw hwc' hnc'
    cases w with
    | const c => exact (hnc' c rfl).elim
    | var z =>
      by_cases hzx : z = x
      · exact Or.inr (by rw [hzx])
      · simp [wireConstUnder, σ, assign1, hzx] at hwc'
    | gate j =>
      have hjm : j < m := hw
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
      by_cases hj0 : j = 0
      · exact Or.inl (by rw [hj0])
      · have := hmin_m j hjm; simp [S', hwc'.2, hj0] at this
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
  have hdis := min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (fun c => min_no_const_lhs hmin hm_lt c)
  have hR := hmem _ hr_lt hr_c (fun c => min_no_const_rhs hmin hm_lt c)
  have hm_wires : ((C.gate m).lhs.wire = .gate 0 ∧ (C.gate m).rhs.wire = .var x) ∨
                  ((C.gate m).lhs.wire = .var x ∧ (C.gate m).rhs.wire = .gate 0) := by
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact (hdis (by rw [h1, h2])).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (hdis (by rw [h1, h2])).elim
  have h0_wires : ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y) ∨
                  ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = .var x) := by
    rcases huse_x with hx1 | hx2 <;> rcases huse_y with hy1 | hy2
    · exact (hxy (Wire.var.inj (hx1.symm.trans hy1))).elim
    · exact Or.inl ⟨hx1, hy2⟩
    · exact Or.inr ⟨hy1, hx2⟩
    · exact (hxy (Wire.var.inj (hx2.symm.trans hy2))).elim
  have huse_0m : (C.gate m).usesWire (.gate 0) := by
    rcases hm_wires with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hno_out0 : C.out.wire ≠ .gate 0 :=
    constUnder_not_out hmin.2.1 σ (by rw [restrictPartial_assign1]; exact hnc_c) hcg0
  have honly_0 : ∀ k < C.size, k ≠ m → ¬ (C.gate k).usesWire (.gate 0) :=
    fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm_lt hu huse_0m)
  exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 h0_wires hm_wires

theorem firstGate_km7_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a) (hctrl_y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x) (hdy : DependsOn (restrictFn f x a) y)
    (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
    (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
    (hnc_ab : NonConst (restrictFn (restrictFn f x a) y (!b)))
    (hlb_ab : FcLB (restrictFn (restrictFn f x a) y (!b)) (need - 5)) :
    False := by
  have hfo_x2 := gate0_fo_ge_two hmin hpos huse_x huse_y hctrl_y hdx
  have hfo_y2 := gate0_fo_ge_two hmin hpos huse_y huse_x hctrl_x hdy
  rcases gate0_fo2_second_gate hmin hsz hpos huse_x hctrl_x hfo_x2 hnc_xnc hlb_xnc
    with ⟨hx, hhx0, hhx_lt, hfox_eq2, huse_hx, hctrl_hx, honly_x⟩
  rcases gate0_fo2_second_gate hmin hsz hpos huse_y hctrl_y hfo_y2 hnc_ync hlb_ync
    with ⟨hy, hhy0, hhy_lt, hfoy_eq2, huse_hy, hctrl_hy, honly_y⟩
  have hhne : hx ≠ hy := by
    intro heq
    rcases heq with rfl
    have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
    rcases same_vars_same_ctrl_eq_or_neg hmin.1 hpos hhx_lt hxy_w huse_x huse_y huse_hx huse_hy
      (by rw [hctrl_x, hctrl_hx]) (by rw [hctrl_y, hctrl_hy]) with ⟨neg, hdup⟩
    exact min_no_dup_gate hmin hhx0 hhx_lt neg hdup
  let σ := assign2 x a y (!b)
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos huse_x (by simp [σ, assign2, hctrl_x])
  have hcghx : constUnder C σ hx = true :=
    constUnder_of_ctrl_var hmin.1 σ hhx_lt huse_hx (by simp [σ, assign2, hctrl_hx])
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign2 f hxy]; exact hnc_ab)
    [x, y] (by simp [hxy])
    (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [σ, assign2, Ne.symm hxy])
    (by rw [restrictPartial_assign2 f hxy]; exact hlb_ab)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo0_pos := constUnder_fanout_pos hmin σ (by rw [restrictPartial_assign2 f hxy]; exact hnc_ab) hpos hcg0
  have hsum_fo0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) hpos
  simp only [hcg0, ite_true] at hsum_fo0
  have hfo0_eq1 : fanout C (.gate 0) = 1 := by omega
  let S' : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hS'hx : S' hx = true := by
    have hh_ne0 : (hx == 0) = false := beq_false_of_ne (Nat.ne_of_gt hhx0)
    simp [S', hcghx, hh_ne0]
  rcases exists_min_true (countTrue_pos_of_true hhx_lt hS'hx) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hS'm_c : constUnder C σ m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hS'm_ne0 : m ≠ 0 := by
    have h1 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1
  have hm0 : 0 < m := by omega
  have hsum_slm := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm_lt
  simp only [hS'm_c, ite_true] at hsum_slm
  have hslm_zero : slackUnder C σ m = 0 := by omega
  have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m).lhs.wire = true ∧
                      wireConstUnder C σ (C.gate m).rhs.wire = true := by
    unfold slackUnder inConst at hslm_zero
    cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
    cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
  have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
      w = .gate 0 ∨ w = .var x ∨ w = .var y := by
    intro w hw hwc' hnc'
    cases w with
    | const c => exact (hnc' c rfl).elim
    | var z =>
      by_cases hzx : z = x
      · exact Or.inr (Or.inl (by rw [hzx]))
      · by_cases hzy : z = y
        · exact Or.inr (Or.inr (by rw [hzy]))
        · simp [wireConstUnder, σ, assign2, hzx, hzy] at hwc'
    | gate j =>
      have hjm : j < m := hw
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
      by_cases hj0 : j = 0
      · exact Or.inl (by rw [hj0])
      · have := hmin_m j hjm; simp [S', hwc'.2, hj0] at this
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
  have hdis := min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (fun c => min_no_const_lhs hmin hm_lt c)
  have hR := hmem _ hr_lt hr_c (fun c => min_no_const_rhs hmin hm_lt c)
  have h0_wires_x : ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y) ∨
                    ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = .var x) := by
    rcases huse_x with hx1 | hx2 <;> rcases huse_y with hy1 | hy2
    · exact (hxy (Wire.var.inj (hx1.symm.trans hy1))).elim
    · exact Or.inl ⟨hx1, hy2⟩
    · exact Or.inr ⟨hy1, hx2⟩
    · exact (hxy (Wire.var.inj (hx2.symm.trans hy2))).elim
  have h0_wires_y : ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = .var x) ∨
                    ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y) := by
    rcases h0_wires_x with h | h; exact Or.inr h; exact Or.inl h
  have hno_out0 : C.out.wire ≠ .gate 0 :=
    constUnder_not_out hmin.2.1 σ (by rw [restrictPartial_assign2 f hxy]; exact hnc_ab) hcg0
  have hcollapse : ∀ (w : Wire α),
      (((C.gate 0).lhs.wire = w ∧ (C.gate 0).rhs.wire = .var y) ∨
       ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = w) ∨
       ((C.gate 0).lhs.wire = w ∧ (C.gate 0).rhs.wire = .var x) ∨
       ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = w)) →
      (((C.gate m).lhs.wire = .gate 0 ∧ (C.gate m).rhs.wire = w) ∨
       ((C.gate m).lhs.wire = w ∧ (C.gate m).rhs.wire = .gate 0)) → False := by
    intro w h0w hmw
    have huse_0m : (C.gate m).usesWire (.gate 0) := by
      rcases hmw with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    have honly_0 : ∀ k < C.size, k ≠ m → ¬ (C.gate k).usesWire (.gate 0) :=
      fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm_lt hu huse_0m)
    rcases h0w with h | h | h | h
    · exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 (Or.inl h) hmw
    · exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 (Or.inr h) hmw
    · exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 (Or.inl h) hmw
    · exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 (Or.inr h) hmw
  rcases hL with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
  · exact hdis (by rw [h1, h2])
  · exact hcollapse (.var x) (by rcases h0_wires_x with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (Or.inl ⟨h1, h2⟩)
  · exact hcollapse (.var y) (by rcases h0_wires_y with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))) (Or.inl ⟨h1, h2⟩)
  · exact hcollapse (.var x) (by rcases h0_wires_x with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (Or.inr ⟨h1, h2⟩)
  · exact hdis (by rw [h1, h2])
  · have hmx : m = hx := by rcases honly_x m hm_lt (Or.inl h1) with h | h; omega; exact h
    have hmy : m = hy := by rcases honly_y m hm_lt (Or.inr h2) with h | h; omega; exact h
    exact hhne (by omega)
  · exact hcollapse (.var y) (by rcases h0_wires_y with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))) (Or.inr ⟨h1, h2⟩)
  · have hmx : m = hx := by rcases honly_x m hm_lt (Or.inr h2) with h | h; omega; exact h
    have hmy : m = hy := by rcases honly_y m hm_lt (Or.inl h1) with h | h; omega; exact h
    exact hhne (by omega)
  · exact hdis (by rw [h1, h2])

theorem firstGateKill_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a) (hctrl_y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hkill : FirstGateKill f need x y a b) : False := by
  cases hkill with
  | km1 dx hdx hnc hlb =>
    have hfox : dx ≤ fanout C (.var x) := by
      rcases hdx with rfl | ⟨rfl, hdep⟩
      · exact fanout_pos_of_uses hpos huse_x
      · exact gate0_fo_ge_two hmin hpos huse_x huse_y hctrl_y hdep
    have h := gate0_ctrl_elim hmin hpos huse_x hctrl_x hnc hlb
    omega
  | km2 dy hdy hnc hlb =>
    have hfoy : dy ≤ fanout C (.var y) := by
      rcases hdy with rfl | ⟨rfl, hdep⟩
      · exact fanout_pos_of_uses hpos huse_y
      · exact gate0_fo_ge_two hmin hpos huse_y huse_x hctrl_x hdep
    have h := gate0_ctrl_elim hmin hpos huse_y hctrl_y hnc hlb
    omega
  | km3 hdx hnc hlb =>
    have hfox := gate0_fo_ge_two hmin hpos huse_x huse_y hctrl_y hdx
    have hwc := master_wire_count_lb hmin (assign1 x (!a))
      (by rw [restrictPartial_assign1]; exact hnc)
      [x] (nodup_singleton x)
      (fun z hz => by simp at hz; subst hz; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  | km4 hdy hnc hlb =>
    have hfoy := gate0_fo_ge_two hmin hpos huse_y huse_x hctrl_x hdy
    have hwc := master_wire_count_lb hmin (assign1 y (!b))
      (by rw [restrictPartial_assign1]; exact hnc)
      [y] (nodup_singleton y)
      (fun z hz => by simp at hz; subst hz; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  | km5 hdx hnc_c hlb_c hnc_nc hlb_nc =>
    exact firstGate_km5_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y hdx hnc_c hlb_c hnc_nc hlb_nc
  | km6 hdy hnc_c hlb_c hnc_nc hlb_nc =>
    exact firstGate_km5_sound hmin hsz hpos (Ne.symm hxy) huse_y huse_x hctrl_y hctrl_x hdy hnc_c hlb_c hnc_nc hlb_nc
  | km7 hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_ab hlb_ab =>
    exact firstGate_km7_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_ab hlb_ab
  | km8 hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_ba hlb_ba =>
    rw [restrictFn_comm f hxy] at hnc_ba hlb_ba
    exact firstGate_km7_sound hmin hsz hpos (Ne.symm hxy) huse_y huse_x hctrl_y hctrl_x hdy hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_ba hlb_ba
  | km9 dx dy hdx hdy cv dv hnc hlb =>
    have hfox : dx ≤ fanout C (.var x) := by
      rcases hdx with rfl | ⟨rfl, hdep⟩
      · exact fanout_pos_of_uses hpos huse_x
      · exact gate0_fo_ge_two hmin hpos huse_x huse_y hctrl_y hdep
    have hfoy : dy ≤ fanout C (.var y) := by
      rcases hdy with rfl | ⟨rfl, hdep⟩
      · exact fanout_pos_of_uses hpos huse_y
      · exact gate0_fo_ge_two hmin hpos huse_y huse_x hctrl_x hdep
    have hwc := master_wire_count_lb hmin (assign2 x cv y dv)
      (by rw [restrictPartial_assign2 f hxy]; exact hnc)
      [x, y] (by simp [hxy])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [assign2, Ne.symm hxy])
      (by rw [restrictPartial_assign2 f hxy]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega

theorem first_gate_rule {f : BoolFn Nat} {need : Nat} {vars : List Nat}
    (hnd : vars.Nodup)
    (hess : ∀ x ∈ vars, DependsOn f x)
    (hclosed : ∀ x, DependsOn f x → x ∈ vars)
    (hge2 : 2 ≤ vars.length)
    (hkill : ∀ x ∈ vars, ∀ y ∈ vars, x < y → ∀ a b : Bool, FirstGateKill f need x y a b) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hge1 := ess_rule hnd hess C hmin.1 hmin.2.1
  have hpos : 0 < C.size := by omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hl, hr⟩
  have hp_mem : p ∈ vars := hclosed p (min_var_in_gate_essential hmin hpos (Or.inl hl))
  have hq_mem : q ∈ vars := hclosed q (min_var_in_gate_essential hmin hpos (Or.inr hr))
  by_cases hlt : p < q
  · exact firstGateKill_sound hmin hsz hpos hpq (Or.inl hl) (Or.inr hr) rfl rfl
      (hkill p hp_mem q hq_mem hlt _ _)
  · have hqt : q < p := by omega
    exact firstGateKill_sound hmin hsz hpos (Ne.symm hpq) (Or.inr hr) (Or.inl hl) rfl rfl
      (hkill q hq_mem p hp_mem hqt _ _)

/-! ### Preliminary Structural Lemmas P1, P2, P3 -/

theorem lemma_P1_clause {α : Type} [DecidableEq α] {h : BoolFn α} {x e : α} {m : Nat}
    (hxe : x ≠ e) (hnc : NonConst h)
    (hno_x : ¬ DependsOn h x) (hno_e : ¬ DependsOn h e)
    (hm : FcLB h m) :
    FcLB (fun env => h env && (env x || env e)) (m + 2) := by
  let H : BoolFn α := fun env => h env && (env x || env e)
  have hres_x1 : restrictFn H x true = h := by
    funext env; simp [H, restrictFn, update_same, not_dependsOn_eq hno_x]
  have hres_x0 : restrictFn H x false = fun env => h env && env e := by
    funext env; simp [H, restrictFn, update_same, update_other env (Ne.symm hxe), not_dependsOn_eq hno_x]
  have hex1 : ∃ env, h env = true := by
    rcases hnc with ⟨env1, env2, hne⟩
    cases h1 : h env1
    · cases h2 : h env2
      · exact (hne (by rw [h1, h2])).elim
      · exact ⟨env2, h2⟩
    · exact ⟨env1, h1⟩
  have hdep_e0 : DependsOn (restrictFn H x false) e := by
    rcases hex1 with ⟨env, henv⟩
    refine ⟨env, ?_⟩
    rw [hres_x0]
    simp [not_dependsOn_eq hno_e, henv, update_same]
  have hlb_x0 : FcLB (restrictFn H x false) (m + 1) := by
    have hre : restrictFn (restrictFn H x false) e true = h := by
      funext env; rw [hres_x0]; simp [restrictFn, not_dependsOn_eq hno_e, update_same]
    apply pin1_add hdep_e0
    · rw [hre]; exact hnc
    · rw [hre]; exact hm
  have hdep_x : DependsOn H x := by
    rcases hex1 with ⟨env, henv⟩
    refine ⟨update env e false, ?_⟩
    simp [H, update_same, update_other _ (Ne.symm hxe), not_dependsOn_eq hno_x, not_dependsOn_eq hno_e, henv]
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hnc_f : NonConst (restrictFn H x (!true)) := dependsOn_nonConst hdep_e0
  have hlb_f : FcLB (restrictFn H x (!true)) ((m + 2) - 2) :=
    fcLB_mono hlb_x0 (by omega)
  rcases fanout1_of_restrict_lb (a := true) hmin hsz hdep_x hnc_f hlb_f
    with ⟨g, hg, hfo1, _, huse, hctrl⟩
  have hcg : constUnder C (assign1 x true) g = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x true) hg huse (by simp [assign1, hctrl])
  rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨k, hk, hck, hmin_k⟩
  have hsl := min_constUnder_slack_pos_assign1 hmin x true hk hmin_k
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C (assign1 x true) u then slackUnder C (assign1 x true) u else 0) hk
  simp only [hck, ite_true] at hsum
  have hwc := master_wire_count_lb hmin (assign1 x true)
    (by rw [restrictPartial_assign1, hres_x1]; exact hnc)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1, hres_x1]; exact hm)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

theorem lemma_P1_K2 {α : Type} [DecidableEq α] {h : BoolFn α} {x y e : α} {m : Nat}
    (hxy : x ≠ y) (hxe : x ≠ e) (hye : y ≠ e) (hnc : NonConst h)
    (hno_x : ¬ DependsOn h x) (hno_y : ¬ DependsOn h y) (hno_e : ¬ DependsOn h e)
    (hm : FcLB h m) :
    FcLB (fun env => h env && (env x || env e) && (env y || env e)) (m + 3) := by
  let H : BoolFn α := fun env => h env && (env x || env e) && (env y || env e)
  have hres_x1 : restrictFn H x true = fun env => h env && (env y || env e) := by
    funext env
    simp [H, restrictFn, not_dependsOn_eq hno_x, update_same,
          update_other env (Ne.symm hxy), update_other env (Ne.symm hxe)]
  have hex1 : ∃ env, h env = true := by
    rcases hnc with ⟨env1, env2, hne⟩
    cases h1 : h env1
    · cases h2 : h env2
      · exact (hne (by rw [h1, h2])).elim
      · exact ⟨env2, h2⟩
    · exact ⟨env1, h1⟩
  have hdep_x : DependsOn H x := by
    rcases hex1 with ⟨env, henv⟩
    refine ⟨update (update env y true) e false, ?_⟩
    simp [H, update_same, update_other _ (Ne.symm hxy), update_other _ (Ne.symm hxe),
          update_other _ hye, not_dependsOn_eq hno_x, not_dependsOn_eq hno_y, not_dependsOn_eq hno_e, henv]
  have hnc_x1 : NonConst (restrictFn H x true) := by
    rw [hres_x1]
    apply dependsOn_nonConst (x := y)
    rcases hex1 with ⟨env, henv⟩
    refine ⟨update env e false, ?_⟩
    simp [update_same, update_other _ (Ne.symm hye), not_dependsOn_eq hno_y, not_dependsOn_eq hno_e, henv]
  apply pin1_add hdep_x hnc_x1
  rw [hres_x1]
  exact lemma_P1_clause hye hnc hno_y hno_e hm

theorem lemma_P2_general {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {p q : α} (hpq : p ≠ q)
    (huse_p : (C.gate 0).usesWire (.var p)) (huse_q : (C.gate 0).usesWire (.var q))
    (h3cof : ∀ a b : Bool,
      ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
         restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b)) :
    2 ≤ fanout C (.var p) ∨ 2 ≤ fanout C (.var q) := by
  let a := (C.gate 0).ctrlOfWire (.var p)
  let b := (C.gate 0).ctrlOfWire (.var q)
  apply Classical.byContradiction
  intro hneither
  have hfop : fanout C (.var p) ≤ 1 := by omega
  have hfoq : fanout C (.var q) ≤ 1 := by omega
  have hno_out_p : C.out.wire ≠ .var p := min_out_ne_var hmin hpos p
  have hno_out_q : C.out.wire ≠ .var q := min_out_ne_var hmin hpos q
  have honly_p : ∀ j < C.size, (C.gate j).usesWire (.var p) → j = 0 :=
    fun j hj hu => unique_consumer_of_fanout_le_one hfop hj hpos hu huse_p
  have honly_q : ∀ j < C.size, (C.gate j).usesWire (.var q) → j = 0 :=
    fun j hj hu => unique_consumer_of_fanout_le_one hfoq hj hpos hu huse_q
  have hsame : ∀ (e1 e2 : α → Bool),
      (∀ z, z ≠ p → z ≠ q → e1 z = e2 z) →
      C.evalGate e1 0 = C.evalGate e2 0 →
      C.eval e1 = C.eval e2 := by
    intro e1 e2 hag hg0
    have hge : ∀ i < C.size, C.evalGate e1 i = C.evalGate e2 i := by
      intro i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        by_cases hi0 : i = 0
        · subst hi0; exact hg0
        · rw [Circuit.evalGate_eq hmin.1 e1 hi, Circuit.evalGate_eq hmin.1 e2 hi]
          have ⟨hl, hr⟩ := hmin.1.1 i hi
          have hnp : ¬ (C.gate i).usesWire (.var p) := fun hu => hi0 (honly_p i hi hu)
          have hnq : ¬ (C.gate i).usesWire (.var q) := fun hu => hi0 (honly_q i hi hu)
          have hW : ∀ w : Wire α, w.lt i → w ≠ .var p → w ≠ .var q →
              C.evalWire e1 w = C.evalWire e2 w := by
            intro w hw h1 h2
            cases w with
            | const c => rfl
            | var z => exact hag z (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
            | gate j => exact ih j hw (Nat.lt_trans hw hi)
          simp only [Circuit.evalLit,
            hW _ hl (fun e => hnp (Or.inl e)) (fun e => hnq (Or.inl e)),
            hW _ hr (fun e => hnp (Or.inr e)) (fun e => hnq (Or.inr e))]
    simp only [Circuit.eval, Circuit.evalLit]
    have hwf2 := hmin.1.2
    cases ho : C.out.wire with
    | const c => rfl
    | var z =>
      have h1 : z ≠ p := fun e => hno_out_p (by rw [ho, e])
      have h2 : z ≠ q := fun e => hno_out_q (by rw [ho, e])
      simp [Circuit.evalWire, hag z h1 h2]
    | gate j =>
      rw [ho] at hwf2
      simp only [Circuit.evalWire]
      exact congrArg (fun v => xor v C.out.neg) (hge j hwf2)
  have hctrl_p_val : ∀ env, C.evalGate (update env p a) 0 = (C.gate 0).op.ctrlVal := by
    intro env
    rw [Circuit.evalGate_eq hmin.1 _ hpos]
    by_cases hl : (C.gate 0).lhs.wire = .var p
    · have ha : a = ctrlOfLit (C.gate 0).op (C.gate 0).lhs := by simp [a, Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hl, Circuit.evalWire, update_same, ha, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_left _ _
    · have hr : (C.gate 0).rhs.wire = .var p := by rcases huse_p with h | h; exact (hl h).elim; exact h
      have ha : a = ctrlOfLit (C.gate 0).op (C.gate 0).rhs := by simp [a, Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hr, Circuit.evalWire, update_same, ha, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_right _ _
  have hctrl_q_val : ∀ env, C.evalGate (update env q b) 0 = (C.gate 0).op.ctrlVal := by
    intro env
    rw [Circuit.evalGate_eq hmin.1 _ hpos]
    by_cases hl : (C.gate 0).lhs.wire = .var q
    · have hb : b = ctrlOfLit (C.gate 0).op (C.gate 0).lhs := by simp [b, Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hl, Circuit.evalWire, update_same, hb, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_left _ _
    · have hr : (C.gate 0).rhs.wire = .var q := by rcases huse_q with h | h; exact (hl h).elim; exact h
      have hb : b = ctrlOfLit (C.gate 0).op (C.gate 0).rhs := by simp [b, Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hr, Circuit.evalWire, update_same, hb, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_right _ _
  apply h3cof a b
  constructor
  · funext env
    rw [← hmin.2.1]; simp only [restrictFn]
    apply hsame
    · intro z hzp hzq; simp [update, hzp, hzq]
    · rw [hctrl_p_val (update env q false), hctrl_p_val (update env q true)]
  · funext env
    rw [← hmin.2.1]; simp only [restrictFn]
    apply hsame
    · intro z hzp hzq; simp [update, hzp, hzq]
    · rw [hctrl_p_val (update env q b), update_comm env (Ne.symm hpq) b (!a), hctrl_q_val (update env p (!a))]

theorem lemma_P3 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {p : α} {a : Bool}
    (huse_p : (C.gate 0).usesWire (.var p))
    (hctrl_p : (C.gate 0).ctrlOfWire (.var p) = a)
    (hfo2 : 2 ≤ fanout C (.var p))
    (hnc : NonConst (restrictFn f p a)) {m : Nat}
    (hlb : FcLB (restrictFn f p a) m) :
    m + 3 ≤ C.size := by
  have := gate0_ctrl_elim hmin hpos huse_p hctrl_p hnc hlb
  omega

end FcKernel
