/-
  FcKernel/WireCount.lean
  The Master Wire-Counting Inequality and U-Avoiding Path Wire-Counting Theorem
  for Free-Complement De Morgan (FC) circuits.
  Zero sorry, zero extra axioms.
-/

import FcKernel.Circuit

namespace FcKernel

open Classical

/-! ### Summation & Counting Helpers -/

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_le {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    sumNat f n ≤ sumNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_zero (n : Nat) : sumNat (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

theorem sumNat_eq_countTrue (P : Nat → Bool) (n : Nat) :
    sumNat (fun i => if P i then 1 else 0) n = countTrue P n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, countTrue, ih]

theorem sumNat_ge_of_elem {f : Nat → Nat} {n k : Nat} (hk : k < n) :
    f k ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hkm : k = m
    · subst hkm; omega
    · have := ih (by omega); omega

theorem sumNat_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumNat (fun i => sumNat (fun j => f i j) n) m =
    sumNat (fun j => sumNat (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumNat]
    symm
    exact sumNat_zero n
  | succ m ih =>
    simp only [sumNat]
    rw [ih, ← sumNat_add]

theorem list_sum_map_sumNat {α : Type} (xs : List α) (f : α → Nat → Nat) (n : Nat) :
    (xs.map (fun x => sumNat (f x) n)).sum =
    sumNat (fun i => (xs.map (fun x => f x i)).sum) n := by
  induction xs with
  | nil => simp [sumNat_zero]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← sumNat_add]

theorem list_sum_map_zero {α : Type} (xs : List α) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ r ih => simp [ih]

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_eq_one_of_mem_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) {w : α} :
    (xs.map (fun x => if w = x then 1 else 0)).sum = if w ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    rw [ih hnd.2]
    by_cases hwa : w = a
    · subst hwa
      simp [hnd.1]
    · simp [hwa]

theorem sumNat_indicator_eq {n k : Nat} (P : Nat → Bool) :
    sumNat (fun u => if P u then (if k = u then 1 else 0) else 0) n =
    if k < n ∧ P k = true then 1 else 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    by_cases hkm : k = m
    · subst hkm
      have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
      have hlt : k < k + 1 := Nat.lt_succ_self k
      cases hPk : P k <;> simp [hnotlt, hlt]
    · by_cases hlt : k < m
      · have hlt' : k < m + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt', hkm]
      · have hlt' : ¬ (k < m + 1) := by omega
        simp [hlt, hlt', hkm]

/-! ### Fanout and Constant-Under-Partial-Assignment Definitions -/

def slotUses {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Nat :=
  (if g.lhs.wire = w then 1 else 0) + (if g.rhs.wire = w then 1 else 0)

def fanout {α : Type} [DecidableEq α] (C : Circuit α) (w : Wire α) : Nat :=
  sumNat (fun i => slotUses (C.gate i) w) C.size

/-- In a minimum circuit, `slotUses (C.gate i) w` is `1` iff `usesWire` holds, `0` otherwise. -/
theorem slotUses_min {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) (w : Wire α) :
    slotUses (C.gate i) w = if (C.gate i).usesWire w then 1 else 0 := by
  have hdis := min_distinct_inputs hmin hi
  unfold slotUses Gate.usesWire
  by_cases hl : (C.gate i).lhs.wire = w
  · have hr : (C.gate i).rhs.wire ≠ w := fun h => hdis (by rw [hl, h])
    simp [hl, hr]
  · by_cases hr : (C.gate i).rhs.wire = w <;> simp [hl, hr]

theorem fanout_pos_of_uses {α : Type} [DecidableEq α] {C : Circuit α} {w : Wire α}
    {i : Nat} (hi : i < C.size) (hu : (C.gate i).usesWire w) :
    1 ≤ fanout C w := by
  have h1 : 1 ≤ slotUses (C.gate i) w := by
    unfold slotUses; rcases hu with hl | hr
    · simp [hl]
    · simp [hr]
  unfold fanout
  exact Nat.le_trans h1 (sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) hi)

theorem fanout_ge_two_of_two_gates {α : Type} [DecidableEq α] {C : Circuit α} {w : Wire α}
    {i j : Nat} (hi : i < C.size) (hj : j < C.size) (hij : i ≠ j)
    (hui : (C.gate i).usesWire w) (huj : (C.gate j).usesWire w) :
    2 ≤ fanout C w := by
  have hsi : 1 ≤ slotUses (C.gate i) w := by
    unfold slotUses; rcases hui with h | h <;> simp [h] <;> omega
  have hsj : 1 ≤ slotUses (C.gate j) w := by
    unfold slotUses; rcases huj with h | h <;> simp [h] <;> omega
  have haux : ∀ n, i < n → j < n →
      slotUses (C.gate i) w + slotUses (C.gate j) w ≤ sumNat (fun k => slotUses (C.gate k) w) n := by
    intro n
    induction n with
    | zero => omega
    | succ m ih =>
      intro him hjm
      simp only [sumNat]
      by_cases hi' : i = m
      · subst hi'
        have hjm' : j < i := by omega
        have := sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) hjm'
        omega
      · by_cases hj' : j = m
        · subst hj'
          have him' : i < j := by omega
          have := sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) him'
          omega
        · have := ih (by omega) (by omega)
          omega
  unfold fanout
  have := haux C.size hi hj
  omega

/-- If `fanout C w ≤ 1` in a minimum circuit and gate `i` uses `w`, then NO other gate `j ≠ i` uses `w`. -/
theorem unique_consumer_of_fanout_le_one {α : Type} [DecidableEq α] {C : Circuit α}
    {w : Wire α} {i j : Nat} (hfo : fanout C w ≤ 1)
    (hi : i < C.size) (hj : j < C.size)
    (hui : (C.gate i).usesWire w) (huj : (C.gate j).usesWire w) : i = j := by
  apply Classical.byContradiction
  intro hne
  have := fanout_ge_two_of_two_gates hi hj hne hui huj
  omega

/-- Semantic constant-ness of a gate under partial assignment `σ`. -/
noncomputable def constUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  decide (∃ b : Bool, ∀ env, C.evalGate (applyPartial σ env) i = b)

noncomputable def wireConstUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) : Wire α → Bool
  | .const _ => true
  | .var x   => (σ x).isSome
  | .gate j  => decide (j < C.size) && constUnder C σ j

noncomputable def inConst {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Nat :=
  (if wireConstUnder C σ (C.gate i).lhs.wire then 1 else 0) +
  (if wireConstUnder C σ (C.gate i).rhs.wire then 1 else 0)

noncomputable def slackUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Nat :=
  2 - inConst C σ i

noncomputable def frontierUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  !constUnder C σ i && (wireConstUnder C σ (C.gate i).lhs.wire || wireConstUnder C σ (C.gate i).rhs.wire)

noncomputable def deadUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  constUnder C σ i || frontierUnder C σ i

theorem constUnder_iff {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) :
    constUnder C σ i = true ↔ ∃ b : Bool, ∀ env, C.evalGate (applyPartial σ env) i = b := by
  simp [constUnder]

theorem wireConstUnder_iff_eval_const {α : Type} {C : Circuit α} (σ : α → Option Bool)
    (w : Wire α) (h : wireConstUnder C σ w = true) :
    ∃ b : Bool, ∀ env, C.evalWire (applyPartial σ env) w = b := by
  cases w with
  | const b => exact ⟨b, fun _ => rfl⟩
  | var x =>
    simp only [wireConstUnder] at h
    cases hσ : σ x with
    | none => simp [hσ] at h
    | some b => exact ⟨b, fun env => by simp [Circuit.evalWire, applyPartial, hσ]⟩
  | gate j =>
    simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [constUnder_iff] at h
    exact h.2

/-- If both inputs of gate `i` satisfy `wireConstUnder`, then gate `i` itself satisfies `constUnder`. -/
theorem constUnder_of_both_wireConst {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size)
    (hl : wireConstUnder C σ (C.gate i).lhs.wire = true)
    (hr : wireConstUnder C σ (C.gate i).rhs.wire = true) :
    constUnder C σ i = true := by
  rcases wireConstUnder_iff_eval_const σ _ hl with ⟨bl, hbl⟩
  rcases wireConstUnder_iff_eval_const σ _ hr with ⟨br, hbr⟩
  rw [constUnder_iff]
  refine ⟨(C.gate i).op.eval (xor bl (C.gate i).lhs.neg) (xor br (C.gate i).rhs.neg), fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf _ hi]
  simp only [Circuit.evalLit, hbl env, hbr env]

/-- Therefore, for every gate in `frontierUnder`, `inConst = 1`! -/
theorem inConst_eq_one_of_frontier {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size)
    (hf : frontierUnder C σ i = true) :
    inConst C σ i = 1 := by
  simp only [frontierUnder, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hf
  rcases hf with ⟨hnc, hl | hr⟩
  · have hnr : wireConstUnder C σ (C.gate i).rhs.wire = false := by
      cases hr' : wireConstUnder C σ (C.gate i).rhs.wire
      · rfl
      · have := constUnder_of_both_wireConst hwf σ hi hl hr'; simp_all
    simp [inConst, hl, hnr]
  · have hnl : wireConstUnder C σ (C.gate i).lhs.wire = false := by
      cases hl' : wireConstUnder C σ (C.gate i).lhs.wire
      · rfl
      · have := constUnder_of_both_wireConst hwf σ hi hl' hr; simp_all
    simp [inConst, hnl, hr]

/-- Every gate in `deadUnder` is reducible in `C.substPartial σ`, yielding the compression LB! -/
theorem deadUnder_lb {α : Type} {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) (σ : α → Option Bool) {m : Nat}
    (hlb : FcLB (restrictPartial f σ) m) :
    m + countTrue (deadUnder C σ) C.size ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDev : D.eval = restrictPartial f σ := by
    rw [C.substPartial_eval hwf σ, hev]
  have hred : ∀ i < D.size, deadUnder C σ i = true →
      ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hdead
    have hiC : i < C.size := hi
    simp only [deadUnder, Bool.or_eq_true] at hdead
    rcases hdead with hconst | hfront
    · rw [constUnder_iff] at hconst
      rcases hconst with ⟨b, hb⟩
      refine ⟨Lit.const b, trivial, fun env => ?_⟩
      rw [C.substPartial_evalGate hwf σ env i hiC, hb env, Circuit.evalLit_const]
    · simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hfront
      have ⟨hl_lt, hr_lt⟩ := hDwf.1 i hi
      rcases hfront.2 with hwl | hwr
      · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
        cases hctrl : (xor bl (C.gate i).lhs.neg == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).rhs, hr_lt, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hlD : D.evalLit env (D.gate i).lhs = xor bl (C.gate i).lhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbl env]
            have ⟨hlC, _⟩ := hwf.1 i hiC
            cases hw : (C.gate i).lhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hlC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).lhs.neg)
                (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hiC))
          rw [hlD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbl env]
          cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
      · rcases wireConstUnder_iff_eval_const σ _ hwr with ⟨br, hbr⟩
        cases hctrl : (xor br (C.gate i).rhs.neg == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).lhs, hl_lt, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hrD : D.evalLit env (D.gate i).rhs = xor br (C.gate i).rhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbr env]
            have ⟨_, hrC⟩ := hwf.1 i hiC
            cases hw : (C.gate i).rhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hrC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).rhs.neg)
                (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hiC))
          rw [hrD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbr env]
          cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
  rcases compress_of_reducible (countTrue (deadUnder C σ) D.size) D (deadUnder C σ) hDwf rfl hred
    with ⟨D', hD'wf, hD'ev, hD'sz⟩
  have hge := hlb D' hD'wf (by rw [hD'ev, hDev])
  have hle := countTrue_le (deadUnder C σ) C.size
  simp only [D, Circuit.substPartial] at hD'sz
  omega

/-- If `f|_σ` is non-constant, no constant-under-σ gate can be the output wire, so in a minimum
    circuit every `u ∈ constUnder` has `fanout C (.gate u) ≥ 1`. -/
theorem constUnder_not_out {α : Type} {C : Circuit α} {f : BoolFn α}
    (hev : C.eval = f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ)) {u : Nat} (hu : constUnder C σ u = true) :
    C.out.wire ≠ .gate u := by
  intro ho
  rw [constUnder_iff] at hu
  rcases hu with ⟨b, hb⟩
  rcases hnc with ⟨e1, e2, hne⟩
  apply hne
  simp only [restrictPartial, ← hev, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, hb e1, hb e2]

theorem constUnder_fanout_pos {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ)) {u : Nat} (hu_lt : u < C.size)
    (hu : constUnder C σ u = true) :
    1 ≤ fanout C (.gate u) := by
  rcases min_gate_live hmin hu_lt with ho | ⟨j, _, hj, huse⟩
  · exact (constUnder_not_out hmin.2.1 σ hnc hu ho).elim
  · exact fanout_pos_of_uses hj huse

/-! ### The Master Wire-Counting Inequality -/

/-- Helper: for any single wire `w`, the sum of indicator(w = var x) over nodup `dom`
    plus indicator(w = gate u ∧ constUnder u) over `u < C.size` is ≤ `if wireConstUnder w then 1 else 0`. -/
theorem wire_slot_count_le {α : Type} [DecidableEq α] (C : Circuit α) (σ : α → Option Bool)
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome) (w : Wire α) :
    (dom.map (fun x => if w = .var x then 1 else 0)).sum +
    sumNat (fun u => if constUnder C σ u then (if w = .gate u then 1 else 0) else 0) C.size ≤
    if wireConstUnder C σ w then 1 else 0 := by
  cases w with
  | const b =>
    have h1 : (dom.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)).sum = 0 := by
      have : (dom.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)) = dom.map (fun _ => 0) := by
        simp
      rw [this, list_sum_map_zero]
    have h2 : sumNat (fun u => if constUnder C σ u then (if (Wire.const b : Wire α) = .gate u then 1 else 0) else 0) C.size = 0 := by
      have : (fun u => if constUnder C σ u then (if (Wire.const b : Wire α) = .gate u then 1 else 0) else 0) = fun _ => 0 := by
        funext u; simp
      rw [this, sumNat_zero]
    rw [h1, h2]; simp [wireConstUnder]
  | var y =>
    have h1 : (dom.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)).sum =
              if y ∈ dom then 1 else 0 := by
      have heq : (dom.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)) =
                 (dom.map (fun x => if y = x then 1 else 0)) := by
        congr 1; funext x; simp
      rw [heq, list_sum_eq_one_of_mem_nodup hnd]
    have h2 : sumNat (fun u => if constUnder C σ u then (if (Wire.var y : Wire α) = .gate u then 1 else 0) else 0) C.size = 0 := by
      have : (fun u => if constUnder C σ u then (if (Wire.var y : Wire α) = .gate u then 1 else 0) else 0) = fun _ => 0 := by
        funext u; simp
      rw [this, sumNat_zero]
    rw [h1, h2, Nat.add_zero]
    by_cases hy : y ∈ dom
    · simp [hy, wireConstUnder, hdom y hy]
    · simp [hy]
  | gate k =>
    have h1 : (dom.map (fun x => if (Wire.gate k : Wire α) = .var x then 1 else 0)).sum = 0 := by
      have : (dom.map (fun x => if (Wire.gate k : Wire α) = .var x then 1 else 0)) = dom.map (fun _ => 0) := by
        simp
      rw [this, list_sum_map_zero]
    have h2 : sumNat (fun u => if constUnder C σ u then (if (Wire.gate k : Wire α) = .gate u then 1 else 0) else 0) C.size =
              if k < C.size ∧ constUnder C σ k = true then 1 else 0 := by
      have heq : ∀ u, (if constUnder C σ u then (if (Wire.gate k : Wire α) = .gate u then 1 else 0) else 0) =
                      (if constUnder C σ u then (if k = u then 1 else 0) else 0) := by
        intro u; simp
      simp only [heq]
      exact sumNat_indicator_eq (constUnder C σ)
    rw [h1, Nat.zero_add, h2]
    simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq]
    exact Nat.le_refl _

/-- **THE MASTER WIRE-COUNTING INEQUALITY:**
    For any minimum circuit `C` computing `f`, partial assignment `σ` with `f|_σ` non-constant,
    and nodup list `dom` of assigned variables:
      `∑_{x ∈ dom} fo(x) + ∑_{u ∈ S} (fo(u) - 1) + ∑_{u ∈ S} slack(u) ≤ |deadUnder|`. -/
theorem master_wire_count {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome) :
    (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    countTrue (deadUnder C σ) C.size := by
  -- Step 1: Double-count wires from `dom ∪ S` into gates `0 .. C.size - 1`.
  have hdouble :
      (dom.map (fun x => fanout C (.var x))).sum +
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) C.size ≤
      sumNat (fun i => if deadUnder C σ i then inConst C σ i else 0) C.size := by
    unfold fanout
    rw [list_sum_map_sumNat]
    have hSswap :
        sumNat (fun u => if constUnder C σ u then sumNat (fun i => slotUses (C.gate i) (.gate u)) C.size else 0) C.size =
        sumNat (fun i => sumNat (fun u => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size) C.size := by
      have hite : ∀ u, (if constUnder C σ u then sumNat (fun i => slotUses (C.gate i) (.gate u)) C.size else 0) =
                       sumNat (fun i => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size := by
        intro u
        cases constUnder C σ u
        · simp [sumNat_zero]
        · simp
      simp only [hite]
      exact sumNat_swap (fun u i => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size C.size
    rw [hSswap, ← sumNat_add]
    apply sumNat_le
    intro i hi
    unfold slotUses
    have hLsum : (dom.map (fun x => (if (C.gate i).lhs.wire = .var x then 1 else 0) +
                                    (if (C.gate i).rhs.wire = .var x then 1 else 0))).sum =
                 (dom.map (fun x => if (C.gate i).lhs.wire = .var x then 1 else 0)).sum +
                 (dom.map (fun x => if (C.gate i).rhs.wire = .var x then 1 else 0)).sum :=
      list_sum_map_add dom (fun x => if (C.gate i).lhs.wire = .var x then 1 else 0)
                           (fun x => if (C.gate i).rhs.wire = .var x then 1 else 0)
    have hRsum : sumNat (fun u => if constUnder C σ u then
                          (if (C.gate i).lhs.wire = .gate u then 1 else 0) +
                          (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size =
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).lhs.wire = .gate u then 1 else 0) else 0) C.size +
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size := by
      rw [← sumNat_add]
      congr 1; funext u
      cases constUnder C σ u <;> simp
    rw [hLsum, hRsum]
    have h1 := wire_slot_count_le C σ dom hnd hdom (C.gate i).lhs.wire
    have h2 := wire_slot_count_le C σ dom hnd hdom (C.gate i).rhs.wire
    by_cases hdead : deadUnder C σ i = true
    · simp only [hdead, ite_true, inConst]
      omega
    · have hndead : deadUnder C σ i = false := by cases h : deadUnder C σ i <;> simp_all
      have hnl : wireConstUnder C σ (C.gate i).lhs.wire = false := by
        cases hl : wireConstUnder C σ (C.gate i).lhs.wire
        · rfl
        · exfalso
          have : deadUnder C σ i = true := by
            simp only [deadUnder, frontierUnder, hl, Bool.true_or, Bool.and_true]
            cases constUnder C σ i <;> rfl
          simp_all
      have hnr : wireConstUnder C σ (C.gate i).rhs.wire = false := by
        cases hr : wireConstUnder C σ (C.gate i).rhs.wire
        · rfl
        · exfalso
          have : deadUnder C σ i = true := by
            simp only [deadUnder, frontierUnder, hr, Bool.or_true, Bool.and_true]
            cases constUnder C σ i <;> rfl
          simp_all
      simp only [hnl, hnr, Bool.false_eq_true, ite_false] at h1 h2
      omega
  -- Step 2: Every `u ∈ S` has `fanout C (.gate u) = 1 + (fanout - 1)`
  have hfoSplit :
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) C.size =
      countTrue (constUnder C σ) C.size +
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_add]
    have haux : ∀ n, n ≤ C.size →
        sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) n =
        sumNat (fun u => (if constUnder C σ u then 1 else 0) +
                         (if constUnder C σ u then fanout C (.gate u) - 1 else 0)) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumNat]
        rw [ih (by omega)]
        cases hcm : constUnder C σ m
        · simp
        · have hpos := constUnder_fanout_pos hmin σ hnc (by omega) hcm
          simp only [ite_true]; omega
    exact haux C.size (Nat.le_refl _)
  -- Step 3: Upper bound `∑_{i ∈ dead} inConst i + ∑_{u ∈ S} slack u ≤ |S| + |dead|`
  have hcap :
      sumNat (fun i => if deadUnder C σ i then inConst C σ i else 0) C.size +
      sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
      countTrue (constUnder C σ) C.size + countTrue (deadUnder C σ) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_add, ← sumNat_add]
    apply sumNat_le
    intro i hi
    cases hc : constUnder C σ i
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add]
      cases hd : deadUnder C σ i
      · simp
      · have hf : frontierUnder C σ i = true := by
          simp only [deadUnder, hc, Bool.false_or] at hd; exact hd
        rw [inConst_eq_one_of_frontier hmin.1 σ hi hf]
        simp
    · have hd : deadUnder C σ i = true := by simp [deadUnder, hc]
      have hinLe : inConst C σ i ≤ 2 := by
        unfold inConst
        split <;> split <;> omega
      simp only [hd, ite_true, slackUnder]
      omega
  omega

/-- Combined Master Wire-Counting + Lower Bound Inequality! -/
theorem master_wire_count_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome)
    {m : Nat} (hlb : FcLB (restrictPartial f σ) m) :
    m + (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    C.size := by
  have h1 := master_wire_count hmin σ hnc dom hnd hdom
  have h2 := deadUnder_lb hmin.1 hmin.2.1 σ hlb
  omega

/-! ### U-Avoiding Path Wire-Counting (for Theorem 1 & Lemma 4C) -/

/-- `ReachesOutAvoiding C U u` holds iff there is a directed path from gate `u` to `C.out`
    whose strictly subsequent gates (after `u`) all avoid `U`. -/
inductive ReachesOutAvoiding {α : Type} (C : Circuit α) (U : Nat → Bool) : Nat → Prop
  | direct {u : Nat} (hu : u < C.size) (ho : C.out.wire = .gate u) :
      ReachesOutAvoiding C U u
  | step {u v : Nat} (hu : u < C.size) (hv : v < C.size) (huv : u < v)
      (huse : (C.gate v).usesWire (.gate u))
      (hnotU : U v = false)
      (hnext : ReachesOutAvoiding C U v) :
      ReachesOutAvoiding C U u

/-- If gate `u` is constant under `τ`? Better: if every gate in `U` other than `u` is constant
    under partial assignment `τ`, AND `u` is the unique gate using variable `x` (`fo(x) = 1`),
    AND `f|_τ` depends on `x`, then `ReachesOutAvoiding C U u` holds! -/
inductive ReachesFromU {α : Type} (C : Circuit α) (U : Nat → Bool) (u : Nat) : Nat → Prop
  | refl : ReachesFromU C U u u
  | step {p i : Nat} (hpi : p < i) (hnotU : U i = false) (hrp : ReachesFromU C U u p)
      (huse : (C.gate i).usesWire (.gate p)) : ReachesFromU C U u i

theorem reachesOutAvoiding_of_dependsOn {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f)
    (U : Nat → Bool) (τ : α → Option Bool) {x : α} (hx_free : τ x = none)
    {u : Nat} (hu : u < C.size)
    (honly_u : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = u)
    (hno_out_x : C.out.wire ≠ .var x)
    (hU_const : ∀ k < C.size, U k = true → k ≠ u → constUnder C τ k = true)
    (hdep : DependsOn (restrictPartial f τ) x) :
    ReachesOutAvoiding C U u := by
  rcases hdep with ⟨env, hne⟩
  let e0 := applyPartial τ (update env x false)
  let e1 := applyPartial τ (update env x true)
  have hdiff_reach : ∀ i < C.size, C.evalGate e0 i ≠ C.evalGate e1 i → ReachesFromU C U u i := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hdi
      by_cases hiu : i = u
      · subst hiu; exact ReachesFromU.refl
      · have hnotU : U i = false := by
          cases hUi : U i
          · rfl
          · exfalso
            have hc := hU_const i hi hUi hiu
            rw [constUnder_iff] at hc
            rcases hc with ⟨b, hb⟩
            exact hdi (by rw [hb (update env x false), hb (update env x true)])
        rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi] at hdi
        have hwire_diff :
            C.evalWire e0 (C.gate i).lhs.wire ≠ C.evalWire e1 (C.gate i).lhs.wire ∨
            C.evalWire e0 (C.gate i).rhs.wire ≠ C.evalWire e1 (C.gate i).rhs.wire := by
          apply Classical.byContradiction
          intro hboth
          have hl : C.evalWire e0 (C.gate i).lhs.wire = C.evalWire e1 (C.gate i).lhs.wire :=
            Classical.byContradiction fun h => hboth (Or.inl h)
          have hr : C.evalWire e0 (C.gate i).rhs.wire = C.evalWire e1 (C.gate i).rhs.wire :=
            Classical.byContradiction fun h => hboth (Or.inr h)
          exact hdi (by simp only [Circuit.evalLit, hl, hr])
        have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
        have hstep : ∀ (w : Wire α), w.lt i → (C.gate i).usesWire w →
            C.evalWire e0 w ≠ C.evalWire e1 w → ReachesFromU C U u i := by
          intro w hw huse hdw
          cases w with
          | const b => exact (hdw rfl).elim
          | var y =>
            by_cases hyx : y = x
            · subst hyx
              exact (hiu (honly_u i hi huse)).elim
            · exfalso; apply hdw
              simp only [Circuit.evalWire, e0, e1, applyPartial, update_other env hyx]
          | gate p =>
            have hpi : p < i := hw
            have hrp := ih p hpi (Nat.lt_trans hpi hi) hdw
            exact ReachesFromU.step hpi hnotU hrp huse
        rcases hwire_diff with hdl | hdr
        · exact hstep _ hl_lt (Or.inl rfl) hdl
        · exact hstep _ hr_lt (Or.inr rfl) hdr
  have hcombine : ∀ i, i < C.size → ReachesFromU C U u i → ReachesOutAvoiding C U i → ReachesOutAvoiding C U u := by
    intro i hi hrf hro
    induction hrf with
    | refl => exact hro
    | @step p k hpk hnotU hrp huse ih =>
      exact ih (Nat.lt_trans hpk hi) (ReachesOutAvoiding.step (Nat.lt_trans hpk hi) hi hpk huse hnotU hro)
  simp only [restrictPartial, ← hev, Circuit.eval, Circuit.evalLit] at hne
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const b => exact (hne (by simp [Circuit.evalWire, ho])).elim
  | var y =>
    by_cases hyx : y = x
    · subst hyx; exact (hno_out_x ho).elim
    · exact (hne (by simp [Circuit.evalWire, ho, applyPartial, update_other env hyx])).elim
  | gate j =>
    rw [ho] at hwf2
    have hdj : C.evalGate e0 j ≠ C.evalGate e1 j := by
      intro heq
      apply hne
      simp only [Circuit.evalWire, ho]
      change xor (C.evalGate e0 j) C.out.neg = xor (C.evalGate e1 j) C.out.neg
      rw [heq]
    exact hcombine j hwf2 (hdiff_reach j hwf2 hdj) (ReachesOutAvoiding.direct hwf2 ho)

/-- Number of input slots of gates `v < C.size` with `Target v = true` that read `gate u`. -/
def fanoutInto {α : Type} [DecidableEq α] (C : Circuit α) (Target : Nat → Bool) (u : Nat) : Nat :=
  sumNat (fun v => if Target v then slotUses (C.gate v) (.gate u) else 0) C.size

/-- **U-Avoiding Path Wire-Counting Theorem** (proves Theorem 1 AND Lemma 4C Steps 3–4 at once!):
    Let `U ⊆ constUnder C σ` and `H ⊆ U`, and suppose every `h ∈ H` satisfies `ReachesOutAvoiding C U h`.
    Define:
      `S' i := constUnder C σ i && !U i`
      `S* i := S' i && decide (ReachesOutAvoiding C U i)`
      `S_dead i := S' i && !decide (ReachesOutAvoiding C U i)`
      `T i := S* i || frontierUnder C σ i`
    Then:
      `|U| + |H| + |S_dead| + ∑_{g ∈ U \ H} fanoutInto C T g ≤ |deadUnder C σ|`! -/
theorem u_avoiding_wire_count {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (U H : Nat → Bool)
    (hU_sub : ∀ u < C.size, U u = true → constUnder C σ u = true)
    (hH_sub : ∀ u < C.size, H u = true → U u = true)
    (hH_path : ∀ u < C.size, H u = true → ReachesOutAvoiding C U u) :
    let S' : Nat → Bool := fun i => constUnder C σ i && !U i
    let Sstar : Nat → Bool := fun i => S' i && decide (ReachesOutAvoiding C U i)
    let Sdead : Nat → Bool := fun i => S' i && !decide (ReachesOutAvoiding C U i)
    let T : Nat → Bool := fun i => Sstar i || frontierUnder C σ i
    countTrue U C.size + countTrue H C.size + countTrue Sdead C.size +
      sumNat (fun g => if U g && !H g then fanoutInto C T g else 0) C.size
      ≤ countTrue (deadUnder C σ) C.size := by
  intro S' Sstar Sdead T
  -- Step 1: Every `u < C.size` with `H u ∨ Sstar u` has `1 ≤ fanoutInto C T u`!
  have h1_out : ∀ u < C.size, (H u || Sstar u) = true → 1 ≤ fanoutInto C T u := by
    intro u hu hHS
    have hconst : constUnder C σ u = true := by
      simp only [Bool.or_eq_true] at hHS
      rcases hHS with hH | hSs
      · exact hU_sub u hu (hH_sub u hu hH)
      · simp only [Sstar, S', Bool.and_eq_true] at hSs; exact hSs.1.1
    have hpath : ReachesOutAvoiding C U u := by
      simp only [Bool.or_eq_true] at hHS
      rcases hHS with hH | hSs
      · exact hH_path u hu hH
      · simp only [Sstar, Bool.and_eq_true, decide_eq_true_eq] at hSs; exact hSs.2
    cases hpath with
    | direct _ ho =>
      exact (constUnder_not_out hmin.2.1 σ hnc hconst ho).elim
    | @step _ v _ hv huv huse hnotU hnext =>
      have hvT : T v = true := by
        simp only [T, Bool.or_eq_true]
        cases hcv : constUnder C σ v
        · right
          simp only [frontierUnder, hcv, Bool.not_false, Bool.true_and, Bool.or_eq_true]
          rcases huse with hl | hr
          · left; simp [hl, wireConstUnder, hu, hconst]
          · right; simp [hr, wireConstUnder, hu, hconst]
        · left
          simp only [Sstar, S', hcv, hnotU, Bool.not_false, Bool.and_true, Bool.true_and, decide_eq_true_eq]
          exact hnext
      have hslot : 1 ≤ (if T v then slotUses (C.gate v) (.gate u) else 0) := by
        simp only [hvT, ite_true, slotUses]
        rcases huse with hl | hr
        · simp [hl]
        · simp [hr]
      exact Nat.le_trans hslot (sumNat_ge_of_elem (f := fun w => if T w then slotUses (C.gate w) (.gate u) else 0) hv)
  -- Step 2: Notice `H u = true` and `Sstar u = true` are disjoint (since `H ⊆ U` and `Sstar ⊆ !U`),
  -- and `U g && !H g` is disjoint from BOTH `H` and `Sstar`!
  -- Let `Src u := U u || Sstar u`. Then `Src u` partitions into `H`, `U && !H`, and `Sstar`,
  -- AND `Src u = true → constUnder C σ u = true`!
  let Src : Nat → Bool := fun u => U u || Sstar u
  have hSrc_const : ∀ u < C.size, Src u = true → constUnder C σ u = true := by
    intro u hu h
    simp only [Src, Bool.or_eq_true] at h
    rcases h with hU | hSs
    · exact hU_sub u hu hU
    · simp only [Sstar, S', Bool.and_eq_true] at hSs; exact hSs.1.1
  -- Sum of `fanoutInto C T u` over `Src` is `≥ |H| + |Sstar| + ∑_{U\H} fanoutInto C T g`
  have hL :
      countTrue H C.size + countTrue Sstar C.size +
      sumNat (fun g => if U g && !H g then fanoutInto C T g else 0) C.size ≤
      sumNat (fun u => if Src u then fanoutInto C T u else 0) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_add, ← sumNat_add]
    apply sumNat_le
    intro u hu
    cases hUu : U u
    · have hHu : H u = false := by
        cases h : H u
        · rfl
        · have := hH_sub u hu h; simp_all
      cases hSsu : Sstar u
      · simp [Src, hUu, hHu, hSsu]
      · have h1 := h1_out u hu (by simp [hSsu])
        simp [Src, hUu, hHu, hSsu]
        exact h1
    · have hSsu : Sstar u = false := by simp [Sstar, S', hUu]
      cases hHu : H u
      · simp [Src, hUu, hSsu]
      · have h1 := h1_out u hu (by simp [hHu])
        simp [Src, hUu, hSsu]
        exact h1
  -- Step 3: Double-count `∑_{u ∈ Src} fanoutInto C T u ≤ ∑_{v ∈ T} inConst C σ v ≤ 2|Sstar| + |W|`
  have hR :
      sumNat (fun u => if Src u then fanoutInto C T u else 0) C.size ≤
      2 * countTrue Sstar C.size + countTrue (frontierUnder C σ) C.size := by
    unfold fanoutInto
    have hswap :
        sumNat (fun u => if Src u then sumNat (fun v => if T v then slotUses (C.gate v) (.gate u) else 0) C.size else 0) C.size =
        sumNat (fun v => if T v then sumNat (fun u => if Src u then slotUses (C.gate v) (.gate u) else 0) C.size else 0) C.size := by
      have h1 : ∀ u, (if Src u then sumNat (fun v => if T v then slotUses (C.gate v) (.gate u) else 0) C.size else 0) =
                     sumNat (fun v => if Src u then (if T v then slotUses (C.gate v) (.gate u) else 0) else 0) C.size := by
        intro u; cases Src u <;> simp [sumNat_zero]
      have h2 : ∀ v, (if T v then sumNat (fun u => if Src u then slotUses (C.gate v) (.gate u) else 0) C.size else 0) =
                     sumNat (fun u => if Src u then (if T v then slotUses (C.gate v) (.gate u) else 0) else 0) C.size := by
        intro v
        cases T v
        · have : (fun u => if Src u = true then (0 : Nat) else 0) = fun _ => 0 := by funext u; simp
          simp only [Bool.false_eq_true, ite_false, this, sumNat_zero]
        · simp
      simp only [h1, h2]
      exact sumNat_swap (fun u v => if Src u then (if T v then slotUses (C.gate v) (.gate u) else 0) else 0) C.size C.size
    rw [hswap]
    have hcap :
        sumNat (fun v => if T v then sumNat (fun u => if Src u then slotUses (C.gate v) (.gate u) else 0) C.size else 0) C.size ≤
        sumNat (fun v => (if Sstar v then 2 else 0) + (if frontierUnder C σ v then 1 else 0)) C.size := by
      apply sumNat_le
      intro v hv
      -- For each `v`, `∑_{u ∈ Src} slotUses (C.gate v) (.gate u) ≤ inConst C σ v`!
      have hslot_le :
          sumNat (fun u => if Src u then slotUses (C.gate v) (.gate u) else 0) C.size ≤ inConst C σ v := by
        have hle_const : ∀ u < C.size,
            (if Src u then slotUses (C.gate v) (.gate u) else 0) ≤
            (if constUnder C σ u then slotUses (C.gate v) (.gate u) else 0) := by
          intro u hu
          cases hSu : Src u
          · simp
          · simp [hSrc_const u hu hSu]
        have h1 := sumNat_le hle_const
        have h2 : sumNat (fun u => if constUnder C σ u then slotUses (C.gate v) (.gate u) else 0) C.size ≤ inConst C σ v := by
          unfold slotUses inConst
          have hsplit : sumNat (fun u => if constUnder C σ u then
                          (if (C.gate v).lhs.wire = .gate u then 1 else 0) +
                          (if (C.gate v).rhs.wire = .gate u then 1 else 0) else 0) C.size =
                        sumNat (fun u => if constUnder C σ u then (if (C.gate v).lhs.wire = .gate u then 1 else 0) else 0) C.size +
                        sumNat (fun u => if constUnder C σ u then (if (C.gate v).rhs.wire = .gate u then 1 else 0) else 0) C.size := by
            rw [← sumNat_add]; congr 1; funext u; cases constUnder C σ u <;> simp
          rw [hsplit]
          have hl := wire_slot_count_le C σ [] List.nodup_nil (fun _ h => by simp at h) (C.gate v).lhs.wire
          have hr := wire_slot_count_le C σ [] List.nodup_nil (fun _ h => by simp at h) (C.gate v).rhs.wire
          simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hl hr
          omega
        exact Nat.le_trans h1 h2
      cases hTv : T v
      · simp
      · simp only [ite_true]
        cases hSsv : Sstar v
        · have hfv : frontierUnder C σ v = true := by
            simp only [T, hSsv, Bool.false_or] at hTv; exact hTv
          rw [inConst_eq_one_of_frontier hmin.1 σ hv hfv] at hslot_le
          simp only [Bool.false_eq_true, ite_false, hfv, ite_true, Nat.zero_add]
          exact hslot_le
        · have hinLe : inConst C σ v ≤ 2 := by unfold inConst; split <;> split <;> omega
          simp only [ite_true]
          omega
    have hsum2 :
        sumNat (fun v => (if Sstar v then 2 else 0) + (if frontierUnder C σ v then 1 else 0)) C.size =
        2 * countTrue Sstar C.size + countTrue (frontierUnder C σ) C.size := by
      rw [sumNat_add, sumNat_eq_countTrue]
      congr 1
      have : ∀ n, sumNat (fun v => if Sstar v then 2 else 0) n = 2 * countTrue Sstar n := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp only [sumNat, countTrue, ih]; cases Sstar m <;> simp <;> omega
      exact this C.size
    omega
  -- Step 4: Partition `deadUnder = U ⊔ Sstar ⊔ Sdead ⊔ frontierUnder`!
  have hpart :
      countTrue U C.size + countTrue Sstar C.size + countTrue Sdead C.size + countTrue (frontierUnder C σ) C.size =
      countTrue (deadUnder C σ) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_eq_countTrue,
        ← sumNat_eq_countTrue, ← sumNat_eq_countTrue,
        ← sumNat_add, ← sumNat_add, ← sumNat_add]
    have haux : ∀ n, n ≤ C.size →
        sumNat (fun i => ((if U i then 1 else 0) + (if Sstar i then 1 else 0)) +
                         (if Sdead i then 1 else 0) + (if frontierUnder C σ i then 1 else 0)) n =
        sumNat (fun i => if deadUnder C σ i then 1 else 0) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumNat]
        rw [ih (by omega)]
        congr 1
        cases hc : constUnder C σ m
        · have hUm : U m = false := by
            cases h : U m
            · rfl
            · have := hU_sub m (by omega) h; simp_all
          simp [hUm, Sstar, Sdead, S', hc, deadUnder]
        · have hfm : frontierUnder C σ m = false := by simp [frontierUnder, hc]
          have hdm : deadUnder C σ m = true := by simp [deadUnder, hc]
          cases hUm : U m
          · simp only [hUm, Bool.false_eq_true, ite_false, Nat.zero_add, hfm, Nat.add_zero, hdm, ite_true,
                       Sstar, Sdead, S', hc, Bool.not_false, Bool.and_true, Bool.true_and]
            cases decide (ReachesOutAvoiding C U m) <;> simp
          · simp [hUm, hfm, hdm, Sstar, Sdead, S', hc]
    exact haux C.size (Nat.le_refl _)
  omega

end FcKernel
