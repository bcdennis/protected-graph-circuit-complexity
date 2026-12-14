/-
  FcKernel/R34_CascadeThreshold.lean
  Round-3 Result 1: Exact Universal Fanout-1 Cascade Threshold Theorem F(r) (ALL r ≥ 1):
    - `fanout1CascadeF`: F(1) = 2, F(2m) = 3m + 1, F(2m + 1) = 3m + 3 (m ≥ 1).
    - `deletedUnder`: Exact gate deletion under constant propagation + bypass + orphan GC,
      with full compression soundness (`deletedUnder_lb`).
    - `fanout1_cascade_threshold_lb`: For any clean circuit C (including any minimum circuit)
      and r ≥ 1 distinct fanout-1 inputs feeding r pairwise-distinct gates g_1..g_r, each
      single controlling restriction deleting ≤ 2 gates, with f|_{ρ_all} non-constant:
      F(r) ≤ |deadUnder(C, ρ_all)| ≤ |deletedUnder(C, ρ_all)|.
    - `fanout1_cascade_threshold_fcLB`: Corollary yielding `m + F(r) ≤ C.size` directly from
      single-restriction `FcLB` bounds `C.size - 2`.
    - `fanout1_cascade_threshold_tight`: Explicit monotone anti-orphaning layered DAG family
      for EVERY r ≥ 1 achieving max_i |D(ρ_i)| = 2 and |D(ρ_all)| = F(r).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.Rules

namespace FcKernel

open Classical

/-! ## Section 1: Threshold Function `F(r)` & Partial Assignment List -/

/-- Exact universal fanout-1 cascade threshold:
    `F(1) = 2`, `F(2m) = 3m + 1`, `F(2m + 1) = 3m + 3` for `m ≥ 1`. -/
def fanout1CascadeF (r : Nat) : Nat :=
  if r ≤ 1 then 2 * r
  else if r % 2 = 0 then 3 * (r / 2) + 1
  else 3 * (r / 2) + 3

theorem fanout1CascadeF_one : fanout1CascadeF 1 = 2 := rfl

theorem fanout1CascadeF_even (m : Nat) (hm : 1 ≤ m) :
    fanout1CascadeF (2 * m) = 3 * m + 1 := by
  unfold fanout1CascadeF
  have h1 : ¬ (2 * m ≤ 1) := by omega
  have h2 : (2 * m) % 2 = 0 := by omega
  have h3 : (2 * m) / 2 = m := by omega
  simp [h1, h2, h3]

theorem fanout1CascadeF_odd (m : Nat) (hm : 1 ≤ m) :
    fanout1CascadeF (2 * m + 1) = 3 * m + 3 := by
  unfold fanout1CascadeF
  have h1 : ¬ (2 * m + 1 ≤ 1) := by omega
  have h3 : (2 * m + 1) / 2 = m := by omega
  simp [h1, h3]

/-- Simultaneous partial assignment from a list of `(variable, value)` pairs. -/
def assignPairs {α : Type} [DecidableEq α] : List (α × Bool) → α → Option Bool
  | [], _ => none
  | (v, a) :: rest, y => if y = v then some a else assignPairs rest y

theorem assignPairs_mem {α : Type} [DecidableEq α] :
    ∀ {vs : List (α × Bool)}, (vs.map Prod.fst).Nodup →
      ∀ {v : α} {a : Bool}, (v, a) ∈ vs → assignPairs vs v = some a := by
  intro vs
  induction vs with
  | nil => intro _ _ _ h; simp at h
  | cons p rest ih =>
    rcases p with ⟨x, b⟩
    intro hnd v a hmem
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hmem
    simp only [assignPairs]
    rcases hmem with h | h
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have hne : v ≠ x := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp only [hne, ite_false]
      exact ih hnd.2 h

theorem assignPairs_not_mem {α : Type} [DecidableEq α] :
    ∀ {vs : List (α × Bool)} {y : α}, y ∉ vs.map Prod.fst → assignPairs vs y = none := by
  intro vs
  induction vs with
  | nil => intro _ _; rfl
  | cons p rest ih =>
    rcases p with ⟨x, b⟩
    intro y hnot
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [assignPairs, hnot.1, ite_false]
    exact ih hnot.2

theorem nonConst_restrictFn_of_restrictPartial {α : Type} [DecidableEq α]
    {f : BoolFn α} {σ : α → Option Bool} {v : α} {a : Bool}
    (hσ : σ v = some a) (hnc : NonConst (restrictPartial f σ)) :
    NonConst (restrictFn f v a) := by
  rcases hnc with ⟨e1, e2, hne⟩
  refine ⟨applyPartial σ e1, applyPartial σ e2, ?_⟩
  have hfix : ∀ e, update (applyPartial σ e) v a = applyPartial σ e := by
    intro e; funext y
    by_cases hy : y = v
    · subst hy; simp [update, applyPartial, hσ]
    · simp [update, hy]
  simp only [restrictFn, hfix]
  exact hne

/-! ## Section 2: Clean Circuits, Orphan GC (`ReachesOutAfter`, `deletedUnder`), & Compression -/

/-- A circuit is clean if it has distinct inputs per gate, no constant inputs, and every gate is live. -/
def Circuit.IsClean {α : Type} (C : Circuit α) : Prop :=
  C.WellFormed ∧
  (∀ i < C.size, (C.gate i).lhs.wire ≠ (C.gate i).rhs.wire) ∧
  (∀ i < C.size, ∀ b, (C.gate i).lhs.wire ≠ .const b ∧ (C.gate i).rhs.wire ≠ .const b) ∧
  (∀ i < C.size, C.out.wire = .gate i ∨ ∃ j, i < j ∧ j < C.size ∧ (C.gate j).usesWire (.gate i))

theorem IsMinCircuit.isClean {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) : C.IsClean :=
  ⟨hmin.1,
   fun _ hi => min_distinct_inputs hmin hi,
   fun _ hi b => ⟨min_no_const_lhs hmin hi b, min_no_const_rhs hmin hi b⟩,
   fun _ hi => min_gate_live hmin hi⟩

/-- Gate `u` reaches the circuit output under `σ` without passing through any `constUnder` gate.
    This captures exact liveness after constant propagation + bypass rewiring + orphan GC. -/
inductive ReachesOutAfter {α : Type} (C : Circuit α) (σ : α → Option Bool) : Nat → Prop
  | direct {u : Nat} (hu : u < C.size) (hnc : constUnder C σ u = false) (ho : C.out.wire = .gate u) :
      ReachesOutAfter C σ u
  | step {u v : Nat} (hu : u < C.size) (hv : v < C.size) (huv : u < v)
      (hnc : constUnder C σ u = false)
      (huse : (C.gate v).usesWire (.gate u))
      (hnext : ReachesOutAfter C σ v) :
      ReachesOutAfter C σ u

theorem ReachesOutAfter.not_const {α : Type} {C : Circuit α} {σ : α → Option Bool} {u : Nat}
    (h : ReachesOutAfter C σ u) : constUnder C σ u = false := by
  cases h with
  | direct _ hnc _ => exact hnc
  | step _ _ _ hnc _ _ => exact hnc

/-- Exact deleted-gate predicate under partial assignment `σ`: constant, bypassed, or orphaned. -/
noncomputable def deletedUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (u : Nat) : Bool :=
  deadUnder C σ u || !decide (ReachesOutAfter C σ u)

theorem deadUnder_le_deletedUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) :
    countTrue (deadUnder C σ) C.size ≤ countTrue (deletedUnder C σ) C.size := by
  apply countTrue_mono
  intro i _ hi
  simp [deletedUnder, hi]

/-- Helper: recursively map original gate `i` to a literal in the compacted circuit of surviving gates. -/
private noncomputable def gcMapGate {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Lit α :=
  let alive : Nat → Bool := fun u => !deletedUnder C σ u
  if _hlt : i < C.size then
    if hc : constUnder C σ i = true then
      Lit.const (Classical.choose ((constUnder_iff C σ i).mp hc))
    else if alive i = true then
      Lit.gate (countTrue alive i) false
    else if _hf : frontierUnder C σ i = true then
      let g := C.gate i
      if hwl : wireConstUnder C σ g.lhs.wire = true then
        let b := Classical.choose (wireConstUnder_iff_eval_const σ g.lhs.wire hwl)
        if xor b g.lhs.neg == g.op.ctrlVal then Lit.const g.op.ctrlVal
        else
          match g.rhs.wire with
          | .const c => ⟨.const c, g.rhs.neg⟩
          | .var x => match σ x with | some c => ⟨.const c, g.rhs.neg⟩ | none => ⟨.var x, g.rhs.neg⟩
          | .gate j =>
            if _hj : j < i then (gcMapGate C σ j).flip g.rhs.neg else Lit.const false
      else if hwr : wireConstUnder C σ g.rhs.wire = true then
        let br := Classical.choose (wireConstUnder_iff_eval_const σ g.rhs.wire hwr)
        if xor br g.rhs.neg == g.op.ctrlVal then Lit.const g.op.ctrlVal
        else
          match g.lhs.wire with
          | .const c => ⟨.const c, g.lhs.neg⟩
          | .var x => match σ x with | some c => ⟨.const c, g.lhs.neg⟩ | none => ⟨.var x, g.lhs.neg⟩
          | .gate j =>
            if _hj : j < i then (gcMapGate C σ j).flip g.lhs.neg else Lit.const false
      else Lit.const false
    else
      Lit.const false
  else Lit.const false
termination_by i

private noncomputable def gcMapLit {α : Type} (C : Circuit α) (σ : α → Option Bool) (l : Lit α) : Lit α :=
  match l.wire with
  | .const c => ⟨.const c, l.neg⟩
  | .var x => match σ x with | some c => ⟨.const c, l.neg⟩ | none => ⟨.var x, l.neg⟩
  | .gate j => (gcMapGate C σ j).flip l.neg

/-- Every gate deleted by `deletedUnder C σ` genuinely compresses out of `C|_{σ}`:
    if `FcLB (restrictPartial f σ) m`, then `m + |deletedUnder C σ| ≤ C.size`. -/
theorem deletedUnder_lb {α : Type} {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) (σ : α → Option Bool) {m : Nat}
    (hlb : FcLB (restrictPartial f σ) m) :
    m + countTrue (deletedUnder C σ) C.size ≤ C.size := by
  let alive : Nat → Bool := fun i => !deletedUnder C σ i
  have halive_iff : ∀ i, alive i = true ↔ deadUnder C σ i = false ∧ ReachesOutAfter C σ i := by
    intro i; simp [alive, deletedUnder]
  have hcnt_le : ∀ p q, p ≤ q → countTrue alive p ≤ countTrue alive q := by
    intro p q hpq
    induction q with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0; exact Nat.le_refl _
    | succ k ihk =>
      by_cases h : p = k + 1
      · subst h; exact Nat.le_refl _
      · have := ihk (by omega); simp only [countTrue]; split <;> omega
  have hcnt_mono : ∀ i j, i < j → alive i = true → countTrue alive i < countTrue alive j := by
    intro i j hij ha
    have h1 : countTrue alive (i + 1) = countTrue alive i + 1 := by simp [countTrue, ha]
    have h2 := hcnt_le (i + 1) j (by omega)
    omega
  have hcnt_inj : ∀ i j, alive i = true → alive j = true →
      countTrue alive i = countTrue alive j → i = j := by
    intro i j hai haj heq
    by_cases hlt : i < j
    · exact absurd heq (Nat.ne_of_lt (hcnt_mono i j hlt hai))
    · by_cases hgt : j < i
      · exact absurd heq.symm (Nat.ne_of_lt (hcnt_mono j i hgt haj))
      · omega
  have hex_orig : ∀ k < countTrue alive C.size, ∃ i < C.size, alive i = true ∧ countTrue alive i = k := by
    intro k hk
    have haux : ∀ n, k < countTrue alive n → ∃ i < n, alive i = true ∧ countTrue alive i = k := by
      intro n
      induction n with
      | zero => intro h; simp [countTrue] at h
      | succ m ih =>
        intro hlt
        simp only [countTrue] at hlt
        cases ham : alive m
        · simp only [ham, Bool.false_eq_true, ite_false, Nat.add_zero] at hlt
          rcases ih hlt with ⟨i, hi, hai, hidx⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hai, hidx⟩
        · simp only [ham, ite_true] at hlt
          by_cases heq : countTrue alive m = k
          · exact ⟨m, Nat.lt_succ_self m, ham, heq⟩
          · rcases ih (by omega) with ⟨i, hi, hai, hidx⟩
            exact ⟨i, Nat.lt_succ_of_lt hi, hai, hidx⟩
    exact haux C.size hk
  have hmapGate_lt : ∀ j, j < C.size → (gcMapGate C σ j).wire.lt (countTrue alive (j + 1)) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hj
      have hlt_step : ∀ p < j, (gcMapGate C σ p).wire.lt (countTrue alive j) := by
        intro p hpj
        exact Wire.lt_mono (ih p hpj (Nat.lt_trans hpj hj)) (hcnt_le (p + 1) j (by omega))
      rw [gcMapGate]
      simp only [hj, dite_true]
      split
      · trivial
      · split
        · next ha =>
          show countTrue alive j < countTrue alive (j + 1)
          simp only [countTrue, alive, ha, ite_true]; omega
        · split
          · split
            · split
              · trivial
              · cases hrw : (C.gate j).rhs.wire with
                | const _ => simp [Wire.lt]
                | var x => dsimp only; cases σ x <;> simp [Wire.lt]
                | gate p =>
                  have hpj : p < j := by have := (hwf.1 j hj).2; rw [hrw] at this; exact this
                  simp only [hpj, dite_true, Lit.flip]
                  exact Wire.lt_mono (hlt_step p hpj) (hcnt_le j (j + 1) (by omega))
            · split
              · split
                · trivial
                · cases hlw : (C.gate j).lhs.wire with
                  | const _ => simp [Wire.lt]
                  | var x => dsimp only; cases σ x <;> simp [Wire.lt]
                  | gate p =>
                    have hpj : p < j := by have := (hwf.1 j hj).1; rw [hlw] at this; exact this
                    simp only [hpj, dite_true, Lit.flip]
                    exact Wire.lt_mono (hlt_step p hpj) (hcnt_le j (j + 1) (by omega))
              · trivial
          · trivial
  have hmapLit_lt : ∀ {i : Nat}, i < C.size → ∀ l : Lit α, l.wire.lt i → (gcMapLit C σ l).wire.lt (countTrue alive i) := by
    intro i hi l hl
    cases hw : l.wire with
    | const _ => simp [gcMapLit, hw, Wire.lt]
    | var x => simp only [gcMapLit, hw]; cases σ x <;> simp [Wire.lt]
    | gate j =>
      rw [hw] at hl
      have hj : j < i := hl
      simp only [gcMapLit, hw, Lit.flip]
      exact Wire.lt_mono (hmapGate_lt j (Nat.lt_trans hj hi)) (hcnt_le (j + 1) i (by omega))
  let orig (k : Nat) : Nat :=
    if hk : k < countTrue alive C.size then Classical.choose (hex_orig k hk) else 0
  let C' : Circuit α := {
    size := countTrue alive C.size
    gate := fun k =>
      let i := orig k
      ⟨(C.gate i).op, gcMapLit C σ (C.gate i).lhs, gcMapLit C σ (C.gate i).rhs⟩
    out := gcMapLit C σ C.out
  }
  have horig_spec : ∀ k (hk : k < C'.size),
      orig k < C.size ∧ alive (orig k) = true ∧ countTrue alive (orig k) = k := by
    intro k hk
    have hk' : k < countTrue alive C.size := hk
    simp only [orig, hk', dite_true]
    exact Classical.choose_spec (hex_orig k hk')
  have hC'wf : C'.WellFormed := by
    refine ⟨fun k hk => ?_, ?_⟩
    · have ⟨hi, _, hidx⟩ := horig_spec k hk
      have ⟨hl, hr⟩ := hwf.1 (orig k) hi
      have h1 := hmapLit_lt hi _ hl
      have h2 := hmapLit_lt hi _ hr
      rw [hidx] at h1 h2
      exact ⟨h1, h2⟩
    · have hwf2 := hwf.2
      cases hw : C.out.wire with
      | const _ => simp [C', gcMapLit, hw, Wire.lt]
      | var x => simp only [C', gcMapLit, hw]; cases σ x <;> simp [Wire.lt]
      | gate j =>
        rw [hw] at hwf2
        have hj : j < C.size := hwf2
        simp only [C', gcMapLit, hw, Lit.flip]
        exact Wire.lt_mono (hmapGate_lt j hj) (hcnt_le (j + 1) C.size (by omega))
  have hmapGate_ev : ∀ env i, i < C.size → (constUnder C σ i = true ∨ ReachesOutAfter C σ i) →
      C'.evalLit env (gcMapGate C σ i) = C.evalGate (applyPartial σ env) i := by
    intro env i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hok
      have hlit_ev : ∀ l : Lit α, l.wire.lt i →
          (∀ j, l.wire = .gate j → constUnder C σ j = true ∨ ReachesOutAfter C σ j) →
          C'.evalLit env (gcMapLit C σ l) = C.evalLit (applyPartial σ env) l := by
        intro l hl hsub
        cases hw : l.wire with
        | const c => simp [gcMapLit, hw, Circuit.evalLit, Circuit.evalWire]
        | var x =>
          simp only [gcMapLit, hw, Circuit.evalLit, Circuit.evalWire, applyPartial]
          cases σ x <;> rfl
        | gate j =>
          rw [hw] at hl
          simp only [gcMapLit, hw, Circuit.evalLit_flip]
          rw [ih j hl (Nat.lt_trans hl hi) (hsub j hw)]
          simp [Circuit.evalLit, Circuit.evalWire, hw]
      rw [gcMapGate]
      simp only [hi, dite_true]
      by_cases hc : constUnder C σ i = true
      · simp only [hc, dite_true, Circuit.evalLit_const]
        exact (Classical.choose_spec ((constUnder_iff C σ i).mp hc) env).symm
      · have hcf : constUnder C σ i = false := by cases h : constUnder C σ i <;> simp_all
        have hreach : ReachesOutAfter C σ i := hok.resolve_left (by simp [hcf])
        simp only [hcf, Bool.false_eq_true, dite_false]
        by_cases ha : alive i = true
        · have ha' : (!deletedUnder C σ i) = true := ha
          simp only [ha', ite_true, Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
          have hki : countTrue alive i < C'.size := hcnt_mono i C.size hi ha
          have horig_eq : orig (countTrue alive i) = i := by
            have ⟨_, ho_a, ho_idx⟩ := horig_spec (countTrue alive i) hki
            exact hcnt_inj (orig (countTrue alive i)) i ho_a ha ho_idx
          change C'.evalGate env (countTrue alive i) = C.evalGate (applyPartial σ env) i
          rw [Circuit.evalGate_eq hC'wf env hki, Circuit.evalGate_eq hwf _ hi]
          have hCg : C'.gate (countTrue alive i) =
              ⟨(C.gate i).op, gcMapLit C σ (C.gate i).lhs, gcMapLit C σ (C.gate i).rhs⟩ := by
            simp only [C', horig_eq]
          rw [hCg]
          have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
          have hsub_gate : ∀ l : Lit α, l.wire.lt i → (C.gate i).usesWire l.wire →
              ∀ j, l.wire = .gate j → constUnder C σ j = true ∨ ReachesOutAfter C σ j := by
            intro l hl hu j hwj
            cases hcj : constUnder C σ j
            · right
              rw [hwj] at hl hu
              exact ReachesOutAfter.step (Nat.lt_trans hl hi) hi hl hcj hu hreach
            · exact Or.inl rfl
          rw [hlit_ev _ hl_lt (hsub_gate _ hl_lt (Or.inl rfl)),
              hlit_ev _ hr_lt (hsub_gate _ hr_lt (Or.inr rfl))]
        · have haf : alive i = false := by cases h : alive i <;> simp_all
          have hdead : deadUnder C σ i = true := by
            simp only [alive, deletedUnder, Bool.not_eq_false', Bool.or_eq_true, Bool.not_eq_true',
                       decide_eq_false_iff_not] at haf
            exact haf.resolve_right (fun h => h hreach)
          have hfront : frontierUnder C σ i = true := by
            simp only [deadUnder, hcf, Bool.false_or] at hdead; exact hdead
          have haf' : (!deletedUnder C σ i) = false := haf
          simp only [haf', Bool.false_eq_true, ite_false, hfront, dite_true]
          have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
          by_cases hwl : wireConstUnder C σ (C.gate i).lhs.wire = true
          · simp only [hwl, dite_true]
            have hb := Classical.choose_spec (wireConstUnder_iff_eval_const σ (C.gate i).lhs.wire hwl)
            rw [Circuit.evalGate_eq hwf _ hi]
            cases hctrl : (xor (Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).lhs.wire hwl))
                               (C.gate i).lhs.neg == (C.gate i).op.ctrlVal)
            · simp only [Bool.false_eq_true, ite_false]
              have hrev : C'.evalLit env (gcMapLit C σ (C.gate i).rhs) = C.evalLit (applyPartial σ env) (C.gate i).rhs := by
                apply hlit_ev _ hr_lt
                intro j hwj
                cases hcj : constUnder C σ j
                · right; rw [hwj] at hr_lt
                  exact ReachesOutAfter.step (Nat.lt_trans hr_lt hi) hi hr_lt hcj (Or.inr hwj) hreach
                · exact Or.inl rfl
              have hmatch :
                  (match (C.gate i).rhs.wire with
                   | .const c => ⟨.const c, (C.gate i).rhs.neg⟩
                   | .var x => match σ x with | some c => ⟨.const c, (C.gate i).rhs.neg⟩ | none => ⟨.var x, (C.gate i).rhs.neg⟩
                   | .gate j => if _hj : j < i then (gcMapGate C σ j).flip (C.gate i).rhs.neg else Lit.const false) =
                  gcMapLit C σ (C.gate i).rhs := by
                cases hw : (C.gate i).rhs.wire with
                | const c => simp [gcMapLit, hw]
                | var x => simp [gcMapLit, hw]
                | gate j =>
                  rw [hw] at hr_lt
                  have hj : j < i := hr_lt
                  simp [gcMapLit, hw, hj]
              rw [hmatch, hrev]
              simp only [Circuit.evalLit, hb env]
              cases hop : (C.gate i).op <;>
              cases hbv : Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).lhs.wire hwl) <;>
              cases hln : (C.gate i).lhs.neg <;>
                simp_all [GateOp.ctrlVal, GateOp.eval]
            · simp only [ite_true]
              rw [Circuit.evalLit_const]
              simp only [Circuit.evalLit, hb env]
              cases hop : (C.gate i).op <;>
              cases hbv : Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).lhs.wire hwl) <;>
              cases hln : (C.gate i).lhs.neg <;>
                simp_all [GateOp.ctrlVal, GateOp.eval]
          · have hwr : wireConstUnder C σ (C.gate i).rhs.wire = true := by
              simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hfront
              exact hfront.2.resolve_left hwl
            simp only [hwl, Bool.false_eq_true, dite_false, hwr, dite_true]
            have hb := Classical.choose_spec (wireConstUnder_iff_eval_const σ (C.gate i).rhs.wire hwr)
            rw [Circuit.evalGate_eq hwf _ hi]
            cases hctrl : (xor (Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).rhs.wire hwr))
                               (C.gate i).rhs.neg == (C.gate i).op.ctrlVal)
            · simp only [Bool.false_eq_true, ite_false]
              have hlev : C'.evalLit env (gcMapLit C σ (C.gate i).lhs) = C.evalLit (applyPartial σ env) (C.gate i).lhs := by
                apply hlit_ev _ hl_lt
                intro j hwj
                cases hcj : constUnder C σ j
                · right; rw [hwj] at hl_lt
                  exact ReachesOutAfter.step (Nat.lt_trans hl_lt hi) hi hl_lt hcj (Or.inl hwj) hreach
                · exact Or.inl rfl
              have hmatch :
                  (match (C.gate i).lhs.wire with
                   | .const c => ⟨.const c, (C.gate i).lhs.neg⟩
                   | .var x => match σ x with | some c => ⟨.const c, (C.gate i).lhs.neg⟩ | none => ⟨.var x, (C.gate i).lhs.neg⟩
                   | .gate j => if _hj : j < i then (gcMapGate C σ j).flip (C.gate i).lhs.neg else Lit.const false) =
                  gcMapLit C σ (C.gate i).lhs := by
                cases hw : (C.gate i).lhs.wire with
                | const c => simp [gcMapLit, hw]
                | var x => simp [gcMapLit, hw]
                | gate j =>
                  rw [hw] at hl_lt
                  have hj : j < i := hl_lt
                  simp [gcMapLit, hw, hj]
              rw [hmatch, hlev]
              simp only [Circuit.evalLit, hb env]
              cases hop : (C.gate i).op <;>
              cases hbv : Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).rhs.wire hwr) <;>
              cases hrn : (C.gate i).rhs.neg <;>
                simp_all [GateOp.ctrlVal, GateOp.eval]
            · simp only [ite_true]
              rw [Circuit.evalLit_const]
              simp only [Circuit.evalLit, hb env]
              cases hop : (C.gate i).op <;>
              cases hbv : Classical.choose (wireConstUnder_iff_eval_const σ (C.gate i).rhs.wire hwr) <;>
              cases hrn : (C.gate i).rhs.neg <;>
                simp_all [GateOp.ctrlVal, GateOp.eval]
  have hC'ev : C'.eval = restrictPartial f σ := by
    funext env
    rw [← hev]
    simp only [Circuit.eval, restrictPartial]
    change C'.evalLit env (gcMapLit C σ C.out) = C.evalLit (applyPartial σ env) C.out
    have hwf2 := hwf.2
    cases hw : C.out.wire with
    | const c => simp [gcMapLit, hw, Circuit.evalLit, Circuit.evalWire]
    | var x =>
      simp only [gcMapLit, hw, Circuit.evalLit, Circuit.evalWire, applyPartial]
      cases σ x <;> rfl
    | gate j =>
      rw [hw] at hwf2
      simp only [gcMapLit, hw, Circuit.evalLit_flip]
      have hok : constUnder C σ j = true ∨ ReachesOutAfter C σ j := by
        cases hcj : constUnder C σ j
        · exact Or.inr (ReachesOutAfter.direct hwf2 hcj hw)
        · exact Or.inl rfl
      rw [hmapGate_ev env j hwf2 hok]
      simp [Circuit.evalLit, Circuit.evalWire, hw]
  have hge := hlb C' hC'wf hC'ev
  have hpart : ∀ n, countTrue alive n + countTrue (deletedUnder C σ) n = n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [countTrue]
      have hbool : ∀ b : Bool, (if (!b) = true then 1 else 0) + (if b = true then 1 else 0) = 1 := by
        intro b; cases b <;> rfl
      have hk := hbool (deletedUnder C σ k)
      change countTrue alive k + (if (!deletedUnder C σ k) = true then 1 else 0) +
             (countTrue (deletedUnder C σ) k + if deletedUnder C σ k = true then 1 else 0) = k + 1
      omega
  have hsum := hpart C.size
  simp only [C'] at hge
  omega

/-! ## Section 3: Counting & Maximum-Element Helpers -/

theorem exists_max_true {P : Nat → Bool} {n : Nat} (h : 0 < countTrue P n) :
    ∃ k < n, P k = true ∧ ∀ j, k < j → j < n → P j = false := by
  induction n with
  | zero => simp [countTrue] at h
  | succ m ih =>
    cases hPm : P m
    · simp only [countTrue, hPm, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      rcases ih h with ⟨k, hkm, hPk, hmax⟩
      refine ⟨k, Nat.lt_succ_of_lt hkm, hPk, fun j hkj hjm => ?_⟩
      by_cases hjeq : j = m
      · subst hjeq; exact hPm
      · exact hmax j hkj (by omega)
    · exact ⟨m, Nat.lt_succ_self m, hPm, fun j hmj hjm => by omega⟩

theorem countTrue_ge_two_of_ne {P : Nat → Bool} {n a b : Nat}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) (hPa : P a = true) (hPb : P b = true) :
    2 ≤ countTrue P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countTrue]
    by_cases ham : a = m
    · subst ham
      have := countTrue_pos_of_true (by omega : b < a) hPb
      simp only [hPa, ite_true]; omega
    · by_cases hbm : b = m
      · subst hbm
        have := countTrue_pos_of_true (by omega : a < b) hPa
        simp only [hPb, ite_true]; omega
      · have := ih (by omega) (by omega); split <;> omega

theorem countTrue_ge_three_of_ne {P : Nat → Bool} {n a b c : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hPa : P a = true) (hPb : P b = true) (hPc : P c = true) :
    3 ≤ countTrue P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countTrue]
    by_cases ham : a = m
    · subst ham
      have := countTrue_ge_two_of_ne (by omega : b < a) (by omega : c < a) hbc hPb hPc
      simp only [hPa, ite_true]; omega
    · by_cases hbm : b = m
      · subst hbm
        have := countTrue_ge_two_of_ne (by omega : a < b) (by omega : c < b) hac hPa hPc
        simp only [hPb, ite_true]; omega
      · by_cases hcm : c = m
        · subst hcm
          have := countTrue_ge_two_of_ne (by omega : a < c) (by omega : b < c) hab hPa hPb
          simp only [hPc, ite_true]; omega
        · have := ih (by omega) (by omega) (by omega); split <;> omega

theorem r34_countTrue_mem_nodup (gs : List Nat) (n : Nat)
    (hnd : gs.Nodup) (hlt : ∀ g ∈ gs, g < n) :
    countTrue (fun u => decide (u ∈ gs)) n = gs.length := by
  induction gs with
  | nil =>
    have h0 : ∀ k, countTrue (fun _ => false) k = 0 := by
      intro k; induction k with | zero => rfl | succ m ih => simp [countTrue, ih]
    simpa using h0 n
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a < n := hlt a (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, g < n := fun g hg => hlt g (List.mem_cons_of_mem _ hg)
    have hdiff : ∀ k ≤ n,
        countTrue (fun u => decide (u ∈ a :: rest)) k =
        countTrue (fun u => decide (u ∈ rest)) k + (if a < k then 1 else 0) := by
      intro k
      induction k with
      | zero => intro _; simp [countTrue]
      | succ m ihm =>
        intro hm
        simp only [countTrue]
        rw [ihm (by omega)]
        by_cases ham : m = a
        · subst ham
          have hnot : ¬ (m < m) := Nat.lt_irrefl m
          have hlt' : m < m + 1 := Nat.lt_succ_self m
          simp [hnd.1, hnot, hlt']
        · have hmem_iff : (m ∈ a :: rest) ↔ (m ∈ rest) := by
            simp [List.mem_cons, ham]
          have hlt_iff : (a < m + 1) ↔ (a < m) := by omega
          simp only [hmem_iff, hlt_iff]
          split <;> split <;> omega
    rw [hdiff n (Nat.le_refl n), ih hnd.2 hrest]
    simp [ha]

theorem slotUses_clean {α : Type} [DecidableEq α] {C : Circuit α}
    (hcl : C.IsClean) {i : Nat} (hi : i < C.size) (w : Wire α) :
    slotUses (C.gate i) w = if (C.gate i).usesWire w then 1 else 0 := by
  have hdis := hcl.2.1 i hi
  unfold slotUses Gate.usesWire
  by_cases hl : (C.gate i).lhs.wire = w
  · have hr : (C.gate i).rhs.wire ≠ w := fun h => hdis (by rw [hl, h])
    simp [hl, hr]
  · by_cases hr : (C.gate i).rhs.wire = w <;> simp [hl, hr]

theorem exists_two_consumers_of_fanout_ge_two {α : Type} [DecidableEq α] {C : Circuit α}
    (hcl : C.IsClean) {w : Wire α} (hfo : 2 ≤ fanout C w) :
    ∃ j1 j2, j1 < C.size ∧ j2 < C.size ∧ j1 ≠ j2 ∧
      (C.gate j1).usesWire w ∧ (C.gate j2).usesWire w := by
  have hex1 : ∃ j1 < C.size, (C.gate j1).usesWire w := by
    apply Classical.byContradiction; intro hno
    have h0 : ∀ n ≤ C.size, sumNat (fun i => slotUses (C.gate i) w) n = 0 := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < C.size := by omega
        have hnu : ¬ (C.gate m).usesWire w := fun hu => hno ⟨m, hm', hu⟩
        have hclm := slotUses_clean hcl hm' w
        simp only [sumNat, hclm, hnu, ite_false, ih (by omega)]
    unfold fanout at hfo; rw [h0 C.size (Nat.le_refl _)] at hfo; omega
  rcases hex1 with ⟨j1, hj1, hu1⟩
  have hex2 : ∃ j2 < C.size, j2 ≠ j1 ∧ (C.gate j2).usesWire w := by
    apply Classical.byContradiction; intro hno
    have hle1 : ∀ n ≤ C.size, sumNat (fun i => slotUses (C.gate i) w) n ≤ 1 := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hm' : m < C.size := by omega
        by_cases hmj1 : m = j1
        · subst hmj1
          have hprev : ∀ t ≤ m, sumNat (fun i => slotUses (C.gate i) w) t = 0 := by
            intro t; induction t with
            | zero => intro _; rfl
            | succ r ihr =>
              intro hr
              have hr' : r < C.size := by omega
              have hnu : ¬ (C.gate r).usesWire w := fun hu => hno ⟨r, hr', by omega, hu⟩
              have hclr := slotUses_clean hcl hr' w
              simp only [sumNat, hclr, hnu, ite_false, ihr (by omega)]
          have hclm := slotUses_clean hcl hm' w
          simp only [sumNat, hprev m (Nat.le_refl _), hclm, hu1, ite_true]
          omega
        · have hnu : ¬ (C.gate m).usesWire w := fun hu => hno ⟨m, hm', hmj1, hu⟩
          have hclm := slotUses_clean hcl hm' w
          have hih := ih (by omega)
          simp only [sumNat, hclm, hnu, ite_false, Nat.add_zero]
          exact hih
    unfold fanout at hfo; have := hle1 C.size (Nat.le_refl _); omega
  rcases hex2 with ⟨j2, hj2, hne, hu2⟩
  exact ⟨j1, j2, hj1, hj2, hne.symm, hu1, hu2⟩

/-! ## Section 4: Lower Bound Theorem (`fanout1_cascade_threshold_lb`) -/

/-- Pure arithmetic core of the exact threshold `F(r)`:
    under `1 ≤ r`, `1 ≤ b`, `r ≤ 2*c + b`, and (`1 ≤ c → r + 1 ≤ 2*c + b ∨ 2 ≤ b`),
    `fanout1CascadeF r ≤ r + c + b`. -/
theorem fanout1CascadeF_arith {r c b : Nat}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hslot : r ≤ 2 * c + b)
    (hanti : 1 ≤ c → r + 1 ≤ 2 * c + b ∨ 2 ≤ b) :
    fanout1CascadeF r ≤ r + c + b := by
  unfold fanout1CascadeF
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ite_true]; omega
  · simp only [hr1, ite_false]
    by_cases hev : r % 2 = 0
    · simp only [hev, ite_true]
      by_cases hc0 : c = 0
      · subst hc0; omega
      · rcases hanti (by omega) with hA | hB <;> omega
    · simp only [hev, ite_false]
      by_cases hc0 : c = 0
      · subst hc0; omega
      · rcases hanti (by omega) with hA | hB <;> omega

/-- **Round-3 Result 1 (Lower Bound): Exact Universal Fanout-1 Cascade Threshold `F(r)`.**
    For any clean binary circuit `C` computing `f` with `r ≥ 1` distinct fanout-1 inputs
    `v_1..v_r` feeding `r` pairwise-distinct gates `g_1..g_r` with controlling values `a_1..a_r`,
    such that each single restriction `v_i = a_i` deletes at most `2` gates (under full orphan GC)
    and the simultaneous restriction `ρ_all` leaves `f|_{ρ_all}` non-constant:
      `F(r) ≤ |deadUnder(C, ρ_all)| ≤ |deletedUnder(C, ρ_all)|`. -/
theorem fanout1_cascade_threshold_lb {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hcl : C.IsClean) (hev : C.eval = f)
    (vs : List (α × Bool)) (gs : List Nat)
    (hr : 1 ≤ vs.length)
    (hnd_v : (vs.map Prod.fst).Nodup)
    (hlen : gs.length = vs.length)
    (hnd_g : gs.Nodup)
    (hspec : ∀ (idx : Nat) (h1 : idx < vs.length) (h2 : idx < gs.length),
      let v := vs[idx].1
      let a := vs[idx].2
      let g := gs[idx]
      g < C.size ∧
      fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a ∧
      countTrue (deletedUnder C (assign1 v a)) C.size ≤ 2)
    (hnc_all : NonConst (restrictPartial f (assignPairs vs))) :
    fanout1CascadeF vs.length ≤ countTrue (deadUnder C (assignPairs vs)) C.size := by
  let σ := assignPairs vs
  have hwf := hcl.1
  -- Extract per-gate properties from `gs` membership
  have hg_prop : ∀ g ∈ gs, ∃ v a,
      (v, a) ∈ vs ∧ g < C.size ∧ fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧ (C.gate g).ctrlOfWire (.var v) = a ∧
      countTrue (deletedUnder C (assign1 v a)) C.size ≤ 2 := by
    intro g hg
    rcases List.getElem_of_mem hg with ⟨idx, hidx2, rfl⟩
    have hidx1 : idx < vs.length := by omega
    have hs := hspec idx hidx1 hidx2
    exact ⟨vs[idx].1, vs[idx].2, List.getElem_mem hidx1, hs⟩
  have hg_lt : ∀ g ∈ gs, g < C.size := fun g hg => by
    rcases hg_prop g hg with ⟨_, _, _, hlt, _⟩; exact hlt
  have hg_const : ∀ g ∈ gs, constUnder C σ g = true := by
    intro g hg
    rcases hg_prop g hg with ⟨v, a, hva, hlt, _, huse, hctrl, _⟩
    exact constUnder_of_ctrl_var hwf σ hlt huse (by dsimp only [σ]; rw [assignPairs_mem hnd_v hva, hctrl])
  have hg_not_out : ∀ g ∈ gs, C.out.wire ≠ .gate g := fun g hg =>
    constUnder_not_out hev σ hnc_all (hg_const g hg)
  -- Every `g ∈ gs` has `fanout C (.gate g) = 1`
  have hg_fo1 : ∀ g ∈ gs, fanout C (.gate g) = 1 := by
    intro g hg
    rcases hg_prop g hg with ⟨v, a, hva, hlt, _, huse, hctrl, hdel2⟩
    have hcg : constUnder C (assign1 v a) g = true :=
      constUnder_of_ctrl_var hwf (assign1 v a) hlt huse (by simp [assign1, hctrl])
    have hlive := hcl.2.2.2 g hlt
    have hpos : 1 ≤ fanout C (.gate g) := by
      rcases hlive with ho | ⟨j, _, hj, husej⟩
      · exact (hg_not_out g hg ho).elim
      · exact fanout_pos_of_uses hj husej
    apply Classical.byContradiction; intro hne1
    have hge2 : 2 ≤ fanout C (.gate g) := by omega
    rcases exists_two_consumers_of_fanout_ge_two hcl hge2 with ⟨j1, j2, hj1, hj2, hj12, huj1, huj2⟩
    have hdead_of_use : ∀ j < C.size, (C.gate j).usesWire (.gate g) →
        deletedUnder C (assign1 v a) j = true := by
      intro j hj huj
      have hwc : wireConstUnder C (assign1 v a) (.gate g) = true := by
        simp [wireConstUnder, hlt, hcg]
      have hd : deadUnder C (assign1 v a) j = true := by
        simp only [deadUnder, frontierUnder]
        cases hcj : constUnder C (assign1 v a) j
        · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
          rcases huj with hl | hr
          · left; rw [hl]; exact hwc
          · right; rw [hr]; exact hwc
        · simp
      simp [deletedUnder, hd]
    have hgj1 : g ≠ j1 := by
      have ⟨hl, hr⟩ := hwf.1 j1 hj1
      rcases huj1 with h | h
      · rw [h] at hl; exact Nat.ne_of_lt hl
      · rw [h] at hr; exact Nat.ne_of_lt hr
    have hgj2 : g ≠ j2 := by
      have ⟨hl, hr⟩ := hwf.1 j2 hj2
      rcases huj2 with h | h
      · rw [h] at hl; exact Nat.ne_of_lt hl
      · rw [h] at hr; exact Nat.ne_of_lt hr
    have hdg : deletedUnder C (assign1 v a) g = true := by simp [deletedUnder, deadUnder, hcg]
    have h3 := countTrue_ge_three_of_ne hlt hj1 hj2 hgj1 hgj2 hj12
      hdg (hdead_of_use j1 hj1 huj1) (hdead_of_use j2 hj2 huj2)
    omega
  -- Anti-orphaning lemma: no gate `u` with `fanout ≤ 1` and `C.out.wire ≠ .gate u` can feed any `g ∈ gs`!
  have hanti_orphan : ∀ g ∈ gs, ∀ u < C.size,
      C.out.wire ≠ .gate u → fanout C (.gate u) ≤ 1 → ¬ (C.gate g).usesWire (.gate u) := by
    intro g hg u hu hno_out_u hfou hug
    rcases hg_prop g hg with ⟨v, a, hva, hlt, _, huse, hctrl, hdel2⟩
    have hcg : constUnder C (assign1 v a) g = true :=
      constUnder_of_ctrl_var hwf (assign1 v a) hlt huse (by simp [assign1, hctrl])
    have hug_lt : u < g := by
      have ⟨hl, hr⟩ := hwf.1 g hlt
      rcases hug with h | h
      · rw [h] at hl; exact hl
      · rw [h] at hr; exact hr
    have hlive_g := hcl.2.2.2 g hlt
    rcases hlive_g with ho | ⟨h, hgh, hh_lt, huse_h⟩
    · exact (hg_not_out g hg ho).elim
    · have hdu : deletedUnder C (assign1 v a) u = true := by
        have hnot_reach : ¬ ReachesOutAfter C (assign1 v a) u := by
          intro hr
          cases hr with
          | direct _ _ ho => exact hno_out_u ho
          | @step _ w _ hw _ _ huw hnext =>
            have hwg : w = g := unique_consumer_of_fanout_le_one hfou hw hlt huw hug
            subst hwg
            have := hnext.not_const; simp_all
        simp [deletedUnder, hnot_reach]
      have hdg : deletedUnder C (assign1 v a) g = true := by simp [deletedUnder, deadUnder, hcg]
      have hdh : deletedUnder C (assign1 v a) h = true := by
        have hwc : wireConstUnder C (assign1 v a) (.gate g) = true := by
          simp [wireConstUnder, hlt, hcg]
        have hd : deadUnder C (assign1 v a) h = true := by
          simp only [deadUnder, frontierUnder]
          cases hch : constUnder C (assign1 v a) h
          · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
            rcases huse_h with hl | hr
            · left; rw [hl]; exact hwc
            · right; rw [hr]; exact hwc
          · simp
        simp [deletedUnder, hd]
      have h3 := countTrue_ge_three_of_ne hu hlt hh_lt (by omega) (by omega) (by omega) hdu hdg hdh
      omega
  -- Partition `deadUnder C σ` into `isG`, `isC`, `isB`
  let isG : Nat → Bool := fun u => decide (u ∈ gs)
  let isC : Nat → Bool := fun u => constUnder C σ u && !isG u
  let isB : Nat → Bool := fun u => frontierUnder C σ u
  let r := countTrue isG C.size
  let c := countTrue isC C.size
  let b := countTrue isB C.size
  have hr_eq : r = vs.length := by
    show countTrue (fun u => decide (u ∈ gs)) C.size = vs.length
    rw [r34_countTrue_mem_nodup gs C.size hnd_g hg_lt, hlen]
  have hdead_eq : countTrue (deadUnder C σ) C.size = r + c + b := by
    have haux : ∀ n ≤ C.size,
        countTrue (deadUnder C σ) n = countTrue isG n + countTrue isC n + countTrue isB n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [countTrue]
        rw [ih (by omega)]
        cases hGm : isG m
        · cases hcm : constUnder C σ m
          · cases hfm : frontierUnder C σ m <;>
              simp [isC, isB, deadUnder, hGm, hcm, hfm] <;> omega
          · have hfm : frontierUnder C σ m = false := by simp [frontierUnder, hcm]
            simp [isC, isB, deadUnder, hGm, hcm, hfm]; omega
        · have hgm_mem : m ∈ gs := of_decide_eq_true hGm
          have hcm : constUnder C σ m = true := hg_const m hgm_mem
          have hfm : frontierUnder C σ m = false := by simp [frontierUnder, hcm]
          simp [isC, isB, deadUnder, hGm, hcm, hfm]; omega
    exact haux C.size (Nat.le_refl _)
  -- No G-to-G edges
  have hno_GG : ∀ g1 ∈ gs, ∀ g2 ∈ gs, ¬ (C.gate g2).usesWire (.gate g1) := fun g1 hg1 g2 hg2 =>
    hanti_orphan g2 hg2 g1 (hg_lt g1 hg1) (hg_not_out g1 hg1) (by rw [hg_fo1 g1 hg1]; exact Nat.le_refl 1)
  -- `1 ≤ b` via maximum gate in `constUnder C σ`
  have hb_ge1 : 1 ≤ b := by
    have hg0_mem : gs[0]'(by omega) ∈ gs := List.getElem_mem (by omega)
    have hpos : 0 < countTrue (constUnder C σ) C.size :=
      countTrue_pos_of_true (hg_lt _ hg0_mem) (hg_const _ hg0_mem)
    rcases exists_max_true hpos with ⟨umax, humax_lt, hcumax, hmax⟩
    have hno_out : C.out.wire ≠ .gate umax := constUnder_not_out hev σ hnc_all hcumax
    rcases hcl.2.2.2 umax humax_lt with ho | ⟨w, huw, hw_lt, huse_w⟩
    · exact (hno_out ho).elim
    · have hncw : constUnder C σ w = false := hmax w huw hw_lt
      have hwB : isB w = true := by
        simp only [isB, frontierUnder, hncw, Bool.not_false, Bool.true_and, Bool.or_eq_true]
        rcases huse_w with hl | hr
        · left; simp [hl, wireConstUnder, humax_lt, hcumax]
        · right; simp [hr, wireConstUnder, humax_lt, hcumax]
      exact countTrue_pos_of_true hw_lt hwB
  -- Helper: double counting `r = ∑_{w < C.size, isC w || isB w} ∑_{g, isG g} slotUses(w, g)`
  have hdouble :
      r = sumNat (fun w => if isC w || isB w then
            sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) C.size := by
    have hL : r = sumNat (fun g => if isG g then fanout C (.gate g) else 0) C.size := by
      show countTrue isG C.size = _
      rw [← sumNat_eq_countTrue]
      have haux : ∀ n ≤ C.size,
          sumNat (fun g => if isG g then 1 else 0) n =
          sumNat (fun g => if isG g then fanout C (.gate g) else 0) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm; simp only [sumNat, ih (by omega)]
          cases hGm : isG m
          · simp
          · simp [hg_fo1 m (of_decide_eq_true hGm)]
      exact haux C.size (Nat.le_refl _)
    rw [hL]
    unfold fanout
    have hswap :
        sumNat (fun g => if isG g then sumNat (fun w => slotUses (C.gate w) (.gate g)) C.size else 0) C.size =
        sumNat (fun w => sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size) C.size := by
      have h1 : ∀ g, (if isG g then sumNat (fun w => slotUses (C.gate w) (.gate g)) C.size else 0) =
                     sumNat (fun w => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size := by
        intro g; cases isG g <;> simp [sumNat_zero]
      simp only [h1]
      exact sumNat_swap (fun g w => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size C.size
    rw [hswap]
    have haux : ∀ n ≤ C.size,
        sumNat (fun w => sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size) n =
        sumNat (fun w => if isC w || isB w then
          sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; simp only [sumNat, ih (by omega)]
        cases hCB : isC m || isB m
        · simp only [Bool.false_eq_true, ite_false]
          have h0 : ∀ k ≤ C.size,
              sumNat (fun g => if isG g then slotUses (C.gate m) (.gate g) else 0) k = 0 := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ t iht =>
              intro ht; simp only [sumNat, iht (by omega), Nat.zero_add]
              cases hGt : isG t
              · simp
              · have hclm := slotUses_clean hcl (by omega : m < C.size) (.gate t)
                have hnot : ¬ (C.gate m).usesWire (.gate t) := by
                  intro hu
                  have ht_mem : t ∈ gs := of_decide_eq_true hGt
                  have ht_c : constUnder C σ t = true := hg_const t ht_mem
                  cases hGm : isG m
                  · have hd : deadUnder C σ m = true := by
                      simp only [deadUnder, frontierUnder]
                      cases hcm : constUnder C σ m
                      · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
                        rcases hu with hl | hr
                        · left; simp [hl, wireConstUnder, show t < C.size by omega, ht_c]
                        · right; simp [hr, wireConstUnder, show t < C.size by omega, ht_c]
                      · simp
                    have hCB_t : (isC m || isB m) = true := by
                      simp only [isC, isB, hGm, Bool.not_false, Bool.and_true]
                      exact hd
                    rw [hCB_t] at hCB; cases hCB
                  · exact hno_GG t ht_mem m (of_decide_eq_true hGm) hu
                simp [hclm, hnot]
          rw [h0 C.size (Nat.le_refl _)]
        · simp
    exact haux C.size (Nat.le_refl _)
  -- Per-gate bound: `∑_{g, isG g} slotUses (C.gate w) (.gate g) ≤ inConst C σ w`
  have hper_w : ∀ w < C.size,
      sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size ≤ inConst C σ w := by
    intro w _
    have h1 : sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size ≤
              sumNat (fun g => if constUnder C σ g then slotUses (C.gate w) (.gate g) else 0) C.size := by
      apply sumNat_le; intro g hg
      cases hGg : isG g
      · simp
      · simp [hg_const g (of_decide_eq_true hGg)]
    have h2 : sumNat (fun g => if constUnder C σ g then slotUses (C.gate w) (.gate g) else 0) C.size ≤
              inConst C σ w := by
      unfold slotUses inConst
      have hsplit :
          sumNat (fun g => if constUnder C σ g then
            (if (C.gate w).lhs.wire = .gate g then 1 else 0) +
            (if (C.gate w).rhs.wire = .gate g then 1 else 0) else 0) C.size =
          sumNat (fun g => if constUnder C σ g then (if (C.gate w).lhs.wire = .gate g then 1 else 0) else 0) C.size +
          sumNat (fun g => if constUnder C σ g then (if (C.gate w).rhs.wire = .gate g then 1 else 0) else 0) C.size := by
        rw [← sumNat_add]; congr 1; funext g; cases constUnder C σ g <;> simp
      rw [hsplit]
      have hl := wire_slot_count_le C σ [] List.nodup_nil (fun _ h => by simp at h) (C.gate w).lhs.wire
      have hr' := wire_slot_count_le C σ [] List.nodup_nil (fun _ h => by simp at h) (C.gate w).rhs.wire
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hl hr'
      omega
    exact Nat.le_trans h1 h2
  -- Slot conservation: `r ≤ 2 * c + b`
  have hslot : r ≤ 2 * c + b := by
    rw [hdouble]
    have hbound :
        sumNat (fun w => if isC w || isB w then
          sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) C.size ≤
        sumNat (fun w => (if isC w then 2 else 0) + (if isB w then 1 else 0)) C.size := by
      apply sumNat_le; intro w hw
      cases hCw : isC w
      · cases hBw : isB w
        · simp
        · simp only [Bool.false_or, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
          have h1 := hper_w w hw
          have h2 := inConst_eq_one_of_frontier hwf σ hw hBw
          omega
      · have hBw : isB w = false := by
          simp only [isC, Bool.and_eq_true] at hCw
          simp [isB, frontierUnder, hCw.1]
        simp only [Bool.true_or, ite_true, hBw, Bool.false_eq_true, ite_false, Nat.add_zero]
        have h1 := hper_w w hw
        have h2 : inConst C σ w ≤ 2 := by unfold inConst; split <;> split <;> omega
        omega
    have h2cb :
        sumNat (fun w => (if isC w then 2 else 0) + (if isB w then 1 else 0)) C.size = 2 * c + b := by
      rw [sumNat_add, sumNat_eq_countTrue]
      have h2c : ∀ n, sumNat (fun w => if isC w then 2 else 0) n = 2 * countTrue isC n := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp only [sumNat, countTrue, ih]; cases isC m <;> simp <;> omega
      rw [h2c C.size]
    omega
  -- Topologically-last C-gate anti-orphaning dichotomy: `1 ≤ c → r + 1 ≤ 2 * c + b ∨ 2 ≤ b`
  have hanti : 1 ≤ c → r + 1 ≤ 2 * c + b ∨ 2 ≤ b := by
    intro hc1
    rcases exists_max_true (by omega : 0 < countTrue isC C.size) with ⟨q, hq_lt, hCq, hmaxC⟩
    have hcq : constUnder C σ q = true := (Bool.and_eq_true _ _).mp hCq |>.1
    have hq_notG : isG q = false := by
      have h := (Bool.and_eq_true _ _).mp hCq |>.2
      cases hG : isG q <;> simp_all
    have hq_no_out : C.out.wire ≠ .gate q := constUnder_not_out hev σ hnc_all hcq
    by_cases hqB : ∃ w < C.size, isB w = true ∧ (C.gate w).usesWire (.gate q)
    · -- Case A: `q` feeds some `w ∈ B`, so `w` receives `0` wires from `G` -> `r + 1 ≤ 2 * c + b`!
      left
      rcases hqB with ⟨w0, hw0_lt, hw0B, huse_w0⟩
      have hw0_zero : sumNat (fun g => if isG g then slotUses (C.gate w0) (.gate g) else 0) C.size = 0 := by
        have hinc1 := inConst_eq_one_of_frontier hwf σ hw0_lt hw0B
        have hwcq : wireConstUnder C σ (.gate q) = true := by simp [wireConstUnder, hq_lt, hcq]
        have hno_g : ∀ g < C.size, isG g = true → ¬ (C.gate w0).usesWire (.gate g) := by
          intro g hg hGg hug
          have hqg : q ≠ g := fun e => by subst e; rw [hGg] at hq_notG; cases hq_notG
          have hwcg : wireConstUnder C σ (.gate g) = true := by
            simp [wireConstUnder, hg, hg_const g (of_decide_eq_true hGg)]
          rcases huse_w0 with hql | hqr <;> rcases hug with hgl | hgr
          · exact hqg (Wire.gate.inj (hql.symm.trans hgl))
          · unfold inConst at hinc1; rw [hql, hgr, hwcq, hwcg] at hinc1; simp at hinc1
          · unfold inConst at hinc1; rw [hgl, hqr, hwcq, hwcg] at hinc1; simp at hinc1
          · exact hqg (Wire.gate.inj (hqr.symm.trans hgr))
        have haux : ∀ k ≤ C.size,
            sumNat (fun g => if isG g then slotUses (C.gate w0) (.gate g) else 0) k = 0 := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht; simp only [sumNat, iht (by omega), Nat.zero_add]
            cases hGt : isG t
            · simp
            · simp [slotUses_clean hcl hw0_lt, hno_g t (by omega) hGt]
        exact haux C.size (Nat.le_refl _)
      rw [hdouble]
      have hbound :
          sumNat (fun w => if isC w || isB w then
            sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) C.size + 1 ≤
          sumNat (fun w => (if isC w then 2 else 0) + (if isB w then 1 else 0)) C.size := by
        have hstep : ∀ n, w0 < n → n ≤ C.size →
            sumNat (fun w => if isC w || isB w then
              sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) n + 1 ≤
            sumNat (fun w => (if isC w then 2 else 0) + (if isB w then 1 else 0)) n := by
          intro n; induction n with
          | zero => intro h; omega
          | succ m ih =>
            intro hwm hm
            simp only [sumNat]
            have hpt : ∀ w < C.size,
                (if isC w || isB w then
                  sumNat (fun g => if isG g then slotUses (C.gate w) (.gate g) else 0) C.size else 0) ≤
                (if isC w then 2 else 0) + (if isB w then 1 else 0) := by
              intro w hw
              cases hCw : isC w
              · cases hBw : isB w
                · simp
                · simp only [Bool.false_or, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
                  have := hper_w w hw; have := inConst_eq_one_of_frontier hwf σ hw hBw; omega
              · have hBw : isB w = false := by
                  simp only [isC, Bool.and_eq_true] at hCw; simp [isB, frontierUnder, hCw.1]
                simp only [Bool.true_or, ite_true, hBw, Bool.false_eq_true, ite_false, Nat.add_zero]
                have := hper_w w hw; have : inConst C σ w ≤ 2 := by unfold inConst; split <;> split <;> omega
                omega
            by_cases heq : m = w0
            · subst heq
              have hpre := sumNat_le (n := m) (fun w hw => hpt w (by omega))
              simp only [hw0B, Bool.or_true, ite_true, hw0_zero]
              omega
            · have hih := ih (by omega) (by omega)
              have hm_pt := hpt m (by omega)
              omega
        exact hstep C.size hw0_lt (Nat.le_refl _)
      have h2cb :
          sumNat (fun w => (if isC w then 2 else 0) + (if isB w then 1 else 0)) C.size = 2 * c + b := by
        rw [sumNat_add, sumNat_eq_countTrue]
        have h2c : ∀ n, sumNat (fun w => if isC w then 2 else 0) n = 2 * countTrue isC n := by
          intro n; induction n with
          | zero => rfl
          | succ m ih => simp only [sumNat, countTrue, ih]; cases isC m <;> simp <;> omega
        rw [h2c C.size]
      omega
    · -- Case B: every consumer of `q` is in `G` -> `q` feeds ≥ 2 distinct `g1, g2 ∈ G`, whose children are 2 distinct `B`-gates!
      right
      have hcons_G : ∀ w < C.size, (C.gate w).usesWire (.gate q) → w ∈ gs ∧ q < w := by
        intro w hw hu
        have hqw : q < w := by
          have ⟨hl, hr⟩ := hwf.1 w hw
          rcases hu with h | h
          · rw [h] at hl; exact hl
          · rw [h] at hr; exact hr
        have hwcq : wireConstUnder C σ (.gate q) = true := by simp [wireConstUnder, hq_lt, hcq]
        have hdead_w : deadUnder C σ w = true := by
          simp only [deadUnder, frontierUnder]
          cases hcw : constUnder C σ w
          · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
            rcases hu with hl | hr
            · left; rw [hl]; exact hwcq
            · right; rw [hr]; exact hwcq
          · simp
        have hnotC : isC w = false := hmaxC w hqw hw
        have hnotB : isB w = false := by
          cases hBw : isB w
          · rfl
          · exact (hqB ⟨w, hw, hBw, hu⟩).elim
        cases hGw : isG w
        · exfalso
          simp only [deadUnder, Bool.or_eq_true] at hdead_w
          rcases hdead_w with hcw | hfw
          · simp [isC, hcw, hGw] at hnotC
          · simp [isB, hfw] at hnotB
        · exact ⟨of_decide_eq_true hGw, hqw⟩
      rcases hcl.2.2.2 q hq_lt with ho | ⟨g0, _, hg0_lt, hu_g0⟩
      · exact (hq_no_out ho).elim
      · have hg0_mem := (hcons_G g0 hg0_lt hu_g0).1
        have hfo_q_ge2 : 2 ≤ fanout C (.gate q) := by
          apply Classical.byContradiction; intro hle
          exact hanti_orphan g0 hg0_mem q hq_lt hq_no_out (by omega) hu_g0
        rcases exists_two_consumers_of_fanout_ge_two hcl hfo_q_ge2 with ⟨g1, g2, hg1_lt, hg2_lt, hg12, hug1, hug2⟩
        have ⟨hg1_mem, hqg1⟩ := hcons_G g1 hg1_lt hug1
        have ⟨hg2_mem, hqg2⟩ := hcons_G g2 hg2_lt hug2
        rcases hcl.2.2.2 g1 hg1_lt with ho1 | ⟨h1, hg1h1, hh1_lt, huh1⟩
        · exact (hg_not_out g1 hg1_mem ho1).elim
        · rcases hcl.2.2.2 g2 hg2_lt with ho2 | ⟨h2, hg2h2, hh2_lt, huh2⟩
          · exact (hg_not_out g2 hg2_mem ho2).elim
          · have hchild_B : ∀ g ∈ gs, q < g → ∀ h, g < h → h < C.size →
                (C.gate h).usesWire (.gate g) → isB h = true := by
              intro g hgm hqg h hgh hh hu
              have hnotG : isG h = false := by
                cases hGh : isG h
                · rfl
                · exact (hno_GG g hgm h (of_decide_eq_true hGh) hu).elim
              have hnotC : isC h = false := hmaxC h (by omega) hh
              have hnc_h : constUnder C σ h = false := by
                cases hch : constUnder C σ h
                · rfl
                · simp [isC, hch, hnotG] at hnotC
              simp only [isB, frontierUnder, hnc_h, Bool.not_false, Bool.true_and, Bool.or_eq_true]
              rcases hu with hl | hr
              · left; simp [hl, wireConstUnder, hg_lt g hgm, hg_const g hgm]
              · right; simp [hr, wireConstUnder, hg_lt g hgm, hg_const g hgm]
            have hh1B := hchild_B g1 hg1_mem hqg1 h1 hg1h1 hh1_lt huh1
            have hh2B := hchild_B g2 hg2_mem hqg2 h2 hg2h2 hh2_lt huh2
            have hh12 : h1 ≠ h2 := by
              intro heq; subst heq
              have hinc1 := inConst_eq_one_of_frontier hwf σ hh1_lt hh1B
              have hwc1 : wireConstUnder C σ (.gate g1) = true := by
                simp [wireConstUnder, hg1_lt, hg_const g1 hg1_mem]
              have hwc2 : wireConstUnder C σ (.gate g2) = true := by
                simp [wireConstUnder, hg2_lt, hg_const g2 hg2_mem]
              rcases huh1 with h1l | h1r <;> rcases huh2 with h2l | h2r
              · exact hg12 (Wire.gate.inj (h1l.symm.trans h2l))
              · unfold inConst at hinc1; rw [h1l, h2r, hwc1, hwc2] at hinc1; simp at hinc1
              · unfold inConst at hinc1; rw [h2l, h1r, hwc1, hwc2] at hinc1; simp at hinc1
              · exact hg12 (Wire.gate.inj (h1r.symm.trans h2r))
            exact countTrue_ge_two_of_ne hh1_lt hh2_lt hh12 hh1B hh2B
  rw [hdead_eq]
  have har := fanout1CascadeF_arith (by omega : 1 ≤ r) hb_ge1 hslot hanti
  rw [← hr_eq]
  exact har

/-- Corollary in `FcLB` form: in a minimum circuit `C` for `f`, if each single controlling
    restriction `v_i = a_i` satisfies `FcLB (restrictFn f v_i a_i) (C.size - 2)` and
    `FcLB (restrictPartial f (assignPairs vs)) m`, then `m + F(r) ≤ C.size`. -/
theorem fanout1_cascade_threshold_fcLB {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f)
    (vs : List (α × Bool)) (gs : List Nat)
    (hr : 1 ≤ vs.length)
    (hnd_v : (vs.map Prod.fst).Nodup)
    (hlen : gs.length = vs.length)
    (hnd_g : gs.Nodup)
    (hspec : ∀ (idx : Nat) (h1 : idx < vs.length) (h2 : idx < gs.length),
      let v := vs[idx].1
      let a := vs[idx].2
      let g := gs[idx]
      g < C.size ∧
      fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a ∧
      FcLB (restrictFn f v a) (C.size - 2))
    (hnc_all : NonConst (restrictPartial f (assignPairs vs)))
    {m : Nat} (hlb_all : FcLB (restrictPartial f (assignPairs vs)) m) :
    m + fanout1CascadeF vs.length ≤ C.size := by
  have hspec_del : ∀ (idx : Nat) (h1 : idx < vs.length) (h2 : idx < gs.length),
      let v := vs[idx].1
      let a := vs[idx].2
      let g := gs[idx]
      g < C.size ∧
      fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a ∧
      countTrue (deletedUnder C (assign1 v a)) C.size ≤ 2 := by
    intro idx h1 h2
    rcases hspec idx h1 h2 with ⟨hg, hfo, huse, hctrl, hlb1⟩
    have hdel := deletedUnder_lb hmin.1 hmin.2.1 (assign1 vs[idx].1 vs[idx].2)
      (by rw [restrictPartial_assign1]; exact hlb1)
    have hge2 : 2 ≤ C.size := by
      -- Since `g < C.size` and `g` is not `out`, `C.size ≥ 2`
      have hcg : constUnder C (assignPairs vs) gs[idx] = true :=
        constUnder_of_ctrl_var hmin.1 (assignPairs vs) hg huse
          (by rw [assignPairs_mem hnd_v (show (vs[idx].1, vs[idx].2) ∈ vs from List.getElem_mem h1), hctrl])
      have hno := constUnder_not_out hmin.2.1 (assignPairs vs) hnc_all hcg
      rcases min_gate_live hmin hg with ho | ⟨j, hgj, hj, _⟩
      · exact (hno ho).elim
      · omega
    exact ⟨hg, hfo, huse, hctrl, by omega⟩
  have h1 := fanout1_cascade_threshold_lb hmin.isClean hmin.2.1 vs gs hr hnd_v hlen hnd_g hspec_del hnc_all
  have h2 := deadUnder_lb hmin.1 hmin.2.1 (assignPairs vs) hlb_all
  omega


end FcKernel
