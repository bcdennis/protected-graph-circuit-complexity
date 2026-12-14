/-
  FcKernel/PriorTrackLemmas.lean
  Pure Lean 4.36.0 formalization (Init/Std only, ZERO sorry, ZERO admit, ZERO axiom,
  ZERO native_decide / Lean.ofReduceBool) of the 4 prior-track theorems:
    1. Monotone 5-Gate Dichotomy Lemma (`monotone_5gate_dichotomy`, `monotone_5gate_dichotomy_op`)
       — Lemma 2 of `r34-s4-50-certs/README.md`
    2. Kupitz 1-NOT Isolation & Counted-NOT Assembly Theorem (`kupitz_one_not_isolation`,
       `counted_not_assembly`, `counted_not_S4_ge_50_of_bounds`, `counted_not_S4_ge_48`)
       — §1 of `r34-s4-50-certs/README.md`
    3. Compositional Direct-Sum Potential Theorem `P(A)` (`direct_sum_potential_P`)
       — §4 of `ladder-doubling-s10-s20-certs/REPORT.md`
    4. Double-Pendant Parity Dichotomy Upper Bounds (`double_pendant_even_same_ub`,
       `double_pendant_odd_opp_ub`, plus exact matching numbers & opposite-parity bounds)
       — §4 Theorem 2 of `r34-circuit-bounds/REPORT.md`
-/

import FcKernel.DisjointNonRO

namespace FcKernel

open Classical

/-! ============================================================================
    SECTION 1: Monotone Circuit Minimality & Monotone 5-Gate Dichotomy Lemma
    ============================================================================ -/

/-- Monotone (AND/OR-only, zero negations) circuit lower bound predicate `B_mon(f) ≥ n`. -/
def MonLB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ C : Circuit α, C.WellFormed → C.IsMonotone → C.eval = f → n ≤ C.size

/-- Minimum-size monotone circuit computing `f`. -/
def IsMinMonCircuit {α : Type} (C : Circuit α) (f : BoolFn α) : Prop :=
  C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧
    ∀ C' : Circuit α, C'.WellFormed → C'.IsMonotone → C'.eval = f → C.size ≤ C'.size

theorem fcLB_implies_monLB {α : Type} {f : BoolFn α} {n : Nat} (h : FcLB f n) : MonLB f n :=
  fun C hwf _ hev => h C hwf hev

theorem Circuit.substPartial_mon {α : Type} {C : Circuit α} (hmon : C.IsMonotone)
    (σ : α → Option Bool) : (C.substPartial σ).IsMonotone :=
  hmon

theorem inlineLit_neg_false {α : Type} {k : Nat} {r l : Lit α}
    (hr : r.neg = false) (hl : l.neg = false) : (inlineLit k r l).neg = false := by
  unfold inlineLit
  cases l.wire with
  | const _ => exact hl
  | var _ => exact hl
  | gate j =>
    by_cases hjk : j = k
    · simp [hjk, Lit.flip, hr, hl]
    · simp [hjk, hl]

theorem inlineGate_mon {α : Type} {C : Circuit α} (hmon : C.IsMonotone)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.neg = false) :
    (inlineGate C k r).IsMonotone := by
  refine ⟨fun i hi => ?_, inlineLit_neg_false hr hmon.2⟩
  have hsu : shiftUp k i < C.size := by
    simp only [inlineGate] at hi
    simp only [shiftUp]; split <;> omega
  have ⟨hl, hr'⟩ := hmon.1 (shiftUp k i) hsu
  exact ⟨inlineLit_neg_false hr hl, inlineLit_neg_false hr hr'⟩

theorem replaceGate_mon {α : Type} {C : Circuit α} (hmon : C.IsMonotone)
    {j : Nat} {gNew : Gate α} (hg : gNew.lhs.neg = false ∧ gNew.rhs.neg = false) :
    (replaceGate C j gNew).IsMonotone := by
  refine ⟨fun i hi => ?_, hmon.2⟩
  show (if i = j then gNew else C.gate i).lhs.neg = false ∧
       (if i = j then gNew else C.gate i).rhs.neg = false
  split
  · exact hg
  · exact hmon.1 i hi

/-- Monotone batch gate compression: if every marked gate `i` reduces to an earlier positive literal,
    the circuit compresses to an equivalent **monotone** circuit of size `C.size - countTrue R C.size`. -/
theorem mon_compress_of_reducible {α : Type} :
    ∀ (m : Nat) (C : Circuit α) (R : Nat → Bool),
      C.WellFormed → C.IsMonotone →
      countTrue R C.size = m →
      (∀ i < C.size, R i = true →
        ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ ∀ env, C.evalGate env i = C.evalLit env r) →
      ∃ C' : Circuit α, C'.WellFormed ∧ C'.IsMonotone ∧ C'.eval = C.eval ∧ C'.size = C.size - m := by
  intro m
  induction m with
  | zero =>
    intro C R hwf hmon _ _
    exact ⟨C, hwf, hmon, rfl, by omega⟩
  | succ m ih =>
    intro C R hwf hmon hcnt hred
    have hpos : 0 < countTrue R C.size := by omega
    rcases exists_min_true hpos with ⟨k, hk, hRk, hmin⟩
    rcases hred k hk hRk with ⟨rk, hrk_lt, hrk_neg, hrk_eq⟩
    let C1 := inlineGate C k rk
    let R1 : Nat → Bool := fun i => if i < k then false else R (i + 1)
    have hC1wf : C1.WellFormed := inlineGate_wf hwf hk hrk_lt
    have hC1mon : C1.IsMonotone := inlineGate_mon hmon hk hrk_neg
    have hC1ev : C1.eval = C.eval := inlineGate_eval hwf hk hrk_lt hrk_eq
    have hC1cnt : countTrue R1 C1.size = m := by
      simp only [C1, inlineGate, R1]
      rw [countTrue_shift_min hk hRk hmin, hcnt]
      omega
    have hC1red : ∀ i < C1.size, R1 i = true →
        ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ ∀ env, C1.evalGate env i = C1.evalLit env r := by
      intro i hi hR1i
      simp only [R1] at hR1i
      have hge : ¬ (i < k) := fun hlt => by simp [hlt] at hR1i
      simp only [hge, ite_false] at hR1i
      have hsu : shiftUp k i = i + 1 := by simp [shiftUp, hge]
      have hi1 : i + 1 < C.size := by simp only [C1, inlineGate] at hi; omega
      rcases hred (i + 1) hi1 hR1i with ⟨ri, hri_lt, hri_neg, hri_eq⟩
      refine ⟨inlineLit k rk ri, inlineLit_lt hrk_lt (by rw [hsu]; exact hri_lt),
              inlineLit_neg_false hrk_neg hri_neg, ?_⟩
      intro env
      rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) i hi, hsu, hri_eq env]
      cases hw : ri.wire with
      | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hri_lt
        simp only [inlineLit, hw]
        by_cases hjk : j = k
        · rcases hjk with rfl
          simp only [ite_true]
          rw [Circuit.evalLit_flip]
          simp only [Circuit.evalLit, Circuit.evalWire, hw]
          rw [hrk_eq env]
          have hrk' := hrk_lt
          cases hwr : rk.wire with
          | const b => simp [Circuit.evalLit, Circuit.evalWire, hwr]
          | var x => simp [Circuit.evalLit, Circuit.evalWire, hwr]
          | gate p =>
            rw [hwr] at hrk'
            have hpk : p < j := hrk'
            have hpsu : shiftUp j p = p := by simp [shiftUp, hpk]
            simp only [Circuit.evalLit, Circuit.evalWire, hwr]
            rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) p (by omega), hpsu]
        · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
          have hj_lt : j < C.size := Nat.lt_trans hri_lt hi1
          have hsd_lt : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hj_lt
          rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) (shiftDown k j) hsd_lt, shiftUp_shiftDown hjk]
    rcases ih C1 R1 hC1wf hC1mon hC1cnt hC1red with ⟨C', hC'wf, hC'mon, hC'ev, hC'sz⟩
    refine ⟨C', hC'wf, hC'mon, by rw [hC'ev, hC1ev], ?_⟩
    simp only [C1, inlineGate] at hC'sz
    omega

/-- Monotone dead-gate compression lower bound: `m + |deadUnder C σ| ≤ C.size`. -/
theorem mon_deadUnder_lb {α : Type} {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hmon : C.IsMonotone) (hev : C.eval = f)
    (σ : α → Option Bool) {m : Nat} (hlb : MonLB (restrictPartial f σ) m) :
    m + countTrue (deadUnder C σ) C.size ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDmon : D.IsMonotone := C.substPartial_mon hmon σ
  have hDev : D.eval = restrictPartial f σ := by rw [C.substPartial_eval hwf σ, hev]
  have hred : ∀ i < D.size, deadUnder C σ i = true →
      ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hdead
    have hiC : i < C.size := hi
    have ⟨hln, hrn⟩ := hmon.1 i hiC
    simp only [deadUnder, Bool.or_eq_true] at hdead
    rcases hdead with hconst | hfront
    · rw [constUnder_iff] at hconst
      rcases hconst with ⟨b, hb⟩
      refine ⟨Lit.const b, trivial, rfl, fun env => ?_⟩
      rw [C.substPartial_evalGate hwf σ env i hiC, hb env, Circuit.evalLit_const]
    · simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hfront
      have ⟨hl_lt, hr_lt⟩ := hDwf.1 i hi
      rcases hfront.2 with hwl | hwr
      · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
        cases hctrl : (bl == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).rhs, hr_lt, hrn, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hlD : D.evalLit env (D.gate i).lhs = bl := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial,
                       hln, Bool.xor_false]
            rw [← hbl env]
            have ⟨hlC, _⟩ := hwf.1 i hiC
            cases hw : (C.gate i).lhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hlC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hiC)
          rw [hlD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases bl <;> simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, rfl, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbl env, hln, Bool.xor_false]
          cases hop : (C.gate i).op <;> cases bl <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · rcases wireConstUnder_iff_eval_const σ _ hwr with ⟨br, hbr⟩
        cases hctrl : (br == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).lhs, hl_lt, hln, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hrD : D.evalLit env (D.gate i).rhs = br := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial,
                       hrn, Bool.xor_false]
            rw [← hbr env]
            have ⟨_, hrC⟩ := hwf.1 i hiC
            cases hw : (C.gate i).rhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hrC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hiC)
          rw [hrD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, rfl, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbr env, hrn, Bool.xor_false]
          cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  rcases mon_compress_of_reducible (countTrue (deadUnder C σ) D.size) D (deadUnder C σ) hDwf hDmon rfl hred
    with ⟨D', hD'wf, hD'mon, hD'ev, hD'sz⟩
  have hge := hlb D' hD'wf hD'mon (by rw [hD'ev, hDev])
  have hle := countTrue_le (deadUnder C σ) C.size
  simp only [D, Circuit.substPartial] at hD'sz
  omega

theorem mon_min_no_reducible_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) {r : Lit α}
    (hr : r.wire.lt k) (hr_neg : r.neg = false)
    (heq : ∀ env, C.evalGate env k = C.evalLit env r) : False := by
  let C' := inlineGate C k r
  have hwf' := inlineGate_wf hmin.1 hk hr
  have hmon' := inlineGate_mon hmin.2.1 hk hr_neg
  have hev' : C'.eval = f := by rw [inlineGate_eval hmin.1 hk hr heq, hmin.2.2.1]
  have hle := hmin.2.2.2 C' hwf' hmon' hev'
  simp only [C', inlineGate] at hle
  omega

theorem mon_min_no_const_lhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).lhs.wire ≠ .const b := by
  intro h
  have ⟨_, hr⟩ := hmin.1.1 k hk
  have ⟨hln, hrn⟩ := hmin.2.1.1 k hk
  cases hctrl : (b == (C.gate k).op.ctrlVal)
  · apply mon_min_no_reducible_gate hmin hk hr hrn
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]
    simp only [Circuit.evalLit, Circuit.evalWire, h, hln, Bool.xor_false]
    cases hop : (C.gate k).op <;> cases b <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply mon_min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial rfl
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]
    simp only [Circuit.evalLit, Circuit.evalWire, h, hln, Bool.xor_false]
    cases hop : (C.gate k).op <;> cases b <;> simp_all [GateOp.ctrlVal, GateOp.eval]

theorem mon_min_no_const_rhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).rhs.wire ≠ .const b := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  have ⟨hln, hrn⟩ := hmin.2.1.1 k hk
  cases hctrl : (b == (C.gate k).op.ctrlVal)
  · apply mon_min_no_reducible_gate hmin hk hl hln
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]
    simp only [Circuit.evalLit, Circuit.evalWire, h, hrn, Bool.xor_false]
    cases hop : (C.gate k).op <;> cases b <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply mon_min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial rfl
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]
    simp only [Circuit.evalLit, Circuit.evalWire, h, hrn, Bool.xor_false]
    cases hop : (C.gate k).op <;> cases b <;> simp_all [GateOp.ctrlVal, GateOp.eval]

theorem mon_min_distinct_inputs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) :
    (C.gate k).lhs.wire ≠ (C.gate k).rhs.wire := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  have ⟨hln, hrn⟩ := hmin.2.1.1 k hk
  apply mon_min_no_reducible_gate hmin hk hl hln
  intro env
  rw [Circuit.evalGate_eq hmin.1 env hk]
  simp only [Circuit.evalLit, h, hln, hrn, Bool.xor_false]
  cases (C.gate k).op <;> cases C.evalWire env (C.gate k).rhs.wire <;> rfl

theorem mon_min_gate_live {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) :
    C.out.wire = .gate k ∨ ∃ j, k < j ∧ j < C.size ∧ (C.gate j).usesWire (.gate k) := by
  apply Classical.byContradiction
  intro h
  have hno_out : C.out.wire ≠ .gate k := fun ho => h (Or.inl ho)
  have hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k) := by
    intro j hj huse
    by_cases hkj : k < j
    · exact h (Or.inr ⟨j, hkj, hj, huse⟩)
    · have ⟨hl, hr⟩ := hmin.1.1 j hj
      rcases huse with hl' | hr'
      · rw [hl'] at hl; exact (by omega : ¬ k < j) hl
      · rw [hr'] at hr; exact (by omega : ¬ k < j) hr
  let C' := inlineGate C k (Lit.const false)
  have hwf' := inlineGate_wf hmin.1 hk (r := Lit.const false) trivial
  have hmon' := inlineGate_mon hmin.2.1 hk (r := Lit.const false) rfl
  have hev' : C'.eval = f := by
    rw [inlineGate_eval_unused hmin.1 hk hno_g hno_out, hmin.2.2.1]
  have hle := hmin.2.2.2 C' hwf' hmon' hev'
  simp only [C', inlineGate] at hle
  omega

theorem mon_min_out_ne_var {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size) (x : α) :
    C.out.wire ≠ .var x := by
  intro ho
  let C0 : Circuit α := ⟨0, C.gate, C.out⟩
  have hwf0 : C0.WellFormed := ⟨fun i hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
  have hmon0 : C0.IsMonotone := ⟨fun i hi => by simp only [C0] at hi; omega, hmin.2.1.2⟩
  have hev0 : C0.eval = f := by
    funext env; rw [← hmin.2.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0]
  have hle := hmin.2.2.2 C0 hwf0 hmon0 hev0
  simp only [C0] at hle; omega

theorem mon_slotUses_min {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {i : Nat} (hi : i < C.size) (w : Wire α) :
    slotUses (C.gate i) w = if (C.gate i).usesWire w then 1 else 0 := by
  have hdis := mon_min_distinct_inputs hmin hi
  unfold slotUses Gate.usesWire
  by_cases hl : (C.gate i).lhs.wire = w
  · have hr : (C.gate i).rhs.wire ≠ w := fun h => hdis (by rw [hl, h])
    simp [hl, hr]
  · by_cases hr : (C.gate i).rhs.wire = w <;> simp [hl, hr]

theorem mon_constUnder_fanout_pos {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ)) {u : Nat} (hu_lt : u < C.size)
    (hu : constUnder C σ u = true) :
    1 ≤ fanout C (.gate u) := by
  rcases mon_min_gate_live hmin hu_lt with ho | ⟨j, _, hj, huse⟩
  · exact (constUnder_not_out hmin.2.2.1 σ hnc hu ho).elim
  · exact fanout_pos_of_uses hj huse

/-- Master Wire-Counting Inequality for minimum **monotone** circuits. -/
theorem mon_master_wire_count {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome) :
    (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    countTrue (deadUnder C σ) C.size := by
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
        intro u; cases constUnder C σ u <;> simp [sumNat_zero]
      simp only [hite]
      exact sumNat_swap (fun u i => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size C.size
    rw [hSswap, ← sumNat_add]
    apply sumNat_le
    intro i _
    unfold slotUses
    have hLsum : (dom.map (fun x => (if (C.gate i).lhs.wire = .var x then 1 else 0) +
                                    (if (C.gate i).rhs.wire = .var x then 1 else 0))).sum =
                 (dom.map (fun x => if (C.gate i).lhs.wire = .var x then 1 else 0)).sum +
                 (dom.map (fun x => if (C.gate i).rhs.wire = .var x then 1 else 0)).sum :=
      list_sum_map_add dom _ _
    have hRsum : sumNat (fun u => if constUnder C σ u then
                          (if (C.gate i).lhs.wire = .gate u then 1 else 0) +
                          (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size =
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).lhs.wire = .gate u then 1 else 0) else 0) C.size +
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size := by
      rw [← sumNat_add]; congr 1; funext u; cases constUnder C σ u <;> simp
    rw [hLsum, hRsum]
    have h1 := wire_slot_count_le C σ dom hnd hdom (C.gate i).lhs.wire
    have h2 := wire_slot_count_le C σ dom hnd hdom (C.gate i).rhs.wire
    by_cases hdead : deadUnder C σ i = true
    · simp only [hdead, ite_true, inConst]; omega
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
      simp only [hnl, hnr, Bool.false_eq_true, ite_false] at h1 h2; omega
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
        simp only [sumNat]; rw [ih (by omega)]
        cases hcm : constUnder C σ m
        · simp
        · have hpos := mon_constUnder_fanout_pos hmin σ hnc (by omega) hcm
          simp only [ite_true]; omega
    exact haux C.size (Nat.le_refl _)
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
        rw [inConst_eq_one_of_frontier hmin.1 σ hi hf]; simp
    · have hd : deadUnder C σ i = true := by simp [deadUnder, hc]
      have hinLe : inConst C σ i ≤ 2 := by unfold inConst; split <;> split <;> omega
      simp only [hd, ite_true, slackUnder]; omega
  omega

theorem mon_master_wire_count_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome)
    {m : Nat} (hlb : MonLB (restrictPartial f σ) m) :
    m + (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    C.size := by
  have h1 := mon_master_wire_count hmin σ hnc dom hnd hdom
  have h2 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ hlb
  omega

/-- Pointwise monotonicity of gate evaluation in a monotone circuit. -/
theorem mon_evalGate_mono {α : Type} {C : Circuit α} (hwf : C.WellFormed) (hmon : C.IsMonotone)
    {e1 e2 : α → Bool} (hle : ∀ z, e1 z = true → e2 z = true) :
    ∀ i < C.size, C.evalGate e1 i = true → C.evalGate e2 i = true := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi h1
    rw [Circuit.evalGate_eq hwf e1 hi] at h1
    rw [Circuit.evalGate_eq hwf e2 hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have ⟨hln, hrn⟩ := hmon.1 i hi
    have hW : ∀ w : Wire α, w.lt i → C.evalWire e1 w = true → C.evalWire e2 w = true := by
      intro w hw hwe1
      cases w with
      | const b => exact hwe1
      | var z => exact hle z hwe1
      | gate j => exact ih j hw (Nat.lt_trans hw hi) hwe1
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false] at h1 ⊢
    cases hop : (C.gate i).op
    · rw [hop] at h1; simp only [GateOp.eval, Bool.and_eq_true] at h1 ⊢
      exact ⟨hW _ hl h1.1, hW _ hr h1.2⟩
    · rw [hop] at h1; simp only [GateOp.eval, Bool.or_eq_true] at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inl (hW _ hl h1)
      · exact Or.inr (hW _ hr h1)

theorem mon_evalWire_mono {α : Type} {C : Circuit α} (hwf : C.WellFormed) (hmon : C.IsMonotone)
    {e1 e2 : α → Bool} (hle : ∀ z, e1 z = true → e2 z = true)
    {w : Wire α} (hw : w.lt C.size) (h1 : C.evalWire e1 w = true) :
    C.evalWire e2 w = true := by
  cases w with
  | const b => exact h1
  | var z => exact hle z h1
  | gate j => exact mon_evalGate_mono hwf hmon hle j hw h1

theorem mon_min_constUnder_slack_pos_assign1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (x : α) (a : Bool) {k : Nat} (hk : k < C.size)
    (hmin_k : ∀ j < k, constUnder C (assign1 x a) j = false) :
    1 ≤ slackUnder C (assign1 x a) k := by
  apply Classical.byContradiction
  intro hnot
  have ⟨hl_c, hr_c⟩ :
      wireConstUnder C (assign1 x a) (C.gate k).lhs.wire = true ∧
      wireConstUnder C (assign1 x a) (C.gate k).rhs.wire = true := by
    unfold slackUnder inConst at hnot
    cases hl : wireConstUnder C (assign1 x a) (C.gate k).lhs.wire <;>
    cases hr : wireConstUnder C (assign1 x a) (C.gate k).rhs.wire <;> simp_all
  have honly : ∀ w : Wire α, w.lt k → wireConstUnder C (assign1 x a) w = true →
      (∀ b, w ≠ .const b) → w = .var x := by
    intro w hw hwc hnc
    cases w with
    | const b => exact (hnc b rfl).elim
    | var z =>
      by_cases hzx : z = x
      · rw [hzx]
      · simp [wireConstUnder, assign1, hzx] at hwc
    | gate j =>
      have hjk : j < k := hw
      have hfj := hmin_k j hjk
      simp [wireConstUnder, hfj] at hwc
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 k hk
  have hlx := honly _ hl_lt hl_c (fun b => mon_min_no_const_lhs hmin hk b)
  have hrx := honly _ hr_lt hr_c (fun b => mon_min_no_const_rhs hmin hk b)
  exact mon_min_distinct_inputs hmin hk (hlx.trans hrx.symm)

/-- Helper: in a minimum monotone circuit with `fanout C (.var x) = 2` and gate `0` using `x`,
    there exists a unique second gate `gx > 0` using `x`. -/
theorem mon_fo2_second_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size) {x : α}
    (huse0 : (C.gate 0).usesWire (.var x)) (hfo2 : fanout C (.var x) = 2) :
    ∃ gx : Nat, 0 < gx ∧ gx < C.size ∧ (C.gate gx).usesWire (.var x) ∧
      ∀ j < C.size, (C.gate j).usesWire (.var x) → j = 0 ∨ j = gx := by
  have hex : ∃ gx, 0 < gx ∧ gx < C.size ∧ (C.gate gx).usesWire (.var x) := by
    apply Classical.byContradiction
    intro hno
    have hle1 : fanout C (.var x) ≤ 1 := by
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
              rw [mon_slotUses_min hmin (by omega)]; simp [hnu]
            show sumNat (fun i => slotUses (C.gate i) (.var x)) (m' + 1) + slotUses (C.gate (m' + 1)) (.var x) =
                 slotUses (C.gate 0) (.var x)
            rw [ih (by omega) (by omega), hs0, Nat.add_zero]
      rw [haux C.size hpos (Nat.le_refl _), mon_slotUses_min hmin hpos]
      split <;> omega
    omega
  rcases hex with ⟨gx, hgx0, hgx_lt, huse_gx⟩
  refine ⟨gx, hgx0, hgx_lt, huse_gx, fun j hj huse_j => ?_⟩
  apply Classical.byContradiction
  intro hneither
  have hj0 : j ≠ 0 := fun e => hneither (Or.inl e)
  have hjg : j ≠ gx := fun e => hneither (Or.inr e)
  have hge3 : 3 ≤ fanout C (.var x) := by
    unfold fanout
    have h2_sum : ∀ p n, 0 < p → p < n →
        slotUses (C.gate 0) (.var x) + slotUses (C.gate p) (.var x) ≤
        sumNat (fun i => slotUses (C.gate i) (.var x)) n := by
      intro p n hp0 hpn
      induction n with
      | zero => omega
      | succ r ihr =>
        simp only [sumNat]
        by_cases hrp : r = p
        · subst hrp
          have := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) (.var x)) hp0
          omega
        · have := ihr (by omega); omega
    have h3 : ∀ n, 0 < n → gx < n → j < n →
        slotUses (C.gate 0) (.var x) + slotUses (C.gate gx) (.var x) + slotUses (C.gate j) (.var x) ≤
        sumNat (fun i => slotUses (C.gate i) (.var x)) n := by
      intro n
      induction n with
      | zero => omega
      | succ m ih =>
        intro h0m hgm hjm
        simp only [sumNat]
        by_cases hmg : m = gx
        · subst hmg; have := h2_sum j m (by omega) (by omega); omega
        · by_cases hmj : m = j
          · subst hmj; have := h2_sum gx m hgx0 (by omega); omega
          · have := ih (by omega) (by omega) (by omega); omega
    have h1 := h3 C.size hpos hgx_lt hj
    rw [mon_slotUses_min hmin hpos, mon_slotUses_min hmin hgx_lt, mon_slotUses_min hmin hj] at h1
    simp only [huse0, huse_gx, huse_j, ite_true] at h1
    omega
  omega

/-- Helper: general 2-element sum lower bound for `sumNat`. -/
theorem sumNat_ge_two_elems {f : Nat → Nat} {i j n : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    f i + f j ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases him : i = m
    · subst him; have := sumNat_ge_of_elem (f := f) (show j < i by omega); omega
    · by_cases hjm : j = m
      · subst hjm; have := sumNat_ge_of_elem (f := f) (show i < j by omega); omega
      · have := ih (by omega) (by omega); omega

/-- **Monotone 5-Gate Dichotomy Lemma (General `op ∈ {.or, .and}` version):**
    For any minimum monotone circuit `C` computing `f` with first gate `g = x op y`
    (`a := op.ctrlVal`), `DependsOn (f|_{y=a}) x`, `DependsOn (f|_{x=a}) y`, and non-constant
    `f|_{x=!a}, f|_{y=!a}, f|_{x=!a, y=!a}`:
      `C.size ≥ min(m_{x=!a} + 3, m_{y=!a} + 3, m_{x=a} + 5, m_{x=!a,y=!a} + 5)`. -/
theorem monotone_5gate_dichotomy_op {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α} {op : GateOp} {x y : α}
    {m_xnc m_ync m_xc m_nc2 : Nat}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size)
    (hop0 : (C.gate 0).op = op) (hxy : x ≠ y)
    (huse0_x : (C.gate 0).usesWire (.var x)) (huse0_y : (C.gate 0).usesWire (.var y))
    (hdx : DependsOn (restrictFn f y op.ctrlVal) x)
    (hdy : DependsOn (restrictFn f x op.ctrlVal) y)
    (hnc_xnc : NonConst (restrictFn f x (!op.ctrlVal)))
    (hnc_ync : NonConst (restrictFn f y (!op.ctrlVal)))
    (hnc_nc2 : NonConst (restrictFn (restrictFn f x (!op.ctrlVal)) y (!op.ctrlVal)))
    (hlb_xnc : MonLB (restrictFn f x (!op.ctrlVal)) m_xnc)
    (hlb_ync : MonLB (restrictFn f y (!op.ctrlVal)) m_ync)
    (hlb_xc : MonLB (restrictFn f x op.ctrlVal) m_xc)
    (hlb_nc2 : MonLB (restrictFn (restrictFn f x (!op.ctrlVal)) y (!op.ctrlVal)) m_nc2) :
    min (min (m_xnc + 3) (m_ync + 3)) (min (m_xc + 5) (m_nc2 + 5)) ≤ C.size := by
  let a := op.ctrlVal
  have hnc_xc : NonConst (restrictFn f x a) := dependsOn_nonConst hdy
  have h0_eval : ∀ env, C.evalGate env 0 = op.eval (env x) (env y) := by
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hpos, hop0]
    have ⟨hln, hrn⟩ := hmin.2.1.1 0 hpos
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
    rcases huse0_x with hlx | hrx <;> rcases huse0_y with hly | hry
    · exact (hxy (Wire.var.inj (hlx.symm.trans hly))).elim
    · simp [hlx, hry, Circuit.evalWire]
    · simp [hrx, hly, Circuit.evalWire]; cases op <;> cases env x <;> cases env y <;> rfl
    · exact (hxy (Wire.var.inj (hrx.symm.trans hry))).elim
  -- Helper: any monotone gate `i` with `(C.gate i).op = op'` using `.var z` has `ctrlOfWire = op'.ctrlVal`.
  have hctrl_mon : ∀ {i : Nat} (hi : i < C.size) {z : α},
      (C.gate i).usesWire (.var z) → (C.gate i).ctrlOfWire (.var z) = (C.gate i).op.ctrlVal := by
    intro i hi z _
    have ⟨hln, hrn⟩ := hmin.2.1.1 i hi
    unfold Gate.ctrlOfWire ctrlOfLit
    split <;> simp [hln, hrn]
  -- Step 1: `fanout x ≥ 2` and `fanout y ≥ 2` (from `hdx` and `hdy`).
  have hfo_x_ge2 : 2 ≤ fanout C (.var x) := by
    have h1 := fanout_pos_of_uses hpos huse0_x
    apply Classical.byContradiction
    intro hlt
    have hcg0 : constUnder C (assign1 y a) 0 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 y a) hpos huse0_y
        (by rw [hctrl_mon hpos huse0_y, hop0]; simp [assign1, a])
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 y a) hpos
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hpos hu huse0_x)
      (mon_min_out_ne_var hmin hpos x) hcg0
    rw [hmin.2.2.1, restrictPartial_assign1] at hnd
    exact hnd hdx
  have hfo_y_ge2 : 2 ≤ fanout C (.var y) := by
    have h1 := fanout_pos_of_uses hpos huse0_y
    apply Classical.byContradiction
    intro hlt
    have hcg0 : constUnder C (assign1 x a) 0 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x a) hpos huse0_x
        (by rw [hctrl_mon hpos huse0_x, hop0]; simp [assign1, a])
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 x a) hpos
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hpos hu huse0_y)
      (mon_min_out_ne_var hmin hpos y) hcg0
    rw [hmin.2.2.1, restrictPartial_assign1] at hnd
    exact hnd hdy
  -- Proof by contradiction assuming `C.size < min(...)`.
  apply Classical.byContradiction
  intro hnot
  have hsz_xnc : C.size < m_xnc + 3 := by omega
  have hsz_ync : C.size < m_ync + 3 := by omega
  have hsz_xc  : C.size < m_xc + 5 := by omega
  have hsz_nc2 : C.size < m_nc2 + 5 := by omega
  -- Step 2: From `assign1 x (!a)`: `fo(x) = 2`, unique second gate `gx > 0`, and `(C.gate gx).op = op`.
  have hwc_xnc := mon_master_wire_count_lb hmin (assign1 x (!a))
    (by rw [restrictPartial_assign1]; exact hnc_xnc)
    [x] (nodup_singleton x) (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_xnc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_xnc
  have hfo_x : fanout C (.var x) = 2 := by omega
  rcases mon_fo2_second_gate hmin hpos huse0_x hfo_x with ⟨gx, hgx0, hgx_lt, huse_gx, honly_x⟩
  have hno_const_xnc : ∀ u < C.size, constUnder C (assign1 x (!a)) u = false := by
    intro u hu
    cases hcu : constUnder C (assign1 x (!a)) u
    · rfl
    · exfalso
      rcases exists_min_true (countTrue_pos_of_true hu hcu) with ⟨k, hk, hck, hmin_k⟩
      have hsl := mon_min_constUnder_slack_pos_assign1 hmin x (!a) hk hmin_k
      have hsum := sumNat_ge_of_elem
        (f := fun v => if constUnder C (assign1 x (!a)) v then slackUnder C (assign1 x (!a)) v else 0) hk
      simp only [hck, ite_true] at hsum
      omega
  have hop_gx : (C.gate gx).op = op := by
    apply Classical.byContradiction
    intro hne
    have hctrl_eq : (C.gate gx).op.ctrlVal = !a := by
      cases h1 : (C.gate gx).op <;> cases hop : op <;> simp_all [a, GateOp.ctrlVal]
    have hcgx : constUnder C (assign1 x (!a)) gx = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x (!a)) hgx_lt huse_gx
        (by rw [hctrl_mon hgx_lt huse_gx, hctrl_eq]; simp [assign1])
    have := hno_const_xnc gx hgx_lt
    simp_all
  -- Step 3: Symmetrically from `assign1 y (!a)`: `fo(y) = 2`, unique `gy > 0`, `(C.gate gy).op = op`, `gx ≠ gy`.
  have hwc_ync := mon_master_wire_count_lb hmin (assign1 y (!a))
    (by rw [restrictPartial_assign1]; exact hnc_ync)
    [y] (nodup_singleton y) (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_ync)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_ync
  have hfo_y : fanout C (.var y) = 2 := by omega
  rcases mon_fo2_second_gate hmin hpos huse0_y hfo_y with ⟨gy, hgy0, hgy_lt, huse_gy, honly_y⟩
  have hno_const_ync : ∀ u < C.size, constUnder C (assign1 y (!a)) u = false := by
    intro u hu
    cases hcu : constUnder C (assign1 y (!a)) u
    · rfl
    · exfalso
      rcases exists_min_true (countTrue_pos_of_true hu hcu) with ⟨k, hk, hck, hmin_k⟩
      have hsl := mon_min_constUnder_slack_pos_assign1 hmin y (!a) hk hmin_k
      have hsum := sumNat_ge_of_elem
        (f := fun v => if constUnder C (assign1 y (!a)) v then slackUnder C (assign1 y (!a)) v else 0) hk
      simp only [hck, ite_true] at hsum
      omega
  have hop_gy : (C.gate gy).op = op := by
    apply Classical.byContradiction
    intro hne
    have hctrl_eq : (C.gate gy).op.ctrlVal = !a := by
      cases h1 : (C.gate gy).op <;> cases hop : op <;> simp_all [a, GateOp.ctrlVal]
    have hcgy : constUnder C (assign1 y (!a)) gy = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 y (!a)) hgy_lt huse_gy
        (by rw [hctrl_mon hgy_lt huse_gy, hctrl_eq]; simp [assign1])
    have := hno_const_ync gy hgy_lt
    simp_all
  have hgx_ne_gy : gx ≠ gy := by
    intro heq
    subst heq
    apply mon_min_no_reducible_gate hmin hgx_lt (r := Lit.gate 0 false) hgx0 rfl
    intro env
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false, h0_eval env]
    rw [Circuit.evalGate_eq hmin.1 env hgx_lt, hop_gx]
    have ⟨hln, hrn⟩ := hmin.2.1.1 gx hgx_lt
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
    rcases huse_gx with hlx | hrx <;> rcases huse_gy with hly | hry
    · exact (hxy (Wire.var.inj (hlx.symm.trans hly))).elim
    · simp [hlx, hry, Circuit.evalWire]
    · simp [hrx, hly, Circuit.evalWire]; cases op <;> cases env x <;> cases env y <;> rfl
    · exact (hxy (Wire.var.inj (hrx.symm.trans hry))).elim
  -- Step 4: Under `assign1 x a`, identify the other input wire `Wx` of `gx` and show `wireConstUnder Wx = false`.
  let Wx : Wire α := if (C.gate gx).lhs.wire = .var x then (C.gate gx).rhs.wire else (C.gate gx).lhs.wire
  have hWx_lt : Wx.lt gx := by
    have ⟨hl, hr⟩ := hmin.1.1 gx hgx_lt
    dsimp only [Wx]; split <;> assumption
  have hgx_eval : ∀ env, C.evalGate env gx = op.eval (env x) (C.evalWire env Wx) := by
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hgx_lt, hop_gx]
    have ⟨hln, hrn⟩ := hmin.2.1.1 gx hgx_lt
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
    by_cases hl : (C.gate gx).lhs.wire = .var x
    · simp [Wx, hl, Circuit.evalWire]
    · have hr : (C.gate gx).rhs.wire = .var x := by rcases huse_gx with h | h; exact (hl h).elim; exact h
      have hW_eq : Wx = (C.gate gx).lhs.wire := by simp [Wx, hl]
      rw [hr, hW_eq]
      change op.eval (C.evalWire env (C.gate gx).lhs.wire) (env x) =
             op.eval (env x) (C.evalWire env (C.gate gx).lhs.wire)
      cases op <;> cases env x <;> cases C.evalWire env (C.gate gx).lhs.wire <;> rfl
  have hWx_not_const : wireConstUnder C (assign1 x a) Wx = false := by
    cases hw : wireConstUnder C (assign1 x a) Wx
    · rfl
    · exfalso
      rcases wireConstUnder_iff_eval_const (assign1 x a) Wx hw with ⟨b, hb⟩
      have hb_upd : ∀ env, C.evalWire (update env x a) Wx = b := by
        intro env
        have h1 : applyPartial (assign1 x a) env = update env x a := by
          funext z; by_cases hzx : z = x <;> simp [applyPartial, assign1, update, hzx]
        rw [← h1]; exact hb env
      by_cases hba : b = a
      · -- `Wx|_{x=a} = a` implies `op.eval (env x) (Wx) = Wx`, contradicting minimality of `gx`!
        apply mon_min_no_reducible_gate hmin hgx_lt (r := ⟨Wx, false⟩) hWx_lt rfl
        intro env
        simp only [Circuit.evalLit, Bool.xor_false, hgx_eval env]
        by_cases hex : env x = a
        · have hself : update env x a = env := by rw [← hex, update_self]
          have hwe : C.evalWire env Wx = a := by rw [← hself, hb_upd env, hba]
          rw [hex, hwe]; cases op <;> rfl
        · have hex' : env x = !a := by cases h1 : env x <;> cases hop : op <;> simp_all [a, GateOp.ctrlVal]
          rw [hex']; exact GateOp.eval_nonctrl_left op _
      · -- `Wx|_{x=a} = !a` implies by monotonicity `Wx ≡ !a`, so `gx` reduces to `.var x`!
        have hbna : b = !a := by cases b <;> cases hop : op <;> simp_all [a, GateOp.ctrlVal]
        have hW_all : ∀ env, C.evalWire env Wx = !a := by
          intro env
          cases hop : op
          · -- `op = .and`, `a = false`, `!a = true`, `update env x false ≤ env`!
            have hle : ∀ z, update env x false z = true → env z = true := by
              intro z hz; by_cases hzx : z = x; subst hzx; simp [update] at hz; simp [update, hzx] at hz; exact hz
            have htrue : C.evalWire (update env x false) Wx = true := by
              have := hb_upd env; simp [a, hop, GateOp.ctrlVal] at this hbna; rw [this, hbna]
            have := mon_evalWire_mono hmin.1 hmin.2.1 hle (Wire.lt_mono hWx_lt (Nat.le_of_lt hgx_lt)) htrue
            simpa [a, hop, GateOp.ctrlVal] using this
          · -- `op = .or`, `a = true`, `!a = false`, `env ≤ update env x true`!
            have hle : ∀ z, env z = true → update env x true z = true := by
              intro z hz; by_cases hzx : z = x; subst hzx; simp [update]; simp [update, hzx, hz]
            cases hwe : C.evalWire env Wx
            · simp [a, hop, GateOp.ctrlVal]
            · exfalso
              have ht := mon_evalWire_mono hmin.1 hmin.2.1 hle (Wire.lt_mono hWx_lt (Nat.le_of_lt hgx_lt)) hwe
              have hf := hb_upd env
              simp [a, hop, GateOp.ctrlVal] at hf hbna
              rw [hf, hbna] at ht; cases ht
        apply mon_min_no_reducible_gate hmin hgx_lt (r := Lit.var x false) trivial rfl
        intro env
        rw [hgx_eval env, hW_all env]
        simpa [Circuit.evalLit, Lit.var, Circuit.evalWire] using GateOp.eval_nonctrl_right op (env x)
  have hcg0_xc : constUnder C (assign1 x a) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x a) hpos huse0_x
      (by rw [hctrl_mon hpos huse0_x, hop0]; simp [assign1, a])
  have hcgx_xc : constUnder C (assign1 x a) gx = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x a) hgx_lt huse_gx
      (by rw [hctrl_mon hgx_lt huse_gx, hop_gx]; simp [assign1, a])
  have hsl0_xc : slackUnder C (assign1 x a) 0 = 1 := by
    have hwy : wireConstUnder C (assign1 x a) (.var y) = false := by simp [wireConstUnder, assign1, Ne.symm hxy]
    have hwx : wireConstUnder C (assign1 x a) (.var x) = true := by simp [wireConstUnder, assign1]
    rcases huse0_x with hlx | hrx <;> rcases huse0_y with hly | hry
    · exact (hxy (Wire.var.inj (hlx.symm.trans hly))).elim
    · simp [slackUnder, inConst, hlx, hry, hwx, hwy]
    · simp [slackUnder, inConst, hrx, hly, hwx, hwy]
    · exact (hxy (Wire.var.inj (hrx.symm.trans hry))).elim
  have hslgx_xc : slackUnder C (assign1 x a) gx = 1 := by
    have hwx : wireConstUnder C (assign1 x a) (.var x) = true := by simp [wireConstUnder, assign1]
    by_cases hl : (C.gate gx).lhs.wire = .var x
    · have hW : (C.gate gx).rhs.wire = Wx := by simp [Wx, hl]
      simp [slackUnder, inConst, hl, hW, hwx, hWx_not_const]
    · have hr : (C.gate gx).rhs.wire = .var x := by rcases huse_gx with h | h; exact (hl h).elim; exact h
      have hW : (C.gate gx).lhs.wire = Wx := by simp [Wx, hl]
      simp [slackUnder, inConst, hr, hW, hwx, hWx_not_const]
  have hwc_xc := mon_master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc_xc)
    [x] (nodup_singleton x) (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_xc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_xc
  have hsum_sl2 : 2 ≤ sumNat (fun u => if constUnder C (assign1 x a) u then slackUnder C (assign1 x a) u else 0) C.size := by
    have h2 := sumNat_ge_two_elems
      (f := fun u => if constUnder C (assign1 x a) u then slackUnder C (assign1 x a) u else 0)
      hpos hgx_lt (by omega)
    simp only [hcg0_xc, hcgx_xc, hsl0_xc, hslgx_xc, ite_true] at h2
    omega
  -- Hence: `fo(gate 0) = 1`, `fo(gate gx) = 1`, and every other constant gate `u ∉ {0, gx}` has `slack = 0`!
  have hfo_g0 : fanout C (.gate 0) = 1 := by
    have hge1 := mon_constUnder_fanout_pos hmin (assign1 x a) (by rw [restrictPartial_assign1]; exact hnc_xc) hpos hcg0_xc
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x a) u then fanout C (.gate u) - 1 else 0) hpos
    simp only [hcg0_xc, ite_true] at hsum; omega
  have hfo_ggx : fanout C (.gate gx) = 1 := by
    have hge1 := mon_constUnder_fanout_pos hmin (assign1 x a) (by rw [restrictPartial_assign1]; exact hnc_xc) hgx_lt hcgx_xc
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x a) u then fanout C (.gate u) - 1 else 0) hgx_lt
    simp only [hcgx_xc, ite_true] at hsum; omega
  -- Step 5: Unique consumers `hg` of gate `0` and `hx` of gate `gx`, `hg ≠ gx`, `hg ≠ hx`, `(C.gate hg).op ≠ op`.
  have hno_out0 : C.out.wire ≠ .gate 0 :=
    constUnder_not_out hmin.2.2.1 (assign1 x a) (by rw [restrictPartial_assign1]; exact hnc_xc) hcg0_xc
  have hno_outgx : C.out.wire ≠ .gate gx :=
    constUnder_not_out hmin.2.2.1 (assign1 x a) (by rw [restrictPartial_assign1]; exact hnc_xc) hcgx_xc
  rcases mon_min_gate_live hmin hpos with ho | ⟨hg, hhg0, hhg_lt, huse_0_hg⟩
  · exact (hno_out0 ho).elim
  rcases mon_min_gate_live hmin hgx_lt with ho | ⟨hx, hhx_gx, hhx_lt, huse_gx_hx⟩
  · exact (hno_outgx ho).elim
  have honly_g0 : ∀ j < C.size, (C.gate j).usesWire (.gate 0) → j = hg :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hhg_lt hu huse_0_hg
  have honly_ggx : ∀ j < C.size, (C.gate j).usesWire (.gate gx) → j = hx :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hhx_lt hu huse_gx_hx
  have hhg_ne_gx : hg ≠ gx := by
    intro heq
    subst heq
    have hWx0 : Wx = .gate 0 := by
      dsimp only [Wx]
      by_cases hl : (C.gate hg).lhs.wire = .var x
      · simp only [hl, ite_true]
        rcases huse_0_hg with h | h; rw [hl] at h; cases h; exact h
      · simp only [hl, ite_false]
        have hr : (C.gate hg).rhs.wire = .var x := by rcases huse_gx with h | h; exact (hl h).elim; exact h
        rcases huse_0_hg with h | h; exact h; rw [hr] at h; cases h
    rw [hWx0] at hWx_not_const
    simp [wireConstUnder, hpos, hcg0_xc] at hWx_not_const
  -- Step 5b: `hg ≠ hx` via distributive 3-gate -> 2-gate monotone replacement!
  have hhg_ne_hx : hg ≠ hx := by
    intro heq
    subst heq
    -- `C.gate hg` has inputs `.gate 0` and `.gate gx` (distinct since `0 < gx`), and neither `0` nor `gx` feeds anything else!
    have hhg_eval : ∀ env, C.evalGate env hg = (C.gate hg).op.eval (C.evalGate env 0) (C.evalGate env gx) := by
      intro env
      rw [Circuit.evalGate_eq hmin.1 env hhg_lt]
      have ⟨hln, hrn⟩ := hmin.2.1.1 hg hhg_lt
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
      rcases huse_0_hg with hl0 | hr0 <;> rcases huse_gx_hx with hlg | hrg
      · have : (0 : Nat) = gx := Wire.gate.inj (hl0.symm.trans hlg); omega
      · simp [hl0, hrg, Circuit.evalWire]
      · simp [hr0, hlg, Circuit.evalWire]
        cases (C.gate hg).op <;> cases C.evalGate env 0 <;> cases C.evalGate env gx <;> rfl
      · have : (0 : Nat) = gx := Wire.gate.inj (hr0.symm.trans hrg); omega
    -- Replace `gx` with `y (op_hg) Wx` and `hg` with `x op (gate gx)`, then delete unused gate `0`!
    let gGxNew : Gate α := ⟨(C.gate hg).op, Lit.var y false, ⟨Wx, false⟩⟩
    let gHgNew : Gate α := ⟨op, Lit.var x false, Lit.gate gx false⟩
    have hgGx_lt : gGxNew.lt gx := ⟨trivial, hWx_lt⟩
    have hgHg_lt : gHgNew.lt hg := ⟨trivial, hhx_gx⟩
    let C1 := replaceGate (replaceGate C gx gGxNew) hg gHgNew
    have hC1wf : C1.WellFormed := replaceGate_wf (replaceGate_wf hmin.1 hgGx_lt) hgHg_lt
    have hC1mon : C1.IsMonotone := replaceGate_mon (replaceGate_mon hmin.2.1 ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    have hC1_eq_of_ne : ∀ env i, i < C.size → i ≠ gx → C1.evalGate env i = C.evalGate env i := by
      intro env i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi higx
        have hW_ne : ∀ w : Wire α, w.lt i → w ≠ .gate gx → C1.evalWire env w = C.evalWire env w := by
          intro w hw hne
          cases w with
          | const _ => rfl
          | var _ => rfl
          | gate j =>
            have hjne : j ≠ gx := fun e => hne (by rw [e])
            exact ih j hw (Nat.lt_trans hw hi) hjne
        by_cases hihg : hg = i
        · rcases hihg with rfl
          rw [Circuit.evalGate_eq hC1wf env hi]
          have hC1g : C1.gate hg = gHgNew := by simp [C1, replaceGate]
          rw [hC1g]
          simp only [gHgNew, Circuit.evalLit, Lit.var, Lit.gate, Circuit.evalWire, Bool.xor_false]
          -- Evaluate `C1.evalGate env gx`:
          have hgx_val : C1.evalGate env gx = (C.gate hg).op.eval (env y) (C.evalWire env Wx) := by
            rw [Circuit.evalGate_eq hC1wf env hgx_lt]
            have hC1gx : C1.gate gx = gGxNew := by simp [C1, replaceGate, show gx ≠ hg by omega]
            rw [hC1gx]
            simp only [gGxNew, Circuit.evalLit, Lit.var, Bool.xor_false]
            have hWx_eq : C1.evalWire env Wx = C.evalWire env Wx := by
              cases hww : Wx with
              | const _ => rfl
              | var _ => rfl
              | gate j =>
                rw [hww] at hWx_lt
                have hjgx : j < gx := hWx_lt
                exact ih j (Nat.lt_trans hjgx hhx_gx) (Nat.lt_trans hjgx hgx_lt) (by omega)
            rw [hWx_eq]; rfl
          rw [hgx_val, hhg_eval env, h0_eval env, hgx_eval env]
          cases op <;> cases (C.gate hg).op <;> cases env x <;> cases env y <;> cases C.evalWire env Wx <;> rfl
        · rw [Circuit.evalGate_eq hC1wf env hi, Circuit.evalGate_eq hmin.1 env hi]
          have hC1g : C1.gate i = C.gate i := by simp [C1, replaceGate, Ne.symm hihg, higx]
          rw [hC1g]
          have ⟨hl, hr⟩ := hmin.1.1 i hi
          have hnogx : ¬ (C.gate i).usesWire (.gate gx) := fun hu => hihg (honly_ggx i hi hu).symm
          simp only [Circuit.evalLit,
            hW_ne _ hl (fun h => hnogx (Or.inl h)),
            hW_ne _ hr (fun h => hnogx (Or.inr h))]
    have hC1ev : C1.eval = f := by
      funext env
      rw [← hmin.2.2.1]
      simp only [Circuit.eval, Circuit.evalLit]
      have hC1o : C1.out = C.out := rfl
      rw [hC1o]
      have hwf2 := hmin.1.2
      cases ho : C.out.wire with
      | const _ => rfl
      | var _ => rfl
      | gate o =>
        rw [ho] at hwf2
        have hone : o ≠ gx := fun e => hno_outgx (by rw [ho, e])
        simp only [Circuit.evalWire]
        rw [hC1_eq_of_ne env o hwf2 hone]
    have hno_g0_C1 : ∀ j < C1.size, ¬ (C1.gate j).usesWire (.gate 0) := by
      intro j hj hu
      simp only [C1, replaceGate] at hj hu
      by_cases hjhg : j = hg
      · subst hjhg
        simp only [ite_true, gHgNew, Gate.usesWire, Lit.var, Lit.gate] at hu
        rcases hu with h | h; cases h; have := Wire.gate.inj h; omega
      · simp only [hjhg, ite_false] at hu
        by_cases hjgx : j = gx
        · subst hjgx
          simp only [ite_true, gGxNew, Gate.usesWire, Lit.var] at hu
          rcases hu with h | h
          · cases h
          · rw [h] at hWx_not_const; simp [wireConstUnder, hpos, hcg0_xc] at hWx_not_const
        · simp only [hjgx, ite_false] at hu
          exact hjhg (honly_g0 j hj hu)
    let C2 := inlineGate C1 0 (Lit.const false)
    have hC2wf := inlineGate_wf hC1wf hpos (r := Lit.const false) trivial
    have hC2mon := inlineGate_mon hC1mon hpos (r := Lit.const false) rfl
    have hC2ev : C2.eval = f := by
      rw [inlineGate_eval_unused hC1wf hpos hno_g0_C1 hno_out0, hC1ev]
    have hle := hmin.2.2.2 C2 hC2wf hC2mon hC2ev
    simp only [C2, C1, inlineGate, replaceGate] at hle
    omega
  -- Step 5c: No gate `u ∉ {0, gx}` is constant under `assign1 x a`, hence `(C.gate hg).op ≠ op`!
  have hno_other_const_xc : ∀ u < C.size, constUnder C (assign1 x a) u = true → u = 0 ∨ u = gx := by
    intro u hu hcu
    apply Classical.byContradiction
    intro hne
    let P : Nat → Bool := fun i => constUnder C (assign1 x a) i && !(i == 0) && !(i == gx)
    have hPu : P u = true := by
      have h1 : u ≠ 0 := fun e => hne (Or.inl e)
      have h2 : u ≠ gx := fun e => hne (Or.inr e)
      simp [P, hcu, h1, h2]
    rcases exists_min_true (countTrue_pos_of_true hu hPu) with ⟨m, hm_lt, hPm, hmin_m⟩
    simp only [P, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hPm
    rcases hPm with ⟨⟨hcm, hm0⟩, hmgx⟩
    -- Since `0, gx, m` are 3 distinct gates in `constUnder`, `slackUnder m = 0`!
    have hslm0 : slackUnder C (assign1 x a) m = 0 := by
      apply Classical.byContradiction
      intro hpos_m
      have h3 : ∀ n, 0 < n → gx < n → m < n →
          (if constUnder C (assign1 x a) 0 then slackUnder C (assign1 x a) 0 else 0) +
          (if constUnder C (assign1 x a) gx then slackUnder C (assign1 x a) gx else 0) +
          (if constUnder C (assign1 x a) m then slackUnder C (assign1 x a) m else 0) ≤
          sumNat (fun v => if constUnder C (assign1 x a) v then slackUnder C (assign1 x a) v else 0) n := by
        intro n
        induction n with
        | zero => omega
        | succ r ihr =>
          intro h0r hgr hmr
          simp only [sumNat]
          by_cases hrg : gx = r
          · rcases hrg with rfl
            have := sumNat_ge_two_elems
              (f := fun v => if constUnder C (assign1 x a) v then slackUnder C (assign1 x a) v else 0)
              hgx0 (show m < gx by omega) (Ne.symm hm0)
            omega
          · by_cases hrm : m = r
            · rcases hrm with rfl
              have := sumNat_ge_two_elems
                (f := fun v => if constUnder C (assign1 x a) v then slackUnder C (assign1 x a) v else 0)
                (show 0 < m by omega) (show gx < m by omega) (by omega)
              omega
            · have := ihr (by omega) (by omega) (by omega); omega
      have := h3 C.size hpos hgx_lt hm_lt
      simp only [hcg0_xc, hcgx_xc, hcm, hsl0_xc, hslgx_xc, ite_true] at this
      omega
    have ⟨hl_c, hr_c⟩ :
        wireConstUnder C (assign1 x a) (C.gate m).lhs.wire = true ∧
        wireConstUnder C (assign1 x a) (C.gate m).rhs.wire = true := by
      unfold slackUnder inConst at hslm0
      cases hl : wireConstUnder C (assign1 x a) (C.gate m).lhs.wire <;>
      cases hr : wireConstUnder C (assign1 x a) (C.gate m).rhs.wire <;>
      simp [hl, hr] at hslm0 ⊢
    have hmem_0gx : ∀ w : Wire α, w.lt m → (C.gate m).usesWire w →
        wireConstUnder C (assign1 x a) w = true → (∀ b, w ≠ .const b) →
        w = .gate 0 ∨ w = .gate gx := by
      intro w hw huse hwc hnc
      cases w with
      | const b => exact (hnc b rfl).elim
      | var z =>
        by_cases hzx : z = x
        · subst hzx
          rcases honly_x m hm_lt huse with h | h
          · exact (hm0 h).elim
          · exact (hmgx h).elim
        · simp [wireConstUnder, assign1, hzx] at hwc
      | gate j =>
        have hjm : j < m := hw
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc
        by_cases hj0 : j = 0
        · exact Or.inl (by rw [hj0])
        · by_cases hjg : j = gx
          · exact Or.inr (by rw [hjg])
          · have := hmin_m j hjm; simp [P, hwc.2, hj0, hjg] at this
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
    have hL := hmem_0gx _ hl_lt (Or.inl rfl) hl_c (fun b => mon_min_no_const_lhs hmin hm_lt b)
    have hR := hmem_0gx _ hr_lt (Or.inr rfl) hr_c (fun b => mon_min_no_const_rhs hmin hm_lt b)
    have hdis := mon_min_distinct_inputs hmin hm_lt
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact hdis (h1.trans h2.symm)
    · have hm_hg := honly_g0 m hm_lt (Or.inl h1)
      have hm_hx := honly_ggx m hm_lt (Or.inr h2)
      exact hhg_ne_hx (hm_hg.symm.trans hm_hx)
    · have hm_hx := honly_ggx m hm_lt (Or.inl h1)
      have hm_hg := honly_g0 m hm_lt (Or.inr h2)
      exact hhg_ne_hx (hm_hg.symm.trans hm_hx)
    · exact hdis (h1.trans h2.symm)
  have hop_hg_ne : (C.gate hg).op ≠ op := by
    intro heq
    have hchg : constUnder C (assign1 x a) hg = true := by
      rw [constUnder_iff]
      refine ⟨a, fun env => ?_⟩
      rw [Circuit.evalGate_eq hmin.1 _ hhg_lt, heq]
      have ⟨hln, hrn⟩ := hmin.2.1.1 hg hhg_lt
      have h0v : C.evalGate (applyPartial (assign1 x a) env) 0 = a := by
        rw [h0_eval]; simp [applyPartial, assign1, a, GateOp.eval_ctrl_left]
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
      rcases huse_0_hg with hl | hr
      · rw [hl]; simp only [Circuit.evalWire, h0v]; exact GateOp.eval_ctrl_left op _
      · rw [hr]; simp only [Circuit.evalWire, h0v]; exact GateOp.eval_ctrl_right op _
    rcases hno_other_const_xc hg hhg_lt hchg with h | h
    · omega
    · exact hhg_ne_gx h
  -- Step 6: Set `σ := assign2 x (!a) y (!a)`: gate `0` becomes `!a`, so gate `hg` (op ≠ op0) becomes `!a`!
  let σ := assign2 x (!a) y (!a)
  have hcg0_nc2 : constUnder C σ 0 = true := by
    rw [constUnder_iff]
    refine ⟨!a, fun env => ?_⟩
    rw [h0_eval]
    simp [σ, applyPartial, assign2, Ne.symm hxy]
    cases op <;> rfl
  have hchg_nc2 : constUnder C σ hg = true := by
    rw [constUnder_iff]
    have hctrl_hg : (C.gate hg).op.ctrlVal = !a := by
      cases h1 : (C.gate hg).op <;> cases h2 : op
      · exact (hop_hg_ne (h1.trans h2.symm)).elim
      · simp [a, h2, GateOp.ctrlVal]
      · simp [a, h2, GateOp.ctrlVal]
      · exact (hop_hg_ne (h1.trans h2.symm)).elim
    refine ⟨!a, fun env => ?_⟩
    rw [Circuit.evalGate_eq hmin.1 _ hhg_lt]
    have ⟨hln, hrn⟩ := hmin.2.1.1 hg hhg_lt
    have h0v : C.evalGate (applyPartial σ env) 0 = !a := by
      rw [h0_eval]; simp [σ, applyPartial, assign2, Ne.symm hxy]; cases op <;> rfl
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
    rcases huse_0_hg with hl | hr
    · rw [hl]; simp only [Circuit.evalWire, h0v, ← hctrl_hg]; exact GateOp.eval_ctrl_left _ _
    · rw [hr]; simp only [Circuit.evalWire, h0v, ← hctrl_hg]; exact GateOp.eval_ctrl_right _ _
  -- Take minimum `u > 0` with `constUnder C σ u = true` (exists since `hg > 0`), and show `1 ≤ slackUnder C σ u`!
  let Q : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hQhg : Q hg = true := by simp [Q, hchg_nc2, show hg ≠ 0 by omega]
  rcases exists_min_true (countTrue_pos_of_true hhg_lt hQhg) with ⟨u, hu_lt, hQu, hmin_u⟩
  simp only [Q, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hQu
  rcases hQu with ⟨hcu, hu0⟩
  have hslu : 1 ≤ slackUnder C σ u := by
    apply Classical.byContradiction
    intro hnot_sl
    have ⟨hl_c, hr_c⟩ :
        wireConstUnder C σ (C.gate u).lhs.wire = true ∧
        wireConstUnder C σ (C.gate u).rhs.wire = true := by
      unfold slackUnder inConst at hnot_sl
      cases hl : wireConstUnder C σ (C.gate u).lhs.wire <;>
      cases hr : wireConstUnder C σ (C.gate u).rhs.wire <;>
      simp [hl, hr] at hnot_sl ⊢
    have hmem_3 : ∀ w : Wire α, w.lt u → wireConstUnder C σ w = true → (∀ b, w ≠ .const b) →
        w = .var x ∨ w = .var y ∨ w = .gate 0 := by
      intro w hw hwc hnc
      cases w with
      | const b => exact (hnc b rfl).elim
      | var z =>
        by_cases hzx : z = x
        · exact Or.inl (by rw [hzx])
        · by_cases hzy : z = y
          · exact Or.inr (Or.inl (by rw [hzy]))
          · simp [wireConstUnder, σ, assign2, hzx, hzy] at hwc
      | gate j =>
        have hju : j < u := hw
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc
        by_cases hj0 : j = 0
        · exact Or.inr (Or.inr (by rw [hj0]))
        · have := hmin_u j hju; simp [Q, hwc.2, hj0] at this
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 u hu_lt
    have hdis := mon_min_distinct_inputs hmin hu_lt
    have hL := hmem_3 _ hl_lt hl_c (fun b => mon_min_no_const_lhs hmin hu_lt b)
    have hR := hmem_3 _ hr_lt hr_c (fun b => mon_min_no_const_rhs hmin hu_lt b)
    -- Helper: `{.var y, .gate 0}` makes `u = gy` (with `op`), so `u` reduces to gate `0`!
    have hkill_y0 : ((C.gate u).lhs.wire = .var y ∧ (C.gate u).rhs.wire = .gate 0) ∨
                    ((C.gate u).lhs.wire = .gate 0 ∧ (C.gate u).rhs.wire = .var y) → False := by
      intro hy0
      have hu_gy : u = gy := by
        have huy : (C.gate u).usesWire (.var y) := by
          rcases hy0 with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
        rcases honly_y u hu_lt huy with h | h
        · exact (hu0 h).elim
        · exact h
      subst hu_gy
      apply mon_min_no_reducible_gate hmin hu_lt (r := Lit.gate 0 false) hgy0 rfl
      intro env
      simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
      rw [Circuit.evalGate_eq hmin.1 env hu_lt, hop_gy]
      have ⟨hln, hrn⟩ := hmin.2.1.1 u hu_lt
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
      rcases hy0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, Circuit.evalWire, h0_eval env]
        cases op <;> cases env x <;> cases env y <;> rfl
      · simp only [h1, h2, Circuit.evalWire, h0_eval env]
        cases op <;> cases env x <;> cases env y <;> rfl
    rcases hL with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
    · exact hdis (h1.trans h2.symm)
    · have hux : u = gx := by rcases honly_x u hu_lt (Or.inl h1) with h | h; exact (hu0 h).elim; exact h
      have huy : u = gy := by rcases honly_y u hu_lt (Or.inr h2) with h | h; exact (hu0 h).elim; exact h
      exact hgx_ne_gy (hux.symm.trans huy)
    · have hux : u = gx := by rcases honly_x u hu_lt (Or.inl h1) with h | h; exact (hu0 h).elim; exact h
      have hug : u = hg := honly_g0 u hu_lt (Or.inr h2)
      exact hhg_ne_gx (hug.symm.trans hux)
    · have huy : u = gy := by rcases honly_y u hu_lt (Or.inl h1) with h | h; exact (hu0 h).elim; exact h
      have hux : u = gx := by rcases honly_x u hu_lt (Or.inr h2) with h | h; exact (hu0 h).elim; exact h
      exact hgx_ne_gy (hux.symm.trans huy)
    · exact hdis (h1.trans h2.symm)
    · exact hkill_y0 (Or.inl ⟨h1, h2⟩)
    · have hug : u = hg := honly_g0 u hu_lt (Or.inl h1)
      have hux : u = gx := by rcases honly_x u hu_lt (Or.inr h2) with h | h; exact (hu0 h).elim; exact h
      exact hhg_ne_gx (hug.symm.trans hux)
    · exact hkill_y0 (Or.inr ⟨h1, h2⟩)
    · exact hdis (h1.trans h2.symm)
  have hsum_u := sumNat_ge_of_elem
    (f := fun v => if constUnder C σ v then slackUnder C σ v else 0) hu_lt
  simp only [hcu, ite_true] at hsum_u
  have hwc_nc2 := mon_master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign2 f hxy]; exact hnc_nc2)
    [x, y] (by simp [hxy])
    (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [σ, assign2, Ne.symm hxy])
    (by rw [restrictPartial_assign2 f hxy]; exact hlb_nc2)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_nc2
  omega

/-- **Headline Theorem 1 (`monotone_5gate_dichotomy`, Lemma 2 of `r34-s4-50-certs/README.md`):**
    For any minimum monotone circuit `C` computing `f` with first gate `g = x || y`,
    `DependsOn (f|_{y=1}) x`, `DependsOn (f|_{x=1}) y`, and non-constant `f|_{x=0}, f|_{y=0}, f|_{x=0,y=0}`:
      `C.size ≥ min(B_mon(f|_{x=0}) + 3, B_mon(f|_{y=0}) + 3, B_mon(f|_{x=1}) + 5, B_mon(f|_{x=0,y=0}) + 5)`. -/
theorem monotone_5gate_dichotomy {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α} {x y : α}
    {m_x0 m_y0 m_x1 m_00 : Nat}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size)
    (hop0 : (C.gate 0).op = .or) (hxy : x ≠ y)
    (huse0_x : (C.gate 0).usesWire (.var x)) (huse0_y : (C.gate 0).usesWire (.var y))
    (hdx : DependsOn (restrictFn f y true) x)
    (hdy : DependsOn (restrictFn f x true) y)
    (hnc_x0 : NonConst (restrictFn f x false))
    (hnc_y0 : NonConst (restrictFn f y false))
    (hnc_00 : NonConst (restrictFn (restrictFn f x false) y false))
    (hlb_x0 : MonLB (restrictFn f x false) m_x0)
    (hlb_y0 : MonLB (restrictFn f y false) m_y0)
    (hlb_x1 : MonLB (restrictFn f x true) m_x1)
    (hlb_00 : MonLB (restrictFn (restrictFn f x false) y false) m_00) :
    min (min (m_x0 + 3) (m_y0 + 3)) (min (m_x1 + 5) (m_00 + 5)) ≤ C.size :=
  monotone_5gate_dichotomy_op hmin hpos hop0 hxy huse0_x huse0_y hdx hdy hnc_x0 hnc_y0 hnc_00
    hlb_x0 hlb_y0 hlb_x1 hlb_00

/-! ============================================================================
    SECTION 2: Kupitz 1-NOT Isolation & Counted-NOT Assembly Theorem
    ============================================================================ -/

/-- Counted binary AND/OR + unary NOT circuit (`DMCircuit` from `FcKernel/Circuit.lean`). -/
abbrev CountedCircuit := DMCircuit

/-- Counted-NOT circuit lower bound predicate `C(f) ≥ n` (`DmLB` from `FcKernel/Circuit.lean`). -/
abbrev CountedLB {α : Type} (f : BoolFn α) (n : Nat) : Prop := DmLB f n

def isNotGate {α : Type} : DMGate α → Bool
  | .not _ => true
  | _      => false

def DMCircuit.notCount {α : Type} (D : DMCircuit α) : Nat :=
  countTrue (fun i => isNotGate (D.gate i)) D.size

theorem countTrue_eq_zero_iff_all {P : Nat → Bool} {n : Nat} :
    countTrue P n = 0 ↔ ∀ i < n, P i = false := by
  induction n with
  | zero => simp [countTrue]
  | succ m ih =>
    simp only [countTrue]
    constructor
    · intro h i hi
      cases hPm : P m
      · simp only [hPm, Bool.false_eq_true, ite_false, Nat.add_zero] at h
        by_cases him : i = m
        · subst him; exact hPm
        · exact ih.mp h i (by omega)
      · simp only [hPm, ite_true] at h; omega
    · intro hall
      have hm := hall m (Nat.lt_succ_self m)
      have hrest := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      simp [hm, hrest]

theorem countTrue_eq_one_iff {P : Nat → Bool} {n : Nat} :
    countTrue P n = 1 ↔ ∃ k < n, P k = true ∧ ∀ i < n, P i = true → i = k := by
  constructor
  · intro h1
    rcases exists_min_true (show 0 < countTrue P n by omega) with ⟨k, hk, hPk, hmin⟩
    refine ⟨k, hk, hPk, fun i hi hPi => ?_⟩
    apply Classical.byContradiction
    intro hik
    have hge2 : 2 ≤ countTrue P n := by
      rw [← sumNat_eq_countTrue]
      have := sumNat_ge_two_elems (f := fun j => if P j then 1 else 0) hk hi (Ne.symm hik)
      simp only [hPk, hPi, ite_true] at this
      exact this
    omega
  · rintro ⟨k, hk, hPk, honly⟩
    rw [← sumNat_eq_countTrue]
    have haux : ∀ m, m ≤ n →
        sumNat (fun i => if P i then 1 else 0) m = if k < m then 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp [sumNat]
      | succ r ih =>
        simp only [sumNat, ih (by omega)]
        by_cases hkr : k = r
        · subst hkr
          simp [hPk, Nat.lt_irrefl]
        · have hPr : P r = false := by
            cases h : P r
            · rfl
            · exact (hkr (honly r (by omega) h).symm).elim
          by_cases hlt : k < r
          · have hlt' : k < r + 1 := Nat.lt_succ_of_lt hlt
            simp [hPr, hlt, hlt']
          · have hlt' : ¬ (k < r + 1) := by omega
            simp [hPr, hlt, hlt']
    simpa [hk] using haux n (Nat.le_refl n)

/-- A counted circuit with 0 NOT gates computes a monotone Boolean function. -/
theorem dmCircuit_zero_not_monotone {α : Type} {D : CountedCircuit α}
    (hwf : D.WellFormed) (h0 : D.notCount = 0)
    {e1 e2 : α → Bool} (hle : ∀ z, e1 z = true → e2 z = true) :
    D.eval e1 = true → D.eval e2 = true := by
  have hno_not : ∀ i < D.size, isNotGate (D.gate i) = false := countTrue_eq_zero_iff_all.mp h0
  have hgate : ∀ i < D.size, D.evalGate e1 i = true → D.evalGate e2 i = true := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi h1
      rw [DMCircuit.evalGate_eq hwf e1 hi] at h1
      rw [DMCircuit.evalGate_eq hwf e2 hi]
      have hlt := hwf.1 i hi
      have hW : ∀ w : Wire α, w.lt i → D.evalWire e1 w = true → D.evalWire e2 w = true := by
        intro w hw hwe1
        cases w with
        | const _ => exact hwe1
        | var z => exact hle z hwe1
        | gate j => exact ih j hw (Nat.lt_trans hw hi) hwe1
      cases hg : D.gate i with
      | and l r =>
        rw [hg] at h1 hlt; simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨hW l hlt.1 h1.1, hW r hlt.2 h1.2⟩
      | or l r =>
        rw [hg] at h1 hlt; simp only [Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (hW l hlt.1 h1)
        · exact Or.inr (hW r hlt.2 h1)
      | not w =>
        have := hno_not i hi; rw [hg] at this; cases this
  intro he1
  simp only [DMCircuit.eval] at he1 ⊢
  have hwf2 := hwf.2
  cases ho : D.out with
  | const _ => rw [ho] at he1; exact he1
  | var z => rw [ho] at he1; exact hle z he1
  | gate j => rw [ho] at he1 hwf2; exact hgate j hwf2 he1

/-- Absorbing all `D.notCount` unary NOT gates into free-complement negations yields a well-formed
    FC circuit for `f` of size `D.size - D.notCount`. -/
theorem dmCircuit_to_fc_sub_notCount {α : Type} {D : CountedCircuit α} {f : BoolFn α}
    (hwf : D.WellFormed) (hev : D.eval = fun env => !f env) :
    ∃ C' : Circuit α, C'.WellFormed ∧ C'.eval = f ∧ C'.size = D.size - D.notCount := by
  let C0 : Circuit α := {
    size := D.size
    gate := fun i =>
      match D.gate i with
      | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
      | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
      | .not w   => ⟨.and, ⟨w, true⟩,  ⟨w, true⟩⟩
    out := ⟨D.out, true⟩
  }
  have hC0wf : C0.WellFormed := by
    refine ⟨fun i hi => ?_, hwf.2⟩
    have hlt := hwf.1 i hi
    show (match D.gate i with
      | .and l r => Gate.mk .and ⟨l, false⟩ ⟨r, false⟩
      | .or  l r => Gate.mk .or  ⟨l, false⟩ ⟨r, false⟩
      | .not w   => Gate.mk .and ⟨w, true⟩  ⟨w, true⟩).lt i
    cases hg : D.gate i <;> rw [hg] at hlt
    · exact hlt
    · exact hlt
    · exact ⟨hlt, hlt⟩
  have hC0gate : ∀ env i, i < D.size → C0.evalGate env i = D.evalGate env i := by
    intro env i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rw [Circuit.evalGate_eq hC0wf env hi, DMCircuit.evalGate_eq hwf env hi]
      have hlt := hwf.1 i hi
      have hW : ∀ w : Wire α, w.lt i → C0.evalWire env w = D.evalWire env w := by
        intro w hw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate j => exact ih j hw (Nat.lt_trans hw hi)
      have hCg : C0.gate i = match D.gate i with
        | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
        | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
        | .not w   => ⟨.and, ⟨w, true⟩,  ⟨w, true⟩⟩ := rfl
      rw [hCg]
      cases hg : D.gate i <;> rw [hg] at hlt
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt]
  have hC0ev : C0.eval = f := by
    funext env
    have hd : D.eval env = !f env := congrFun hev env
    simp only [Circuit.eval, Circuit.evalLit, DMCircuit.eval] at hd ⊢
    have hCo : C0.out = ⟨D.out, true⟩ := rfl
    rw [hCo]
    have hW : C0.evalWire env D.out = D.evalWire env D.out := by
      have hwf2 := hwf.2
      cases hw : D.out with
      | const _ => rfl
      | var _ => rfl
      | gate j => rw [hw] at hwf2; exact hC0gate env j hwf2
    rw [hW, hd]
    cases f env <;> rfl
  let R : Nat → Bool := fun i => isNotGate (D.gate i)
  have hred : ∀ i < C0.size, R i = true →
      ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C0.evalGate env i = C0.evalLit env r := by
    intro i hi hRi
    have hiD : i < D.size := hi
    cases hg : D.gate i with
    | and _ _ => simp [R, isNotGate, hg] at hRi
    | or _ _ => simp [R, isNotGate, hg] at hRi
    | not w =>
      have hlt : w.lt i := by have := hwf.1 i hiD; rw [hg] at this; exact this
      refine ⟨⟨w, true⟩, hlt, fun env => ?_⟩
      rw [hC0gate env i hiD, DMCircuit.evalGate_eq hwf env hiD, hg]
      simp only [Circuit.evalLit, Bool.xor_true]
      congr 1
      cases hw : w with
      | const _ => rfl
      | var _ => rfl
      | gate j => rw [hw] at hlt; exact (hC0gate env j (Nat.lt_trans hlt hiD)).symm
  rcases compress_of_reducible D.notCount C0 R hC0wf rfl hred with ⟨C', hC'wf, hC'ev, hC'sz⟩
  exact ⟨C', hC'wf, by rw [hC'ev, hC0ev], hC'sz⟩

/-- Evaluate a `DMCircuit` replacing gate `k`'s output with a fresh external Boolean input `z`. -/
def DMCircuit.evalGateWithZ {α : Type} (D : DMCircuit α) (k : Nat) (env : α → Bool) (z : Bool)
    (i : Nat) : Bool :=
  if i = k then z
  else
    match D.gate i with
    | .and l r =>
      (match l with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false) &&
      (match r with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false)
    | .or  l r =>
      (match l with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false) ||
      (match r with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false)
    | .not w =>
      !(match w with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false)
termination_by i

def DMCircuit.evalWireWithZ {α : Type} (D : DMCircuit α) (k : Nat) (env : α → Bool) (z : Bool) :
    Wire α → Bool
  | .const b => b
  | .var x   => env x
  | .gate j  => D.evalGateWithZ k env z j

def DMCircuit.evalWithZ {α : Type} (D : DMCircuit α) (k : Nat) (env : α → Bool) (z : Bool) : Bool :=
  D.evalWireWithZ k env z D.out

theorem DMCircuit.evalGateWithZ_eq {α : Type} {D : DMCircuit α} (hwf : D.WellFormed)
    (k : Nat) (env : α → Bool) (z : Bool) {i : Nat} (hi : i < D.size) :
    D.evalGateWithZ k env z i =
      if i = k then z
      else
        match D.gate i with
        | .and l r => D.evalWireWithZ k env z l && D.evalWireWithZ k env z r
        | .or  l r => D.evalWireWithZ k env z l || D.evalWireWithZ k env z r
        | .not w   => !(D.evalWireWithZ k env z w) := by
  rw [DMCircuit.evalGateWithZ]
  by_cases hik : i = k
  · simp [hik]
  · simp only [hik, ite_false]
    have hlt := hwf.1 i hi
    have haux : ∀ w : Wire α, w.lt i →
        (match w with
         | .const b => b | .var x => env x
         | .gate j => if _h : j < i then D.evalGateWithZ k env z j else false) =
        D.evalWireWithZ k env z w := by
      intro w hw
      cases w with
      | const _ => rfl
      | var _ => rfl
      | gate j => have hj : j < i := hw; simp [hj, DMCircuit.evalWireWithZ]
    cases hg : D.gate i <;> rw [hg] at hlt
    · simp only [haux _ hlt.1, haux _ hlt.2]
    · simp only [haux _ hlt.1, haux _ hlt.2]
    · simp only [haux _ hlt]

/-- **Kupitz 1-NOT Isolation Lemma:**
    If a counted AND/OR/NOT circuit `D` computes `!f` using **exactly 1 NOT gate**,
    where `f(0) = false` and `f(1) = true`, then the wire feeding that unique NOT gate computes `f`
    itself as a pure monotone (AND/OR-only) circuit of size `≤ D.size - 1`. -/
theorem kupitz_one_not_isolation {α : Type} {D : CountedCircuit α} {f : BoolFn α}
    (hwf : D.WellFormed) (hev : D.eval = fun env => !f env)
    (h1not : D.notCount = 1)
    (hf0 : f (fun _ => false) = false) (hf1 : f (fun _ => true) = true) :
    ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size + 1 ≤ D.size := by
  rcases countTrue_eq_one_iff.mp h1not with ⟨k, hk, hPk, honly⟩
  cases hgk : D.gate k with
  | and _ _ => simp [isNotGate, hgk] at hPk
  | or _ _  => simp [isNotGate, hgk] at hPk
  | not w =>
    have hw_lt : w.lt k := by have := hwf.1 k hk; rw [hgk] at this; exact this
    -- 1. `D.evalWithZ k env (D.evalGate env k) = D.eval env`
    have hevalZ_self : ∀ env i, i < D.size → D.evalGateWithZ k env (D.evalGate env k) i = D.evalGate env i := by
      intro env i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        rw [DMCircuit.evalGateWithZ_eq hwf k env _ hi]
        by_cases hik : i = k
        · subst hik; simp
        · simp only [hik, ite_false]
          rw [DMCircuit.evalGate_eq hwf env hi]
          have hlt := hwf.1 i hi
          have hW : ∀ u : Wire α, u.lt i → D.evalWireWithZ k env (D.evalGate env k) u = D.evalWire env u := by
            intro u hu
            cases u with
            | const _ => rfl
            | var _ => rfl
            | gate j => exact ih j hu (Nat.lt_trans hu hi)
          cases hg : D.gate i <;> rw [hg] at hlt
          · simp [hW _ hlt.1, hW _ hlt.2]
          · simp [hW _ hlt.1, hW _ hlt.2]
          · simp [hW _ hlt]
    have hM_rep : ∀ env, D.evalWithZ k env (!(D.evalWire env w)) = !f env := by
      intro env
      have hgk_val : D.evalGate env k = !(D.evalWire env w) := by
        rw [DMCircuit.evalGate_eq hwf env hk, hgk]
      rw [← hgk_val, ← congrFun hev env]
      simp only [DMCircuit.evalWithZ, DMCircuit.eval]
      have hwf2 := hwf.2
      cases ho : D.out with
      | const _ => rfl
      | var _ => rfl
      | gate j => rw [ho] at hwf2; exact hevalZ_self env j hwf2
    -- 2. `D.evalWithZ k` is monotone in `(env, z)` because no gate `i ≠ k` is a NOT gate!
    have hM_mono : ∀ {e1 e2 : α → Bool} {z1 z2 : Bool},
        (∀ x, e1 x = true → e2 x = true) → (z1 = true → z2 = true) →
        D.evalWithZ k e1 z1 = true → D.evalWithZ k e2 z2 = true := by
      intro e1 e2 z1 z2 hle hz
      have hgate : ∀ i < D.size, D.evalGateWithZ k e1 z1 i = true → D.evalGateWithZ k e2 z2 i = true := by
        intro i
        induction i using Nat.strongRecOn with
        | _ i ih =>
          intro hi h1
          rw [DMCircuit.evalGateWithZ_eq hwf k e1 z1 hi] at h1
          rw [DMCircuit.evalGateWithZ_eq hwf k e2 z2 hi]
          by_cases hik : i = k
          · simp only [hik, ite_true] at h1 ⊢; exact hz h1
          · simp only [hik, ite_false] at h1 ⊢
            have hlt := hwf.1 i hi
            have hW : ∀ u : Wire α, u.lt i → D.evalWireWithZ k e1 z1 u = true → D.evalWireWithZ k e2 z2 u = true := by
              intro u hu hu1
              cases u with
              | const _ => exact hu1
              | var x => exact hle x hu1
              | gate j => exact ih j hu (Nat.lt_trans hu hi) hu1
            cases hg : D.gate i with
            | and l r =>
              rw [hg] at h1 hlt; simp only [Bool.and_eq_true] at h1 ⊢
              exact ⟨hW l hlt.1 h1.1, hW r hlt.2 h1.2⟩
            | or l r =>
              rw [hg] at h1 hlt; simp only [Bool.or_eq_true] at h1 ⊢
              rcases h1 with h1 | h1
              · exact Or.inl (hW l hlt.1 h1)
              · exact Or.inr (hW r hlt.2 h1)
            | not u =>
              have hi_eq := honly i hi (by simp [isNotGate, hg])
              exact (hik hi_eq).elim
      intro h1
      simp only [DMCircuit.evalWithZ] at h1 ⊢
      have hwf2 := hwf.2
      cases ho : D.out with
      | const _ => rw [ho] at h1; exact h1
      | var x => rw [ho] at h1; exact hle x h1
      | gate j => rw [ho] at h1 hwf2; exact hgate j hwf2 h1
    -- 3. Therefore `D.evalWire env w = f env` for ALL `env`!
    have hw_eq_f : ∀ env, D.evalWire env w = f env := by
      intro env
      cases hfe : f env
      · -- `f env = false`: if `D.evalWire env w = true`, then `M env false = true ≤ M 1 (!W 1) = !f 1 = false`!
        cases hwe : D.evalWire env w
        · rfl
        · exfalso
          have htrue : D.evalWithZ k env false = true := by
            have := hM_rep env; rw [hwe, hfe] at this; exact this
          have h1 : D.evalWithZ k (fun _ => true) (!(D.evalWire (fun _ => true) w)) = true :=
            hM_mono (fun _ _ => rfl) (fun h => by cases h) htrue
          have hfalse : D.evalWithZ k (fun _ => true) (!(D.evalWire (fun _ => true) w)) = false := by
            rw [hM_rep, hf1]; rfl
          rw [h1] at hfalse; cases hfalse
      · -- `f env = true`: if `D.evalWire env w = false`, then `true = !f 0 = M 0 (!W 0) ≤ M env true = false`!
        cases hwe : D.evalWire env w
        · exfalso
          have h0 : D.evalWithZ k (fun _ => false) (!(D.evalWire (fun _ => false) w)) = true := by
            rw [hM_rep, hf0]; rfl
          have ht : D.evalWithZ k env true = true :=
            hM_mono (fun _ h => by cases h) (fun _ => rfl) h0
          have hf : D.evalWithZ k env true = false := by
            have := hM_rep env; rw [hwe, hfe] at this; exact this
          rw [ht] at hf; cases hf
        · rfl
    -- 4. Extract the prefix monotone circuit of size `k` (`k + 1 ≤ D.size`) computing `w = f`!
    let C : Circuit α := {
      size := k
      gate := fun i =>
        match D.gate i with
        | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
        | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
        | .not u   => ⟨.and, ⟨u, false⟩, ⟨u, false⟩⟩
      out := ⟨w, false⟩
    }
    have hCwf : C.WellFormed := by
      refine ⟨fun i hi => ?_, hw_lt⟩
      have hiD : i < D.size := Nat.lt_trans hi hk
      have hlt := hwf.1 i hiD
      show (match D.gate i with
        | .and l r => Gate.mk .and ⟨l, false⟩ ⟨r, false⟩
        | .or  l r => Gate.mk .or  ⟨l, false⟩ ⟨r, false⟩
        | .not u   => Gate.mk .and ⟨u, false⟩ ⟨u, false⟩).lt i
      cases hg : D.gate i <;> rw [hg] at hlt
      · exact hlt
      · exact hlt
      · exact ⟨hlt, hlt⟩
    have hCmon : C.IsMonotone := by
      refine ⟨fun i _ => ?_, rfl⟩
      show (match D.gate i with
        | .and l r => Gate.mk .and ⟨l, false⟩ ⟨r, false⟩
        | .or  l r => Gate.mk .or  ⟨l, false⟩ ⟨r, false⟩
        | .not u   => Gate.mk .and ⟨u, false⟩ ⟨u, false⟩).lhs.neg = false ∧
        (match D.gate i with
        | .and l r => Gate.mk .and ⟨l, false⟩ ⟨r, false⟩
        | .or  l r => Gate.mk .or  ⟨l, false⟩ ⟨r, false⟩
        | .not u   => Gate.mk .and ⟨u, false⟩ ⟨u, false⟩).rhs.neg = false
      cases D.gate i <;> exact ⟨rfl, rfl⟩
    have hCgate : ∀ env i, i < k → C.evalGate env i = D.evalGate env i := by
      intro env i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        have hiD : i < D.size := Nat.lt_trans hi hk
        rw [Circuit.evalGate_eq hCwf env hi, DMCircuit.evalGate_eq hwf env hiD]
        have hlt := hwf.1 i hiD
        have hW : ∀ u : Wire α, u.lt i → C.evalWire env u = D.evalWire env u := by
          intro u hu
          cases u with
          | const _ => rfl
          | var _ => rfl
          | gate j => exact ih j hu (Nat.lt_trans hu hi)
        have hCg : C.gate i = match D.gate i with
          | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
          | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
          | .not u   => ⟨.and, ⟨u, false⟩, ⟨u, false⟩⟩ := rfl
        rw [hCg]
        cases hg : D.gate i with
        | and l r => rw [hg] at hlt; simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
        | or l r  => rw [hg] at hlt; simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
        | not u   =>
          have hi_eq := honly i hiD (by simp [isNotGate, hg])
          omega
    have hCev : C.eval = f := by
      funext env
      rw [← hw_eq_f env]
      change C.evalLit env ⟨w, false⟩ = D.evalWire env w
      simp only [Circuit.evalLit, Bool.xor_false]
      cases hw : w with
      | const _ => rfl
      | var _ => rfl
      | gate j => rw [hw] at hw_lt; exact hCgate env j hw_lt
    exact ⟨C, hCwf, hCmon, hCev, by show k + 1 ≤ D.size; omega⟩

/-- **Headline Theorem 2A (`counted_not_assembly`):**
    For any Boolean function `f` with `f(0) = false` and `f(1) = true`,
      `FcLB f B_fc → MonLB f B_mon → CountedLB (fun env => !f env) (min (B_mon + 1) (B_fc + 2))`. -/
theorem counted_not_assembly {α : Type} {f : BoolFn α} {B_fc B_mon : Nat}
    (hf0 : f (fun _ => false) = false) (hf1 : f (fun _ => true) = true)
    (hfc : FcLB f B_fc) (hmon : MonLB f B_mon) :
    CountedLB (fun env => !f env) (min (B_mon + 1) (B_fc + 2)) := by
  intro D hwf hev
  match hnc : D.notCount with
  | 0 =>
    exfalso
    have h0 : D.eval (fun _ => false) = true := by rw [hev]; dsimp only; rw [hf0]; rfl
    have h1 : D.eval (fun _ => true) = true :=
      dmCircuit_zero_not_monotone hwf hnc (fun _ h => by cases h) h0
    have h1f : D.eval (fun _ => true) = false := by rw [hev]; dsimp only; rw [hf1]; rfl
    rw [h1] at h1f; cases h1f
  | 1 =>
    rcases kupitz_one_not_isolation hwf hev hnc hf0 hf1 with ⟨C, hCwf, hCmon, hCev, hCsz⟩
    have hge := hmon C hCwf hCmon hCev
    omega
  | n + 2 =>
    rcases dmCircuit_to_fc_sub_notCount hwf hev with ⟨C', hC'wf, hC'ev, hC'sz⟩
    have hge := hfc C' hC'wf hC'ev
    have hle := countTrue_le (fun i => isNotGate (D.gate i)) D.size
    change D.notCount ≤ D.size at hle
    omega

theorem coverFn_Q4_false : coverFn graph_Q4 (fun _ => false) = false := by
  cases hc : coverFn graph_Q4 (fun _ => false)
  · rfl
  · rcases (coverFn_iff graph_Q4 _).mp hc 0 (by decide) with ⟨_, _, _, h1⟩; cases h1

theorem coverFn_Q4_true : coverFn graph_Q4 (fun _ => true) = true := by
  apply (coverFn_iff graph_Q4 _).mpr
  intro v hv
  have hdeg := graph_Q4_deg_ge_4 v hv
  rcases coverFn_exists_incident_avoiding_two (by omega : 3 ≤ graph_Q4.deg v) (j1 := 99) (j2 := 99)
    with ⟨k, hk, hinc, _, _⟩
  exact ⟨k, hk, hinc, rfl⟩

/-- **Headline Theorem 2B (`counted_not_S4_ge_50_of_bounds`):**
    Exact top-level assembly for 4-variable 3-SAT `S_4 = NOT COVER(Q_4)`:
      `B(COVER(Q_4)) ≥ 48 → B_mon(COVER(Q_4)) ≥ 49 → C(S_4) ≥ 50`. -/
theorem counted_not_S4_ge_50_of_bounds
    (hfc : FcLB (coverFn graph_Q4) 48) (hmon : MonLB (coverFn graph_Q4) 49) :
    CountedLB (fun env => !(coverFn graph_Q4 env)) 50 := by
  simpa using counted_not_assembly coverFn_Q4_false coverFn_Q4_true hfc hmon

/-- **Unconditional Bonus Corollary (`counted_not_S4_ge_48`):**
    Combining our pure-Lean `B_COVER_Q4_ge_47` with `counted_not_assembly` unconditionally
    certifies `C(S_4) ≥ 48` (already +3 over Kupitz's published 45!) with zero external certs. -/
theorem counted_not_S4_ge_48 :
    CountedLB (fun env => !(coverFn graph_Q4 env)) 48 := by
  simpa using counted_not_assembly coverFn_Q4_false coverFn_Q4_true
    B_COVER_Q4_ge_47 (fcLB_implies_monLB B_COVER_Q4_ge_47)

/-! ============================================================================
    SECTION 3: Compositional Direct-Sum Potential Theorem `P(A)` (`StrongDS`)
    ============================================================================ -/

/-- Read-once monotone formula tree (arbitrary AND/OR tree with pairwise-distinct variables). -/
inductive MonROFormula (α : Type) where
  | var (x : α)
  | and (l r : MonROFormula α)
  | or  (l r : MonROFormula α)
deriving DecidableEq, Repr

def MonROFormula.eval {α : Type} : MonROFormula α → BoolFn α
  | .var x,   env => env x
  | .and l r, env => l.eval env && r.eval env
  | .or  l r, env => l.eval env || r.eval env

def MonROFormula.vars {α : Type} : MonROFormula α → List α
  | .var x   => [x]
  | .and l r => l.vars ++ r.vars
  | .or  l r => l.vars ++ r.vars

theorem MonROFormula.vars_ne_nil {α : Type} : ∀ R : MonROFormula α, R.vars ≠ []
  | .var _   => by simp [MonROFormula.vars]
  | .and l _ => by simp [MonROFormula.vars, l.vars_ne_nil]
  | .or  l _ => by simp [MonROFormula.vars, l.vars_ne_nil]

theorem MonROFormula.eval_false {α : Type} : ∀ R : MonROFormula α, R.eval (fun _ => false) = false
  | .var _   => rfl
  | .and l r => by simp [MonROFormula.eval, l.eval_false, r.eval_false]
  | .or  l r => by simp [MonROFormula.eval, l.eval_false, r.eval_false]

theorem MonROFormula.eval_true {α : Type} : ∀ R : MonROFormula α, R.eval (fun _ => true) = true
  | .var _   => rfl
  | .and l r => by simp [MonROFormula.eval, l.eval_true, r.eval_true]
  | .or  l r => by simp [MonROFormula.eval, l.eval_true, r.eval_true]

theorem MonROFormula.eval_eq_of_agree {α : Type} :
    ∀ (R : MonROFormula α) {e1 e2 : α → Bool},
      (∀ x ∈ R.vars, e1 x = e2 x) → R.eval e1 = R.eval e2
  | .var x, _, _, h => h x (List.mem_cons_self ..)
  | .and l r, _, _, h => by
    simp only [MonROFormula.eval]
    rw [l.eval_eq_of_agree (fun x hx => h x (List.mem_append_left _ hx)),
        r.eval_eq_of_agree (fun x hx => h x (List.mem_append_right _ hx))]
  | .or l r, _, _, h => by
    simp only [MonROFormula.eval]
    rw [l.eval_eq_of_agree (fun x hx => h x (List.mem_append_left _ hx)),
        r.eval_eq_of_agree (fun x hx => h x (List.mem_append_right _ hx))]

theorem MonROFormula.dependsOn_of_mem {α : Type} [DecidableEq α] :
    ∀ (R : MonROFormula α), R.vars.Nodup → ∀ x ∈ R.vars, DependsOn R.eval x
  | .var y, _, x, hx => by
    simp only [MonROFormula.vars, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨fun _ => false, by simp [MonROFormula.eval, update]⟩
  | .and l r, hnd, x, hx => by
    simp only [MonROFormula.vars, List.nodup_append, List.mem_append] at hnd hx
    rcases hx with hxl | hxr
    · rcases l.dependsOn_of_mem hnd.1 x hxl with ⟨el, hne⟩
      let env : α → Bool := fun z => if z ∈ l.vars then el z else true
      refine ⟨env, ?_⟩
      simp only [MonROFormula.eval]
      have hL : ∀ b, l.eval (update env x b) = l.eval (update el x b) := fun b =>
        l.eval_eq_of_agree (fun z hz => by by_cases hzx : z = x <;> simp [update, env, hz, hzx])
      have hR : ∀ b, r.eval (update env x b) = true := fun b => by
        rw [r.eval_eq_of_agree (e2 := fun _ => true) (fun z hz => by
          have hznl : z ∉ l.vars := fun hm => hnd.2.2 z hm z hz rfl
          have hzx : z ≠ x := fun e => hznl (e ▸ hxl)
          simp [update, env, hznl, hzx]), r.eval_true]
      rw [hL false, hL true, hR false, hR true, Bool.and_true, Bool.and_true]
      exact hne
    · rcases r.dependsOn_of_mem hnd.2.1 x hxr with ⟨er, hne⟩
      let env : α → Bool := fun z => if z ∈ r.vars then er z else true
      refine ⟨env, ?_⟩
      simp only [MonROFormula.eval]
      have hR : ∀ b, r.eval (update env x b) = r.eval (update er x b) := fun b =>
        r.eval_eq_of_agree (fun z hz => by by_cases hzx : z = x <;> simp [update, env, hz, hzx])
      have hL : ∀ b, l.eval (update env x b) = true := fun b => by
        rw [l.eval_eq_of_agree (e2 := fun _ => true) (fun z hz => by
          have hznr : z ∉ r.vars := fun hm => hnd.2.2 z hz z hm rfl
          have hzx : z ≠ x := fun e => hznr (e ▸ hxr)
          simp [update, env, hznr, hzx]), l.eval_true]
      rw [hL false, hL true, hR false, hR true, Bool.true_and, Bool.true_and]
      exact hne
  | .or l r, hnd, x, hx => by
    simp only [MonROFormula.vars, List.nodup_append, List.mem_append] at hnd hx
    rcases hx with hxl | hxr
    · rcases l.dependsOn_of_mem hnd.1 x hxl with ⟨el, hne⟩
      let env : α → Bool := fun z => if z ∈ l.vars then el z else false
      refine ⟨env, ?_⟩
      simp only [MonROFormula.eval]
      have hL : ∀ b, l.eval (update env x b) = l.eval (update el x b) := fun b =>
        l.eval_eq_of_agree (fun z hz => by by_cases hzx : z = x <;> simp [update, env, hz, hzx])
      have hR : ∀ b, r.eval (update env x b) = false := fun b => by
        rw [r.eval_eq_of_agree (e2 := fun _ => false) (fun z hz => by
          have hznl : z ∉ l.vars := fun hm => hnd.2.2 z hm z hz rfl
          have hzx : z ≠ x := fun e => hznl (e ▸ hxl)
          simp [update, env, hznl, hzx]), r.eval_false]
      rw [hL false, hL true, hR false, hR true, Bool.or_false, Bool.or_false]
      exact hne
    · rcases r.dependsOn_of_mem hnd.2.1 x hxr with ⟨er, hne⟩
      let env : α → Bool := fun z => if z ∈ r.vars then er z else false
      refine ⟨env, ?_⟩
      simp only [MonROFormula.eval]
      have hR : ∀ b, r.eval (update env x b) = r.eval (update er x b) := fun b =>
        r.eval_eq_of_agree (fun z hz => by by_cases hzx : z = x <;> simp [update, env, hz, hzx])
      have hL : ∀ b, l.eval (update env x b) = false := fun b => by
        rw [l.eval_eq_of_agree (e2 := fun _ => false) (fun z hz => by
          have hznr : z ∉ r.vars := fun hm => hnd.2.2 z hz z hm rfl
          have hzx : z ≠ x := fun e => hznr (e ▸ hxr)
          simp [update, env, hznr, hzx]), l.eval_false]
      rw [hL false, hL true, hR false, hR true, Bool.false_or, Bool.false_or]
      exact hne

/-- **Read-Once Monotone 1-Variable Peeling Lemma:**
    Every read-once monotone formula `R` with `|R.vars| ≥ 2` has a variable `x ∈ R.vars`
    and setting `v ∈ {false, true}` such that `R|_{x=v}` is a read-once monotone formula `R'`
    with `|R'.vars| = |R.vars| - 1` and variables strictly inside `R.vars \ {x}`. -/
theorem MonROFormula.peel_var {α : Type} [DecidableEq α] :
    ∀ (R : MonROFormula α), R.vars.Nodup → 2 ≤ R.vars.length →
      ∃ x ∈ R.vars, ∃ (v : Bool) (R' : MonROFormula α),
        R'.vars.Nodup ∧ (∀ y ∈ R'.vars, y ∈ R.vars ∧ y ≠ x) ∧
        R'.vars.length + 1 = R.vars.length ∧ R'.eval = restrictFn R.eval x v
  | .var _, _, hlen => by simp [MonROFormula.vars] at hlen
  | .and l r, hnd, hlen => by
    simp only [MonROFormula.vars, List.nodup_append, List.length_append] at hnd hlen
    cases hl : l with
    | var x =>
      rw [hl] at hnd hlen
      simp only [MonROFormula.vars, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd hlen
      refine ⟨x, by simp [MonROFormula.vars], true, r, hnd.2.1, ?_, by simp [MonROFormula.vars], ?_⟩
      · intro y hy
        have hyx : y ≠ x := fun e => hnd.2.2 x rfl y hy e.symm
        exact ⟨by simp [MonROFormula.vars, hy], hyx⟩
      · funext env
        simp only [restrictFn, MonROFormula.eval, update_same, Bool.true_and]
        exact r.eval_eq_of_agree (fun z hz => by
          have hzx : z ≠ x := fun e => hnd.2.2 x rfl z hz e.symm
          simp [update, hzx])
    | and a b =>
      have hl_ge2 : 2 ≤ (MonROFormula.and a b).vars.length := by
        have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
        have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
        have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
        simp [MonROFormula.vars]; omega
      rw [hl] at hnd hlen
      rcases (MonROFormula.and a b).peel_var hnd.1 hl_ge2 with ⟨x, hx, v, l', hl'nd, hl'sub, hl'len, hl'ev⟩
      refine ⟨x, show x ∈ (MonROFormula.and a b).vars ++ r.vars from List.mem_append_left _ hx, v, .and l' r, ?_, ?_, ?_, ?_⟩
      · simp only [MonROFormula.vars, List.nodup_append]
        exact ⟨hl'nd, hnd.2.1, fun y hy z hz => hnd.2.2 y (hl'sub y hy).1 z hz⟩
      · intro y hy
        change y ∈ l'.vars ++ r.vars at hy
        rw [List.mem_append] at hy
        rcases hy with h1 | h2
        · have ⟨hm, hne⟩ := hl'sub y h1; exact ⟨List.mem_append_left _ hm, hne⟩
        · exact ⟨List.mem_append_right _ h2, fun e => hnd.2.2 x hx y h2 e.symm⟩
      · change (l'.vars ++ r.vars).length + 1 = ((MonROFormula.and a b).vars ++ r.vars).length
        rw [List.length_append, List.length_append]; omega
      · funext env
        change (l'.eval env && r.eval env) = ((MonROFormula.and a b).eval (update env x v) && r.eval (update env x v))
        have h1 : l'.eval env = (MonROFormula.and a b).eval (update env x v) := congrFun hl'ev env
        have h2 : r.eval env = r.eval (update env x v) :=
          r.eval_eq_of_agree (fun z hz => by
            have hzx : z ≠ x := fun e => hnd.2.2 x hx z hz e.symm
            simp [update, hzx])
        rw [h1, h2]
    | or a b =>
      have hl_ge2 : 2 ≤ (MonROFormula.or a b).vars.length := by
        have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
        have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
        have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
        simp [MonROFormula.vars]; omega
      rw [hl] at hnd hlen
      rcases (MonROFormula.or a b).peel_var hnd.1 hl_ge2 with ⟨x, hx, v, l', hl'nd, hl'sub, hl'len, hl'ev⟩
      refine ⟨x, show x ∈ (MonROFormula.or a b).vars ++ r.vars from List.mem_append_left _ hx, v, .and l' r, ?_, ?_, ?_, ?_⟩
      · simp only [MonROFormula.vars, List.nodup_append]
        exact ⟨hl'nd, hnd.2.1, fun y hy z hz => hnd.2.2 y (hl'sub y hy).1 z hz⟩
      · intro y hy
        change y ∈ l'.vars ++ r.vars at hy
        rw [List.mem_append] at hy
        rcases hy with h1 | h2
        · have ⟨hm, hne⟩ := hl'sub y h1; exact ⟨List.mem_append_left _ hm, hne⟩
        · exact ⟨List.mem_append_right _ h2, fun e => hnd.2.2 x hx y h2 e.symm⟩
      · change (l'.vars ++ r.vars).length + 1 = ((MonROFormula.or a b).vars ++ r.vars).length
        rw [List.length_append, List.length_append]; omega
      · funext env
        change (l'.eval env && r.eval env) = ((MonROFormula.or a b).eval (update env x v) && r.eval (update env x v))
        have h1 : l'.eval env = (MonROFormula.or a b).eval (update env x v) := congrFun hl'ev env
        have h2 : r.eval env = r.eval (update env x v) :=
          r.eval_eq_of_agree (fun z hz => by
            have hzx : z ≠ x := fun e => hnd.2.2 x hx z hz e.symm
            simp [update, hzx])
        rw [h1, h2]
  | .or l r, hnd, hlen => by
    simp only [MonROFormula.vars, List.nodup_append, List.length_append] at hnd hlen
    cases hl : l with
    | var x =>
      rw [hl] at hnd hlen
      simp only [MonROFormula.vars, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd hlen
      refine ⟨x, by simp [MonROFormula.vars], false, r, hnd.2.1, ?_, by simp [MonROFormula.vars], ?_⟩
      · intro y hy
        have hyx : y ≠ x := fun e => hnd.2.2 x rfl y hy e.symm
        exact ⟨by simp [MonROFormula.vars, hy], hyx⟩
      · funext env
        simp only [restrictFn, MonROFormula.eval, update_same, Bool.false_or]
        exact r.eval_eq_of_agree (fun z hz => by
          have hzx : z ≠ x := fun e => hnd.2.2 x rfl z hz e.symm
          simp [update, hzx])
    | and a b =>
      have hl_ge2 : 2 ≤ (MonROFormula.and a b).vars.length := by
        have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
        have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
        have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
        simp [MonROFormula.vars]; omega
      rw [hl] at hnd hlen
      rcases (MonROFormula.and a b).peel_var hnd.1 hl_ge2 with ⟨x, hx, v, l', hl'nd, hl'sub, hl'len, hl'ev⟩
      refine ⟨x, show x ∈ (MonROFormula.and a b).vars ++ r.vars from List.mem_append_left _ hx, v, .or l' r, ?_, ?_, ?_, ?_⟩
      · simp only [MonROFormula.vars, List.nodup_append]
        exact ⟨hl'nd, hnd.2.1, fun y hy z hz => hnd.2.2 y (hl'sub y hy).1 z hz⟩
      · intro y hy
        change y ∈ l'.vars ++ r.vars at hy
        rw [List.mem_append] at hy
        rcases hy with h1 | h2
        · have ⟨hm, hne⟩ := hl'sub y h1; exact ⟨List.mem_append_left _ hm, hne⟩
        · exact ⟨List.mem_append_right _ h2, fun e => hnd.2.2 x hx y h2 e.symm⟩
      · change (l'.vars ++ r.vars).length + 1 = ((MonROFormula.and a b).vars ++ r.vars).length
        rw [List.length_append, List.length_append]; omega
      · funext env
        change (l'.eval env || r.eval env) = ((MonROFormula.and a b).eval (update env x v) || r.eval (update env x v))
        have h1 : l'.eval env = (MonROFormula.and a b).eval (update env x v) := congrFun hl'ev env
        have h2 : r.eval env = r.eval (update env x v) :=
          r.eval_eq_of_agree (fun z hz => by
            have hzx : z ≠ x := fun e => hnd.2.2 x hx z hz e.symm
            simp [update, hzx])
        rw [h1, h2]
    | or a b =>
      have hl_ge2 : 2 ≤ (MonROFormula.or a b).vars.length := by
        have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
        have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
        have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
        simp [MonROFormula.vars]; omega
      rw [hl] at hnd hlen
      rcases (MonROFormula.or a b).peel_var hnd.1 hl_ge2 with ⟨x, hx, v, l', hl'nd, hl'sub, hl'len, hl'ev⟩
      refine ⟨x, show x ∈ (MonROFormula.or a b).vars ++ r.vars from List.mem_append_left _ hx, v, .or l' r, ?_, ?_, ?_, ?_⟩
      · simp only [MonROFormula.vars, List.nodup_append]
        exact ⟨hl'nd, hnd.2.1, fun y hy z hz => hnd.2.2 y (hl'sub y hy).1 z hz⟩
      · intro y hy
        change y ∈ l'.vars ++ r.vars at hy
        rw [List.mem_append] at hy
        rcases hy with h1 | h2
        · have ⟨hm, hne⟩ := hl'sub y h1; exact ⟨List.mem_append_left _ hm, hne⟩
        · exact ⟨List.mem_append_right _ h2, fun e => hnd.2.2 x hx y h2 e.symm⟩
      · change (l'.vars ++ r.vars).length + 1 = ((MonROFormula.or a b).vars ++ r.vars).length
        rw [List.length_append, List.length_append]; omega
      · funext env
        change (l'.eval env || r.eval env) = ((MonROFormula.or a b).eval (update env x v) || r.eval (update env x v))
        have h1 : l'.eval env = (MonROFormula.or a b).eval (update env x v) := congrFun hl'ev env
        have h2 : r.eval env = r.eval (update env x v) :=
          r.eval_eq_of_agree (fun z hz => by
            have hzx : z ≠ x := fun e => hnd.2.2 x hx z hz e.symm
            simp [update, hzx])
        rw [h1, h2]

/-- A finite-support factor `f` whose exact set of essential variables is `vars` (`vars ≠ []`, `vars.Nodup`). -/
structure ValidFactor {α : Type} [DecidableEq α] (f : BoolFn α) (vars : List α) : Prop where
  ne_nil : vars ≠ []
  nodup  : vars.Nodup
  ess    : ∀ x ∈ vars, DependsOn f x
  supp   : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2

theorem ValidFactor.nonConst {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (h : ValidFactor f vars) : NonConst f := by
  cases hv : vars with
  | nil => exact (h.ne_nil hv).elim
  | cons x _ => exact dependsOn_nonConst (h.ess x (by rw [hv]; exact List.mem_cons_self ..))

theorem ValidFactor.not_dependsOn {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (h : ValidFactor f vars) {y : α} (hy : y ∉ vars) : ¬ DependsOn f y := by
  rintro ⟨env, hne⟩
  apply hne
  exact h.supp _ _ (fun x hx => by
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    simp [update, hxy])

theorem MonROFormula.validFactor {α : Type} [DecidableEq α] (R : MonROFormula α)
    (hnd : R.vars.Nodup) : ValidFactor R.eval R.vars :=
  ⟨R.vars_ne_nil, hnd, R.dependsOn_of_mem hnd, fun _ _ hag => R.eval_eq_of_agree hag⟩

/-- Conjunction, concatenated support variables, total support size, and total potential
    of a list of variable-disjoint certified factors `(fn, vars, pot)`. -/
def conjFn {α : Type} (fs : List (BoolFn α × List α × Nat)) : BoolFn α :=
  fun env => fs.all (fun c => c.1 env)

def totalVars {α : Type} (fs : List (BoolFn α × List α × Nat)) : List α :=
  fs.flatMap (fun c => c.2.1)

def totalSupport {α : Type} (fs : List (BoolFn α × List α × Nat)) : Nat :=
  (totalVars fs).length

def totalPot {α : Type} (fs : List (BoolFn α × List α × Nat)) : Nat :=
  (fs.map (fun c => c.2.2)).sum

theorem conjFn_nil {α : Type} (env : α → Bool) : conjFn ([] : List (BoolFn α × List α × Nat)) env = true := rfl

theorem conjFn_cons {α : Type} (c : BoolFn α × List α × Nat) (rest : List (BoolFn α × List α × Nat))
    (env : α → Bool) :
    conjFn (c :: rest) env = (c.1 env && conjFn rest env) := rfl

theorem conjFn_append {α : Type} (a b : List (BoolFn α × List α × Nat)) (env : α → Bool) :
    conjFn (a ++ b) env = (conjFn a env && conjFn b env) := by
  simp [conjFn, List.all_append]

theorem totalVars_append {α : Type} (a b : List (BoolFn α × List α × Nat)) :
    totalVars (a ++ b) = totalVars a ++ totalVars b := by
  simp [totalVars, List.flatMap_append]

theorem totalSupport_append {α : Type} (a b : List (BoolFn α × List α × Nat)) :
    totalSupport (a ++ b) = totalSupport a + totalSupport b := by
  simp [totalSupport, totalVars_append, List.length_append]

theorem totalPot_append {α : Type} (a b : List (BoolFn α × List α × Nat)) :
    totalPot (a ++ b) = totalPot a + totalPot b := by
  simp [totalPot, List.map_append, List.sum_append]

theorem conjFn_supp {α : Type} [DecidableEq α] :
    ∀ (fs : List (BoolFn α × List α × Nat)),
      (∀ c ∈ fs, ValidFactor c.1 c.2.1) →
      ∀ e1 e2, (∀ x ∈ totalVars fs, e1 x = e2 x) → conjFn fs e1 = conjFn fs e2 := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _; rfl
  | cons c rest ih =>
    intro hval e1 e2 hag
    rw [conjFn_cons, conjFn_cons]
    have hc := hval c (List.mem_cons_self ..)
    have h1 : c.1 e1 = c.1 e2 := hc.supp e1 e2 (fun x hx => hag x (by simp [totalVars, hx]))
    have h2 : conjFn rest e1 = conjFn rest e2 :=
      ih (fun d hd => hval d (List.mem_cons_of_mem _ hd)) e1 e2
        (fun x hx => hag x (by simp only [totalVars, List.flatMap_cons, List.mem_append]; exact Or.inr hx))
    rw [h1, h2]

theorem conjFn_exists_true {α : Type} [DecidableEq α] :
    ∀ (fs : List (BoolFn α × List α × Nat)),
      (totalVars fs).Nodup → (∀ c ∈ fs, ValidFactor c.1 c.2.1) →
      ∃ env, conjFn fs env = true := by
  intro fs
  induction fs with
  | nil => intro _ _; exact ⟨fun _ => false, rfl⟩
  | cons c rest ih =>
    intro hnd hval
    simp only [totalVars, List.flatMap_cons, List.nodup_append] at hnd
    have hc := hval c (List.mem_cons_self ..)
    rcases exists_true_of_nonConst hc.nonConst with ⟨ec, hec⟩
    rcases ih hnd.2.1 (fun d hd => hval d (List.mem_cons_of_mem _ hd)) with ⟨er, her⟩
    let env : α → Bool := fun z => if z ∈ c.2.1 then ec z else er z
    refine ⟨env, ?_⟩
    rw [conjFn_cons]
    have h1 : c.1 env = true := by
      rw [hc.supp env ec (fun z hz => by simp [env, hz]), hec]
    have h2 : conjFn rest env = true := by
      rw [conjFn_supp rest (fun d hd => hval d (List.mem_cons_of_mem _ hd)) env er
        (fun z hz => by
          have hzn : z ∉ c.2.1 := fun hm => hnd.2.2 z hm z hz rfl
          simp [env, hzn]), her]
    rw [h1, h2]; rfl

theorem conjFn_nonConst {α : Type} [DecidableEq α] {fs : List (BoolFn α × List α × Nat)}
    (hne : fs ≠ []) (hnd : (totalVars fs).Nodup) (hval : ∀ c ∈ fs, ValidFactor c.1 c.2.1) :
    NonConst (conjFn fs) := by
  rcases conjFn_exists_true fs hnd hval with ⟨et, het⟩
  cases hfs : fs with
  | nil => exact (hne hfs).elim
  | cons c rest =>
    have hc := hval c (by rw [hfs]; exact List.mem_cons_self ..)
    rcases exists_false_of_nonConst hc.nonConst with ⟨ef, hef⟩
    refine ⟨ef, et, ?_⟩
    have h0 : conjFn fs ef = false := by rw [hfs, conjFn_cons, hef]; rfl
    rw [← hfs, h0, het]; decide

theorem conjFn_dependsOn_of_split {α : Type} [DecidableEq α]
    {pre suf : List (BoolFn α × List α × Nat)} {c : BoolFn α × List α × Nat}
    (hnd : (totalVars (pre ++ c :: suf)).Nodup)
    (hval : ∀ d ∈ pre ++ c :: suf, ValidFactor d.1 d.2.1)
    {x : α} (hx : x ∈ c.2.1) :
    DependsOn (conjFn (pre ++ c :: suf)) x := by
  have hval_pre : ∀ d ∈ pre, ValidFactor d.1 d.2.1 := fun d hd => hval d (by simp [hd])
  have hval_c : ValidFactor c.1 c.2.1 := hval c (by simp)
  have hval_suf : ∀ d ∈ suf, ValidFactor d.1 d.2.1 := fun d hd => hval d (by simp [hd])
  have hnd_ps : (totalVars (pre ++ suf)).Nodup := by
    simp only [totalVars, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd ⊢
    exact ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb => hnd.2.2 a ha b (List.mem_append_right _ hb)⟩
  have hdisj : ∀ z ∈ c.2.1, z ∉ totalVars (pre ++ suf) := by
    simp only [totalVars, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.mem_append] at hnd ⊢
    intro z hzc hm
    rcases hm with hp | hs
    · exact hnd.2.2 z hp z (Or.inl hzc) rfl
    · exact hnd.2.1.2.2 z hzc z hs rfl
  rcases conjFn_exists_true (pre ++ suf) hnd_ps (fun d hd => by simp at hd; rcases hd with h | h; exact hval_pre d h; exact hval_suf d h)
    with ⟨eo, heo⟩
  rcases hval_c.ess x hx with ⟨ec, hne⟩
  let env : α → Bool := fun z => if z ∈ c.2.1 then ec z else eo z
  refine ⟨env, ?_⟩
  have heval : ∀ b, conjFn (pre ++ c :: suf) (update env x b) = c.1 (update ec x b) := by
    intro b
    rw [conjFn_append, conjFn_cons]
    have hc_eq : c.1 (update env x b) = c.1 (update ec x b) :=
      hval_c.supp _ _ (fun z hz => by by_cases hzx : z = x <;> simp [update, env, hz, hzx])
    have hps_eq : (conjFn pre (update env x b) && conjFn suf (update env x b)) = true := by
      rw [← conjFn_append]
      rw [conjFn_supp (pre ++ suf) (fun d hd => by simp at hd; rcases hd with h | h; exact hval_pre d h; exact hval_suf d h)
        (update env x b) eo (fun z hz => by
          have hznc : z ∉ c.2.1 := fun hm => hdisj z hm hz
          have hzx : z ≠ x := fun e => hznc (e ▸ hx)
          simp [update, env, hznc, hzx]), heo]
    rw [hc_eq]
    cases hp : conjFn pre (update env x b) <;> cases hs : conjFn suf (update env x b) <;>
      simp_all
  rw [heval false, heval true]
  exact hne

theorem conjFn_dependsOn_same_restrict {α : Type} [DecidableEq α]
    {pre suf : List (BoolFn α × List α × Nat)} {c : BoolFn α × List α × Nat}
    (hnd : (totalVars (pre ++ c :: suf)).Nodup)
    (hval : ∀ d ∈ pre ++ c :: suf, ValidFactor d.1 d.2.1)
    {x y : α} (hx : x ∈ c.2.1) (hy : y ∈ c.2.1) {b : Bool}
    (hdep : DependsOn (restrictFn c.1 y b) x) :
    DependsOn (restrictFn (conjFn (pre ++ c :: suf)) y b) x := by
  have hval_pre : ∀ d ∈ pre, ValidFactor d.1 d.2.1 := fun d hd => hval d (by simp [hd])
  have hval_c : ValidFactor c.1 c.2.1 := hval c (by simp)
  have hval_suf : ∀ d ∈ suf, ValidFactor d.1 d.2.1 := fun d hd => hval d (by simp [hd])
  have hnd_ps : (totalVars (pre ++ suf)).Nodup := by
    simp only [totalVars, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd ⊢
    exact ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb => hnd.2.2 a ha b (List.mem_append_right _ hb)⟩
  have hdisj : ∀ z ∈ c.2.1, z ∉ totalVars (pre ++ suf) := by
    simp only [totalVars, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.mem_append] at hnd ⊢
    intro z hzc hm
    rcases hm with hp | hs
    · exact hnd.2.2 z hp z (Or.inl hzc) rfl
    · exact hnd.2.1.2.2 z hzc z hs rfl
  rcases conjFn_exists_true (pre ++ suf) hnd_ps (fun d hd => by simp at hd; rcases hd with h | h; exact hval_pre d h; exact hval_suf d h)
    with ⟨eo, heo⟩
  rcases hdep with ⟨ec, hne⟩
  let env : α → Bool := fun z => if z ∈ c.2.1 then ec z else eo z
  refine ⟨env, ?_⟩
  simp only [restrictFn] at hne ⊢
  have heval : ∀ v, conjFn (pre ++ c :: suf) (update (update env x v) y b) = c.1 (update (update ec x v) y b) := by
    intro v
    rw [conjFn_append, conjFn_cons]
    have hc_eq : c.1 (update (update env x v) y b) = c.1 (update (update ec x v) y b) :=
      hval_c.supp _ _ (fun z hz => by
        by_cases hzy : z = y
        · subst hzy; simp [update]
        · by_cases hzx : z = x <;> simp [update, env, hz, hzx, hzy])
    have hps_eq : (conjFn pre (update (update env x v) y b) && conjFn suf (update (update env x v) y b)) = true := by
      rw [← conjFn_append]
      rw [conjFn_supp (pre ++ suf) (fun d hd => by simp at hd; rcases hd with h | h; exact hval_pre d h; exact hval_suf d h)
        (update (update env x v) y b) eo (fun z hz => by
          have hznc : z ∉ c.2.1 := fun hm => hdisj z hm hz
          have hzx : z ≠ x := fun e => hznc (e ▸ hx)
          have hzy : z ≠ y := fun e => hznc (e ▸ hy)
          simp [update, env, hznc, hzx, hzy]), heo]
    rw [hc_eq]
    cases hp : conjFn pre (update (update env x v) y b) <;> cases hs : conjFn suf (update (update env x v) y b) <;>
      simp_all
  rw [heval false, heval true]
  exact hne

theorem conjFn_dependsOn_cross_restrict {α : Type} [DecidableEq α]
    {fs : List (BoolFn α × List α × Nat)}
    (hnd : (totalVars fs).Nodup)
    (hval : ∀ d ∈ fs, ValidFactor d.1 d.2.1)
    {c1 c2 : BoolFn α × List α × Nat}
    {a b_mid e : List (BoolFn α × List α × Nat)}
    (hsplit : fs = a ++ c1 :: b_mid ++ c2 :: e ∨ fs = a ++ c2 :: b_mid ++ c1 :: e)
    {x y : α} (hx : x ∈ c1.2.1) (hy : y ∈ c2.2.1) {v : Bool}
    (hnc2 : NonConst (restrictFn c2.1 y v)) :
    DependsOn (restrictFn (conjFn fs) y v) x := by
  -- Helper for ordered split `a ++ u :: b_mid ++ w :: e`:
  have hord : ∀ (a m r : List (BoolFn α × List α × Nat)) (u w : BoolFn α × List α × Nat),
      fs = a ++ u :: m ++ w :: r →
      (u = c1 ∧ w = c2) ∨ (u = c2 ∧ w = c1) →
      DependsOn (restrictFn (conjFn fs) y v) x := by
    intro a' m' r' u w heq_fs huw
    have hnd' : (totalVars (a' ++ u :: m' ++ w :: r')).Nodup := heq_fs ▸ hnd
    have hval' : ∀ d ∈ a' ++ u :: m' ++ w :: r', ValidFactor d.1 d.2.1 := heq_fs ▸ hval
    have hrest_val : ∀ d ∈ a' ++ m' ++ r', ValidFactor d.1 d.2.1 := fun d hd =>
      hval' d (by
        simp only [List.mem_append, List.mem_cons] at hd ⊢
        rcases hd with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h))
    have hnd_all : (totalVars a' ++ u.2.1 ++ totalVars m' ++ w.2.1 ++ totalVars r').Nodup := by
      simpa [totalVars, List.flatMap_append, List.flatMap_cons, List.append_assoc] using hnd'
    have hnd_amr : (totalVars (a' ++ m' ++ r')).Nodup := by
      simp only [totalVars_append]
      rw [List.nodup_append, List.nodup_append] at hnd_all ⊢
      have h1 := hnd_all.1; rw [List.nodup_append] at h1
      have h2 := h1.1; rw [List.nodup_append] at h2
      have h3 := h2.1
      refine ⟨⟨h3.1, h2.2.1, fun z hz t ht => h2.2.2 z (List.mem_append_left _ hz) t ht⟩,
              hnd_all.2.1, fun z hz t ht => ?_⟩
      simp only [List.mem_append] at hz
      rcases hz with ha | hm
      · exact hnd_all.2.2 z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))) t ht
      · exact hnd_all.2.2 z (List.mem_append_left _ (List.mem_append_right _ hm)) t ht
    have hdisj_uw : ∀ z ∈ u.2.1, z ∉ w.2.1 := by
      rw [List.nodup_append] at hnd_all
      have h1 := hnd_all.1; rw [List.nodup_append] at h1
      intro z hzu hzw
      exact h1.2.2 z (by simp [hzu]) z hzw rfl
    have hdisj_u_amr : ∀ z ∈ u.2.1, z ∉ totalVars (a' ++ m' ++ r') := by
      rw [List.nodup_append] at hnd_all
      have h1 := hnd_all.1; rw [List.nodup_append] at h1
      have h2 := h1.1; rw [List.nodup_append] at h2
      have h3 := h2.1; rw [List.nodup_append] at h3
      intro z hzu hm
      simp only [totalVars_append, List.mem_append] at hm
      rcases hm with (ha | hm') | hr
      · exact h3.2.2 z ha z hzu rfl
      · exact h2.2.2 z (List.mem_append_right _ hzu) z hm' rfl
      · exact hnd_all.2.2 z (by simp [hzu]) z hr rfl
    have hdisj_w_amr : ∀ z ∈ w.2.1, z ∉ totalVars (a' ++ m' ++ r') := by
      rw [List.nodup_append] at hnd_all
      have h1 := hnd_all.1; rw [List.nodup_append] at h1
      intro z hzw hm
      simp only [totalVars_append, List.mem_append] at hm
      rcases hm with (ha | hm') | hr
      · exact h1.2.2 z (List.mem_append_left _ (List.mem_append_left _ ha)) z hzw rfl
      · exact h1.2.2 z (List.mem_append_right _ hm') z hzw rfl
      · exact hnd_all.2.2 z (List.mem_append_right _ hzw) z hr rfl
    rcases conjFn_exists_true (a' ++ m' ++ r') hnd_amr hrest_val with ⟨eo, heo⟩
    have hval1 : ValidFactor c1.1 c1.2.1 := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hval' _ (by simp)
      · exact hval' _ (by simp)
    have hval2 : ValidFactor c2.1 c2.2.1 := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hval' _ (by simp)
      · exact hval' _ (by simp)
    have hdisj12 : ∀ z ∈ c1.2.1, z ∉ c2.2.1 := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj_uw
      · intro z h1 h2; exact hdisj_uw z h2 h1
    have hdisj1_amr : ∀ z ∈ c1.2.1, z ∉ totalVars (a' ++ m' ++ r') := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj_u_amr
      · exact hdisj_w_amr
    have hdisj2_amr : ∀ z ∈ c2.2.1, z ∉ totalVars (a' ++ m' ++ r') := by
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj_w_amr
      · exact hdisj_u_amr
    rcases hval1.ess x hx with ⟨e1, hne1⟩
    rcases exists_true_of_nonConst hnc2 with ⟨e2, he2⟩
    simp only [restrictFn] at he2
    let env : α → Bool := fun z => if z ∈ c1.2.1 then e1 z else if z ∈ c2.2.1 then e2 z else eo z
    refine ⟨env, ?_⟩
    simp only [restrictFn]
    have hstep : ∀ b, conjFn fs (update (update env x b) y v) = c1.1 (update e1 x b) := by
      intro b
      have h1 : c1.1 (update (update env x b) y v) = c1.1 (update e1 x b) :=
        hval1.supp _ _ (fun z hz => by
          have hzy : z ≠ y := fun e => hdisj12 z hz (e ▸ hy)
          by_cases hzx : z = x
          · subst hzx; simp [update, hzy]
          · simp [update, env, hz, hzx, hzy])
      have h2 : c2.1 (update (update env x b) y v) = true := by
        rw [hval2.supp _ (update e2 y v) (fun z hz => by
          have hz1 : z ∉ c1.2.1 := fun hm => hdisj12 z hm hz
          have hzx : z ≠ x := fun e => hz1 (e ▸ hx)
          by_cases hzy : z = y <;> simp [update, env, hz1, hz, hzx, hzy]), he2]
      have hamr : conjFn (a' ++ m' ++ r') (update (update env x b) y v) = true := by
        rw [conjFn_supp (a' ++ m' ++ r') hrest_val _ eo (fun z hz => by
          have hz1 : z ∉ c1.2.1 := fun hm => hdisj1_amr z hm hz
          have hz2 : z ∉ c2.2.1 := fun hm => hdisj2_amr z hm hz
          have hzx : z ≠ x := fun e => hz1 (e ▸ hx)
          have hzy : z ≠ y := fun e => hz2 (e ▸ hy)
          simp [update, env, hz1, hz2, hzx, hzy]), heo]
      rw [conjFn_append, conjFn_append] at hamr
      rw [heq_fs, conjFn_append, conjFn_cons, conjFn_append, conjFn_cons]
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h1, h2]
        cases ha : conjFn a' (update (update env x b) y v) <;>
        cases hm : conjFn m' (update (update env x b) y v) <;>
        cases hr : conjFn r' (update (update env x b) y v) <;> simp_all
      · rw [h1, h2]
        cases ha : conjFn a' (update (update env x b) y v) <;>
        cases hm : conjFn m' (update (update env x b) y v) <;>
        cases hr : conjFn r' (update (update env x b) y v) <;> simp_all
    rw [hstep false, hstep true]
    exact hne1
  rcases hsplit with h | h
  · exact hord a b_mid e c1 c2 h (Or.inl ⟨rfl, rfl⟩)
  · exact hord a b_mid e c2 c1 h (Or.inr ⟨rfl, rfl⟩)

/-- **Compositional Direct-Sum Potential Derivation `DirectSumCert` (`StrongDS`):**
    Inductively certifies `P(f) ≥ t` for read-once monotone formulas (`P(R) = |R|`)
    and reduced cores using ONLY `PIN_1`, `SPLIT_2`, and `STRONG_FIRST_GATE`
    ((3a) Internal First-Gate + (3b) Cross-Component Immunity), supporting both
    pure Kupitz (`useSplitPol = false`, `mode = 10`) and `+ SPLIT_POL` (`useSplitPol = true`, `mode = 2`). -/
inductive DirectSumCert {α : Type} [DecidableEq α] (useSplitPol : Bool) :
    BoolFn α → List α → Nat → Prop where
  | readOnce (R : MonROFormula α) (hnd : R.vars.Nodup) :
      DirectSumCert useSplitPol R.eval R.vars R.vars.length
  | pin1 {f : BoolFn α} {vars : List α} {t : Nat}
      (hval : ValidFactor f vars) (ht : 1 ≤ t)
      (x : α) (hx : x ∈ vars) (v : Bool)
      (fs : List (BoolFn α × List α × Nat))
      (hne : fs ≠ []) (hnd : (totalVars fs).Nodup)
      (hsub : ∀ c ∈ fs, ∀ y ∈ c.2.1, y ∈ vars ∧ y ≠ x)
      (heq : conjFn fs = restrictFn f x v)
      (hcert : ∀ c ∈ fs, DirectSumCert useSplitPol c.1 c.2.1 c.2.2)
      (hbound : t ≤ 1 + totalPot fs) :
      DirectSumCert useSplitPol f vars t
  | split2 {f : BoolFn α} {vars : List α} {t : Nat}
      (hval : ValidFactor f vars) (ht : 1 ≤ t)
      (x : α) (hx : x ∈ vars)
      (fs0 fs1 : List (BoolFn α × List α × Nat))
      (hne0 : fs0 ≠ []) (hnd0 : (totalVars fs0).Nodup)
      (hsub0 : ∀ c ∈ fs0, ∀ y ∈ c.2.1, y ∈ vars ∧ y ≠ x)
      (heq0 : conjFn fs0 = restrictFn f x false)
      (hcert0 : ∀ c ∈ fs0, DirectSumCert useSplitPol c.1 c.2.1 c.2.2)
      (hne1 : fs1 ≠ []) (hnd1 : (totalVars fs1).Nodup)
      (hsub1 : ∀ c ∈ fs1, ∀ y ∈ c.2.1, y ∈ vars ∧ y ≠ x)
      (heq1 : conjFn fs1 = restrictFn f x true)
      (hcert1 : ∀ c ∈ fs1, DirectSumCert useSplitPol c.1 c.2.1 c.2.2)
      (hbound0 : t ≤ 2 + totalPot fs0)
      (hbound1 : t ≤ 2 + totalPot fs1) :
      DirectSumCert useSplitPol f vars t
  | strongFirstGate {f : BoolFn α} {vars : List α} {t : Nat}
      (hval : ValidFactor f vars) (ht : 1 ≤ t)
      (fs : α → Bool → List (BoolFn α × List α × Nat))
      (hne : ∀ x ∈ vars, ∀ v, fs x v ≠ [])
      (hnd : ∀ x ∈ vars, ∀ v, (totalVars (fs x v)).Nodup)
      (hsub : ∀ x ∈ vars, ∀ v, ∀ c ∈ fs x v, ∀ y ∈ c.2.1, y ∈ vars ∧ y ≠ x)
      (heq : ∀ x ∈ vars, ∀ v, conjFn (fs x v) = restrictFn f x v)
      (hcert : ∀ x ∈ vars, ∀ v, ∀ c ∈ fs x v, DirectSumCert useSplitPol c.1 c.2.1 c.2.2)
      (h3a : ∀ x ∈ vars, ∀ y ∈ vars, x ≠ y → ∀ a b : Bool,
        let m := if DependsOn (restrictFn f y b) x then 2 else 1
        let q := if DependsOn (restrictFn f x a) y then 2 else 1
        t ≤ totalPot (fs x a) + m + 1 ∨
        t ≤ totalPot (fs x (!a)) + m ∨
        t ≤ totalPot (fs y b) + q + 1 ∨
        t ≤ totalPot (fs y (!b)) + q ∨
        (useSplitPol = true ∧ DependsOn (restrictFn f y b) x ∧
          t ≤ totalPot (fs x a) + 4 ∧ t ≤ totalPot (fs x (!a)) + 3) ∨
        (useSplitPol = true ∧ DependsOn (restrictFn f x a) y ∧
          t ≤ totalPot (fs y b) + 4 ∧ t ≤ totalPot (fs y (!b)) + 3))
      (h3b : ∀ x ∈ vars, ∀ a : Bool,
        t ≤ totalPot (fs x a) + 3 ∨
        t ≤ totalPot (fs x (!a)) + 2 ∨
        (useSplitPol = true ∧
          t ≤ totalPot (fs x a) + 4 ∧ t ≤ totalPot (fs x (!a)) + 3)) :
      DirectSumCert useSplitPol f vars t

theorem DirectSumCert.validFactor {α : Type} [DecidableEq α] {useSplitPol : Bool}
    {f : BoolFn α} {vars : List α} {t : Nat} (h : DirectSumCert useSplitPol f vars t) :
    ValidFactor f vars := by
  cases h with
  | readOnce R hnd => exact R.validFactor hnd
  | pin1 hval _ _ _ _ _ _ _ _ _ _ _ => exact hval
  | split2 hval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hval
  | strongFirstGate hval _ _ _ _ _ _ _ _ _ => exact hval

theorem DirectSumCert.pot_pos {α : Type} [DecidableEq α] {useSplitPol : Bool}
    {f : BoolFn α} {vars : List α} {t : Nat} (h : DirectSumCert useSplitPol f vars t) :
    1 ≤ t := by
  cases h with
  | readOnce R _ =>
    have := R.vars_ne_nil
    cases hv : R.vars <;> simp_all
  | pin1 _ ht _ _ _ _ _ _ _ _ _ _ => exact ht
  | split2 _ ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ht
  | strongFirstGate _ ht _ _ _ _ _ _ _ _ => exact ht

theorem totalPot_pos_of_cert {α : Type} [DecidableEq α] {useSplitPol : Bool}
    {fs : List (BoolFn α × List α × Nat)} (hne : fs ≠ [])
    (hcert : ∀ c ∈ fs, DirectSumCert useSplitPol c.1 c.2.1 c.2.2) :
    1 ≤ totalPot fs := by
  cases fs with
  | nil => exact (hne rfl).elim
  | cons c rest =>
    simp only [totalPot, List.map_cons, List.sum_cons]
    have h1 := (hcert c (List.mem_cons_self ..)).pot_pos
    omega

/-- Helper: substituting a strictly smaller decomposition `fs_sub` of `c|_{x=v}` in place of `c`
    in a variable-disjoint conjunction `pre ++ c :: suf` preserves all invariants and drops support. -/
theorem replace_factor_props {α : Type} [DecidableEq α] {useSplitPol : Bool}
    {pre suf : List (BoolFn α × List α × Nat)} {c : BoolFn α × List α × Nat}
    (hnd : (totalVars (pre ++ c :: suf)).Nodup)
    (hcert : ∀ d ∈ pre ++ c :: suf, DirectSumCert useSplitPol d.1 d.2.1 d.2.2)
    {x : α} (hx : x ∈ c.2.1) {v : Bool}
    {fs_sub : List (BoolFn α × List α × Nat)}
    (hne_sub : fs_sub ≠ []) (hnd_sub : (totalVars fs_sub).Nodup)
    (hsub : ∀ d ∈ fs_sub, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x)
    (heq_sub : conjFn fs_sub = restrictFn c.1 x v)
    (hcert_sub : ∀ d ∈ fs_sub, DirectSumCert useSplitPol d.1 d.2.1 d.2.2) :
    let fs' := pre ++ fs_sub ++ suf
    fs' ≠ [] ∧
    (totalVars fs').Nodup ∧
    (∀ d ∈ fs', DirectSumCert useSplitPol d.1 d.2.1 d.2.2) ∧
    conjFn fs' = restrictFn (conjFn (pre ++ c :: suf)) x v ∧
    totalSupport fs' < totalSupport (pre ++ c :: suf) ∧
    totalPot fs' = totalPot fs_sub + (totalPot pre + totalPot suf) := by
  intro fs'
  have hval_all : ∀ d ∈ pre ++ c :: suf, ValidFactor d.1 d.2.1 := fun d hd => (hcert d hd).validFactor
  have hnd_split : (totalVars pre ++ c.2.1 ++ totalVars suf).Nodup := by
    simpa [totalVars, List.flatMap_append, List.flatMap_cons, List.append_assoc] using hnd
  have hsub_tv : ∀ y ∈ totalVars fs_sub, y ∈ c.2.1 ∧ y ≠ x := by
    intro y hy
    simp only [totalVars, List.mem_flatMap] at hy
    rcases hy with ⟨d, hd, hyd⟩
    exact hsub d hd y hyd
  have hne' : fs' ≠ [] := by
    intro hemp
    have hlen : fs'.length = 0 := by rw [hemp]; rfl
    have hpos : 0 < fs_sub.length := by cases fs_sub with | nil => exact (hne_sub rfl).elim | cons _ _ => simp
    simp only [fs', List.length_append] at hlen; omega
  have hnd' : (totalVars fs').Nodup := by
    simp only [fs', totalVars_append]
    rw [List.nodup_append, List.nodup_append] at hnd_split ⊢
    refine ⟨⟨hnd_split.1.1, hnd_sub, fun a ha b hb => hnd_split.1.2.2 a ha b (hsub_tv b hb).1⟩,
            hnd_split.2.1, fun a ha b hb => ?_⟩
    simp only [List.mem_append] at ha
    rcases ha with hp | hs
    · exact hnd_split.2.2 a (List.mem_append_left _ hp) b hb
    · exact hnd_split.2.2 a (List.mem_append_right _ (hsub_tv a hs).1) b hb
  have hcert' : ∀ d ∈ fs', DirectSumCert useSplitPol d.1 d.2.1 d.2.2 := by
    intro d hd
    simp only [fs', List.mem_append] at hd
    rcases hd with (h | h) | h
    · exact hcert d (by simp [h])
    · exact hcert_sub d h
    · exact hcert d (by simp [h])
  have heq' : conjFn fs' = restrictFn (conjFn (pre ++ c :: suf)) x v := by
    funext env
    simp only [fs', conjFn_append, conjFn_cons, restrictFn]
    rw [congrFun heq_sub env]
    have hx_not_pre : x ∉ totalVars pre := by
      rw [List.nodup_append, List.nodup_append] at hnd_split
      intro hm; exact hnd_split.1.2.2 x hm x hx rfl
    have hx_not_suf : x ∉ totalVars suf := by
      rw [List.nodup_append] at hnd_split
      intro hm; exact hnd_split.2.2 x (List.mem_append_right _ hx) x hm rfl
    have hpre_eq : conjFn pre env = conjFn pre (update env x v) :=
      conjFn_supp pre (fun d hd => hval_all d (by simp [hd])) _ _
        (fun z hz => by have hzx : z ≠ x := fun e => hx_not_pre (e ▸ hz); simp [update, hzx])
    have hsuf_eq : conjFn suf env = conjFn suf (update env x v) :=
      conjFn_supp suf (fun d hd => hval_all d (by simp [hd])) _ _
        (fun z hz => by have hzx : z ≠ x := fun e => hx_not_suf (e ▸ hz); simp [update, hzx])
    rw [hpre_eq, hsuf_eq]
    dsimp only [restrictFn]
    rw [Bool.and_assoc]
  have hsupp_lt : totalSupport fs' < totalSupport (pre ++ c :: suf) := by
    have hsub_len : (totalVars fs_sub).length < c.2.1.length := by
      have hnd_c : c.2.1.Nodup := (hval_all c (by simp)).nodup
      have hsub_er : ∀ y ∈ totalVars fs_sub, y ∈ c.2.1.erase x := by
        intro y hy
        have ⟨hm, hne⟩ := hsub_tv y hy
        exact (mem_erase_iff_of_nodup c.2.1 x y hnd_c).mpr ⟨hm, hne⟩
      have hle := nodup_length_le_of_subset hnd_sub hsub_er
      have her := erase_length_of_mem c.2.1 x hx
      omega
    simp only [totalVars] at hsub_len
    simp only [fs', totalSupport, totalVars, List.flatMap_append, List.flatMap_cons, List.length_append]
    omega
  have hpot' : totalPot fs' = totalPot fs_sub + (totalPot pre + totalPot suf) := by
    simp only [fs', totalPot_append]; omega
  exact ⟨hne', hnd', hcert', heq', hsupp_lt, hpot'⟩

/-- Helper: split a list at any element `c ∈ fs`. -/
theorem exists_split_of_mem {β : Type} {c : β} {fs : List β} (hc : c ∈ fs) :
    ∃ pre suf : List β, fs = pre ++ c :: suf := by
  induction fs with
  | nil => simp at hc
  | cons a rest ih =>
    rw [List.mem_cons] at hc
    rcases hc with rfl | hr
    · exact ⟨[], rest, rfl⟩
    · rcases ih hr with ⟨pre, suf, heq⟩
      exact ⟨a :: pre, suf, by simp [heq]⟩

/-- Helper: locate two elements with `p ∈ c1.vars` and `q ∈ c2.vars` in a `totalVars`-nodup list,
    either in the same factor or in two ordered distinct positions. -/
theorem locate_two_vars {α : Type} [DecidableEq α]
    {fs : List (BoolFn α × List α × Nat)} (hnd : (totalVars fs).Nodup)
    {p q : α} (hp : p ∈ totalVars fs) (hq : q ∈ totalVars fs) :
    (∃ pre c suf, fs = pre ++ c :: suf ∧ p ∈ c.2.1 ∧ q ∈ c.2.1) ∨
    (∃ a c1 b c2 e, (fs = a ++ c1 :: b ++ c2 :: e ∨ fs = a ++ c2 :: b ++ c1 :: e) ∧
                    p ∈ c1.2.1 ∧ q ∈ c2.2.1) := by
  induction fs with
  | nil => simp [totalVars] at hp
  | cons c rest ih =>
    simp only [totalVars, List.flatMap_cons, List.nodup_append, List.mem_append] at hnd hp hq
    rcases hp with hpc | hpr <;> rcases hq with hqc | hqr
    · exact Or.inl ⟨[], c, rest, rfl, hpc, hqc⟩
    · simp only [List.mem_flatMap] at hqr
      rcases hqr with ⟨c2, hc2_mem, hqc2⟩
      rcases exists_split_of_mem hc2_mem with ⟨b, e, hr_eq⟩
      exact Or.inr ⟨[], c, b, c2, e, Or.inl (by simp [hr_eq]), hpc, hqc2⟩
    · simp only [List.mem_flatMap] at hpr
      rcases hpr with ⟨c1, hc1_mem, hpc1⟩
      rcases exists_split_of_mem hc1_mem with ⟨b, e, hr_eq⟩
      exact Or.inr ⟨[], c1, b, c, e, Or.inr (by simp [hr_eq]), hpc1, hqc⟩
    · rcases ih hnd.2.1 hpr hqr with ⟨pre, c0, suf, heq, h1, h2⟩ | ⟨a, c1, b, c2, e, heq, h1, h2⟩
      · exact Or.inl ⟨c :: pre, c0, suf, by simp [heq], h1, h2⟩
      · refine Or.inr ⟨c :: a, c1, b, c2, e, ?_, h1, h2⟩
        rcases heq with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])

/-- **Headline Theorem 3 (`direct_sum_potential_P`, `ladder-doubling-s10-s20-certs/REPORT.md` §4):**
    For EVERY finite variable-disjoint conjunction `F = C_1 ∧ ... ∧ C_m` (`m ≥ 1`) of read-once
    monotone factors and certified cores (`DirectSumCert`), the minimum free-complement binary
    AND/OR circuit size satisfies:
      `B(F) ≥ (∑_{i=1}^m P(C_i)) - 1`. -/
theorem direct_sum_potential_P {α : Type} [DecidableEq α] {useSplitPol : Bool}
    (fs : List (BoolFn α × List α × Nat))
    (hne : fs ≠ []) (hnd : (totalVars fs).Nodup)
    (hcert : ∀ c ∈ fs, DirectSumCert useSplitPol c.1 c.2.1 c.2.2) :
    FcLB (conjFn fs) (totalPot fs - 1) := by
  -- Strong induction on `N = totalSupport fs`.
  suffices hmain : ∀ N, ∀ (fs : List (BoolFn α × List α × Nat)),
      totalSupport fs = N → fs ≠ [] → (totalVars fs).Nodup →
      (∀ c ∈ fs, DirectSumCert useSplitPol c.1 c.2.1 c.2.2) →
      FcLB (conjFn fs) (totalPot fs - 1) from
    hmain (totalSupport fs) fs rfl hne hnd hcert
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro fs hN hne hnd hcert
    have hval_all : ∀ c ∈ fs, ValidFactor c.1 c.2.1 := fun c hc => (hcert c hc).validFactor
    -- Case A: Some factor `c ∈ fs` is certified by `readOnce`, `pin1`, or `split2`!
    by_cases hnonSFG : ∃ c ∈ fs,
        (∃ (R : MonROFormula α) (hRnd : R.vars.Nodup), c = (R.eval, R.vars, R.vars.length)) ∨
        (∃ (x : α) (_ : x ∈ c.2.1) (v : Bool) (fs_sub : List (BoolFn α × List α × Nat)),
          fs_sub ≠ [] ∧ (totalVars fs_sub).Nodup ∧
          (∀ d ∈ fs_sub, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x) ∧
          conjFn fs_sub = restrictFn c.1 x v ∧
          (∀ d ∈ fs_sub, DirectSumCert useSplitPol d.1 d.2.1 d.2.2) ∧
          c.2.2 ≤ 1 + totalPot fs_sub) ∨
        (∃ (x : α) (_ : x ∈ c.2.1) (fs0 fs1 : List (BoolFn α × List α × Nat)),
          fs0 ≠ [] ∧ (totalVars fs0).Nodup ∧
          (∀ d ∈ fs0, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x) ∧
          conjFn fs0 = restrictFn c.1 x false ∧
          (∀ d ∈ fs0, DirectSumCert useSplitPol d.1 d.2.1 d.2.2) ∧
          fs1 ≠ [] ∧ (totalVars fs1).Nodup ∧
          (∀ d ∈ fs1, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x) ∧
          conjFn fs1 = restrictFn c.1 x true ∧
          (∀ d ∈ fs1, DirectSumCert useSplitPol d.1 d.2.1 d.2.2) ∧
          c.2.2 ≤ 2 + totalPot fs0 ∧ c.2.2 ≤ 2 + totalPot fs1)
    · rcases hnonSFG with ⟨c, hc_mem, hcase⟩
      rcases exists_split_of_mem hc_mem with ⟨pre, suf, hfs_eq⟩
      subst hfs_eq
      rcases hcase with ⟨R, hRnd, hc_eq⟩ |
          ⟨x, hx, v, fs_sub, hne_s, hnd_s, hsub_s, heq_s, hcert_s, hbd_s⟩ |
          ⟨x, hx, fs0, fs1, hne0, hnd0, hsub0, heq0, hcert0, hne1, hnd1, hsub1, heq1, hcert1, hbd0, hbd1⟩
      · -- Read-once factor `c = (R.eval, R.vars, R.vars.length)`!
        subst hc_eq
        by_cases hlen1 : R.vars.length ≤ 1
        · -- Unit variable `R = .var x`!
          cases hR : R with
          | and a b =>
            have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
            have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
            have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
            rw [hR] at hlen1; simp [MonROFormula.vars] at hlen1; omega
          | or a b =>
            have ha := a.vars_ne_nil; have hb := b.vars_ne_nil
            have ha1 : 1 ≤ a.vars.length := by cases h : a.vars <;> simp_all
            have hb1 : 1 ≤ b.vars.length := by cases h : b.vars <;> simp_all
            rw [hR] at hlen1; simp [MonROFormula.vars] at hlen1; omega
          | var x =>
            rw [hR] at hnd hcert hN hval_all
            by_cases hrest_nil : pre ++ suf = []
            · have hp0 : pre = [] := by cases pre <;> simp_all
              have hs0 : suf = [] := by cases suf <;> simp_all
              subst hp0; subst hs0
              simp only [List.nil_append, totalPot, MonROFormula.vars, List.map_cons, List.map_nil,
                         List.sum_cons, List.sum_nil, List.length_singleton, Nat.add_zero, Nat.sub_self]
              exact fcLB_zero _
            · let fs' := pre ++ suf
              have hnd' : (totalVars fs').Nodup := by
                simp only [fs', totalVars, List.flatMap_append, List.flatMap_cons,
                           List.nodup_append] at hnd ⊢
                exact ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb => hnd.2.2 a ha b (List.mem_append_right _ hb)⟩
              have hcert' : ∀ d ∈ fs', DirectSumCert useSplitPol d.1 d.2.1 d.2.2 := fun d hd => by
                simp only [fs', List.mem_append] at hd
                rcases hd with h | h
                · exact hcert d (by simp [h])
                · exact hcert d (by simp [h])
              have hval' : ∀ d ∈ fs', ValidFactor d.1 d.2.1 := fun d hd => (hcert' d hd).validFactor
              have hsupp' : totalSupport fs' < N := by
                simp only [fs', totalSupport, totalVars, List.flatMap_append, List.flatMap_cons,
                           MonROFormula.vars, List.length_append, List.length_cons, List.length_nil] at hN ⊢
                omega
              have heq' : restrictFn (conjFn (pre ++ ((MonROFormula.var x).eval, [x], 1) :: suf)) x true = conjFn fs' := by
                funext env
                simp only [restrictFn, conjFn_append, conjFn_cons, MonROFormula.eval, update_same,
                           Bool.true_and, fs']
                have hx_not : x ∉ totalVars (pre ++ suf) := by
                  simp only [totalVars, List.flatMap_append, List.flatMap_cons, MonROFormula.vars,
                             List.nodup_append, List.mem_append] at hnd ⊢
                  intro hm
                  rcases hm with hp | hs
                  · exact hnd.2.2 x hp x (Or.inl (List.mem_cons_self ..)) rfl
                  · exact hnd.2.1.2.2 x (List.mem_cons_self ..) x hs rfl
                have hpre_eq : conjFn pre (update env x true) = conjFn pre env :=
                  conjFn_supp pre (fun d hd => hval' d (by simp [fs', hd])) _ _
                    (fun z hz => by
                      have hzx : z ≠ x := fun e => hx_not (by rw [totalVars_append]; exact List.mem_append_left _ (e ▸ hz))
                      simp [update, hzx])
                have hsuf_eq : conjFn suf (update env x true) = conjFn suf env :=
                  conjFn_supp suf (fun d hd => hval' d (by simp [fs', hd])) _ _
                    (fun z hz => by
                      have hzx : z ≠ x := fun e => hx_not (by rw [totalVars_append]; exact List.mem_append_right _ (e ▸ hz))
                      simp [update, hzx])
                rw [hpre_eq, hsuf_eq]
              have hih := ih (totalSupport fs') hsupp' fs' rfl hrest_nil hnd' hcert'
              have hdep_x : DependsOn (conjFn (pre ++ ((MonROFormula.var x).eval, [x], 1) :: suf)) x :=
                conjFn_dependsOn_of_split hnd hval_all (List.mem_cons_self ..)
              have hnc' : NonConst (restrictFn (conjFn (pre ++ ((MonROFormula.var x).eval, [x], 1) :: suf)) x true) := by
                rw [heq']; exact conjFn_nonConst hrest_nil hnd' hval'
              have hpin := pin1_add hdep_x hnc' (by rw [heq']; exact hih)
              have hpot_pos : 1 ≤ totalPot fs' := totalPot_pos_of_cert hrest_nil hcert'
              have hpot_eq : totalPot (pre ++ ((MonROFormula.var x).eval, (MonROFormula.var x).vars, (MonROFormula.var x).vars.length) :: suf) = totalPot fs' + 1 := by
                simp only [fs', totalPot, MonROFormula.vars, List.length_singleton, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
              exact fcLB_mono hpin (by rw [hpot_eq]; omega)
        · -- `2 ≤ R.vars.length`: peel 1 variable via `MonROFormula.peel_var`!
          rcases R.peel_var hRnd (by omega) with ⟨x, hx, v, R', hR'nd, hR'sub, hR'len, hR'ev⟩
          let fs_sub : List (BoolFn α × List α × Nat) := [(R'.eval, R'.vars, R'.vars.length)]
          have hrep := replace_factor_props (useSplitPol := useSplitPol) hnd hcert hx (v := v) (fs_sub := fs_sub)
            (by simp [fs_sub]) (by simpa [fs_sub, totalVars] using hR'nd)
            (fun d hd y hy => by simp [fs_sub] at hd; subst hd; exact hR'sub y hy)
            (by funext env; simp [fs_sub, conjFn, congrFun hR'ev env])
            (fun d hd => by simp [fs_sub] at hd; subst hd; exact DirectSumCert.readOnce R' hR'nd)
          rcases hrep with ⟨hne', hnd', hcert', heq', hsupp', hpot'⟩
          let fs' := pre ++ fs_sub ++ suf
          have hih := ih (totalSupport fs') (hN ▸ hsupp') fs' rfl hne' hnd' hcert'
          have hdep_x := conjFn_dependsOn_of_split hnd hval_all hx
          have hnc' : NonConst (restrictFn (conjFn (pre ++ (R.eval, R.vars, R.vars.length) :: suf)) x v) := by
            rw [← heq']; exact conjFn_nonConst hne' hnd' (fun d hd => (hcert' d hd).validFactor)
          have hpin := pin1_add hdep_x hnc' (by rw [← heq']; exact hih)
          have hpot_pos : 1 ≤ totalPot fs' := totalPot_pos_of_cert hne' hcert'
          have hpot_eq : totalPot (pre ++ (R.eval, R.vars, R.vars.length) :: suf) = totalPot fs' + 1 := by
            rw [hpot']
            simp only [fs_sub, totalPot, List.map_append, List.map_cons, List.map_nil,
                       List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
            omega
          exact fcLB_mono hpin (by rw [hpot_eq]; omega)
      · -- `PIN_1` core factor!
        have hrep := replace_factor_props hnd hcert hx hne_s hnd_s hsub_s heq_s hcert_s
        rcases hrep with ⟨hne', hnd', hcert', heq', hsupp', hpot'⟩
        let fs' := pre ++ fs_sub ++ suf
        have hih := ih (totalSupport fs') (hN ▸ hsupp') fs' rfl hne' hnd' hcert'
        have hdep_x := conjFn_dependsOn_of_split hnd hval_all hx
        have hnc' : NonConst (restrictFn (conjFn (pre ++ c :: suf)) x v) := by
          rw [← heq']; exact conjFn_nonConst hne' hnd' (fun d hd => (hcert' d hd).validFactor)
        have hpin := pin1_add hdep_x hnc' (by rw [← heq']; exact hih)
        have hpot_pos : 1 ≤ totalPot fs' := totalPot_pos_of_cert hne' hcert'
        have hpot_orig : totalPot (pre ++ c :: suf) = c.2.2 + (totalPot pre + totalPot suf) := by
          simp only [totalPot, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        exact fcLB_mono hpin (by rw [hpot_orig, hpot'] at *; omega)
      · -- `SPLIT_2` core factor!
        have hrep0 := replace_factor_props hnd hcert hx hne0 hnd0 hsub0 heq0 hcert0
        have hrep1 := replace_factor_props hnd hcert hx hne1 hnd1 hsub1 heq1 hcert1
        rcases hrep0 with ⟨hne0', hnd0', hcert0', heq0', hsupp0', hpot0'⟩
        rcases hrep1 with ⟨hne1', hnd1', hcert1', heq1', hsupp1', hpot1'⟩
        let fs0' := pre ++ fs0 ++ suf
        let fs1' := pre ++ fs1 ++ suf
        have hih0 := ih (totalSupport fs0') (hN ▸ hsupp0') fs0' rfl hne0' hnd0' hcert0'
        have hih1 := ih (totalSupport fs1') (hN ▸ hsupp1') fs1' rfl hne1' hnd1' hcert1'
        have hdep_x := conjFn_dependsOn_of_split hnd hval_all hx
        have hnc0' : NonConst (restrictFn (conjFn (pre ++ c :: suf)) x false) := by
          rw [← heq0']; exact conjFn_nonConst hne0' hnd0' (fun d hd => (hcert0' d hd).validFactor)
        have hnc1' : NonConst (restrictFn (conjFn (pre ++ c :: suf)) x true) := by
          rw [← heq1']; exact conjFn_nonConst hne1' hnd1' (fun d hd => (hcert1' d hd).validFactor)
        have hpot0_pos : 1 ≤ totalPot fs0' := totalPot_pos_of_cert hne0' hcert0'
        have hpot1_pos : 1 ≤ totalPot fs1' := totalPot_pos_of_cert hne1' hcert1'
        have hpot_orig : totalPot (pre ++ c :: suf) = c.2.2 + (totalPot pre + totalPot suf) := by
          simp only [totalPot, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have hsp := split2_rule (need := totalPot (pre ++ c :: suf) - 1) hdep_x hnc0' hnc1'
          (by rw [← heq0']; exact fcLB_mono hih0 (by rw [hpot_orig, hpot0'] at *; omega))
          (by rw [← heq1']; exact fcLB_mono hih1 (by rw [hpot_orig, hpot1'] at *; omega))
        exact hsp
    · -- Case B: EVERY factor `c ∈ fs` is certified by `STRONG_FIRST_GATE`!
      have hall_sfg : ∀ c ∈ fs,
          ∃ (fs_c : α → Bool → List (BoolFn α × List α × Nat)),
            (∀ x ∈ c.2.1, ∀ v, fs_c x v ≠ []) ∧
            (∀ x ∈ c.2.1, ∀ v, (totalVars (fs_c x v)).Nodup) ∧
            (∀ x ∈ c.2.1, ∀ v, ∀ d ∈ fs_c x v, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x) ∧
            (∀ x ∈ c.2.1, ∀ v, conjFn (fs_c x v) = restrictFn c.1 x v) ∧
            (∀ x ∈ c.2.1, ∀ v, ∀ d ∈ fs_c x v, DirectSumCert useSplitPol d.1 d.2.1 d.2.2) ∧
            (∀ x ∈ c.2.1, ∀ y ∈ c.2.1, x ≠ y → ∀ a b : Bool,
              let m := if DependsOn (restrictFn c.1 y b) x then 2 else 1
              let q := if DependsOn (restrictFn c.1 x a) y then 2 else 1
              c.2.2 ≤ totalPot (fs_c x a) + m + 1 ∨
              c.2.2 ≤ totalPot (fs_c x (!a)) + m ∨
              c.2.2 ≤ totalPot (fs_c y b) + q + 1 ∨
              c.2.2 ≤ totalPot (fs_c y (!b)) + q ∨
              (useSplitPol = true ∧ DependsOn (restrictFn c.1 y b) x ∧
                c.2.2 ≤ totalPot (fs_c x a) + 4 ∧ c.2.2 ≤ totalPot (fs_c x (!a)) + 3) ∨
              (useSplitPol = true ∧ DependsOn (restrictFn c.1 x a) y ∧
                c.2.2 ≤ totalPot (fs_c y b) + 4 ∧ c.2.2 ≤ totalPot (fs_c y (!b)) + 3)) ∧
            (∀ x ∈ c.2.1, ∀ a : Bool,
              c.2.2 ≤ totalPot (fs_c x a) + 3 ∨
              c.2.2 ≤ totalPot (fs_c x (!a)) + 2 ∨
              (useSplitPol = true ∧
                c.2.2 ≤ totalPot (fs_c x a) + 4 ∧ c.2.2 ≤ totalPot (fs_c x (!a)) + 3)) := by
        intro ⟨cf, cv, ct⟩ hc
        cases hcert (cf, cv, ct) hc with
        | readOnce R hRnd =>
          exact (hnonSFG ⟨(R.eval, R.vars, R.vars.length), hc, Or.inl ⟨R, hRnd, rfl⟩⟩).elim
        | pin1 _ _ x hx v fs_s hne_s hnd_s hsub_s heq_s hcert_s hbd_s =>
          exact (hnonSFG ⟨(cf, cv, ct), hc, Or.inr (Or.inl ⟨x, hx, v, fs_s, hne_s, hnd_s, hsub_s, heq_s, hcert_s, hbd_s⟩)⟩).elim
        | split2 _ _ x hx fs0 fs1 hne0 hnd0 hsub0 heq0 hcert0 hne1 hnd1 hsub1 heq1 hcert1 hbd0 hbd1 =>
          exact (hnonSFG ⟨(cf, cv, ct), hc, Or.inr (Or.inr ⟨x, hx, fs0, fs1, hne0, hnd0, hsub0, heq0, hcert0, hne1, hnd1, hsub1, heq1, hcert1, hbd0, hbd1⟩)⟩).elim
        | strongFirstGate _ _ fs_c hne_c hnd_c hsub_c heq_c hcert_c h3a h3b =>
          exact ⟨fs_c, hne_c, hnd_c, hsub_c, heq_c, hcert_c, h3a, h3b⟩
      apply Classical.byContradiction
      intro hnot
      rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
      -- Every `strongFirstGate` factor has `≥ 2` variables, so `C.size ≥ 1` by `ess_rule`!
      have hpos : 0 < C.size := by
        cases hfs : fs with
        | nil => exact (hne hfs).elim
        | cons c0 rest =>
          rcases hall_sfg c0 (by rw [hfs]; exact List.mem_cons_self ..) with ⟨fs0, hne0, _, hsub0, _, hcert0, _, _⟩
          have hc0_val := hval_all c0 (by rw [hfs]; exact List.mem_cons_self ..)
          cases hv0 : c0.2.1 with
          | nil => exact (hc0_val.ne_nil hv0).elim
          | cons x0 _ =>
            have hx0 : x0 ∈ c0.2.1 := by rw [hv0]; exact List.mem_cons_self ..
            cases hsub_list : fs0 x0 false with
            | nil => exact (hne0 x0 hx0 false hsub_list).elim
            | cons d0 _ =>
              have hd0_mem : d0 ∈ fs0 x0 false := by rw [hsub_list]; exact List.mem_cons_self ..
              have hd0_val := (hcert0 x0 hx0 false d0 hd0_mem).validFactor
              cases hvd0 : d0.2.1 with
              | nil => exact (hd0_val.ne_nil hvd0).elim
              | cons y0 _ =>
                have ⟨hy0_in, hy0_ne⟩ := hsub0 x0 hx0 false d0 hd0_mem y0 (by rw [hvd0]; exact List.mem_cons_self ..)
                have hx0_dep : DependsOn (conjFn fs) x0 := by
                  rw [hfs]; exact conjFn_dependsOn_of_split (pre := []) (suf := rest) (hfs ▸ hnd) (hfs ▸ hval_all) hx0
                have hy0_dep : DependsOn (conjFn fs) y0 := by
                  rw [hfs]; exact conjFn_dependsOn_of_split (pre := []) (suf := rest) (hfs ▸ hnd) (hfs ▸ hval_all) hy0_in
                have hess := ess_rule (f := conjFn fs) (vars := [x0, y0]) (by simp [Ne.symm hy0_ne])
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hx0_dep; exact hy0_dep)
                have h1 := hess C hmin.1 hmin.2.1
                simp at h1; omega
      rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
      have hp_dep : DependsOn (conjFn fs) p := min_var_in_gate_essential hmin hpos (Or.inl hlp)
      have hq_dep : DependsOn (conjFn fs) q := min_var_in_gate_essential hmin hpos (Or.inr hrq)
      have hp_in : p ∈ totalVars fs := Classical.byContradiction fun hnm => by
        rcases hp_dep with ⟨env, hne_e⟩
        exact hne_e (conjFn_supp fs hval_all _ _ (fun z hz => by have hzp : z ≠ p := fun e => hnm (e ▸ hz); simp [update, hzp]))
      have hq_in : q ∈ totalVars fs := Classical.byContradiction fun hnm => by
        rcases hq_dep with ⟨env, hne_e⟩
        exact hne_e (conjFn_supp fs hval_all _ _ (fun z hz => by have hzq : z ≠ q := fun e => hnm (e ▸ hz); simp [update, hzq]))
      let a := (C.gate 0).ctrlOfWire (.var p)
      let b := (C.gate 0).ctrlOfWire (.var q)
      -- Helper to obtain `NonConst` and `FcLB` on any restriction `z = v` inside a split `fs = pre ++ c :: suf`.
      have hrestrict_ih : ∀ (pre suf : List (BoolFn α × List α × Nat)) (c : BoolFn α × List α × Nat)
          (hsp : fs = pre ++ c :: suf)
          (fs_c : α → Bool → List (BoolFn α × List α × Nat))
          (_ : ∀ x ∈ c.2.1, ∀ v, fs_c x v ≠ [])
          (_ : ∀ x ∈ c.2.1, ∀ v, (totalVars (fs_c x v)).Nodup)
          (_ : ∀ x ∈ c.2.1, ∀ v, ∀ d ∈ fs_c x v, ∀ y ∈ d.2.1, y ∈ c.2.1 ∧ y ≠ x)
          (_ : ∀ x ∈ c.2.1, ∀ v, conjFn (fs_c x v) = restrictFn c.1 x v)
          (_ : ∀ x ∈ c.2.1, ∀ v, ∀ d ∈ fs_c x v, DirectSumCert useSplitPol d.1 d.2.1 d.2.2)
          {z : α} (hz : z ∈ c.2.1) (v : Bool),
          NonConst (restrictFn (conjFn fs) z v) ∧
          FcLB (restrictFn (conjFn fs) z v) (totalPot (fs_c z v) + (totalPot pre + totalPot suf) - 1) ∧
          1 ≤ totalPot (fs_c z v) + (totalPot pre + totalPot suf) := by
        intro pre suf c hsp fs_c hne_c hnd_c hsub_c heq_c hcert_c z hz v
        have hrep := replace_factor_props (hsp ▸ hnd) (hsp ▸ hcert) hz
          (hne_c z hz v) (hnd_c z hz v) (hsub_c z hz v) (heq_c z hz v) (hcert_c z hz v)
        rcases hrep with ⟨hne', hnd', hcert', heq', hsupp', hpot'⟩
        let fs' := pre ++ fs_c z v ++ suf
        have hih := ih (totalSupport fs') (by rw [← hN, hsp]; exact hsupp') fs' rfl hne' hnd' hcert'
        have hnc' : NonConst (restrictFn (conjFn fs) z v) := by
          rw [hsp, ← heq']; exact conjFn_nonConst hne' hnd' (fun d hd => (hcert' d hd).validFactor)
        have hlb' : FcLB (restrictFn (conjFn fs) z v) (totalPot (fs_c z v) + (totalPot pre + totalPot suf) - 1) := by
          rw [hsp, ← heq', ← hpot']; exact hih
        have hpos' : 1 ≤ totalPot (fs_c z v) + (totalPot pre + totalPot suf) := by
          rw [← hpot']; exact totalPot_pos_of_cert hne' hcert'
        exact ⟨hnc', hlb', hpos'⟩
      rcases locate_two_vars hnd hp_in hq_in with
          ⟨pre, c, suf, hsp, hpc, hqc⟩ | ⟨a_l, c1, b_l, c2, e_l, hsp, hpc1, hqc2⟩
      · -- Case 1: Both `p, q` lie in the SAME `strongFirstGate` core `c`!
        have hc_mem : c ∈ fs := by rw [hsp]; simp
        rcases hall_sfg c hc_mem with ⟨fs_c, hne_c, hnd_c, hsub_c, heq_c, hcert_c, h3a, _⟩
        have hpot_orig : totalPot fs = c.2.2 + (totalPot pre + totalPot suf) := by
          rw [hsp]; simp only [totalPot, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have ⟨hnc_pa, hlb_pa, hpos_pa⟩ := hrestrict_ih pre suf c hsp fs_c hne_c hnd_c hsub_c heq_c hcert_c hpc a
        have ⟨hnc_pna, hlb_pna, hpos_pna⟩ := hrestrict_ih pre suf c hsp fs_c hne_c hnd_c hsub_c heq_c hcert_c hpc (!a)
        have ⟨hnc_qb, hlb_qb, hpos_qb⟩ := hrestrict_ih pre suf c hsp fs_c hne_c hnd_c hsub_c heq_c hcert_c hqc b
        have ⟨hnc_qnb, hlb_qnb, hpos_qnb⟩ := hrestrict_ih pre suf c hsp fs_c hne_c hnd_c hsub_c heq_c hcert_c hqc (!b)
        have hfo_m : (if DependsOn (restrictFn c.1 q b) p then 2 else 1) ≤ fanout C (.var p) := by
          split
          · next hdep =>
            have hdepF : DependsOn (restrictFn (conjFn fs) q b) p := by
              rw [hsp]; exact conjFn_dependsOn_same_restrict (hsp ▸ hnd) (hsp ▸ hval_all) hpc hqc hdep
            exact gate0_fo_ge_two hmin hpos (Or.inl hlp) (Or.inr hrq) rfl hdepF
          · exact fanout_pos_of_uses hpos (Or.inl hlp)
        have hfo_q : (if DependsOn (restrictFn c.1 p a) q then 2 else 1) ≤ fanout C (.var q) := by
          split
          · next hdep =>
            have hdepF : DependsOn (restrictFn (conjFn fs) p a) q := by
              rw [hsp]; exact conjFn_dependsOn_same_restrict (hsp ▸ hnd) (hsp ▸ hval_all) hqc hpc hdep
            exact gate0_fo_ge_two hmin hpos (Or.inr hrq) (Or.inl hlp) rfl hdepF
          · exact fanout_pos_of_uses hpos (Or.inr hrq)
        rcases h3a p hpc q hqc hpq a b with h1 | h2 | h3 | h4 | ⟨_, hdep, h5a, h5b⟩ | ⟨_, hdep, h6a, h6b⟩
        · have hge := gate0_ctrl_elim hmin hpos (Or.inl hlp) (a := a) rfl hnc_pa hlb_pa
          omega
        · have hwc := master_wire_count_lb hmin (assign1 p (!a))
            (by rw [restrictPartial_assign1]; exact hnc_pna) [p] (nodup_singleton p)
            (fun z hz => by simp at hz; subst hz; simp [assign1])
            (by rw [restrictPartial_assign1]; exact hlb_pna)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
          omega
        · have hge := gate0_ctrl_elim hmin hpos (Or.inr hrq) (a := b) rfl hnc_qb hlb_qb
          omega
        · have hwc := master_wire_count_lb hmin (assign1 q (!b))
            (by rw [restrictPartial_assign1]; exact hnc_qnb) [q] (nodup_singleton q)
            (fun z hz => by simp at hz; subst hz; simp [assign1])
            (by rw [restrictPartial_assign1]; exact hlb_qnb)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
          omega
        · have hdepF : DependsOn (restrictFn (conjFn fs) q b) p := by
            rw [hsp]; exact conjFn_dependsOn_same_restrict (hsp ▸ hnd) (hsp ▸ hval_all) hpc hqc hdep
          exact firstGate_km5_sound hmin hsz hpos hpq (Or.inl hlp) (Or.inr hrq) rfl rfl hdepF
            hnc_pa (fcLB_mono hlb_pa (by omega)) hnc_pna (fcLB_mono hlb_pna (by omega))
        · have hdepF : DependsOn (restrictFn (conjFn fs) p a) q := by
            rw [hsp]; exact conjFn_dependsOn_same_restrict (hsp ▸ hnd) (hsp ▸ hval_all) hqc hpc hdep
          exact firstGate_km5_sound hmin hsz hpos hpq.symm (Or.inr hrq) (Or.inl hlp) rfl rfl hdepF
            hnc_qb (fcLB_mono hlb_qb (by omega)) hnc_qnb (fcLB_mono hlb_qnb (by omega))
      · -- Case 2: `p ∈ c1` and `q ∈ c2` lie in DISTINCT `strongFirstGate` cores!
        have hc1_mem : c1 ∈ fs := by rcases hsp with h | h <;> rw [h] <;> simp
        have hc2_mem : c2 ∈ fs := by rcases hsp with h | h <;> rw [h] <;> simp
        rcases hall_sfg c1 hc1_mem with ⟨fs1, hne1, hnd1, hsub1, heq1, hcert1, _, h3b1⟩
        rcases hall_sfg c2 hc2_mem with ⟨fs2, hne2, hnd2, _, heq2, hcert2, _, _⟩
        have hnc_c2_qb : NonConst (restrictFn c2.1 q b) := by
          rw [← heq2 q hqc2 b]
          exact conjFn_nonConst (hne2 q hqc2 b) (hnd2 q hqc2 b)
            (fun d hd => (hcert2 q hqc2 b d hd).validFactor)
        have hdepF : DependsOn (restrictFn (conjFn fs) q b) p :=
          conjFn_dependsOn_cross_restrict hnd hval_all hsp hpc1 hqc2 hnc_c2_qb
        have hfo2 : 2 ≤ fanout C (.var p) :=
          gate0_fo_ge_two hmin hpos (Or.inl hlp) (Or.inr hrq) rfl hdepF
        rcases exists_split_of_mem hc1_mem with ⟨pre, suf, hsp1⟩
        have hpot_orig : totalPot fs = c1.2.2 + (totalPot pre + totalPot suf) := by
          rw [hsp1]; simp only [totalPot, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have ⟨hnc_pa, hlb_pa, hpos_pa⟩ := hrestrict_ih pre suf c1 hsp1 fs1 hne1 hnd1 hsub1 heq1 hcert1 hpc1 a
        have ⟨hnc_pna, hlb_pna, hpos_pna⟩ := hrestrict_ih pre suf c1 hsp1 fs1 hne1 hnd1 hsub1 heq1 hcert1 hpc1 (!a)
        rcases h3b1 p hpc1 a with h1 | h2 | ⟨_, h3a, h3b⟩
        · have hge := gate0_ctrl_elim hmin hpos (Or.inl hlp) (a := a) rfl hnc_pa hlb_pa
          omega
        · have hwc := master_wire_count_lb hmin (assign1 p (!a))
            (by rw [restrictPartial_assign1]; exact hnc_pna) [p] (nodup_singleton p)
            (fun z hz => by simp at hz; subst hz; simp [assign1])
            (by rw [restrictPartial_assign1]; exact hlb_pna)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
          omega
        · exact firstGate_km5_sound hmin hsz hpos hpq (Or.inl hlp) (Or.inr hrq) rfl rfl hdepF
            hnc_pa (fcLB_mono hlb_pa (by omega)) hnc_pna (fcLB_mono hlb_pna (by omega))

/-- Single-component corollary of `direct_sum_potential_P`: certifying `P(A) ≥ t` gives `B(A) ≥ t - 1`. -/
theorem direct_sum_potential_P_single {α : Type} [DecidableEq α] {useSplitPol : Bool}
    {f : BoolFn α} {vars : List α} {t : Nat}
    (hcert : DirectSumCert useSplitPol f vars t) :
    FcLB f (t - 1) := by
  have h := direct_sum_potential_P (useSplitPol := useSplitPol) [(f, vars, t)]
    (by simp) (by simpa [totalVars] using hcert.validFactor.nodup)
    (fun c hc => by simp at hc; subst hc; exact hcert)
  apply fcLB_of_eq (by simpa [totalPot] using h)
  intro env; simp [conjFn]

/-! ============================================================================
    SECTION 4: Double-Pendant Parity Dichotomy Upper Bounds (`D_same`, `D_opp`)
    ============================================================================ -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hnd.1 ((hinj b a hfb) ▸ hb)

/-- Construct the double-pendant width-`k` ladder graph (`k ≥ 1`):
    - Vertices `0 .. 2*k - 1` form the `2 × k` ladder (`2*i` top rail, `2*i + 1` bottom rail).
    - Pendant vertex `2*k` attaches to top-left vertex `0`.
    - Pendant vertex `2*k + 1` attaches to `rightHub < 2*k`. -/
def doublePendantGraph (k rightHub : Nat) (hk : 1 ≤ k) (hrh : rightHub < 2 * k) : FinGraph where
  n := 2 * k + 2
  edges :=
    (List.range k).map (fun i => (2 * i, 2 * i + 1)) ++
    (List.range (k - 1)).map (fun i => (2 * i, 2 * i + 2)) ++
    (List.range (k - 1)).map (fun i => (2 * i + 1, 2 * i + 3)) ++
    [(0, 2 * k), (rightHub, 2 * k + 1)]
  wf_lt := by
    intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | (rfl | rfl) <;> dsimp <;> omega
  wf_nodup := by
    have h1 : ((List.range k).map (fun i => (2 * i, 2 * i + 1))).Nodup :=
      nodup_map_of_inj (fun a b h => by injection h with h1 _; omega) List.nodup_range
    have h2 : ((List.range (k - 1)).map (fun i => (2 * i, 2 * i + 2))).Nodup :=
      nodup_map_of_inj (fun a b h => by injection h with h1 _; omega) List.nodup_range
    have h3 : ((List.range (k - 1)).map (fun i => (2 * i + 1, 2 * i + 3))).Nodup :=
      nodup_map_of_inj (fun a b h => by injection h with h1 _; omega) List.nodup_range
    have h4 : ([(0, 2 * k), (rightHub, 2 * k + 1)] : List (Nat × Nat)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨fun h => by injection h with _ h2'; omega, not_false⟩
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨i, _, h1e⟩; rcases hb with ⟨j, _, h2e⟩
      have := h1e.trans h2e.symm; injection this with e1 e2; omega
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
      rcases hb with ⟨j, _, h2e⟩
      rcases ha with ⟨i, _, h1e⟩ | ⟨i, _, h1e⟩
      · have := h1e.trans h2e.symm; injection this with e1 e2; omega
      · have := h1e.trans h2e.symm; injection this with e1 e2; omega
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with (⟨i, hi, h1e⟩ | ⟨i, hi, h1e⟩) | ⟨i, hi, h1e⟩ <;>
        rcases hb with h2e | h2e <;>
        (have := h1e.trans h2e; injection this with e1 e2; omega)
  wf_no_rev := by
    have hlt : ∀ e ∈
        (List.range k).map (fun i => (2 * i, 2 * i + 1)) ++
        (List.range (k - 1)).map (fun i => (2 * i, 2 * i + 2)) ++
        (List.range (k - 1)).map (fun i => (2 * i + 1, 2 * i + 3)) ++
        [(0, 2 * k), (rightHub, 2 * k + 1)], e.1 < e.2 := by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | (rfl | rfl) <;> dsimp <;> omega
    intro e he hrev
    have h1 := hlt e he
    have h2 := hlt (e.2, e.1) hrev
    dsimp at h2; omega

/-- Same-rail double-pendant ladder graph `D_same(k)` (pendants at top-left `0` and top-right `2*(k-1)`). -/
def doublePendantSameGraph (k : Nat) : FinGraph :=
  if h : 1 ≤ k then doublePendantGraph k (2 * (k - 1)) h (by omega)
  else doublePendantGraph 1 0 (Nat.le_refl 1) (by omega)

/-- Opposite-rail double-pendant ladder graph `D_opp(k)` (pendants at top-left `0` and bottom-right `2*k-1`). -/
def doublePendantOppGraph (k : Nat) : FinGraph :=
  if h : 1 ≤ k then doublePendantGraph k (2 * k - 1) h (by omega)
  else doublePendantGraph 1 1 (Nat.le_refl 1) (by omega)

/-- Protected Boolean function `D_same(k)` (`f_{D_same(k)^+}`). -/
def D_same (k : Nat) : BoolFn Nat := protectedFn (doublePendantSameGraph k)

/-- Protected Boolean function `D_opp(k)` (`f_{D_opp(k)^+}`). -/
def D_opp (k : Nat) : BoolFn Nat := protectedFn (doublePendantOppGraph k)

theorem doublePendantGraph_edges_length {k rightHub : Nat} (hk : 1 ≤ k) (hrh : rightHub < 2 * k) :
    (doublePendantGraph k rightHub hk hrh).edges.length = 3 * k := by
  simp only [doublePendantGraph, List.length_append, List.length_map, List.length_range,
             List.length_cons, List.length_nil]
  omega

theorem doublePendantGraph_edge_topRail {k rightHub : Nat} (hk : 1 ≤ k) (hrh : rightHub < 2 * k)
    {i : Nat} (hi : i < k - 1) :
    (doublePendantGraph k rightHub hk hrh).edges[k + i]'(by rw [doublePendantGraph_edges_length]; omega) =
    (2 * i, 2 * i + 2) := by
  have h1 : k + i < ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2)) ++
      (List.range (k - 1)).map (fun j => (2 * j + 1, 2 * j + 3))).length := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  have h2 : k + i < ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2))).length := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  have h3 : ((List.range k).map (fun j => (2 * j, 2 * j + 1))).length ≤ k + i := by
    simp only [List.length_map, List.length_range]; omega
  simp only [doublePendantGraph]
  rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right h3]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  have hsub : k + i - k = i := by omega
  simp [hsub]

theorem doublePendantGraph_edge_botRail {k rightHub : Nat} (hk : 1 ≤ k) (hrh : rightHub < 2 * k)
    {i : Nat} (hi : i < k - 1) :
    (doublePendantGraph k rightHub hk hrh).edges[2 * k - 1 + i]'(by rw [doublePendantGraph_edges_length]; omega) =
    (2 * i + 1, 2 * i + 3) := by
  have h1 : 2 * k - 1 + i < ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2)) ++
      (List.range (k - 1)).map (fun j => (2 * j + 1, 2 * j + 3))).length := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  have h2 : ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2))).length ≤ 2 * k - 1 + i := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  simp only [doublePendantGraph]
  rw [List.getElem_append_left h1, List.getElem_append_right h2]
  simp only [List.length_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  have hsub : 2 * k - 1 + i - (k + (k - 1)) = i := by omega
  simp [hsub]

theorem doublePendantGraph_edge_leftPend {k rightHub : Nat} (hk : 1 ≤ k) (hrh : rightHub < 2 * k) :
    (doublePendantGraph k rightHub hk hrh).edges[3 * k - 2]'(by rw [doublePendantGraph_edges_length]; omega) =
    (0, 2 * k) := by
  have h1 : ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2)) ++
      (List.range (k - 1)).map (fun j => (2 * j + 1, 2 * j + 3))).length ≤ 3 * k - 2 := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  simp only [doublePendantGraph]
  rw [List.getElem_append_right h1]
  have hsub : 3 * k - 2 - (k + (k - 1) + (k - 1)) = 0 := by omega
  simp only [List.length_append, List.length_map, List.length_range, hsub, List.getElem_cons_zero]

theorem doublePendantGraph_edge_rightPend {k rightHub : Nat} (hk : 1 ≤ k) (hrh : rightHub < 2 * k) :
    (doublePendantGraph k rightHub hk hrh).edges[3 * k - 1]'(by rw [doublePendantGraph_edges_length]; omega) =
    (rightHub, 2 * k + 1) := by
  have h1 : ((List.range k).map (fun j => (2 * j, 2 * j + 1)) ++
      (List.range (k - 1)).map (fun j => (2 * j, 2 * j + 2)) ++
      (List.range (k - 1)).map (fun j => (2 * j + 1, 2 * j + 3))).length ≤ 3 * k - 1 := by
    simp only [List.length_append, List.length_map, List.length_range]; omega
  simp only [doublePendantGraph]
  rw [List.getElem_append_right h1]
  have hsub : 3 * k - 1 - (k + (k - 1) + (k - 1)) = 1 := by omega
  simp only [List.length_append, List.length_map, List.length_range, hsub, List.getElem_cons_succ, List.getElem_cons_zero]

/-- Explicit perfect matching of size `2 * m + 1` in `doublePendantSameGraph (2 * m)` (`m ≥ 1`). -/
theorem doublePendantSameGraph_even_perfect_matching (m : Nat) (hm : 1 ≤ m) :
    ∃ M : List Nat, (doublePendantSameGraph (2 * m)).IsMatching M ∧ M.length = 2 * m + 1 := by
  let k := 2 * m
  have hk : 1 ≤ k := by omega
  have hrh : 2 * (k - 1) < 2 * k := by omega
  have hGeq : doublePendantSameGraph (2 * m) = doublePendantGraph k (2 * (k - 1)) hk hrh := by
    simp [doublePendantSameGraph, hk, k]
  rw [hGeq]
  let G := doublePendantGraph k (2 * (k - 1)) hk hrh
  let topM := (List.range (m - 1)).map (fun j => k + (2 * j + 1))
  let botM := (List.range m).map (fun j => (2 * k - 1) + 2 * j)
  let M := topM ++ botM ++ [3 * k - 2, 3 * k - 1]
  have hlen : M.length = 2 * m + 1 := by
    simp only [M, topM, botM, List.length_append, List.length_map, List.length_range,
               List.length_cons, List.length_nil]
    omega
  have hnd : M.Nodup := by
    have ht : topM.Nodup := nodup_map_of_inj (fun a b h => by omega) List.nodup_range
    have hb : botM.Nodup := nodup_map_of_inj (fun a b h => by omega) List.nodup_range
    have hp : ([3 * k - 2, 3 * k - 1] : List Nat).Nodup := by simp; omega
    simp only [M, List.nodup_append]
    refine ⟨⟨ht, hb, ?_⟩, hp, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [topM, botM, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨j1, hj1, rfl⟩; rcases hb with ⟨j2, hj2, heq⟩; omega
    · intro a ha b hb hab; subst hab
      simp only [topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rcases hb with h | h <;> omega
  have hlt : ∀ j ∈ M, j < G.edges.length := by
    intro j hj
    rw [doublePendantGraph_edges_length]
    simp only [M, topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl) <;> omega
  -- Characterize endpoints of every edge index in `M`!
  have hend : ∀ (j : Nat) (hj_mem : j ∈ M) (hj : j < G.edges.length),
      (∃ i < m - 1, j = k + (2 * i + 1) ∧ G.edges[j] = (4 * i + 2, 4 * i + 4)) ∨
      (∃ i < m, j = (2 * k - 1) + 2 * i ∧ G.edges[j] = (4 * i + 1, 4 * i + 3)) ∨
      (j = 3 * k - 2 ∧ G.edges[j] = (0, 4 * m)) ∨
      (j = 3 * k - 1 ∧ G.edges[j] = (4 * m - 2, 4 * m + 1)) := by
    intro j hj_mem hj
    simp only [M, topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
    rcases hj_mem with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl)
    · left; refine ⟨i, hi, rfl, ?_⟩
      have h := doublePendantGraph_edge_topRail hk hrh (i := 2 * i + 1) (by omega)
      simpa [G, show 2 * (2 * i + 1) = 4 * i + 2 by omega, show 2 * (2 * i + 1) + 2 = 4 * i + 4 by omega] using h
    · right; left; refine ⟨i, hi, rfl, ?_⟩
      have h := doublePendantGraph_edge_botRail hk hrh (i := 2 * i) (by omega)
      simpa [G, show 2 * (2 * i) + 1 = 4 * i + 1 by omega, show 2 * (2 * i) + 3 = 4 * i + 3 by omega] using h
    · right; right; left; refine ⟨rfl, ?_⟩
      have h := doublePendantGraph_edge_leftPend hk hrh
      simpa [G, k, show 2 * (2 * m) = 4 * m by omega] using h
    · right; right; right; refine ⟨rfl, ?_⟩
      have h := doublePendantGraph_edge_rightPend hk hrh
      simpa [G, k, show 2 * (2 * m - 1) = 4 * m - 2 by omega, show 2 * (2 * m) + 1 = 4 * m + 1 by omega] using h
  refine ⟨M, ⟨hnd, hlt, ?_⟩, hlen⟩
  intro j1 hj1 j2 hj2 hne h1 h2
  rcases hend j1 hj1 h1 with ⟨i1, hi1, rfl, he1⟩ | ⟨i1, hi1, rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
  rcases hend j2 hj2 h2 with ⟨i2, hi2, rfl, he2⟩ | ⟨i2, hi2, rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
  first | exact (hne rfl).elim | (rw [he1, he2]; dsimp; exact ⟨by omega, by omega, by omega, by omega⟩)

/-- Explicit perfect matching of size `2 * m + 2` in `doublePendantOppGraph (2 * m + 1)` (`m ≥ 1`). -/
theorem doublePendantOppGraph_odd_perfect_matching (m : Nat) (hm : 1 ≤ m) :
    ∃ M : List Nat, (doublePendantOppGraph (2 * m + 1)).IsMatching M ∧ M.length = 2 * m + 2 := by
  let k := 2 * m + 1
  have hk : 1 ≤ k := by omega
  have hrh : 2 * k - 1 < 2 * k := by omega
  have hGeq : doublePendantOppGraph (2 * m + 1) = doublePendantGraph k (2 * k - 1) hk hrh := by
    simp [doublePendantOppGraph, hk, k]
  rw [hGeq]
  let G := doublePendantGraph k (2 * k - 1) hk hrh
  let topM := (List.range m).map (fun j => k + (2 * j + 1))
  let botM := (List.range m).map (fun j => (2 * k - 1) + 2 * j)
  let M := topM ++ botM ++ [3 * k - 2, 3 * k - 1]
  have hlen : M.length = 2 * m + 2 := by
    simp only [M, topM, botM, List.length_append, List.length_map, List.length_range,
               List.length_cons, List.length_nil]
    omega
  have hnd : M.Nodup := by
    have ht : topM.Nodup := nodup_map_of_inj (fun a b h => by omega) List.nodup_range
    have hb : botM.Nodup := nodup_map_of_inj (fun a b h => by omega) List.nodup_range
    have hp : ([3 * k - 2, 3 * k - 1] : List Nat).Nodup := by simp; omega
    simp only [M, List.nodup_append]
    refine ⟨⟨ht, hb, ?_⟩, hp, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [topM, botM, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨j1, hj1, rfl⟩; rcases hb with ⟨j2, hj2, heq⟩; omega
    · intro a ha b hb hab; subst hab
      simp only [topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rcases hb with h | h <;> omega
  have hlt : ∀ j ∈ M, j < G.edges.length := by
    intro j hj
    rw [doublePendantGraph_edges_length]
    simp only [M, topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl) <;> omega
  have hend : ∀ (j : Nat) (hj_mem : j ∈ M) (hj : j < G.edges.length),
      (∃ i < m, j = k + (2 * i + 1) ∧ G.edges[j] = (4 * i + 2, 4 * i + 4)) ∨
      (∃ i < m, j = (2 * k - 1) + 2 * i ∧ G.edges[j] = (4 * i + 1, 4 * i + 3)) ∨
      (j = 3 * k - 2 ∧ G.edges[j] = (0, 4 * m + 2)) ∨
      (j = 3 * k - 1 ∧ G.edges[j] = (4 * m + 1, 4 * m + 3)) := by
    intro j hj_mem hj
    simp only [M, topM, botM, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hj_mem
    rcases hj_mem with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl)
    · left; refine ⟨i, hi, rfl, ?_⟩
      have h := doublePendantGraph_edge_topRail hk hrh (i := 2 * i + 1) (by omega)
      simpa [G, show 2 * (2 * i + 1) = 4 * i + 2 by omega, show 2 * (2 * i + 1) + 2 = 4 * i + 4 by omega] using h
    · right; left; refine ⟨i, hi, rfl, ?_⟩
      have h := doublePendantGraph_edge_botRail hk hrh (i := 2 * i) (by omega)
      simpa [G, show 2 * (2 * i) + 1 = 4 * i + 1 by omega, show 2 * (2 * i) + 3 = 4 * i + 3 by omega] using h
    · right; right; left; refine ⟨rfl, ?_⟩
      have h := doublePendantGraph_edge_leftPend hk hrh
      simpa [G, k, show 2 * (2 * m + 1) = 4 * m + 2 by omega] using h
    · right; right; right; refine ⟨rfl, ?_⟩
      have h := doublePendantGraph_edge_rightPend hk hrh
      simpa [G, k, show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega, show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega] using h
  refine ⟨M, ⟨hnd, hlt, ?_⟩, hlen⟩
  intro j1 hj1 j2 hj2 hne h1 h2
  rcases hend j1 hj1 h1 with ⟨i1, hi1, rfl, he1⟩ | ⟨i1, hi1, rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
  rcases hend j2 hj2 h2 with ⟨i2, hi2, rfl, he2⟩ | ⟨i2, hi2, rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
  first | exact (hne rfl).elim | (rw [he1, he2]; dsimp; exact ⟨by omega, by omega, by omega, by omega⟩)

/-- **Headline Theorem 4A (`double_pendant_even_same_ub`, `r34-circuit-bounds/REPORT.md` §4 Thm 2):**
    For all `m ≥ 1`, `D_same(2*m)` admits a perfect matching of size `2*m + 1` and satisfies
    `B_mon(D_same(2*m)) ≤ 14 * m` (strictly beating `7*(2*m) + 1 = 14*m + 1`). -/
theorem double_pendant_even_same_ub (m : Nat) (hm : 1 ≤ m) :
    MonUB (D_same (2 * m)) (14 * m) := by
  rcases doublePendantSameGraph_even_perfect_matching m hm with ⟨M, hM, hlen⟩
  have hk : 1 ≤ 2 * m := by omega
  have hn : (doublePendantSameGraph (2 * m)).n = 4 * m + 2 := by
    simp [doublePendantSameGraph, hk, doublePendantGraph]; omega
  have he : (doublePendantSameGraph (2 * m)).edges.length = 6 * m := by
    have hGeq : doublePendantSameGraph (2 * m) = doublePendantGraph (2 * m) (2 * (2 * m - 1)) hk (by omega) := by
      simp [doublePendantSameGraph, hk]
    rw [hGeq, doublePendantGraph_edges_length]; omega
  have hub := protectedFn_monUB_of_matching (G := doublePendantSameGraph (2 * m)) (by omega) hM
  apply monUB_mono hub
  rw [hn, he, hlen]; omega

/-- **Headline Theorem 4B (`double_pendant_odd_opp_ub`, `r34-circuit-bounds/REPORT.md` §4 Thm 2):**
    For all `m ≥ 1`, `D_opp(2*m + 1)` admits a perfect matching of size `2*m + 2` and satisfies
    `B_mon(D_opp(2*m + 1)) ≤ 14 * m + 7` (strictly beating `7*(2*m + 1) + 1 = 14*m + 8`). -/
theorem double_pendant_odd_opp_ub (m : Nat) (hm : 1 ≤ m) :
    MonUB (D_opp (2 * m + 1)) (14 * m + 7) := by
  rcases doublePendantOppGraph_odd_perfect_matching m hm with ⟨M, hM, hlen⟩
  have hk : 1 ≤ 2 * m + 1 := by omega
  have hn : (doublePendantOppGraph (2 * m + 1)).n = 4 * m + 4 := by
    simp [doublePendantOppGraph, hk, doublePendantGraph]; omega
  have he : (doublePendantOppGraph (2 * m + 1)).edges.length = 6 * m + 3 := by
    have hGeq : doublePendantOppGraph (2 * m + 1) = doublePendantGraph (2 * m + 1) (2 * (2 * m + 1) - 1) hk (by omega) := by
      simp [doublePendantOppGraph, hk]
    rw [hGeq, doublePendantGraph_edges_length]; omega
  have hub := protectedFn_monUB_of_matching (G := doublePendantOppGraph (2 * m + 1)) (by omega) hM
  apply monUB_mono hub
  rw [hn, he, hlen]; omega

/-- Exact matching numbers for the balanced parity cases: `ν(D_same(2m)) = 2m + 1`, `ν(D_opp(2m+1)) = 2m + 2`. -/
theorem double_pendant_balanced_nu (m : Nat) (hm : 1 ≤ m) :
    (doublePendantSameGraph (2 * m)).nu = 2 * m + 1 ∧
    (doublePendantOppGraph (2 * m + 1)).nu = 2 * m + 2 := by
  constructor
  · rcases doublePendantSameGraph_even_perfect_matching m hm with ⟨M, hM, hlen⟩
    have hn : (doublePendantSameGraph (2 * m)).n = 4 * m + 2 := by
      simp [doublePendantSameGraph, show 1 ≤ 2 * m by omega, doublePendantGraph]; omega
    rw [nu_eq_of_half hM (by omega), hlen]
  · rcases doublePendantOppGraph_odd_perfect_matching m hm with ⟨M, hM, hlen⟩
    have hn : (doublePendantOppGraph (2 * m + 1)).n = 4 * m + 4 := by
      simp [doublePendantOppGraph, show 1 ≤ 2 * m + 1 by omega, doublePendantGraph]; omega
    rw [nu_eq_of_half hM (by omega), hlen]

end FcKernel
