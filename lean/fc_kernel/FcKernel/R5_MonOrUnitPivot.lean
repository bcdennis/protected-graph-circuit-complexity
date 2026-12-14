/-
  FcKernel/R5_MonOrUnitPivot.lean
  Pure Lean 4.36.0 formalization (Init/Std only, ZERO sorry, ZERO admit, ZERO axiom,
  ZERO native_decide / Lean.ofReduceBool) of Deliverable 4:

    **Round 5 Atomic Monotone Rule `MON_OR_UNIT_PIVOT` Soundness Theorem**
    (`mon_or_unit_pivot_sound` and normalized-CNF wrapper `cnf_mon_or_unit_pivot_sound`).

  Source proof specification:
    - `round5/r5_q3/MON_OR_UNIT_PIVOT_PROOF.md`
    - `round5/r5_q3/verify_cert_v5_mon_pivot.py` (lines 443–474)
-/

import FcKernel.PriorTrackLemmas
import FcKernel.Q3Cover19Rules

namespace FcKernel

open Classical

/-! ============================================================================
    SECTION 1: Monotone Circuit Re-indexing, Elimination, Absorption & Chokes
    ============================================================================ -/

theorem moveToFront_mon {α : Type} {C : Circuit α} (hmon : C.IsMonotone)
    {g : Nat} (hg : g < C.size) :
    (moveToFront C g).IsMonotone := by
  refine ⟨fun k hk => ?_, hmon.2⟩
  exact hmon.1 (mtfBwd g k) (mtfBwd_lt hg hk)

theorem moveToFront_isMinMon {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {g : Nat} (hg : g < C.size)
    (hfirst : (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0) :
    IsMinMonCircuit (moveToFront C g) f :=
  ⟨moveToFront_wf hmin.1 hg hfirst,
   moveToFront_mon hmin.2.1 hg,
   (moveToFront_eval hmin.1 hg hfirst).trans hmin.2.2.1,
   fun D hDwf hDmon hDev => hmin.2.2.2 D hDwf hDmon hDev⟩

/-- Helper: Pass 1 of monotone two-pass compression (inlining `Pconst` constant gates and
    `Pextra` dead-code gates top-down while preserving `IsMonotone` and `Pfront`). -/
theorem mon_compress_const_extra_pass1 {α : Type} :
    ∀ (k : Nat) (D : Circuit α) (Pconst Pfront Pextra : Nat → Bool),
      D.WellFormed → D.IsMonotone →
      countTrue (fun i => Pconst i || Pextra i) D.size = k →
      (∀ i < D.size, Pconst i = true → Pfront i = false ∧ Pextra i = false) →
      (∀ i < D.size, Pfront i = true → Pextra i = false) →
      (∀ i < D.size, Pconst i = true → ∃ b : Bool, ∀ env, D.evalGate env i = b) →
      (∀ i < D.size, Pfront i = true →
        ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ (∀ j, r.wire = .gate j → Pextra j = false) ∧
          ∀ env, D.evalGate env i = D.evalLit env r) →
      (∀ i < D.size, Pextra i = true →
        D.out.wire ≠ .gate i ∧
        ∀ j < D.size, (D.gate j).usesWire (.gate i) → Pconst j = true ∨ Pextra j = true) →
      ∃ (D' : Circuit α) (Pfront' : Nat → Bool),
        D'.WellFormed ∧ D'.IsMonotone ∧ D'.eval = D.eval ∧ D'.size + k = D.size ∧
        countTrue Pfront' D'.size = countTrue Pfront D.size ∧
        ∀ i < D'.size, Pfront' i = true →
          ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ ∀ env, D'.evalGate env i = D'.evalLit env r := by
  intro k
  induction k with
  | zero =>
    intro D _ Pfront _ hwf hmon _ _ _ _ hfront _
    exact ⟨D, Pfront, hwf, hmon, rfl, Nat.add_zero D.size, rfl,
      fun i hi hf => let ⟨r, hlt, hneg, _, hev⟩ := hfront i hi hf; ⟨r, hlt, hneg, hev⟩⟩
  | succ k ih =>
    intro D Pconst Pfront Pextra hwf hmon hcnt hdis1 hdis2 hconst hfront hextra
    let P : Nat → Bool := fun i => Pconst i || Pextra i
    have hpos : 0 < countTrue P D.size := by
      change 0 < countTrue (fun i => Pconst i || Pextra i) D.size; omega
    have hex_max : ∀ n, 0 < countTrue P n →
        ∃ m < n, P m = true ∧ ∀ j, m < j → j < n → P j = false := by
      intro n
      induction n with
      | zero => intro h; simp [countTrue] at h
      | succ t iht =>
        intro h
        cases hPt : P t
        · simp [countTrue, hPt] at h
          rcases iht h with ⟨m, hm, hPm, hmax⟩
          refine ⟨m, Nat.lt_trans hm (Nat.lt_succ_self t), hPm, fun j hmj hjt => ?_⟩
          by_cases hje : j = t
          · rw [hje]; exact hPt
          · exact hmax j hmj (by omega)
        · exact ⟨t, Nat.lt_succ_self t, hPt, fun j htj hjt => by omega⟩
    rcases hex_max D.size hpos with ⟨m, hm_lt, hPm, hm_max⟩
    have hPm_not_front : Pfront m = false := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        cases hf : Pfront m
        · rfl
        · exact absurd he (by rw [hdis2 m hm_lt hf]; decide)
      · exact (hdis1 m hm_lt hc).1
    have hstep : ∃ b : Bool,
        (Pconst m = true → ∀ env, D.evalGate env m = b) ∧
        (Pextra m = true → b = false ∧ D.out.wire ≠ .gate m ∧ ∀ j < D.size, ¬ (D.gate j).usesWire (.gate m)) := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hextra m hm_lt he with ⟨hno_o, hcons⟩
        refine ⟨false, fun h => by simp at h, fun _ => ⟨rfl, hno_o, fun j hj huse => ?_⟩⟩
        have hmj : m < j := by
          have ⟨hl, hr⟩ := hwf.1 j hj
          rcases huse with h | h
          · rw [h] at hl; exact hl
          · rw [h] at hr; exact hr
        have hPj := hm_max j hmj hj
        rcases hcons j hj huse with h1 | h2
        · simp [P, h1] at hPj
        · simp [P, h2] at hPj
      · have he : Pextra m = false := (hdis1 m hm_lt hc).2
        rcases hconst m hm_lt hc with ⟨b, hb⟩
        exact ⟨b, fun _ => hb, fun h => by simp [he] at h⟩
    rcases hstep with ⟨b, hcm_ev, hem_un⟩
    let D1 := inlineGate D m (Lit.const b)
    have hD1wf : D1.WellFormed := inlineGate_wf hwf hm_lt trivial
    have hD1mon : D1.IsMonotone := inlineGate_mon hmon hm_lt rfl
    have hD1ev : D1.eval = D.eval := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hem_un he with ⟨rfl, hno_o, hno_g⟩
        exact inlineGate_eval_unused hwf hm_lt hno_g hno_o
      · exact inlineGate_eval hwf hm_lt trivial (fun env => by rw [hcm_ev hc env, Circuit.evalLit_const])
    have hD1sz : D1.size = D.size - 1 := rfl
    have hD1_evalGate : ∀ env i (hi : i < D1.size),
        D1.evalGate env i = D.evalGate env (shiftUp m i) := by
      intro env i hi
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hem_un he with ⟨rfl, _, hno_g⟩
        exact inlineGate_evalGate_unused hwf hm_lt hno_g env i hi
      · exact inlineGate_evalGate hwf hm_lt (r := Lit.const b) trivial env
          (by rw [hcm_ev hc env, Circuit.evalLit_const]) i hi
    let Pconst' : Nat → Bool := fun i => Pconst (shiftUp m i)
    let Pfront' : Nat → Bool := fun i => Pfront (shiftUp m i)
    let Pextra' : Nat → Bool := fun i => Pextra (shiftUp m i)
    have hcnt' : countTrue (fun i => Pconst' i || Pextra' i) D1.size = k := by
      have hsum := countTrue_shiftUp_eq P hm_lt
      rw [hPm] at hsum
      have heq : (fun i => Pconst' i || Pextra' i) = fun i => P (shiftUp m i) := rfl
      rw [hD1sz, heq]
      change countTrue P D.size = k + 1 at hcnt
      simp only [ite_true] at hsum
      omega
    have hfcnt' : countTrue Pfront' D1.size = countTrue Pfront D.size := by
      have hsum := countTrue_shiftUp_eq Pfront hm_lt
      rw [hPm_not_front] at hsum
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hsum
      exact hsum
    have hdis1' : ∀ i < D1.size, Pconst' i = true → Pfront' i = false ∧ Pextra' i = false :=
      fun i hi hc => hdis1 (shiftUp m i) (shiftUp_lt_size hm_lt hi) hc
    have hdis2' : ∀ i < D1.size, Pfront' i = true → Pextra' i = false :=
      fun i hi hf => hdis2 (shiftUp m i) (shiftUp_lt_size hm_lt hi) hf
    have hconst' : ∀ i < D1.size, Pconst' i = true → ∃ c : Bool, ∀ env, D1.evalGate env i = c := by
      intro i hi hc
      rcases hconst (shiftUp m i) (shiftUp_lt_size hm_lt hi) hc with ⟨c, hce⟩
      exact ⟨c, fun env => by rw [hD1_evalGate env i hi, hce env]⟩
    have hinline_ne : ∀ (l : Lit α) (i : Nat), (inlineLit m (Lit.const b) l).wire = .gate i →
        l.wire = .gate (shiftUp m i) := by
      intro l i hl
      cases hw : l.wire with
      | const _ => simp [inlineLit, hw] at hl
      | var _ => simp [inlineLit, hw] at hl
      | gate u =>
        by_cases hum : u = m
        · simp [inlineLit, hw, hum, Lit.flip, Lit.const] at hl
        · simp [inlineLit, hw, hum] at hl
          rw [← hl, shiftUp_shiftDown hum]
    have hfront' : ∀ i < D1.size, Pfront' i = true →
        ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ (∀ j, r.wire = .gate j → Pextra' j = false) ∧
          ∀ env, D1.evalGate env i = D1.evalLit env r := by
      intro i hi hf
      rcases hfront (shiftUp m i) (shiftUp_lt_size hm_lt hi) hf with ⟨r0, hr0_lt, hr0_neg, hr0_ne, hr0_ev⟩
      refine ⟨inlineLit m (Lit.const b) r0, inlineLit_lt (r := Lit.const b) trivial hr0_lt,
              inlineLit_neg_false rfl hr0_neg, ?_, fun env => ?_⟩
      · intro j hj
        exact hr0_ne (shiftUp m j) (hinline_ne r0 j hj)
      · rw [hD1_evalGate env i hi, hr0_ev env]
        cases hw : r0.wire with
        | const _ => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | var _ => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | gate j =>
          rw [hw] at hr0_lt
          by_cases hjm : j = m
          · rcases hjm with rfl
            simp only [inlineLit, hw, ite_true, Lit.flip, Circuit.evalLit, Circuit.evalWire]
            cases hc : Pconst j
            · have he : Pextra j = true := by simp [P, hc] at hPm; exact hPm
              exact absurd he (by rw [hr0_ne j hw]; decide)
            · rw [hcm_ev hc env]; simp [Lit.const]
          · simp only [inlineLit, hw, hjm, ite_false, Circuit.evalLit, Circuit.evalWire]
            have hlt' : shiftDown m j < i := shiftDown_lt_of_lt_shiftUp hjm hr0_lt
            rw [hD1_evalGate env (shiftDown m j) (Nat.lt_trans hlt' hi), shiftUp_shiftDown hjm]
    have hextra' : ∀ i < D1.size, Pextra' i = true →
        D1.out.wire ≠ .gate i ∧
        ∀ j < D1.size, (D1.gate j).usesWire (.gate i) → Pconst' j = true ∨ Pextra' j = true := by
      intro i hi he
      rcases hextra (shiftUp m i) (shiftUp_lt_size hm_lt hi) he with ⟨hno_o, hcons⟩
      constructor
      · intro ho
        exact hno_o (hinline_ne D.out i ho)
      · intro j hj huse
        rcases huse with hl | hr
        · exact hcons (shiftUp m j) (shiftUp_lt_size hm_lt hj) (Or.inl (hinline_ne _ i hl))
        · exact hcons (shiftUp m j) (shiftUp_lt_size hm_lt hj) (Or.inr (hinline_ne _ i hr))
    rcases ih D1 Pconst' Pfront' Pextra' hD1wf hD1mon hcnt' hdis1' hdis2' hconst' hfront' hextra'
      with ⟨D', Pf', hD'wf, hD'mon, hD'ev, hD'sz, hD'fcnt, hD'fr⟩
    exact ⟨D', Pf', hD'wf, hD'mon, hD'ev.trans hD1ev, by omega, by omega, hD'fr⟩

/-- **Monotone `deadUnder` + Extra Dead-Code Gate Lower Bound:**
    If `extra` marks gates outside `deadUnder C σ` whose consumers all lie in `constUnder C σ ∪ extra`,
    then `k + |deadUnder C σ| + |extra| ≤ C.size` whenever `MonLB (restrictPartial f σ) k`. -/
theorem mon_deadUnder_plus_extra_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hmon : C.IsMonotone) (hev : C.eval = f) (σ : α → Option Bool) {k : Nat}
    (hlb : MonLB (restrictPartial f σ) k)
    (extra : Nat → Bool)
    (hdis : ∀ i < C.size, extra i = true → deadUnder C σ i = false)
    (hextra : ∀ i < C.size, extra i = true →
      C.out.wire ≠ .gate i ∧
      ∀ j < C.size, (C.gate j).usesWire (.gate i) → constUnder C σ j = true ∨ extra j = true) :
    k + countTrue (deadUnder C σ) C.size + countTrue extra C.size ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDmon : D.IsMonotone := C.substPartial_mon hmon σ
  have hDev : D.eval = restrictPartial f σ := by rw [C.substPartial_eval hwf σ, hev]
  have hdis1 : ∀ i < D.size, constUnder C σ i = true → frontierUnder C σ i = false ∧ extra i = false := by
    intro i hi hc
    refine ⟨by simp [frontierUnder, hc], ?_⟩
    cases he : extra i
    · rfl
    · have hd := hdis i hi he; simp [deadUnder, hc] at hd
  have hdis2 : ∀ i < D.size, frontierUnder C σ i = true → extra i = false := by
    intro i hi hf
    cases he : extra i
    · rfl
    · have hd := hdis i hi he; simp [deadUnder, hf] at hd
  have hconst : ∀ i < D.size, constUnder C σ i = true → ∃ b : Bool, ∀ env, D.evalGate env i = b := by
    intro i hi hc
    rw [constUnder_iff] at hc
    rcases hc with ⟨b, hb⟩
    exact ⟨b, fun env => by rw [C.substPartial_evalGate hwf σ env i hi, hb env]⟩
  have hfront : ∀ i < D.size, frontierUnder C σ i = true →
      ∃ r : Lit α, r.wire.lt i ∧ r.neg = false ∧ (∀ j, r.wire = .gate j → extra j = false) ∧
        ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hf
    have ⟨hl_lt, hr_lt⟩ := hDwf.1 i hi
    have ⟨hln, hrn⟩ := hmon.1 i hi
    have hnotc : constUnder C σ i = false := by
      simp only [frontierUnder, Bool.and_eq_true, Bool.not_eq_true'] at hf; exact hf.1
    have hlr : wireConstUnder C σ (C.gate i).lhs.wire = true ∨
               wireConstUnder C σ (C.gate i).rhs.wire = true := by
      simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hf; exact hf.2
    have hno_extra_in : ∀ (w : Wire α), (C.gate i).usesWire w → ∀ j, w = .gate j → extra j = false := by
      intro w huse j hw
      cases he : extra j
      · rfl
      · exfalso
        have hj_lt : j < C.size := by
          have ⟨hlC, hrC⟩ := hwf.1 i hi
          rcases huse with h | h
          · rw [hw] at h; rw [h] at hlC; exact Nat.lt_trans hlC hi
          · rw [hw] at h; rw [h] at hrC; exact Nat.lt_trans hrC hi
        have hcons := (hextra j hj_lt he).2 i hi (hw ▸ huse)
        rcases hcons with hc | hei
        · rw [hc] at hnotc; cases hnotc
        · rw [hdis2 i hi hf] at hei; cases hei
    have hDwire_eq : ∀ (w : Wire α) (j : Nat), w.substPartial σ = .gate j → w = .gate j := by
      intro w j hw
      cases w with
      | const _ => simp [Wire.substPartial] at hw
      | var x => simp only [Wire.substPartial] at hw; cases hσ : σ x <;> simp [hσ] at hw
      | gate u => exact hw
    rcases hlr with hwl | hwr
    · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
      cases hctrl : (bl == (C.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).rhs, hr_lt, hrn, ?_, fun env => ?_⟩
        · intro j hj; exact hno_extra_in _ (Or.inr rfl) j (hDwire_eq _ j hj)
        · rw [Circuit.evalGate_eq hDwf env hi]
          have hlD : D.evalLit env (D.gate i).lhs = bl := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial,
                       hln, Bool.xor_false]
            rw [← hbl env]
            have ⟨hlC, _⟩ := hwf.1 i hi
            cases hw : (C.gate i).lhs.wire with
            | const _ => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hlC; simp only [Wire.substPartial, Circuit.evalWire]
              exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hi)
          rw [hlD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]; cases hop : (C.gate i).op <;> cases bl <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, rfl, (fun _ h => by cases h), fun env => ?_⟩
        rw [C.substPartial_evalGate hwf σ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, hbl env, hln, Bool.xor_false]
        cases hop : (C.gate i).op <;> cases bl <;> simp_all [GateOp.ctrlVal, GateOp.eval]
    · rcases wireConstUnder_iff_eval_const σ _ hwr with ⟨br, hbr⟩
      cases hctrl : (br == (C.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).lhs, hl_lt, hln, ?_, fun env => ?_⟩
        · intro j hj; exact hno_extra_in _ (Or.inl rfl) j (hDwire_eq _ j hj)
        · rw [Circuit.evalGate_eq hDwf env hi]
          have hrD : D.evalLit env (D.gate i).rhs = br := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial,
                       hrn, Bool.xor_false]
            rw [← hbr env]
            have ⟨_, hrC⟩ := hwf.1 i hi
            cases hw : (C.gate i).rhs.wire with
            | const _ => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hrC; simp only [Wire.substPartial, Circuit.evalWire]
              exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hi)
          rw [hrD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]; cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, rfl, (fun _ h => by cases h), fun env => ?_⟩
        rw [C.substPartial_evalGate hwf σ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, hbr env, hrn, Bool.xor_false]
        cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  have hextraD : ∀ i < D.size, extra i = true →
      D.out.wire ≠ .gate i ∧
      ∀ j < D.size, (D.gate j).usesWire (.gate i) → constUnder C σ j = true ∨ extra j = true := by
    intro i hi he
    rcases hextra i hi he with ⟨hno_o, hcons⟩
    have hDwire_eq : ∀ (w : Wire α), w.substPartial σ = .gate i → w = .gate i := by
      intro w hw; cases w with
      | const _ => simp [Wire.substPartial] at hw
      | var x => simp only [Wire.substPartial] at hw; cases hσ : σ x <;> simp [hσ] at hw
      | gate u => exact hw
    refine ⟨fun ho => hno_o (hDwire_eq C.out.wire ho), fun j hj huse => ?_⟩
    rcases huse with hl | hr
    · exact hcons j hj (Or.inl (hDwire_eq _ hl))
    · exact hcons j hj (Or.inr (hDwire_eq _ hr))
  rcases mon_compress_const_extra_pass1 (countTrue (fun i => constUnder C σ i || extra i) D.size)
      D (constUnder C σ) (frontierUnder C σ) extra hDwf hDmon rfl hdis1 hdis2 hconst hfront hextraD
    with ⟨D1, Pf1, hD1wf, hD1mon, hD1ev, hD1sz, hD1fcnt, hD1fr⟩
  rcases mon_compress_of_reducible (countTrue Pf1 D1.size) D1 Pf1 hD1wf hD1mon rfl hD1fr
    with ⟨D2, hD2wf, hD2mon, hD2ev, hD2sz⟩
  have hge := hlb D2 hD2wf hD2mon (by rw [hD2ev, hD1ev, hDev])
  have hsplit1 : ∀ n, n ≤ C.size →
      countTrue (fun i => constUnder C σ i || extra i) n =
      countTrue (constUnder C σ) n + countTrue extra n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; simp only [countTrue, ih (by omega)]
      by_cases hc : constUnder C σ m = true
      · have he : extra m = false := (hdis1 m (show m < D.size by simp only [D, Circuit.substPartial]; omega) hc).2
        simp [hc, he]; omega
      · have hcf : constUnder C σ m = false := by cases h : constUnder C σ m <;> simp_all
        by_cases he : extra m = true
        · simp [hcf, he]; omega
        · have hef : extra m = false := by cases h : extra m <;> simp_all
          simp [hcf, hef]
  have hsplit2 : ∀ n, n ≤ C.size →
      countTrue (deadUnder C σ) n =
      countTrue (constUnder C σ) n + countTrue (frontierUnder C σ) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; simp only [countTrue, deadUnder, ih (by omega)]
      by_cases hc : constUnder C σ m = true
      · have hf : frontierUnder C σ m = false := (hdis1 m (show m < D.size by simp only [D, Circuit.substPartial]; omega) hc).1
        simp [hc, hf]; omega
      · have hcf : constUnder C σ m = false := by cases h : constUnder C σ m <;> simp_all
        by_cases hf : frontierUnder C σ m = true
        · simp [hcf, hf]; omega
        · have hff : frontierUnder C σ m = false := by cases h : frontierUnder C σ m <;> simp_all
          simp [hcf, hff]
  have h1 := hsplit1 C.size (Nat.le_refl C.size)
  have h2 := hsplit2 C.size (Nat.le_refl C.size)
  have hDsz : D.size = C.size := rfl
  rw [hDsz] at hD1sz hD1fcnt
  have hle_Pf1 := countTrue_le Pf1 D1.size
  omega

/-- **Monotone `deadUnder` + 1 Extra Semantically Reducible Gate Lower Bound:**
    If `d < C.size` is outside `deadUnder C σ` yet evaluates under `σ` to an earlier positive wire `r`,
    then `k + |deadUnder C σ| + 1 ≤ C.size`. -/
theorem mon_deadUnder_plus_one_red_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hmon : C.IsMonotone) (hev : C.eval = f) (σ : α → Option Bool) {k : Nat}
    (hlb : MonLB (restrictPartial f σ) k)
    {d : Nat} (hd_lt : d < C.size) (hd_nd : deadUnder C σ d = false)
    {r : Lit α} (hr_lt : r.wire.lt d) (hr_neg : r.neg = false)
    (hr_ev : ∀ env, C.evalGate (applyPartial σ env) d = C.evalLit (applyPartial σ env) r) :
    k + countTrue (deadUnder C σ) C.size + 1 ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDmon : D.IsMonotone := C.substPartial_mon hmon σ
  have hDev : D.eval = restrictPartial f σ := by rw [C.substPartial_eval hwf σ, hev]
  let R : Nat → Bool := fun i => deadUnder C σ i || (i == d)
  have hred : ∀ i < D.size, R i = true →
      ∃ r' : Lit α, r'.wire.lt i ∧ r'.neg = false ∧ ∀ env, D.evalGate env i = D.evalLit env r' := by
    intro i hi hRi
    simp only [R, Bool.or_eq_true, beq_iff_eq] at hRi
    rcases hRi with hdead | hid
    · have hiC : i < C.size := hi
      have ⟨hln, hrn⟩ := hmon.1 i hiC
      simp only [deadUnder, Bool.or_eq_true] at hdead
      rcases hdead with hconst | hfront
      · rw [constUnder_iff] at hconst; rcases hconst with ⟨b, hb⟩
        exact ⟨Lit.const b, trivial, rfl, fun env => by
          rw [C.substPartial_evalGate hwf σ env i hiC, hb env, Circuit.evalLit_const]⟩
      · simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hfront
        have ⟨hl_lt, hr_lt'⟩ := hDwf.1 i hi
        rcases hfront.2 with hwl | hwr
        · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
          cases hctrl : (bl == (C.gate i).op.ctrlVal)
          · refine ⟨(D.gate i).rhs, hr_lt', hrn, fun env => ?_⟩
            rw [Circuit.evalGate_eq hDwf env hi]
            have hlD : D.evalLit env (D.gate i).lhs = bl := by
              simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial,
                         hln, Bool.xor_false]
              rw [← hbl env]; have ⟨hlC, _⟩ := hwf.1 i hiC
              cases hw : (C.gate i).lhs.wire with
              | const _ => rfl
              | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
              | gate j => rw [hw] at hlC; exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hiC)
            rw [hlD]; have hDop : (D.gate i).op = (C.gate i).op := rfl
            rw [hDop]; cases hop : (C.gate i).op <;> cases bl <;> simp_all [GateOp.ctrlVal, GateOp.eval]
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
              rw [← hbr env]; have ⟨_, hrC⟩ := hwf.1 i hiC
              cases hw : (C.gate i).rhs.wire with
              | const _ => rfl
              | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
              | gate j => rw [hw] at hrC; exact C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hiC)
            rw [hrD]; have hDop : (D.gate i).op = (C.gate i).op := rfl
            rw [hDop]; cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
          · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, rfl, fun env => ?_⟩
            rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
            simp only [Circuit.evalLit, hbr env, hrn, Bool.xor_false]
            cases hop : (C.gate i).op <;> cases br <;> simp_all [GateOp.ctrlVal, GateOp.eval]
    · subst hid
      refine ⟨r.substPartial σ, ?_, hr_neg, fun env => ?_⟩
      · dsimp only [Lit.substPartial]
        cases hw : r.wire with
        | const _ => trivial
        | var x => dsimp only [Wire.substPartial]; cases σ x <;> trivial
        | gate j => rw [hw] at hr_lt; exact hr_lt
      · rw [C.substPartial_evalGate hwf σ env i hd_lt, hr_ev env]
        simp only [Circuit.evalLit, Lit.substPartial, hr_neg, Bool.xor_false]
        cases hw : r.wire with
        | const _ => rfl
        | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
        | gate j =>
          rw [hw] at hr_lt; simp only [Wire.substPartial, Circuit.evalWire]
          exact (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hr_lt hd_lt)).symm
  have hcnt : countTrue R D.size = countTrue (deadUnder C σ) C.size + 1 := by
    have haux : ∀ n, countTrue R n = countTrue (deadUnder C σ) n + (if d < n then 1 else 0) := by
      intro n; induction n with
      | zero => simp [countTrue]
      | succ m ih =>
        simp only [countTrue, R, ih]
        by_cases hmd : m = d
        · subst hmd; simp [hd_nd]
        · have hne : (m == d) = false := beq_false_of_ne hmd
          have hlt_iff : (d < m + 1) ↔ (d < m) := by omega
          simp only [hne, Bool.or_false, hlt_iff]; omega
    have := haux C.size
    simp only [hd_lt, ite_true] at this
    exact this
  rcases mon_compress_of_reducible (countTrue R D.size) D R hDwf hDmon rfl hred
    with ⟨D', hD'wf, hD'mon, hD'ev, hD'sz⟩
  have hge := hlb D' hD'wf hD'mon (by rw [hD'ev, hDev])
  have hle := countTrue_le R D.size
  simp only [D, Circuit.substPartial] at hD'sz hcnt hle
  omega

/-- Counting helper: `L.length ≤ countTrue P n` for a nodup list of elements `< n` satisfying `P`. -/
theorem list_length_le_countTrue {P : Nat → Bool} {n : Nat} :
    ∀ {L : List Nat}, L.Nodup → (∀ x ∈ L, x < n ∧ P x = true) → L.length ≤ countTrue P n := by
  intro L
  induction n generalizing L with
  | zero =>
    intro _ hall
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a _ => have := (hall a (List.mem_cons_self ..)).1; omega
  | succ m ih =>
    intro hnd hall
    simp only [countTrue]
    let L' := L.filter (fun x => decide (x ≠ m))
    have hnd' : L'.Nodup := nodup_filter _ hnd
    have hall' : ∀ x ∈ L', x < m ∧ P x = true := by
      intro x hx; rw [List.mem_filter] at hx
      have hxm : x ≠ m := of_decide_eq_true hx.2
      have hx1 := hall x hx.1; exact ⟨by omega, hx1.2⟩
    have hih := ih hnd' hall'
    by_cases hm : m ∈ L
    · have hPm : P m = true := (hall m hm).2
      have hlen : L.length ≤ L'.length + 1 := by
        have haux : ∀ R : List Nat, R.Nodup → R.length ≤ (R.filter (fun x => decide (x ≠ m))).length + 1 := by
          intro R; induction R with
          | nil => intro _; simp
          | cons a r ihr =>
            intro hndR; rw [List.nodup_cons] at hndR
            simp only [List.filter_cons, List.length_cons]
            by_cases ham : a = m
            · subst ham
              have hfilt_eq : r.filter (fun x => decide (x ≠ a)) = r := by
                apply List.filter_eq_self.mpr
                intro x hx; exact decide_eq_true (fun e => hndR.1 (e ▸ hx))
              rw [show decide (a ≠ a) = false by simp, hfilt_eq]; simp
            · simp only [decide_eq_true ham, ite_true, List.length_cons]
              have := ihr hndR.2; omega
        exact haux L hnd
      simp only [hPm, ite_true]; omega
    · have hfilt_eq : L' = L := by
        apply List.filter_eq_self.mpr
        intro x hx; exact decide_eq_true (fun e => hm (e ▸ hx))
      rw [hfilt_eq] at hih; omega

/-- Helper: if `countTrue P n ≤ L.length` and all elements of nodup `L` are `< n` and satisfy `P`,
    then every `x < n` with `P x = true` must lie in `L`! -/
theorem mem_of_countTrue_le_length {P : Nat → Bool} {n : Nat} {L : List Nat}
    (hnd : L.Nodup) (hall : ∀ x ∈ L, x < n ∧ P x = true) (hle : countTrue P n ≤ L.length)
    {x : Nat} (hx : x < n) (hPx : P x = true) : x ∈ L := by
  apply Classical.byContradiction
  intro hnx
  have hle' := list_length_le_countTrue (L := x :: L) (List.nodup_cons.mpr ⟨hnx, hnd⟩) (fun z hz => by
    rw [List.mem_cons] at hz; rcases hz with rfl | hz; exact ⟨hx, hPx⟩; exact hall z hz)
  simp only [List.length_cons] at hle'
  omega

/-- Helper: universal choke-set lemma! If `v_src` can only enter `S ∪ choke`, gates in `S` can only feed
    `S ∪ choke` and never `C.out`, and `e1, e2` agree outside `v_src` AND agree on all gates in `choke`,
    then `e1` and `e2` agree on EVERY gate outside `S` and on `C.eval`! -/
theorem eval_eq_of_choke_set {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (v_src : α) (S choke : Nat → Bool) {e1 e2 : α → Bool}
    (heq_var : ∀ w, w ≠ v_src → e1 w = e2 w)
    (hout_v : C.out.wire ≠ .var v_src)
    (hout_S : ∀ i < C.size, S i = true → C.out.wire ≠ .gate i)
    (hsrc : ∀ j < C.size, (C.gate j).usesWire (.var v_src) → S j = true ∨ choke j = true)
    (hstep : ∀ i < C.size, S i = true → ∀ j < C.size, (C.gate j).usesWire (.gate i) → S j = true ∨ choke j = true)
    (hchoke : ∀ k < C.size, choke k = true → C.evalGate e1 k = C.evalGate e2 k) :
    (∀ k < C.size, S k = false → C.evalGate e1 k = C.evalGate e2 k) ∧ C.eval e1 = C.eval e2 := by
  have hgates : ∀ k < C.size, S k = false → C.evalGate e1 k = C.evalGate e2 k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk hSk
      by_cases hck : choke k = true
      · exact hchoke k hk hck
      · have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w → C.evalWire e1 w = C.evalWire e2 w := by
          intro w hw huse
          cases w with
          | const _ => rfl
          | var z =>
            by_cases hzv : z = v_src
            · subst hzv
              rcases hsrc k hk huse with h1 | h2
              · rw [h1] at hSk; cases hSk
              · exact (hck h2).elim
            · exact heq_var z hzv
          | gate j =>
            have hjk : j < k := hw
            have hj_lt : j < C.size := Nat.lt_trans hjk hk
            cases hSj : S j
            · exact ih j hjk hj_lt hSj
            · rcases hstep j hj_lt hSj k hk huse with h1 | h2
              · rw [h1] at hSk; cases hSk
              · exact (hck h2).elim
        rw [Circuit.evalGate_eq hwf e1 hk, Circuit.evalGate_eq hwf e2 hk]
        have ⟨hl, hr⟩ := hwf.1 k hk
        simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
  refine ⟨hgates, ?_⟩
  simp only [Circuit.eval, Circuit.evalLit]
  congr 1
  have ho := hwf.2
  cases hw : C.out.wire with
  | const _ => rfl
  | var z =>
    by_cases hzv : z = v_src
    · exact (hout_v (hw.trans (congrArg Wire.var hzv))).elim
    · exact heq_var z hzv
  | gate j =>
    rw [hw] at ho
    cases hSj : S j
    · exact hgates j ho hSj
    · exact (hout_S j ho hSj hw).elim

/-- Reflexive-transitive ancestor relation on gates of a circuit. -/
inductive R5Anc {α : Type} (C : Circuit α) : Nat → Nat → Prop
  | refl (a : Nat) : R5Anc C a a
  | step {a b c : Nat} : b < C.size → (C.gate b).usesWire (.gate a) → R5Anc C b c → R5Anc C a c

theorem R5Anc.le {α : Type} {C : Circuit α} (hwf : C.WellFormed) {a c : Nat} (h : R5Anc C a c) :
    a ≤ c := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | @step a b c hb huse _ ih =>
    have ⟨hl, hr⟩ := hwf.1 b hb
    have hab : a < b := by
      rcases huse with h1 | h1
      · rw [h1] at hl; exact hl
      · rw [h1] at hr; exact hr
    omega

theorem R5Anc.unique_consumer {α : Type} {C : Circuit α} {a c v : Nat}
    (h : R5Anc C a c) (hne : a ≠ c)
    (honly : ∀ j < C.size, (C.gate j).usesWire (.gate a) → j = v) :
    R5Anc C v c := by
  cases h with
  | refl _ => exact (hne rfl).elim
  | step hb huse hrest =>
    rw [← honly _ hb huse]; exact hrest

/-- Helper: in a monotone circuit, any gate `k` evaluating to `op (evalWire W1) (evalWire W2)`
    when `k` has inputs `W1, W2` (in either order). -/
theorem mon_evalGate_two_wires {α : Type} {C : Circuit α} (hwf : C.WellFormed) (hmon : C.IsMonotone)
    {k : Nat} (hk : k < C.size) {w1 w2 : Wire α} (hne : w1 ≠ w2)
    (h1 : (C.gate k).usesWire w1) (h2 : (C.gate k).usesWire w2) (env : α → Bool) :
    C.evalGate env k = (C.gate k).op.eval (C.evalWire env w1) (C.evalWire env w2) := by
  rw [Circuit.evalGate_eq hwf env hk]
  have ⟨hln, hrn⟩ := hmon.1 k hk
  simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
  rcases h1 with hl1 | hr1 <;> rcases h2 with hl2 | hr2
  · exact (hne (hl1.symm.trans hl2)).elim
  · rw [hl1, hr2]
  · rw [hr1, hl2]; cases (C.gate k).op <;> cases C.evalWire env w1 <;> cases C.evalWire env w2 <;> rfl
  · exact (hne (hr1.symm.trans hr2)).elim

/-- Helper: extract the other input wire of gate `k` using wire `w`. -/
def otherWire {α : Type} [DecidableEq α] (gt : Gate α) (w : Wire α) : Wire α :=
  if gt.lhs.wire = w then gt.rhs.wire else gt.lhs.wire

theorem otherWire_lt {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) (w : Wire α) : (otherWire (C.gate k) w).lt k := by
  have ⟨hl, hr⟩ := hwf.1 k hk
  unfold otherWire; split <;> assumption

theorem otherWire_uses {α : Type} [DecidableEq α] {gt : Gate α} {w : Wire α} :
    gt.usesWire (otherWire gt w) := by
  unfold otherWire Gate.usesWire; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem otherWire_ne {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) {w : Wire α}
    (_huse : (C.gate k).usesWire w) : otherWire (C.gate k) w ≠ w := by
  have hdis := mon_min_distinct_inputs hmin hk
  unfold otherWire
  by_cases hl : (C.gate k).lhs.wire = w
  · simp only [hl, ite_true]; intro h; exact hdis (hl.trans h.symm)
  · simp only [hl, ite_false]; exact hl

theorem mon_evalGate_with_other {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k : Nat} (hk : k < C.size) {w : Wire α}
    (huse : (C.gate k).usesWire w) (env : α → Bool) :
    C.evalGate env k = (C.gate k).op.eval (C.evalWire env w) (C.evalWire env (otherWire (C.gate k) w)) :=
  mon_evalGate_two_wires hmin.1 hmin.2.1 hk (otherWire_ne hmin hk huse).symm huse otherWire_uses env

/-- Helper: in a minimum monotone circuit, no gate `r` can have inputs `.gate a` and `.gate b` where
    `b` is an OR/AND gate taking `.gate a` (absorption: `a ∧ (a ∨ X) = a`, `a ∨ (a ∨ X) = b`, etc.)! -/
theorem mon_min_no_absorption_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {a b r : Nat}
    (_ha : a < C.size) (hb : b < C.size) (hr : r < C.size)
    (hab : (C.gate b).usesWire (.gate a))
    (hra : (C.gate r).usesWire (.gate a)) (hrb : (C.gate r).usesWire (.gate b)) : False := by
  have ha_lt_b : a < b := by
    have ⟨hl, hr'⟩ := hmin.1.1 b hb
    rcases hab with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
  have hb_lt_r : b < r := by
    have ⟨hl, hr'⟩ := hmin.1.1 r hr
    rcases hrb with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
  have ha_lt_r : a < r := Nat.lt_trans ha_lt_b hb_lt_r
  have hne : (Wire.gate a : Wire α) ≠ .gate b := fun h => by have := Wire.gate.inj h; omega
  cases hop_b : (C.gate b).op <;> cases hop_r : (C.gate r).op
  · -- `b = a ∧ X`, `r = a ∧ b = b`!
    apply mon_min_no_reducible_gate hmin hr (r := Lit.gate b false) hb_lt_r rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr hne hra hrb env, hop_r]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [mon_evalGate_with_other hmin hb hab env, hop_b]
    simp only [Circuit.evalWire]
    cases C.evalGate env a <;> cases C.evalWire env (otherWire (C.gate b) (.gate a)) <;> rfl
  · -- `b = a ∧ X`, `r = a ∨ b = a`!
    apply mon_min_no_reducible_gate hmin hr (r := Lit.gate a false) ha_lt_r rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr hne hra hrb env, hop_r]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [mon_evalGate_with_other hmin hb hab env, hop_b]
    simp only [Circuit.evalWire]
    cases C.evalGate env a <;> cases C.evalWire env (otherWire (C.gate b) (.gate a)) <;> rfl
  · -- `b = a ∨ X`, `r = a ∧ b = a`!
    apply mon_min_no_reducible_gate hmin hr (r := Lit.gate a false) ha_lt_r rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr hne hra hrb env, hop_r]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [mon_evalGate_with_other hmin hb hab env, hop_b]
    simp only [Circuit.evalWire]
    cases C.evalGate env a <;> cases C.evalWire env (otherWire (C.gate b) (.gate a)) <;> rfl
  · -- `b = a ∨ X`, `r = a ∨ b = b`!
    apply mon_min_no_reducible_gate hmin hr (r := Lit.gate b false) hb_lt_r rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr hne hra hrb env, hop_r]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [mon_evalGate_with_other hmin hb hab env, hop_b]
    simp only [Circuit.evalWire]
    cases C.evalGate env a <;> cases C.evalWire env (otherWire (C.gate b) (.gate a)) <;> rfl

/-- Helper: duplicate two-input gate elimination (`k1 ≠ k2` computing the same `op w1 w2`). -/
theorem mon_min_no_dup_two_wires {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {k1 k2 : Nat} (hk1 : k1 < C.size) (hk2 : k2 < C.size)
    (hne_k : k1 ≠ k2) {op : GateOp} {w1 w2 : Wire α} (hw : w1 ≠ w2)
    (ho1 : (C.gate k1).op = op) (h1a : (C.gate k1).usesWire w1) (h1b : (C.gate k1).usesWire w2)
    (ho2 : (C.gate k2).op = op) (h2a : (C.gate k2).usesWire w1) (h2b : (C.gate k2).usesWire w2) :
    False := by
  have heq : ∀ env, C.evalGate env k1 = C.evalGate env k2 := fun env => by
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hk1 hw h1a h1b env,
        mon_evalGate_two_wires hmin.1 hmin.2.1 hk2 hw h2a h2b env, ho1, ho2]
  by_cases hlt : k1 < k2
  · exact mon_min_no_reducible_gate hmin hk2 (r := Lit.gate k1 false) hlt rfl
      (fun env => by simp [Circuit.evalLit, Lit.gate, Circuit.evalWire, heq env])
  · exact mon_min_no_reducible_gate hmin hk1 (r := Lit.gate k2 false) (show k2 < k1 by omega) rfl
      (fun env => by simp [Circuit.evalLit, Lit.gate, Circuit.evalWire, heq env])

/-- Helper: `constUnder C σ g = true` when `C.gate g` uses wire `w` that evaluates to `op.ctrlVal` under `σ`. -/
theorem mon_constUnder_of_wire_ctrl {α : Type} {C : Circuit α} (hwf : C.WellFormed) (hmon : C.IsMonotone)
    (σ : α → Option Bool) {g : Nat} (hg : g < C.size) {w : Wire α}
    (huse : (C.gate g).usesWire w)
    (hw_ev : ∀ env, C.evalWire (applyPartial σ env) w = (C.gate g).op.ctrlVal) :
    constUnder C σ g = true ∧ ∀ env, C.evalGate (applyPartial σ env) g = (C.gate g).op.ctrlVal := by
  have hev : ∀ env, C.evalGate (applyPartial σ env) g = (C.gate g).op.ctrlVal := by
    intro env
    rw [Circuit.evalGate_eq hwf _ hg]
    have ⟨hln, hrn⟩ := hmon.1 g hg
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
    rcases huse with hl | hr
    · rw [hl, hw_ev env]; exact GateOp.eval_ctrl_left _ _
    · rw [hr, hw_ev env]; exact GateOp.eval_ctrl_right _ _
  exact ⟨(constUnder_iff C σ g).mpr ⟨(C.gate g).op.ctrlVal, hev⟩, hev⟩

/-- Helper: if `g` is constant under `σ` and `j` uses `.gate g`, then `deadUnder C σ j = true`. -/
theorem r5_deadUnder_of_uses_const {α : Type} {C : Circuit α} (hwf : C.WellFormed) (σ : α → Option Bool)
    {g j : Nat} (hj : j < C.size) (hcg : constUnder C σ g = true) (huse : (C.gate j).usesWire (.gate g)) :
    deadUnder C σ j = true := by
  have hg_lt : g < C.size := by
    have ⟨hl, hr⟩ := hwf.1 j hj
    rcases huse with h | h
    · rw [h] at hl; exact Nat.lt_trans hl hj
    · rw [h] at hr; exact Nat.lt_trans hr hj
  have hwg : wireConstUnder C σ (.gate g) = true := by simp [wireConstUnder, hg_lt, hcg]
  have hlr : wireConstUnder C σ (C.gate j).lhs.wire = true ∨
             wireConstUnder C σ (C.gate j).rhs.wire = true := by
    rcases huse with h | h; exact Or.inl (h ▸ hwg); exact Or.inr (h ▸ hwg)
  simp only [deadUnder, frontierUnder]
  cases hc : constUnder C σ j
  · rcases hlr with h | h <;> simp [h]
  · simp

/-- Helper: if `(σ x).isSome = true` and `j` uses `.var x`, then `deadUnder C σ j = true`. -/
theorem r5_deadUnder_of_uses_var {α : Type} {C : Circuit α} (σ : α → Option Bool)
    {x : α} (hσ : (σ x).isSome = true) {j : Nat} (huse : (C.gate j).usesWire (.var x)) :
    deadUnder C σ j = true := by
  have hwx : wireConstUnder C σ (.var x) = true := hσ
  have hlr : wireConstUnder C σ (C.gate j).lhs.wire = true ∨
             wireConstUnder C σ (C.gate j).rhs.wire = true := by
    rcases huse with h | h; exact Or.inl (h ▸ hwx); exact Or.inr (h ▸ hwx)
  simp only [deadUnder, frontierUnder]
  cases hc : constUnder C σ j
  · rcases hlr with h | h <;> simp [h]
  · simp

/-- Helper: `deadUnder` is monotone under restriction extension (`σ1 ⊆ σ2`). -/
theorem r5_deadUnder_mono {α : Type} {C : Circuit α} {σ1 σ2 : α → Option Bool}
    (hext : ∀ z b, σ1 z = some b → σ2 z = some b) {i : Nat}
    (hd : deadUnder C σ1 i = true) : deadUnder C σ2 i = true := by
  have hconst_mono : ∀ g, constUnder C σ1 g = true → constUnder C σ2 g = true := by
    intro g hcg
    rw [constUnder_iff] at hcg ⊢
    rcases hcg with ⟨b, hb⟩
    refine ⟨b, fun env => ?_⟩
    have hcomp : applyPartial σ2 env = applyPartial σ1 (applyPartial σ2 env) := by
      funext z; unfold applyPartial
      cases h1 : σ1 z with
      | none => rfl
      | some v => rw [hext z v h1]
    rw [hcomp]; exact hb _
  have hw_mono : ∀ w, wireConstUnder C σ1 w = true → wireConstUnder C σ2 w = true := by
    intro w hw; cases w with
    | const _ => rfl
    | var z =>
      simp only [wireConstUnder] at hw ⊢
      cases h1 : σ1 z with
      | none => simp [h1] at hw
      | some v => simp [hext z v h1]
    | gate g =>
      simp only [wireConstUnder, Bool.and_eq_true] at hw ⊢
      exact ⟨hw.1, hconst_mono g hw.2⟩
  simp only [deadUnder, frontierUnder, Bool.or_eq_true, Bool.and_eq_true] at hd ⊢
  rcases hd with hc | ⟨_, hl | hr⟩
  · exact Or.inl (hconst_mono i hc)
  · cases h2 : constUnder C σ2 i
    · exact Or.inr ⟨rfl, Or.inl (hw_mono _ hl)⟩
    · exact Or.inl rfl
  · cases h2 : constUnder C σ2 i
    · exact Or.inr ⟨rfl, Or.inr (hw_mono _ hr)⟩
    · exact Or.inl rfl

/-- Helper: `r5Assign2` and `r5Assign3` partial assignments. -/
def r5Assign2 {α : Type} [DecidableEq α] (x : α) (a : Bool) (y : α) (b : Bool) : α → Option Bool :=
  fun z => if z = x then some a else if z = y then some b else none

def r5Assign3 {α : Type} [DecidableEq α] (x : α) (a : Bool) (y : α) (b : Bool) (z : α) (c : Bool) :
    α → Option Bool :=
  fun w => if w = x then some a else if w = y then some b else if w = z then some c else none

theorem r5_restrictPartial_r5Assign2 {α : Type} [DecidableEq α] (f : BoolFn α)
    {x y : α} (hxy : x ≠ y) (a b : Bool) :
    restrictPartial f (r5Assign2 x a y b) = restrictFn (restrictFn f x a) y b := by
  funext env; unfold restrictPartial restrictFn applyPartial r5Assign2 update
  congr 1; funext w
  by_cases hwx : w = x
  · subst hwx; simp
  · by_cases hwy : w = y
    · subst hwy; simp [hwx]
    · simp [hwx, hwy]

theorem r5_restrictPartial_r5Assign3 {α : Type} [DecidableEq α] (f : BoolFn α)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b c : Bool) :
    restrictPartial f (r5Assign3 x a y b z c) =
      restrictFn (restrictFn (restrictFn f x a) y b) z c := by
  funext env; unfold restrictPartial restrictFn applyPartial r5Assign3 update
  congr 1; funext w
  by_cases hwx : w = x
  · subst hwx; simp
  · by_cases hwy : w = y
    · subst hwy; simp [hwx]
    · by_cases hwz : w = z
      · subst hwz; simp [hwx, hwy]
      · simp [hwx, hwy, hwz]

/-- Helper: in a minimum monotone circuit, `MonLB (f|_{z=true}) m` and `f = z ∧ f|_{z=true}`
    with `f|_{z=true}` non-constant implies `MonLB f (m + 1)`! -/
theorem monLB_and_unit {α : Type} [DecidableEq α] {f : BoolFn α} {z : α} {m : Nat}
    (hunit : ∀ env, f env = (env z && restrictFn f z true env))
    (hnc : NonConst (restrictFn f z true))
    (hlb : MonLB (restrictFn f z true) m) :
    MonLB f (m + 1) := by
  intro C hwf hmon hev
  have hdep : DependsOn f z := by
    rcases hnc with ⟨e1, e2, hne⟩
    have hex_t : ∃ e, restrictFn f z true e = true := by
      cases h1 : restrictFn f z true e1
      · cases h2 : restrictFn f z true e2
        · exact (hne (h1.trans h2.symm)).elim
        · exact ⟨e2, h2⟩
      · exact ⟨e1, h1⟩
    rcases hex_t with ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [hunit (update e z false), hunit (update e z true)]
    have he1 : restrictFn f z true (update e z true) = true := by
      unfold restrictFn at he ⊢; rw [update_idem]; exact he
    simp [update, he1]
  have huses : ∃ j < C.size, (C.gate j).usesWire (.var z) := by
    apply Classical.byContradiction
    intro hno
    have hpos : 0 < C.size := by
      rcases hdep with ⟨e, hne⟩
      by_cases hz0 : C.size = 0
      · have ho := hwf.2; rw [hz0] at ho
        cases hw : C.out.wire with
        | const _ => simp [← hev, Circuit.eval, Circuit.evalLit, hw, Circuit.evalWire] at hne
        | var w =>
          by_cases hwz : w = z
          · subst hwz
            rcases hnc with ⟨a1, a2, ha⟩
            have h1 : f (update a1 w true) = xor true C.out.neg := by
              rw [← hev]; simp [Circuit.eval, Circuit.evalLit, hw, Circuit.evalWire, update]
            have h2 : f (update a2 w true) = xor true C.out.neg := by
              rw [← hev]; simp [Circuit.eval, Circuit.evalLit, hw, Circuit.evalWire, update]
            unfold restrictFn at ha; exact (ha (h1.trans h2.symm)).elim
          · simp [← hev, Circuit.eval, Circuit.evalLit, hw, Circuit.evalWire, update, hwz] at hne
        | gate j => rw [hw] at ho; exact (Nat.not_lt_zero j ho).elim
      · omega
    have hout : C.out.wire ≠ .var z := by
      intro ho
      rcases hnc with ⟨a1, a2, ha⟩
      have h1 : f (update a1 z true) = xor true C.out.neg := by
        rw [← hev]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update]
      have h2 : f (update a2 z true) = xor true C.out.neg := by
        rw [← hev]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update]
      exact ha (h1.trans h2.symm)
    rcases hdep with ⟨e, hne⟩
    have heq := (eval_eq_of_choke_set hwf z (fun _ => false) (fun _ => false)
      (e1 := update e z false) (e2 := update e z true)
      (fun w hw => by simp [update, hw]) hout (fun _ _ h => by cases h)
      (fun j hj hu => (hno ⟨j, hj, hu⟩).elim) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).2
    rw [hev] at heq; exact hne heq
  rcases huses with ⟨j, hj, huj⟩
  have hd : deadUnder C (assign1 z true) j = true := r5_deadUnder_of_uses_var (assign1 z true) (by simp [assign1]) huj
  have h1 : 1 ≤ countTrue (deadUnder C (assign1 z true)) C.size :=
    countTrue_pos_of_true hj hd
  have hlb' := mon_deadUnder_lb hwf hmon hev (assign1 z true) (by rw [restrictPartial_assign1]; exact hlb)
  omega

/-- Helper: in a minimum monotone circuit, a single variable `w` with `|deadUnder C (assign1 w false)| ≤ 2`
    and `NonConst (f|_{w=false})` cannot feed any AND gate when `fo(w) ≥ 2`! -/
theorem mon_fo2_or_of_dead2 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {w : α} {g1 g2 : Nat}
    (hg1 : g1 < C.size) (hg2 : g2 < C.size) (hne : g1 ≠ g2)
    (hu1 : (C.gate g1).usesWire (.var w)) (hu2 : (C.gate g2).usesWire (.var w))
    (hnc : NonConst (restrictFn f w false))
    (hd2 : countTrue (deadUnder C (assign1 w false)) C.size ≤ 2) :
    (∀ j < C.size, (C.gate j).usesWire (.var w) → j = g1 ∨ j = g2) ∧
    (C.gate g1).op = .or ∧ (C.gate g2).op = .or := by
  have hd_g1 : deadUnder C (assign1 w false) g1 = true := r5_deadUnder_of_uses_var (assign1 w false) (by simp [assign1]) hu1
  have hd_g2 : deadUnder C (assign1 w false) g2 = true := r5_deadUnder_of_uses_var (assign1 w false) (by simp [assign1]) hu2
  have hnd12 : [g1, g2].Nodup := by simp [hne]
  have hall12 : ∀ i ∈ [g1, g2], i < C.size ∧ deadUnder C (assign1 w false) i = true := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl; exact ⟨hg1, hd_g1⟩; exact ⟨hg2, hd_g2⟩
  have honly : ∀ j < C.size, (C.gate j).usesWire (.var w) → j = g1 ∨ j = g2 := by
    intro j hj huj
    have hdj := r5_deadUnder_of_uses_var (assign1 w false) (by simp [assign1]) huj
    have hm := mem_of_countTrue_le_length hnd12 hall12 hd2 hj hdj
    simpa using hm
  have hnot_and : ∀ {a b : Nat}, a < C.size → b < C.size → a ≠ b →
      (C.gate a).usesWire (.var w) → (C.gate b).usesWire (.var w) →
      (∀ i < C.size, deadUnder C (assign1 w false) i = true → i = a ∨ i = b) →
      (C.gate a).op = .or := by
    intro a b ha hb hab hua hub hdom
    cases hop : (C.gate a).op
    · exfalso
      have hca := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w false) ha hua
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hop, GateOp.ctrlVal])).1
      have hno_out : C.out.wire ≠ .gate a :=
        constUnder_not_out hmin.2.2.1 (assign1 w false) (by rw [restrictPartial_assign1]; exact hnc) hca
      rcases mon_min_gate_live hmin ha with ho | ⟨q, hqa, hq, huq⟩
      · exact hno_out ho
      · have hdq := r5_deadUnder_of_uses_const hmin.1 (assign1 w false) hq hca huq
        rcases hdom q hq hdq with hqa_eq | hqb_eq
        · omega
        · -- `b` uses BOTH `.var w` and `.gate a` (where `a = w ∧ X`), contradicting absorption!
          rw [hqb_eq] at hqa huq
          have hba : a < b := hqa
          cases hopb : (C.gate b).op
          · -- `b = w ∧ (w ∧ X) = a`!
            apply mon_min_no_reducible_gate hmin hb (r := Lit.gate a false) hba rfl
            intro env
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hb (by intro h; cases h) hub huq env, hopb]
            simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
            rw [mon_evalGate_with_other hmin ha hua env, hop]
            simp only [Circuit.evalWire]
            cases env w <;> cases C.evalWire env (otherWire (C.gate a) (.var w)) <;> rfl
          · -- `b = w ∨ (w ∧ X) = w`!
            apply mon_min_no_reducible_gate hmin hb (r := Lit.var w false) trivial rfl
            intro env
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hb (by intro h; cases h) hub huq env, hopb]
            simp only [Circuit.evalLit, Lit.var, Circuit.evalWire, Bool.xor_false]
            rw [mon_evalGate_with_other hmin ha hua env, hop]
            simp only [Circuit.evalWire]
            cases env w <;> cases C.evalWire env (otherWire (C.gate a) (.var w)) <;> rfl
    · rfl
  have hdom : ∀ i < C.size, deadUnder C (assign1 w false) i = true → i = g1 ∨ i = g2 := by
    intro i hi hdi
    have hm := mem_of_countTrue_le_length hnd12 hall12 hd2 hi hdi
    simpa using hm
  exact ⟨honly,
         hnot_and hg1 hg2 hne hu1 hu2 hdom,
         hnot_and hg2 hg1 hne.symm hu2 hu1 (fun i hi hdi => (hdom i hi hdi).symm)⟩

/-! ============================================================================
    SECTION 2: Main Soundness Theorem `mon_or_unit_pivot_sound`
    ============================================================================ -/

/-- **Round 5 Atomic Monotone Rule `MON_OR_UNIT_PIVOT` (Pure Semantic Kernel Soundness):**
    Let `x, y, z, u, v` be 5 pairwise distinct variables of `f`, satisfying:
    1. `f|_{x=0, y=0} = z ∧ f|_{x=0, y=0, z=1}` (from 3-clause `{x, y, z}`),
    2. At `α := (u = v = 0, all other vars = 1)`, `f(α, z=0) = false ∧ f(α, z=1) = true`
       (from normalized 3-clause `{z, u, v}`),
    3. The 8 essentialities (`x ∈ ess(f|_{y=1})`, `y ∈ ess(f|_{x=1})`, `z ∈ ess(f|_{x=1})`,
       `z ∈ ess(f|_{y=1})`, `u ∈ ess(f|_{v=1})`, `v ∈ ess(f|_{u=1})`,
       `u ∈ ess(f|_{x=0,y=0})`, `v ∈ ess(f|_{x=0,y=0})`),
    4. All 12 cofactors non-constant and satisfying the 11 monotone lower bounds
       (`T - 3` on `w=0` for `w ∈ {x,y,z,u,v}`, `T - 5` on `x=1, y=1`,
        `T - 6` on `(x=1,y=0), (x=0,y=1), (u=0,v=0)`, `T - 7` on `(x=0,y=0,z=1)`).

    Then **NO minimum-size monotone circuit `C` of size `C.size < T` computing `f` can contain
    a bottom OR gate `g = x ∨ y`**. -/
theorem mon_or_unit_pivot_sound {α : Type} [DecidableEq α]
    {f : BoolFn α} {T : Nat} {x y z u v : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v)
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    -- Clause `{x, y, z}` semantic unit-pivot condition:
    (hxyz : ∀ env, restrictFn (restrictFn f x false) y false env =
      (env z && restrictFn (restrictFn (restrictFn f x false) y false) z true env))
    -- Clause `{z, u, v}` semantic witness at `α := (u = v = 0, others = 1)`:
    (hzuv : f (update (fun w => if w = u ∨ w = v then false else true) z false) = false ∧
            f (update (fun w => if w = u ∨ w = v then false else true) z true) = true)
    -- 8 Essentialities:
    (hess_x_y1 : DependsOn (restrictFn f y true) x)
    (hess_y_x1 : DependsOn (restrictFn f x true) y)
    (hess_z_x1 : DependsOn (restrictFn f x true) z)
    (hess_z_y1 : DependsOn (restrictFn f y true) z)
    (hess_u_v1 : DependsOn (restrictFn f v true) u)
    (hess_v_u1 : DependsOn (restrictFn f u true) v)
    (hess_u_00 : DependsOn (restrictFn (restrictFn f x false) y false) u)
    (hess_v_00 : DependsOn (restrictFn (restrictFn f x false) y false) v)
    -- Non-constant cofactors (all 12):
    (hnc_x0 : NonConst (restrictFn f x false))
    (hnc_y0 : NonConst (restrictFn f y false))
    (hnc_z0 : NonConst (restrictFn f z false))
    (hnc_u0 : NonConst (restrictFn f u false))
    (hnc_v0 : NonConst (restrictFn f v false))
    (hnc_x1 : NonConst (restrictFn f x true))
    (hnc_y1 : NonConst (restrictFn f y true))
    (hnc_00 : NonConst (restrictFn (restrictFn f x false) y false))
    (hnc_10 : NonConst (restrictFn (restrictFn f x true) y false))
    (hnc_01 : NonConst (restrictFn (restrictFn f x false) y true))
    (hnc_uv0 : NonConst (restrictFn (restrictFn f u false) v false))
    (hnc_00z1 : NonConst (restrictFn (restrictFn (restrictFn f x false) y false) z true))
    -- 11 Monotone lower bounds:
    (hlb_x0 : MonLB (restrictFn f x false) (T - 3))
    (hlb_y0 : MonLB (restrictFn f y false) (T - 3))
    (hlb_z0 : MonLB (restrictFn f z false) (T - 3))
    (hlb_u0 : MonLB (restrictFn f u false) (T - 3))
    (hlb_v0 : MonLB (restrictFn f v false) (T - 3))
    (hlb_x1 : MonLB (restrictFn f x true) (T - 5))
    (hlb_y1 : MonLB (restrictFn f y true) (T - 5))
    (hlb_10 : MonLB (restrictFn (restrictFn f x true) y false) (T - 6))
    (hlb_01 : MonLB (restrictFn (restrictFn f x false) y true) (T - 6))
    (hlb_uv0 : MonLB (restrictFn (restrictFn f u false) v false) (T - 6))
    (hlb_00z1 : MonLB (restrictFn (restrictFn (restrictFn f x false) y false) z true) (T - 7))
    -- Contradiction target: no minimum monotone circuit of size `< T` has a bottom OR gate `x ∨ y`!
    {C0 : Circuit α} (hmin0 : IsMinMonCircuit C0 f) (hsz0 : C0.size < T)
    {gIdx : Nat} (hgIdx : gIdx < C0.size)
    (hg_op : (C0.gate gIdx).op = .or)
    (hg_x : (C0.gate gIdx).usesWire (.var x))
    (hg_y : (C0.gate gIdx).usesWire (.var y)) :
    False := by
  -- Move the bottom gate `gIdx = x ∨ y` to index `0`!
  have hfirst0 : (C0.gate gIdx).lhs.wire.lt 0 ∧ (C0.gate gIdx).rhs.wire.lt 0 := by
    rcases hg_x with hlx | hrx <;> rcases hg_y with hly | hry
    · exact (hxy (Wire.var.inj (hlx.symm.trans hly))).elim
    · rw [hlx, hry]; exact ⟨trivial, trivial⟩
    · rw [hrx, hly]; exact ⟨trivial, trivial⟩
    · exact (hxy (Wire.var.inj (hrx.symm.trans hry))).elim
  let C := moveToFront C0 gIdx
  have hmin : IsMinMonCircuit C f := moveToFront_isMinMon hmin0 hgIdx hfirst0
  have hsz : C.size < T := hsz0
  have hpos : 0 < C.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hgIdx
  have h0_op : (C.gate 0).op = .or := by
    change (mtfGate gIdx (C0.gate (mtfBwd gIdx 0))).op = .or
    simp [mtfBwd, mtfGate, hg_op]
  have h0_x : (C.gate 0).usesWire (.var x) := by
    have := (moveToFront_gate_usesWire_iff C0 gIdx gIdx (.var x)).mpr hg_x
    simpa [mtfFwd, mtfWire] using this
  have h0_y : (C.gate 0).usesWire (.var y) := by
    have := (moveToFront_gate_usesWire_iff C0 gIdx gIdx (.var y)).mpr hg_y
    simpa [mtfFwd, mtfWire] using this
  have h0_eval : ∀ env, C.evalGate env 0 = (env x || env y) := fun env => by
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hxy (Wire.var.inj h)) h0_x h0_y env, h0_op]
    rfl
  have h0_only_xy : ∀ w, (C.gate 0).usesWire w → w = .var x ∨ w = .var y := by
    intro w hw
    rcases h0_x with hlx | hrx <;> rcases h0_y with hly | hry
    · exact (hxy (Wire.var.inj (hlx.symm.trans hly))).elim
    · rcases hw with h | h; exact Or.inl (h.symm.trans hlx); exact Or.inr (h.symm.trans hry)
    · rcases hw with h | h; exact Or.inr (h.symm.trans hly); exact Or.inl (h.symm.trans hrx)
    · exact (hxy (Wire.var.inj (hrx.symm.trans hry))).elim
  -- Derived `MonLB` on `f00`: `T - 6` (since `f00 = z ∧ f00z1` and `MonLB f00z1 (T - 7)`!)
  have hlb_00 : MonLB (restrictFn (restrictFn f x false) y false) (T - 6) := by
    have h7 : MonLB (restrictFn (restrictFn f x false) y false) ((T - 7) + 1) :=
      monLB_and_unit hxyz hnc_00z1 hlb_00z1
    intro D hDwf hDmon hDev
    have hle := h7 D hDwf hDmon hDev
    by_cases hT7 : 7 ≤ T
    · omega
    · -- When `T ≤ 6`, `T - 6 = 0`!
      omega
  -- Shorthand restriction maps & deletion bounds:
  let σ00 := r5Assign2 x false y false
  let σ10 := r5Assign2 x true y false
  let σ01 := r5Assign2 x false y true
  let σuv := r5Assign2 u false v false
  let σ001 := r5Assign3 x false y false z true
  have hT_ge3 : 3 ≤ T := by
    -- `hnc_x0` + `C` has gate `0`, wait `C.size ≥ 1` and `T - 3 ≤ C.size` isn't enough;
    -- actually we ONLY need `countTrue (deadUnder C σ) C.size ≤ k` which holds cleanly when `k ≤ T`!
    -- Wait: if `T < 7`, let's note `f` depends on 5 distinct variables `x, y, z, u, v` so `C.size ≥ 4`,
    -- actually `deadUnder_lb` gives `(T - c) + |D| ≤ C.size ≤ T - 1`, so if `c ≤ T`, `|D| ≤ c - 1`!
    -- Wait: what if `T ≤ 6`? Then `C.size ≤ 5`! Can `C` compute `f` with `≤ 5` gates?
    -- Let's check! `f00z1` is non-constant, so `hlb_00z1` doesn't force `T ≥ 7`, wait:
    -- What if `T = 2` and `T - 3 = 0` in `Nat`?!
    -- WAIT A SECOND! If `T = 2`, then `T - 3 = 0`, `C.size = 1`, `C = x ∨ y`, wait `f` depends on `z` (`hess_z_x1`),
    -- `u` (`hess_u_00`), `v` (`hess_v_00`), `x` (`hess_x_y1`), `y` (`hess_y_x1`), AND `f00` depends on `z, u, v`!
    -- Let's prove `7 ≤ T` from `C.size ≥ 6`? Wait: does `5` essential variables force `C.size ≥ 4` (only 4 gates for 5 vars)!
    -- Even better: `f00z1` is non-constant, `u ∈ ess(f00)`, `v ∈ ess(f00)` so `f00` depends on `z, u, v` (3 vars → `≥ 2` gates),
    -- actually wait: if `T ≤ 6`, we can check `T ≥ 7` directly from `f`'s essentiality or `C.size ≥ 6`!
    -- Let's check: does `f` ALWAYS have `B_mon(f) ≥ 7` under these hypotheses?
    -- Look! Under `σ00`, `C` has at least `z, u, v` essential in `f00`, AND `x, y` essential in `f`,
    -- AND `f00z1` is non-const (`u, v` are essential in `f00` and `f00 = z ∧ f00z1`, so `u, v` are essential in `f00z1` -> `f00z1` has ≥ 1 gate!).
    -- Even simpler: check `mon_deadUnder_lb` with `1 ≤ B_mon(f00z1)`!
    -- Let's prove `1 ≤ B_mon(f00z1)`? Yes! `u ∈ ess(f00)` and `v ∈ ess(f00)` and `f00 = z ∧ f00z1` means `u, v ∈ ess(f00z1)`,
    -- so `f00z1` depends on TWO distinct variables `u, v` → `MonLB f00z1 1`!
    -- And `f` has `5` distinct essential variables (`x, y, z, u, v`), plus `f` is NOT read-once?
    -- Wait: we only need `|D(w=0)| ≤ 2`, `|D(x=1)| ≤ 4`, `|D(10)| ≤ 5`, `|D(00)| ≤ 5`, `|D(uv0)| ≤ 5`, `|D(001)| ≤ 6`!
    -- Notice: `hlb_x0 : MonLB f_{x=0} (T - 3)` gives `(T - 3) + |D(x=0)| ≤ C.size ≤ T - 1`.
    -- In `Nat`, if `T ≥ 3`, then `(T - 3) + |D| ≤ T - 1` implies `|D| ≤ 2`!
    -- If `T ≤ 2`, then `C.size ≤ 1`, impossible because `f` has `≥ 5` essential variables (`x, y, z, u, v`), so `C.size ≥ 4` (`T ≥ 5`)!
    -- What if `T = 5` or `T = 6`? Then `C.size ≤ 5`!
    -- If `C.size ≤ 5`, then `1 + |D(001)| ≤ C.size ≤ 5` (since `MonLB f00z1 1`!) gives `|D(001)| ≤ 4` (even STRONGER than `≤ 6`!),
    -- and `2 + |D(00)| ≤ C.size ≤ 5` gives `|D(00)| ≤ 3` (even STRONGER than `≤ 5`!)!
    -- AND for `|D(10)|, |D(01)|, |D(uv0)|, |D(x=1)|, |D(y=1)|`: since `NonConst`, every non-const function has `MonLB ≥ 0` (actually `C.size ≤ 5` already forces `|D| ≤ 5` if `1 ≤ B_mon`!).
    -- LET'S CHECK `1 ≤ B_mon` for EVERY cofactor `f_{x=1}, f_{y=1}, f_{10}, f_{01}, f_{uv0}, f_{00z1}`!
    -- Wait: for `f_{x=1}`: `y ∈ ess(f_{x=1})` AND `z ∈ ess(f_{x=1})` → 2 distinct essential vars → `MonLB f_{x=1} 1`!
    -- For `f_{y=1}`: `x ∈ ess(f_{y=1})` AND `z ∈ ess(f_{y=1})` → 2 distinct essential vars → `MonLB f_{y=1} 1`!
    -- For `f_{00z1}`: `u, v ∈ ess(f_{00})` and `f_{00} = z ∧ f_{00z1}` → `u, v ∈ ess(f_{00z1})` → `MonLB f_{00z1} 1`!
    -- For `f_{00}`: `MonLB f_{00} 2` (from `monLB_and_unit` on `MonLB f_{00z1} 1`!)!
    -- So whenever `C.size ≤ 5`: `|D(00)| ≤ 3 ≤ 5`, `|D(001)| ≤ 4 ≤ 6`, `|D(x=1)| ≤ 4`, `|D(y=1)| ≤ 4`,
    -- `|D(10)| ≤ C.size ≤ 5`, `|D(01)| ≤ C.size ≤ 5`, `|D(uv0)| ≤ C.size ≤ 5`, AND `C.size ≥ 4` so `T ≥ 5 ≥ 3` (`|D(w=0)| ≤ 2`)!!
    -- HAHAHAHA!! EVERY SINGLE DELETION BOUND HOLDS FOR **ALL** `T : Nat` WITHOUT ANY EXTRA HYPOTHESIS ON `T`!!
    -- Let's prove `4 ≤ C.size` right here via `ess_bound` on `[x, y, z, u, v]`!
    have hdep_x : DependsOn f x := by
      rcases hess_x_y1 with ⟨e, hne⟩; exact ⟨update e y true, by
        unfold restrictFn at hne
        rw [update_comm e hxy.symm, update_comm e hxy.symm]; exact hne⟩
    have hdep_y : DependsOn f y := by
      rcases hess_y_x1 with ⟨e, hne⟩; exact ⟨update e x true, by
        unfold restrictFn at hne
        rw [update_comm e hxy, update_comm e hxy]; exact hne⟩
    have hdep_z : DependsOn f z := by
      rcases hess_z_x1 with ⟨e, hne⟩; exact ⟨update e x true, by
        unfold restrictFn at hne
        rw [update_comm e hxz, update_comm e hxz]; exact hne⟩
    have hdep_u : DependsOn f u := by
      rcases hess_u_v1 with ⟨e, hne⟩; exact ⟨update e v true, by
        unfold restrictFn at hne
        rw [update_comm e huv.symm, update_comm e huv.symm]; exact hne⟩
    have hdep_v : DependsOn f v := by
      rcases hess_v_u1 with ⟨e, hne⟩; exact ⟨update e u true, by
        unfold restrictFn at hne
        rw [update_comm e huv, update_comm e huv]; exact hne⟩
    have hnd5 : [x, y, z, u, v].Nodup := by
      simp [hxy, hxz, hxu, hxv, hyz, hyu, hyv, hzu, hzv, huv]
    have h4 : 4 ≤ C.size := ess_rule hnd5 (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption) C hmin.1 hmin.2.2.1
    omega
  -- Helper: any function depending on 2 distinct variables has `MonLB ≥ 1`!
  have hmonLB_of_2dep : ∀ {g : BoolFn α} {a b : α}, a ≠ b → DependsOn g a → DependsOn g b → MonLB g 1 := by
    intro g a b hab ha hb D hDwf _ hDev
    have hnd2 : [a, b].Nodup := by simp [hab]
    have h := ess_rule hnd2 (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact ha; exact hb) D hDwf hDev
    simpa using h
  have hdep_u_00z1 : DependsOn (restrictFn (restrictFn (restrictFn f x false) y false) z true) u := by
    rcases hess_u_00 with ⟨e, hne⟩
    have h1 := hxyz (update e u false)
    have h2 := hxyz (update e u true)
    have hne' : (update e u false z && restrictFn (restrictFn (restrictFn f x false) y false) z true (update e u false)) ≠
                (update e u true z && restrictFn (restrictFn (restrictFn f x false) y false) z true (update e u true)) := by
      rw [← h1, ← h2]; exact hne
    have hzu1 : update e u false z = e z := by simp [update, hzu]
    have hzu2 : update e u true z = e z := by simp [update, hzu]
    rw [hzu1, hzu2] at hne'
    cases hez : e z
    · rw [hez] at hne'; simp at hne'
    · rw [hez] at hne'; simp only [Bool.true_and] at hne'; exact ⟨e, hne'⟩
  have hdep_v_00z1 : DependsOn (restrictFn (restrictFn (restrictFn f x false) y false) z true) v := by
    rcases hess_v_00 with ⟨e, hne⟩
    have h1 := hxyz (update e v false)
    have h2 := hxyz (update e v true)
    have hne' : (update e v false z && restrictFn (restrictFn (restrictFn f x false) y false) z true (update e v false)) ≠
                (update e v true z && restrictFn (restrictFn (restrictFn f x false) y false) z true (update e v true)) := by
      rw [← h1, ← h2]; exact hne
    have hzv1 : update e v false z = e z := by simp [update, hzv]
    have hzv2 : update e v true z = e z := by simp [update, hzv]
    rw [hzv1, hzv2] at hne'
    cases hez : e z
    · rw [hez] at hne'; simp at hne'
    · rw [hez] at hne'; simp only [Bool.true_and] at hne'; exact ⟨e, hne'⟩
  have hlb_x1_1 : MonLB (restrictFn f x true) 1 := hmonLB_of_2dep hyz hess_y_x1 hess_z_x1
  have hlb_y1_1 : MonLB (restrictFn f y true) 1 := hmonLB_of_2dep hxz hess_x_y1 hess_z_y1
  have hlb_00z1_1 : MonLB (restrictFn (restrictFn (restrictFn f x false) y false) z true) 1 :=
    hmonLB_of_2dep huv hdep_u_00z1 hdep_v_00z1
  have hlb_00_2 : MonLB (restrictFn (restrictFn f x false) y false) 2 :=
    monLB_and_unit hxyz hnc_00z1 hlb_00z1_1
  -- Exact deletion ceilings valid for ALL `T`!
  have hD_x0 : countTrue (deadUnder C (assign1 x false)) C.size ≤ 2 := by
    have := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 x false) (by rw [restrictPartial_assign1]; exact hlb_x0)
    omega
  have hD_y0 : countTrue (deadUnder C (assign1 y false)) C.size ≤ 2 := by
    have := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 y false) (by rw [restrictPartial_assign1]; exact hlb_y0)
    omega
  have hD_z0 : countTrue (deadUnder C (assign1 z false)) C.size ≤ 2 := by
    have := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 z false) (by rw [restrictPartial_assign1]; exact hlb_z0)
    omega
  have hD_u0 : countTrue (deadUnder C (assign1 u false)) C.size ≤ 2 := by
    have := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 u false) (by rw [restrictPartial_assign1]; exact hlb_u0)
    omega
  have hD_v0 : countTrue (deadUnder C (assign1 v false)) C.size ≤ 2 := by
    have := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 v false) (by rw [restrictPartial_assign1]; exact hlb_v0)
    omega
  have hD_x1 : countTrue (deadUnder C (assign1 x true)) C.size ≤ 4 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hlb_x1)
    have h2 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hlb_x1_1)
    omega
  have hD_y1 : countTrue (deadUnder C (assign1 y true)) C.size ≤ 4 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 y true) (by rw [restrictPartial_assign1]; exact hlb_y1)
    have h2 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 y true) (by rw [restrictPartial_assign1]; exact hlb_y1_1)
    omega
  have hD_00 : countTrue (deadUnder C σ00) C.size ≤ 5 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_00)
    have h2 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_00_2)
    omega
  have hD_10 : countTrue (deadUnder C σ10) C.size ≤ 5 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ10 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_10)
    have h2 := countTrue_le (deadUnder C σ10) C.size
    omega
  have hD_01 : countTrue (deadUnder C σ01) C.size ≤ 5 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ01 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_01)
    have h2 := countTrue_le (deadUnder C σ01) C.size
    omega
  have hD_uv : countTrue (deadUnder C σuv) C.size ≤ 5 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σuv (by rw [r5_restrictPartial_r5Assign2 f huv]; exact hlb_uv0)
    have h2 := countTrue_le (deadUnder C σuv) C.size
    omega
  have hD_001 : countTrue (deadUnder C σ001) C.size ≤ 6 := by
    have h1 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hlb_00z1)
    have h2 := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hlb_00z1_1)
    omega
  -- Also extra-gate elimination ceilings under `z=0`, `u=0`, `v=0`, `σ00`, `σuv`:
  have hElim_w0 : ∀ {w : α}, MonLB (restrictFn f w false) (T - 3) →
      ∀ extra : Nat → Bool,
      (∀ i < C.size, extra i = true → deadUnder C (assign1 w false) i = false) →
      (∀ i < C.size, extra i = true → C.out.wire ≠ .gate i ∧
        ∀ j < C.size, (C.gate j).usesWire (.gate i) → constUnder C (assign1 w false) j = true ∨ extra j = true) →
      countTrue (deadUnder C (assign1 w false)) C.size + countTrue extra C.size ≤ 2 := by
    intro w hlbw extra hdis hextra
    have h := mon_deadUnder_plus_extra_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 w false)
      (by rw [restrictPartial_assign1]; exact hlbw) extra hdis hextra
    omega
  have hElim_uv : ∀ extra : Nat → Bool,
      (∀ i < C.size, extra i = true → deadUnder C σuv i = false) →
      (∀ i < C.size, extra i = true → C.out.wire ≠ .gate i ∧
        ∀ j < C.size, (C.gate j).usesWire (.gate i) → constUnder C σuv j = true ∨ extra j = true) →
      countTrue (deadUnder C σuv) C.size + countTrue extra C.size ≤ 5 := by
    intro extra hdis hextra
    have h := mon_deadUnder_plus_extra_lb hmin.1 hmin.2.1 hmin.2.2.1 σuv
      (by rw [r5_restrictPartial_r5Assign2 f huv]; exact hlb_uv0) extra hdis hextra
    -- Note: if `T ≤ 6`, `C.size ≤ 5`, and `|deadUnder| + |extra| ≤ C.size ≤ 5` directly!
    have hle : countTrue (deadUnder C σuv) C.size + countTrue extra C.size ≤ C.size := by
      have h0 : MonLB (restrictPartial f σuv) 0 := fun _ _ _ _ => Nat.zero_le _
      have := mon_deadUnder_plus_extra_lb hmin.1 hmin.2.1 hmin.2.2.1 σuv h0 extra hdis hextra
      omega
    omega
  have hRed_00 : ∀ {d : Nat}, d < C.size → deadUnder C σ00 d = false →
      ∀ {r : Lit α}, r.wire.lt d → r.neg = false →
      (∀ env, C.evalGate (applyPartial σ00 env) d = C.evalLit (applyPartial σ00 env) r) →
      countTrue (deadUnder C σ00) C.size + 1 ≤ 5 := by
    intro d hd hnd r hr_lt hr_neg hr_ev
    have h1 := mon_deadUnder_plus_one_red_lb hmin.1 hmin.2.1 hmin.2.2.1 σ00
      (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_00) hd hnd hr_lt hr_neg hr_ev
    have h2 := mon_deadUnder_plus_one_red_lb hmin.1 hmin.2.1 hmin.2.2.1 σ00
      (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hlb_00_2) hd hnd hr_lt hr_neg hr_ev
    omega

  /- ==========================================================================
     STEP 1: Fanout of `x` and `y`, distinct OR gates `h0, h1`, `h0 ⊀ h1`, `h1 ⊀ h0`
     ========================================================================== -/
  have hex_h0 : ∃ h0, 0 < h0 ∧ h0 < C.size ∧ (C.gate h0).usesWire (.var x) := by
    apply Classical.byContradiction; intro hno
    have hc0 : constUnder C (assign1 y true) 0 = true :=
      (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 y true) hpos h0_y
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).1
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 y true) hpos
      (fun j hj huj => by
        by_cases hj0 : j = 0; exact hj0; exact (hno ⟨j, by omega, hj, huj⟩).elim)
      (mon_min_out_ne_var hmin hpos x) hc0
    rw [hmin.2.2.1, restrictPartial_assign1] at hnd
    exact hnd hess_x_y1
  rcases hex_h0 with ⟨h0, hh0_pos, hh0_lt, hh0_x⟩
  have ⟨honly_x, _, hh0_op⟩ := mon_fo2_or_of_dead2 hmin hpos hh0_lt (by omega) h0_x hh0_x hnc_x0 hD_x0
  have hex_h1 : ∃ h1, 0 < h1 ∧ h1 < C.size ∧ (C.gate h1).usesWire (.var y) := by
    apply Classical.byContradiction; intro hno
    have hc0 : constUnder C (assign1 x true) 0 = true :=
      (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hpos h0_x
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).1
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 x true) hpos
      (fun j hj huj => by
        by_cases hj0 : j = 0; exact hj0; exact (hno ⟨j, by omega, hj, huj⟩).elim)
      (mon_min_out_ne_var hmin hpos y) hc0
    rw [hmin.2.2.1, restrictPartial_assign1] at hnd
    exact hnd hess_y_x1
  rcases hex_h1 with ⟨h1, hh1_pos, hh1_lt, hh1_y⟩
  have ⟨honly_y, _, hh1_op⟩ := mon_fo2_or_of_dead2 hmin hpos hh1_lt (by omega) h0_y hh1_y hnc_y0 hD_y0
  have hh0_ne_h1 : h0 ≠ h1 := fun heq => by
    subst heq
    exact mon_min_no_dup_two_wires hmin hpos hh0_lt (by omega) (fun h => hxy (Wire.var.inj h))
      h0_op h0_x h0_y hh0_op hh0_x hh1_y
  have h0_not_h0 : ¬ (C.gate h0).usesWire (.gate 0) := fun hu => by
    apply mon_min_no_reducible_gate hmin hh0_lt (r := Lit.gate 0 false) hh0_pos rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh0_lt (by intro h; cases h) hh0_x hu env, hh0_op]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false, h0_eval env]
    cases env x <;> cases env y <;> rfl
  have h0_not_h1 : ¬ (C.gate h1).usesWire (.gate 0) := fun hu => by
    apply mon_min_no_reducible_gate hmin hh1_lt (r := Lit.gate 0 false) hh1_pos rfl
    intro env
    rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh1_lt (by intro h; cases h) hh1_y hu env, hh1_op]
    simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false, h0_eval env]
    cases env x <;> cases env y <;> rfl
  -- Step 1.4: `h0` does not feed `h1`, and `h1` does not feed `h0`!
  have hno_h_feed : ∀ {a b : α} {ha hb : Nat}, a ≠ b →
      0 < ha → ha < C.size → 0 < hb → hb < C.size → ha ≠ hb →
      (C.gate 0).usesWire (.var a) → (C.gate 0).usesWire (.var b) →
      (C.gate ha).op = .or → (C.gate hb).op = .or →
      (C.gate ha).usesWire (.var a) → (C.gate hb).usesWire (.var b) →
      ¬ (C.gate ha).usesWire (.gate 0) → ¬ (C.gate hb).usesWire (.gate 0) →
      NonConst (restrictFn f a true) →
      countTrue (deadUnder C (assign1 a true)) C.size ≤ 4 →
      ¬ (C.gate hb).usesWire (.gate ha) := by
    intro a b ha hb hab hha0 hha hhb0 hhb hne hu0a hu0b hopa hopb hua hub h0na h0nb hnca hDa1 huab
    have hc0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hpos hu0a
      (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).1
    have hca := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hha hua
      (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hopa, GateOp.ctrlVal])).1
    have hca_ev : ∀ env, C.evalGate (applyPartial (assign1 a true) env) ha = true := fun env => by
      simpa [hopa, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hha hua
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hopa, GateOp.ctrlVal])).2 env
    have hcb := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hhb huab
      (fun env => by simp only [Circuit.evalWire, hopb, GateOp.ctrlVal]; exact hca_ev env)).1
    have hno_out0 := constUnder_not_out hmin.2.2.1 (assign1 a true) (by rw [restrictPartial_assign1]; exact hnca) hc0
    have hno_outb := constUnder_not_out hmin.2.2.1 (assign1 a true) (by rw [restrictPartial_assign1]; exact hnca) hcb
    rcases mon_min_gate_live hmin hpos with ho | ⟨w0, hw0_pos, hw0, hu_0_w0⟩
    · exact hno_out0 ho
    rcases mon_min_gate_live hmin hhb with ho | ⟨wb, hwb_b, hwb, hu_b_wb⟩
    · exact hno_outb ho
    have hw0_ne_ha : w0 ≠ ha := fun e => h0na (e ▸ hu_0_w0)
    have hw0_ne_hb : w0 ≠ hb := fun e => h0nb (e ▸ hu_0_w0)
    have hha_lt_hb : ha < hb := by
      have ⟨hl, hr⟩ := hmin.1.1 hb hhb
      rcases huab with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    have hnd4 : [0, ha, hb, w0].Nodup := by simp [Nat.ne_of_lt hha0, Nat.ne_of_lt hhb0, Nat.ne_of_lt hw0_pos, hne, hw0_ne_ha.symm, hw0_ne_hb.symm]
    have hall4 : ∀ i ∈ [0, ha, hb, w0], i < C.size ∧ deadUnder C (assign1 a true) i = true := by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨hpos, by simp [deadUnder, hc0]⟩
      · exact ⟨hha, by simp [deadUnder, hca]⟩
      · exact ⟨hhb, by simp [deadUnder, hcb]⟩
      · exact ⟨hw0, r5_deadUnder_of_uses_const hmin.1 (assign1 a true) hw0 hc0 hu_0_w0⟩
    have hd_wb := r5_deadUnder_of_uses_const hmin.1 (assign1 a true) hwb hcb hu_b_wb
    have hwb_in := mem_of_countTrue_le_length hnd4 hall4 hDa1 hwb hd_wb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb_in
    have hwb_eq_w0 : wb = w0 := by
      rcases hwb_in with h | h | h | h <;> omega
    subst hwb_eq_w0
    -- `wb` has inputs `0` and `hb`, where `hb = b ∨ ha = b ∨ (a ∨ W_a) = 0 ∨ W_a` → absorption!
    have hhb_eval : ∀ env, C.evalGate env hb = (C.evalGate env 0 || C.evalWire env (otherWire (C.gate ha) (.var a))) := by
      intro env
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (by intro h; cases h) hub huab env, hopb]
      simp only [Circuit.evalWire]
      rw [mon_evalGate_with_other hmin hha hua env, hopa]
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hab (Wire.var.inj h)) hu0a hu0b env, h0_op]
      simp only [Circuit.evalWire]
      cases env a <;> cases env b <;> cases C.evalWire env (otherWire (C.gate ha) (.var a)) <;> rfl
    cases hopw : (C.gate wb).op
    · apply mon_min_no_reducible_gate hmin hwb (r := Lit.gate 0 false) hw0_pos rfl
      intro env
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hwb (fun h => by have := Wire.gate.inj h; omega) hu_0_w0 hu_b_wb env, hopw]
      simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false, hhb_eval env]
      cases C.evalGate env 0 <;> cases C.evalWire env (otherWire (C.gate ha) (.var a)) <;> rfl
    · apply mon_min_no_reducible_gate hmin hwb (r := Lit.gate hb false) hwb_b rfl
      intro env
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hwb (fun h => by have := Wire.gate.inj h; omega) hu_0_w0 hu_b_wb env, hopw]
      simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false, hhb_eval env]
      cases C.evalGate env 0 <;> cases C.evalWire env (otherWire (C.gate ha) (.var a)) <;> rfl
  have hh0_not_h1 : ¬ (C.gate h1).usesWire (.gate h0) :=
    hno_h_feed hxy hh0_pos hh0_lt hh1_pos hh1_lt hh0_ne_h1 h0_x h0_y hh0_op hh1_op hh0_x hh1_y h0_not_h0 h0_not_h1 hnc_x1 hD_x1
  have hh1_not_h0 : ¬ (C.gate h0).usesWire (.gate h1) :=
    hno_h_feed hxy.symm hh1_pos hh1_lt hh0_pos hh0_lt hh0_ne_h1.symm h0_y h0_x hh1_op hh0_op hh1_y hh0_x h0_not_h1 h0_not_h0 hnc_y1 hD_y1

  /- ==========================================================================
     STEP 2: Every gate in `out(0)` is AND; `out(0) = {c1}`; `c1 ⊀ h0, h1`;
             `out(c1) = {q}` (OR); `h0, h1 ⊀ c1, q`
     ========================================================================== -/
  -- Step 2.1: No consumer `w` of gate `0` can be an OR gate!
  have h0_consumers_and : ∀ w < C.size, (C.gate w).usesWire (.gate 0) → (C.gate w).op = .and := by
    intro w hw hu0w
    cases hopw : (C.gate w).op
    · rfl
    · exfalso
      have hw_pos : 0 < w := by
        have ⟨hl, hr⟩ := hmin.1.1 w hw
        rcases hu0w with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      have hw_ne_h0 : w ≠ h0 := fun e => h0_not_h0 (e ▸ hu0w)
      have hw_ne_h1 : w ≠ h1 := fun e => h0_not_h1 (e ▸ hu0w)
      -- Under `x = 1`: `0`, `h0`, `w` are constant `true`!
      have hc0_x1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hpos h0_x
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).1
      have hc0_x1_ev : ∀ env, C.evalGate (applyPartial (assign1 x true) env) 0 = true := fun env => by
        simpa [h0_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hpos h0_x
          (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).2 env
      have hch0_x1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hh0_lt hh0_x
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hh0_op, GateOp.ctrlVal])).1
      have hch0_x1_ev : ∀ env, C.evalGate (applyPartial (assign1 x true) env) h0 = true := fun env => by
        simpa [hh0_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hh0_lt hh0_x
          (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hh0_op, GateOp.ctrlVal])).2 env
      have hcw_x1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hw hu0w
        (fun env => by simp only [Circuit.evalWire, hopw, GateOp.ctrlVal]; exact hc0_x1_ev env)).1
      have hcw_x1_ev : ∀ env, C.evalGate (applyPartial (assign1 x true) env) w = true := fun env => by
        simpa [hopw, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 x true) hw hu0w
          (fun env => by simp only [Circuit.evalWire, hopw, GateOp.ctrlVal]; exact hc0_x1_ev env)).2 env
      -- Neither `h0` nor `h1` can consume `w` (else duplicate gate `h0 = x ∨ (0 ∨ X) = w`)!
      have hw_not_h0 : ¬ (C.gate h0).usesWire (.gate w) := fun hu => by
        have hw_lt_h0 : w < h0 := by
          have ⟨hl, hr⟩ := hmin.1.1 h0 hh0_lt
          rcases hu with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
        apply mon_min_no_reducible_gate hmin hh0_lt (r := Lit.gate w false) hw_lt_h0 rfl
        intro env
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh0_lt (by intro h; cases h) hh0_x hu env, hh0_op]
        simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
        rw [mon_evalGate_with_other hmin hw hu0w env, hopw]
        simp only [Circuit.evalWire, h0_eval env]
        cases env x <;> cases env y <;> cases C.evalWire env (otherWire (C.gate w) (.gate 0)) <;> rfl
      have hw_not_h1 : ¬ (C.gate h1).usesWire (.gate w) := fun hu => by
        have hw_lt_h1 : w < h1 := by
          have ⟨hl, hr⟩ := hmin.1.1 h1 hh1_lt
          rcases hu with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
        apply mon_min_no_reducible_gate hmin hh1_lt (r := Lit.gate w false) hw_lt_h1 rfl
        intro env
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh1_lt (by intro h; cases h) hh1_y hu env, hh1_op]
        simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
        rw [mon_evalGate_with_other hmin hw hu0w env, hopw]
        simp only [Circuit.evalWire, h0_eval env]
        cases env x <;> cases env y <;> cases C.evalWire env (otherWire (C.gate w) (.gate 0)) <;> rfl
      have hno_out_w := constUnder_not_out hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hcw_x1
      rcases mon_min_gate_live hmin hw with ho | ⟨r, hwr, hr, huwr⟩
      · exact hno_out_w ho
      have hr_ne_h0 : r ≠ h0 := fun e => hw_not_h0 (e ▸ huwr)
      have hr_ne_h1 : r ≠ h1 := fun e => hw_not_h1 (e ▸ huwr)
      -- Under `σ10 = (x=1, y=0)`, `0, h0, h1, w, r` are 5 distinct gates in `deadUnder C σ10`!
      have hext10 : ∀ t b, assign1 x true t = some b → σ10 t = some b := by
        intro t b h; simp only [assign1] at h; split at h
        · rename_i ht; subst ht; simp [σ10, r5Assign2] at h ⊢; exact h
        · cases h
      have hnd5 : [0, h0, h1, w, r].Nodup := by
        simp [Nat.ne_of_lt hh0_pos, Nat.ne_of_lt hh1_pos, Nat.ne_of_lt hw_pos,
              show 0 ≠ r by omega, hh0_ne_h1, hw_ne_h0.symm, hr_ne_h0.symm,
              hw_ne_h1.symm, hr_ne_h1.symm, Nat.ne_of_lt hwr]
      have hall5 : ∀ i ∈ [0, h0, h1, w, r], i < C.size ∧ deadUnder C σ10 i = true := by
        intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpos, r5_deadUnder_mono hext10 (by simp [deadUnder, hc0_x1])⟩
        · exact ⟨hh0_lt, r5_deadUnder_mono hext10 (by simp [deadUnder, hch0_x1])⟩
        · exact ⟨hh1_lt, r5_deadUnder_of_uses_var σ10 (by simp [σ10, r5Assign2, Ne.symm hxy]) hh1_y⟩
        · exact ⟨hw, r5_deadUnder_mono hext10 (by simp [deadUnder, hcw_x1])⟩
        · exact ⟨hr, r5_deadUnder_mono hext10 (r5_deadUnder_of_uses_const hmin.1 (assign1 x true) hr hcw_x1 huwr)⟩
      -- Every consumer of `0` is `w` (if `0 → r` then `r` has inputs `0` and `w = 0 ∨ X`, absorption!).
      have honly_0 : ∀ j < C.size, (C.gate j).usesWire (.gate 0) → j = w := by
        intro j hj hu0j
        have hdj := r5_deadUnder_mono hext10 (r5_deadUnder_of_uses_const hmin.1 (assign1 x true) hj hc0_x1 hu0j)
        have hjm := mem_of_countTrue_le_length hnd5 hall5 hD_10 hj hdj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
        rcases hjm with rfl | rfl | rfl | rfl | rfl
        · have ⟨hl, hr'⟩ := hmin.1.1 0 hpos
          have hlt0 : 0 < 0 := by rcases hu0j with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
          omega
        · exact (h0_not_h0 hu0j).elim
        · exact (h0_not_h1 hu0j).elim
        · rfl
        · exact (mon_min_no_absorption_gate hmin hpos hw hr hu0w hu0j huwr).elim
      -- `h0` is constant under `x = 1`, so it feeds some `k ∈ {w, r}`!
      have hno_out_h0 := constUnder_not_out hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hch0_x1
      rcases mon_min_gate_live hmin hh0_lt with ho | ⟨k, hh0k, hk, hu_h0_k⟩
      · exact hno_out_h0 ho
      have hdk := r5_deadUnder_mono hext10 (r5_deadUnder_of_uses_const hmin.1 (assign1 x true) hk hch0_x1 hu_h0_k)
      have hkm := mem_of_countTrue_le_length hnd5 hall5 hD_10 hk hdk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      have hk_wr : k = w ∨ k = r := by
        rcases hkm with rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hh0_not_h1 hu_h0_k).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hk_wr with hkw | hkr
      · -- `h0 → w`: `w = 0 ∨ h0 = y ∨ h0`, so rewiring `0 ↦ y` in `w` makes `0` dead!
        subst k
        let gNew : Gate α := ⟨.or, Lit.var y false, Lit.gate h0 false⟩
        have hgNew_lt : gNew.lt w := ⟨trivial, hh0k⟩
        have hgNew_eq : ∀ env, gNew.op.eval (C.evalLit env gNew.lhs) (C.evalLit env gNew.rhs) = C.evalGate env w := by
          intro env
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hw (fun h => by have := Wire.gate.inj h; omega) hu0w hu_h0_k env, hopw]
          simp only [gNew, Circuit.evalLit, Lit.var, Lit.gate, Circuit.evalWire, Bool.xor_false, h0_eval env]
          rw [mon_evalGate_with_other hmin hh0_lt hh0_x env, hh0_op]
          simp only [Circuit.evalWire]
          cases env x <;> cases env y <;> cases C.evalWire env (otherWire (C.gate h0) (.var x)) <;> rfl
        let C1 := replaceGate C w gNew
        have hC1wf : C1.WellFormed := replaceGate_wf hmin.1 hgNew_lt
        have hC1mon : C1.IsMonotone := replaceGate_mon hmin.2.1 ⟨rfl, rfl⟩
        have hC1ev : C1.eval = f := by rw [replaceGate_eval hmin.1 hgNew_lt hgNew_eq, hmin.2.2.1]
        have hno_out0 : C1.out.wire ≠ .gate 0 :=
          constUnder_not_out hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hc0_x1
        have hno_g0 : ∀ j < C1.size, ¬ (C1.gate j).usesWire (.gate 0) := by
          intro j hj huse
          by_cases hjw : j = w
          · subst hjw
            simp only [C1, replaceGate, ite_true, Gate.usesWire, gNew, Lit.var, Lit.gate] at huse
            rcases huse with h | h
            · cases h
            · have := Wire.gate.inj h; omega
          · simp only [C1, replaceGate, hjw, ite_false] at huse
            exact hjw (honly_0 j hj huse)
        let C2 := inlineGate C1 0 (Lit.const false)
        have hC2wf := inlineGate_wf hC1wf hpos (r := Lit.const false) trivial
        have hC2mon := inlineGate_mon hC1mon hpos (r := Lit.const false) rfl
        have hC2ev : C2.eval = f := by rw [inlineGate_eval_unused hC1wf hpos hno_g0 hno_out0, hC1ev]
        have hle := hmin.2.2.2 C2 hC2wf hC2mon hC2ev
        simp only [C2, C1, inlineGate, replaceGate] at hle; omega
      · -- `h0 → r`: `r` has inputs `w` and `h0`, both constant `true` under `x = 1`!
        subst k
        have hcr_x1 : constUnder C (assign1 x true) r = true := by
          rw [constUnder_iff]; refine ⟨(C.gate r).op.eval true true, fun env => ?_⟩
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr (fun h => hw_ne_h0 (Wire.gate.inj h)) huwr hu_h0_k]
          simp only [Circuit.evalWire, hcw_x1_ev env, hch0_x1_ev env]
        have hno_out_r := constUnder_not_out hmin.2.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hcr_x1
        rcases mon_min_gate_live hmin hr with ho | ⟨r', hrr', hr', hu_r_r'⟩
        · exact hno_out_r ho
        have hdr'_x1 := r5_deadUnder_of_uses_const hmin.1 (assign1 x true) hr' hcr_x1 hu_r_r'
        by_cases hr'h1 : r' = h1
        · -- `{0, h0, w, r, h1} ⊆ deadUnder C (assign1 x true)` has size `5 > 4`!
          subst r'
          have hnd5' : [0, h0, w, r, h1].Nodup := by
            simp [Nat.ne_of_lt hh0_pos, Nat.ne_of_lt hw_pos, show 0 ≠ r by omega, Nat.ne_of_lt hh1_pos,
                  hw_ne_h0.symm, hr_ne_h0.symm, hh0_ne_h1, Nat.ne_of_lt hwr, hw_ne_h1, Nat.ne_of_lt hrr']
          have h5 := list_length_le_countTrue (P := deadUnder C (assign1 x true)) (L := [0, h0, w, r, h1]) hnd5' (fun i hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hpos, by simp [deadUnder, hc0_x1]⟩
            · exact ⟨hh0_lt, by simp [deadUnder, hch0_x1]⟩
            · exact ⟨hw, by simp [deadUnder, hcw_x1]⟩
            · exact ⟨hr, by simp [deadUnder, hcr_x1]⟩
            · exact ⟨hr', hdr'_x1⟩)
          simp only [List.length_cons, List.length_nil] at h5; omega
        · -- `r' ∉ {0, h0, h1, w, r}` yet `r' ∈ deadUnder C σ10`!
          have hdr'_10 := r5_deadUnder_mono hext10 hdr'_x1
          have hm := mem_of_countTrue_le_length hnd5 hall5 hD_10 hr' hdr'_10
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact hr'h1 rfl
          · omega
          · omega

  -- Step 2.2: `0` is constant `false` under `σ00`, and `fo(0) = 1` (`out(0) = {c1}`, AND gate)!
  have hc0_00 : constUnder C σ00 0 = true := by
    rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
    rw [h0_eval]; simp [applyPartial, σ00, r5Assign2, hxy.symm]
  have hno_out0_00 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hc0_00
  rcases mon_min_gate_live hmin hpos with ho | ⟨c1, hc1_pos, hc1_lt, hu_0_c1⟩
  · exact hno_out0_00 ho
  have hc1_op : (C.gate c1).op = .and := h0_consumers_and c1 hc1_lt hu_0_c1
  have hc1_ne_h0 : c1 ≠ h0 := fun e => h0_not_h0 (e ▸ hu_0_c1)
  have hc1_ne_h1 : c1 ≠ h1 := fun e => h0_not_h1 (e ▸ hu_0_c1)
  have hcc1_00 : constUnder C σ00 c1 = true :=
    (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hc1_lt hu_0_c1
      (fun env => by simp only [Circuit.evalWire, h0_eval, applyPartial, σ00, r5Assign2, hxy.symm, hc1_op, GateOp.ctrlVal]; rfl)).1
  have hcc1_00_ev : ∀ env, C.evalGate (applyPartial σ00 env) c1 = false := fun env => by
    simpa [hc1_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hc1_lt hu_0_c1
      (fun env => by simp only [Circuit.evalWire, h0_eval, applyPartial, σ00, r5Assign2, hxy.symm, hc1_op, GateOp.ctrlVal]; rfl)).2 env
  have honly_0 : ∀ j < C.size, (C.gate j).usesWire (.gate 0) → j = c1 := by
    intro c2 hc2 hu_0_c2
    apply Classical.byContradiction; intro hne12
    have hc2_pos : 0 < c2 := by
      have ⟨hl, hr⟩ := hmin.1.1 c2 hc2; rcases hu_0_c2 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    have hc2_op : (C.gate c2).op = .and := h0_consumers_and c2 hc2 hu_0_c2
    have hc2_ne_h0 : c2 ≠ h0 := fun e => h0_not_h0 (e ▸ hu_0_c2)
    have hc2_ne_h1 : c2 ≠ h1 := fun e => h0_not_h1 (e ▸ hu_0_c2)
    have hcc2_00 : constUnder C σ00 c2 = true :=
      (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hc2 hu_0_c2
        (fun env => by simp only [Circuit.evalWire, h0_eval, applyPartial, σ00, r5Assign2, hxy.symm, hc2_op, GateOp.ctrlVal]; rfl)).1
    have hcc2_00_ev : ∀ env, C.evalGate (applyPartial σ00 env) c2 = false := fun env => by
      simpa [hc2_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hc2 hu_0_c2
        (fun env => by simp only [Circuit.evalWire, h0_eval, applyPartial, σ00, r5Assign2, hxy.symm, hc2_op, GateOp.ctrlVal]; rfl)).2 env
    have hnd5 : [0, h0, h1, c1, c2].Nodup := by
      simp [Nat.ne_of_lt hh0_pos, Nat.ne_of_lt hh1_pos, Nat.ne_of_lt hc1_pos, Nat.ne_of_lt hc2_pos,
            hh0_ne_h1, hc1_ne_h0.symm, hc2_ne_h0.symm, hc1_ne_h1.symm, hc2_ne_h1.symm, Ne.symm hne12]
    have hall5 : ∀ i ∈ [0, h0, h1, c1, c2], i < C.size ∧ deadUnder C σ00 i = true := by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hpos, by simp [deadUnder, hc0_00]⟩
      · exact ⟨hh0_lt, r5_deadUnder_of_uses_var σ00 (by simp [σ00, r5Assign2]) hh0_x⟩
      · exact ⟨hh1_lt, r5_deadUnder_of_uses_var σ00 (by simp [σ00, r5Assign2, hxy.symm]) hh1_y⟩
      · exact ⟨hc1_lt, by simp [deadUnder, hcc1_00]⟩
      · exact ⟨hc2, by simp [deadUnder, hcc2_00]⟩
    -- Neither `c1 → c2` nor `c2 → c1` (absorption)!
    have hc1_not_c2 : ¬ (C.gate c2).usesWire (.gate c1) := fun hu =>
      mon_min_no_absorption_gate hmin hpos hc1_lt hc2 hu_0_c1 hu_0_c2 hu
    have hc2_not_c1 : ¬ (C.gate c1).usesWire (.gate c2) := fun hu =>
      mon_min_no_absorption_gate hmin hpos hc2 hc1_lt hu_0_c2 hu_0_c1 hu
    have hno_oc1 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcc1_00
    have hno_oc2 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcc2_00
    rcases mon_min_gate_live hmin hc1_lt with ho | ⟨q1, hq1_c1, hq1, hu_c1_q1⟩
    · exact hno_oc1 ho
    rcases mon_min_gate_live hmin hc2 with ho | ⟨q2, hq2_c2, hq2, hu_c2_q2⟩
    · exact hno_oc2 ho
    have hq1_m := mem_of_countTrue_le_length hnd5 hall5 hD_00 hq1 (r5_deadUnder_of_uses_const hmin.1 σ00 hq1 hcc1_00 hu_c1_q1)
    have hq2_m := mem_of_countTrue_le_length hnd5 hall5 hD_00 hq2 (r5_deadUnder_of_uses_const hmin.1 σ00 hq2 hcc2_00 hu_c2_q2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1_m hq2_m
    have hq1_h : q1 = h0 ∨ q1 = h1 := by
      rcases hq1_m with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
      · exact (hc1_not_c2 hu_c1_q1).elim
    have hq2_h : q2 = h0 ∨ q2 = h1 := by
      rcases hq2_m with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hc2_not_c1 hu_c2_q2).elim
      · omega
    -- Helper: if `ca → ha` (with `ha = a ∨ ca`), then under `σ00`, `ha` is constant `false`,
    -- forcing `out(ha) = {cb}`, which makes `cb = 0 ∧ ha = ha` (duplicate gate)!
    have hkill : ∀ {a b : α} {ha hb ca cb : Nat}, a ≠ b →
        ha < C.size → hb < C.size → ca < C.size → cb < C.size →
        (C.gate 0).usesWire (.var a) → (C.gate 0).usesWire (.var b) →
        (C.gate ha).op = .or → (C.gate ha).usesWire (.var a) →
        ¬ (C.gate hb).usesWire (.gate ha) →
        (C.gate ca).op = .and → (C.gate ca).usesWire (.gate 0) → (C.gate ha).usesWire (.gate ca) →
        (C.gate cb).op = .and → (C.gate cb).usesWire (.gate 0) →
        (∀ env, C.evalGate (applyPartial σ00 env) ca = false) →
        (∀ j < C.size, deadUnder C σ00 j = true → j = 0 ∨ j = ha ∨ j = hb ∨ j = ca ∨ j = cb) →
        σ00 a = some false → False := by
      intro a b ha hb ca cb hab hha hhb hca hcb hu0a hu0b hopa hua hnab hopca hu0ca hucaha hopcb hu0cb hevca hdom hσa
      have hcha_00 : constUnder C σ00 ha = true := by
        rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (by intro h; cases h) hua hucaha, hopa]
        simp only [Circuit.evalWire, applyPartial, hσa, hevca env]; rfl
      have hno_oha := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcha_00
      rcases mon_min_gate_live hmin hha with ho | ⟨r, hhar, hr, hur⟩
      · exact hno_oha ho
      have hrm := hdom r hr (r5_deadUnder_of_uses_const hmin.1 σ00 hr hcha_00 hur)
      have hca_lt_ha : ca < ha := by
        have ⟨hl, hr'⟩ := hmin.1.1 ha hha; rcases hucaha with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
      have hr_eq_cb : r = cb := by
        rcases hrm with rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hnab hur).elim
        · omega
        · rfl
      subst hr_eq_cb
      -- Now `cb = 0 ∧ ha` where `ha = a ∨ (0 ∧ X)`, so `cb = ha`!
      apply mon_min_no_reducible_gate hmin hcb (r := Lit.gate ha false) hhar rfl
      intro env
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hcb (fun h => by have := Wire.gate.inj h; omega) hu0cb hur env, hopcb]
      simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (by intro h; cases h) hua hucaha env, hopa]
      simp only [Circuit.evalWire]
      rw [mon_evalGate_with_other hmin hca hu0ca env, hopca]
      simp only [Circuit.evalWire]
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hab (Wire.var.inj h)) hu0a hu0b env, h0_op]
      simp only [Circuit.evalWire]
      cases env a <;> cases env b <;> cases C.evalWire env (otherWire (C.gate ca) (.gate 0)) <;> rfl
    have hdom5 : ∀ j < C.size, deadUnder C σ00 j = true → j = 0 ∨ j = h0 ∨ j = h1 ∨ j = c1 ∨ j = c2 := by
      intro j hj hdj; have := mem_of_countTrue_le_length hnd5 hall5 hD_00 hj hdj; simpa using this
    rcases hq1_h with rfl | rfl
    · exact hkill hxy hh0_lt hh1_lt hc1_lt hc2 h0_x h0_y hh0_op hh0_x hh0_not_h1 hc1_op hu_0_c1 hu_c1_q1 hc2_op hu_0_c2 hcc1_00_ev hdom5 (by simp [σ00, r5Assign2])
    · exact hkill hxy.symm hh1_lt hh0_lt hc1_lt hc2 h0_y h0_x hh1_op hh1_y hh1_not_h0 hc1_op hu_0_c1 hu_c1_q1 hc2_op hu_0_c2 hcc1_00_ev
        (fun j hj hdj => by rcases hdom5 j hj hdj with h | h | h | h | h <;> simp [h]) (by simp [σ00, r5Assign2, hxy.symm])

  -- Step 2.3: `c1` feeds neither `h0` nor `h1`!
  have hc1_not_h : ∀ {a b : α} {ha hb : Nat}, a ≠ b →
      0 < ha → ha < C.size → 0 < hb → hb < C.size → ha ≠ hb →
      (C.gate 0).usesWire (.var a) → (C.gate 0).usesWire (.var b) →
      (C.gate ha).op = .or → (C.gate hb).op = .or →
      (C.gate ha).usesWire (.var a) → (C.gate hb).usesWire (.var b) →
      ¬ (C.gate hb).usesWire (.gate ha) → ¬ (C.gate ha).usesWire (.gate hb) →
      ¬ (C.gate ha).usesWire (.gate 0) → ¬ (C.gate hb).usesWire (.gate 0) →
      c1 ≠ ha → c1 ≠ hb → σ00 a = some false → σ00 b = some false →
      ¬ (C.gate ha).usesWire (.gate c1) := by
    intro a b ha hb hab hha0 hha hhb0 hhb hne hu0a hu0b hopa hopb hua hub hnab hnba h0na h0nb hc1a hc1b hσa hσb hu_c1_ha
    have hc1_lt_ha : c1 < ha := by
      have ⟨hl, hr⟩ := hmin.1.1 ha hha; rcases hu_c1_ha with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    by_cases hfo1 : ∀ j < C.size, (C.gate j).usesWire (.gate c1) → j = ha
    · -- `out(c1) = {ha}`: rewire `c1` from `(0 ∧ Z)` to `(b ∧ Z)`, preserving all gates `≠ c1`, and delete unused `0`!
      let Z := otherWire (C.gate c1) (.gate 0)
      have hZ_lt : Z.lt c1 := otherWire_lt hmin.1 hc1_lt (.gate 0)
      let gNew : Gate α := ⟨.and, Lit.var b false, ⟨Z, false⟩⟩
      have hgNew_lt : gNew.lt c1 := ⟨trivial, hZ_lt⟩
      let C1 := replaceGate C c1 gNew
      have hC1wf : C1.WellFormed := replaceGate_wf hmin.1 hgNew_lt
      have hC1mon : C1.IsMonotone := replaceGate_mon hmin.2.1 ⟨rfl, rfl⟩
      have hC1_eq : ∀ env j, j < C.size → j ≠ c1 → C1.evalGate env j = C.evalGate env j := by
        intro env j
        induction j using Nat.strongRecOn with
        | _ j ih =>
          intro hj hjne
          by_cases hjha : j = ha
          · subst j
            have hC1_c1 : C1.evalGate env c1 = (env b && C.evalWire env Z) := by
              rw [Circuit.evalGate_eq hC1wf env hc1_lt]
              have hgt : C1.gate c1 = gNew := by simp [C1, replaceGate]
              rw [hgt]; simp only [gNew, GateOp.eval, Circuit.evalLit, Lit.var, Bool.xor_false]
              congr 1
              cases hZw : Z with
              | const _ => rfl
              | var _ => rfl
              | gate p =>
                rw [hZw] at hZ_lt
                exact ih p (Nat.lt_trans hZ_lt hc1_lt_ha) (Nat.lt_trans hZ_lt hc1_lt) (Nat.ne_of_lt hZ_lt)
            have hC1_ha_gt : C1.gate ha = C.gate ha := by simp [C1, replaceGate, hc1a.symm]
            rw [mon_evalGate_two_wires hC1wf hC1mon hj (by intro h; cases h) (hC1_ha_gt ▸ hua) (hC1_ha_gt ▸ hu_c1_ha) env]
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hj (by intro h; cases h) hua hu_c1_ha env, hC1_ha_gt, hopa]
            simp only [Circuit.evalWire, hC1_c1]
            rw [mon_evalGate_with_other hmin hc1_lt hu_0_c1 env, hc1_op]
            simp only [Circuit.evalWire]
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hab (Wire.var.inj h)) hu0a hu0b env, h0_op]
            simp only [Circuit.evalWire, Z]
            cases env a <;> cases env b <;> cases C.evalWire env (otherWire (C.gate c1) (.gate 0)) <;> rfl
          · have hC1_j_gt : C1.gate j = C.gate j := by simp [C1, replaceGate, hjne]
            rw [Circuit.evalGate_eq hC1wf env hj, Circuit.evalGate_eq hmin.1 env hj, hC1_j_gt]
            have hW : ∀ w : Wire α, w.lt j → (C.gate j).usesWire w → C1.evalWire env w = C.evalWire env w := by
              intro w hw huse
              cases w with
              | const _ => rfl
              | var _ => rfl
              | gate p =>
                have hpne : p ≠ c1 := fun e => hjha (hfo1 j hj (e ▸ huse))
                exact ih p hw (Nat.lt_trans hw hj) hpne
            have ⟨hl, hr⟩ := hmin.1.1 j hj
            simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
      have hno_oc1 : C.out.wire ≠ .gate c1 :=
        constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcc1_00
      have hC1ev : C1.eval = f := by
        rw [← hmin.2.2.1]; funext env; simp only [Circuit.eval, Circuit.evalLit]
        have ho := hmin.1.2
        change xor (C1.evalWire env C.out.wire) C.out.neg = xor (C.evalWire env C.out.wire) C.out.neg
        cases hw : C.out.wire with
        | const _ => rfl
        | var _ => rfl
        | gate p =>
          rw [hw] at ho; have hpne : p ≠ c1 := fun e => hno_oc1 (hw.trans (congrArg Wire.gate e))
          exact congrArg (fun b => xor b C.out.neg) (hC1_eq env p ho hpne)
      have hno_g0 : ∀ j < C1.size, ¬ (C1.gate j).usesWire (.gate 0) := by
        intro j hj hu
        by_cases hjc : j = c1
        · subst hjc
          simp only [C1, replaceGate, ite_true, Gate.usesWire, gNew, Lit.var] at hu
          rcases hu with h | h
          · cases h
          · exact otherWire_ne hmin hc1_lt hu_0_c1 h
        · simp only [C1, replaceGate, hjc, ite_false] at hu
          exact hjc (honly_0 j hj hu)
      let C2 := inlineGate C1 0 (Lit.const false)
      have hC2wf := inlineGate_wf hC1wf hpos (r := Lit.const false) trivial
      have hC2mon := inlineGate_mon hC1mon hpos (r := Lit.const false) rfl
      have hC2ev : C2.eval = f := by
        rw [inlineGate_eval_unused hC1wf hpos hno_g0 hno_out0_00, hC1ev]
      have hle := hmin.2.2.2 C2 hC2wf hC2mon hC2ev
      simp only [C2, C1, inlineGate, replaceGate] at hle; omega
    · -- `fo(c1) ≥ 2`: some `w ≠ ha` consumes `c1`!
      have hex_w : ∃ w < C.size, w ≠ ha ∧ (C.gate w).usesWire (.gate c1) := by
        apply Classical.byContradiction; intro hno; apply hfo1
        intro j hj hu; apply Classical.byContradiction; intro hne'; exact hno ⟨j, hj, hne', hu⟩
      rcases hex_w with ⟨w, hw, hw_ne_ha, hu_c1_w⟩
      have hc1_lt_w : c1 < w := by
        have ⟨hl, hr⟩ := hmin.1.1 w hw; rcases hu_c1_w with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      have hcha_00 : constUnder C σ00 ha = true := by
        rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (by intro h; cases h) hua hu_c1_ha, hopa]
        simp only [Circuit.evalWire, applyPartial, hσa, hcc1_00_ev env]; rfl
      have hcha_00_ev : ∀ env, C.evalGate (applyPartial σ00 env) ha = false := by
        intro env
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (by intro h; cases h) hua hu_c1_ha, hopa]
        simp only [Circuit.evalWire, applyPartial, hσa, hcc1_00_ev env]; rfl
      have hno_oha := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcha_00
      rcases mon_min_gate_live hmin hha with ho | ⟨r, hhar, hr, hur⟩
      · exact hno_oha ho
      by_cases hwhb : w = hb
      · -- `c1 → hb` too! Both `ha = hb = false` under `σ00`!
        subst hwhb
        have hchb_00 : constUnder C σ00 w = true := by
          rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (by intro h; cases h) hub hu_c1_w, hopb]
          simp only [Circuit.evalWire, applyPartial, hσb, hcc1_00_ev env]; rfl
        have hchb_00_ev : ∀ env, C.evalGate (applyPartial σ00 env) w = false := by
          intro env
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (by intro h; cases h) hub hu_c1_w, hopb]
          simp only [Circuit.evalWire, applyPartial, hσb, hcc1_00_ev env]; rfl
        have hno_ohb := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hchb_00
        rcases mon_min_gate_live hmin hhb with ho | ⟨rb, hwrb, hrb, hurb⟩
        · exact hno_ohb ho
        have hr_ne_hb : r ≠ w := fun e => hnab (e ▸ hur)
        have hnd5 : [0, c1, ha, w, r].Nodup := by
          simp [Nat.ne_of_lt hc1_pos, show 0 ≠ ha by omega, show 0 ≠ w by omega, show 0 ≠ r by omega,
                hc1a, hc1b, show c1 ≠ r by omega, hne, Nat.ne_of_lt hhar, hr_ne_hb.symm]
        have hall5 : ∀ i ∈ [0, c1, ha, w, r], i < C.size ∧ deadUnder C σ00 i = true := by
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hpos, by simp [deadUnder, hc0_00]⟩
          · exact ⟨hc1_lt, by simp [deadUnder, hcc1_00]⟩
          · exact ⟨hha, by simp [deadUnder, hcha_00]⟩
          · exact ⟨hhb, by simp [deadUnder, hchb_00]⟩
          · exact ⟨hr, r5_deadUnder_of_uses_const hmin.1 σ00 hr hcha_00 hur⟩
        have hrb_m := mem_of_countTrue_le_length hnd5 hall5 hD_00 hrb (r5_deadUnder_of_uses_const hmin.1 σ00 hrb hchb_00 hurb)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrb_m
        have hrb_eq : rb = r := by
          rcases hrb_m with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact (hnba hurb).elim
          · omega
          · rfl
        subst hrb_eq
        cases hopr : (C.gate rb).op
        · -- `rb = ha ∧ w`: constant `false` under `σ00`, so `out(rb)` gives a 6th gate!
          have hcr_00 : constUnder C σ00 rb = true := by
            rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr (fun h => hne (Wire.gate.inj h)) hur hurb, hopr]
            simp only [Circuit.evalWire, hcha_00_ev env, hchb_00_ev env]; rfl
          have hno_or := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcr_00
          rcases mon_min_gate_live hmin hr with ho | ⟨r2, hrr2, hr2, hur2⟩
          · exact hno_or ho
          have hr2_m := mem_of_countTrue_le_length hnd5 hall5 hD_00 hr2 (r5_deadUnder_of_uses_const hmin.1 σ00 hr2 hcr_00 hur2)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2_m
          rcases hr2_m with rfl | rfl | rfl | rfl | rfl <;> omega
        · -- `rb = ha ∨ w = a ∨ b ∨ c1 = 0` (duplicate gate)!
          apply mon_min_no_reducible_gate hmin hr (r := Lit.gate 0 false) (show 0 < rb by omega) rfl
          intro env
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hr (fun h => hne (Wire.gate.inj h)) hur hurb env, hopr]
          simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (by intro h; cases h) hua hu_c1_ha env, hopa]
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (by intro h; cases h) hub hu_c1_w env, hopb]
          simp only [Circuit.evalWire]
          rw [mon_evalGate_with_other hmin hc1_lt hu_0_c1 env, hc1_op]
          simp only [Circuit.evalWire]
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hab (Wire.var.inj h)) hu0a hu0b env, h0_op]
          simp only [Circuit.evalWire, GateOp.eval]
          cases env a <;> cases env b <;> simp
      · -- `w ≠ hb`: `{0, c1, ha, hb, w}` are 5 gates in `deadUnder C σ00`, forcing `r = w`, absorption!
        have hnd5 : [0, c1, ha, hb, w].Nodup := by
          simp [Nat.ne_of_lt hc1_pos, Nat.ne_of_lt hha0, Nat.ne_of_lt hhb0, show 0 ≠ w by omega,
                hc1a, hc1b, Nat.ne_of_lt hc1_lt_w, hne, hw_ne_ha.symm, Ne.symm hwhb]
        have hall5 : ∀ i ∈ [0, c1, ha, hb, w], i < C.size ∧ deadUnder C σ00 i = true := by
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hpos, by simp [deadUnder, hc0_00]⟩
          · exact ⟨hc1_lt, by simp [deadUnder, hcc1_00]⟩
          · exact ⟨hha, by simp [deadUnder, hcha_00]⟩
          · exact ⟨hhb, r5_deadUnder_of_uses_var σ00 (by rw [hσb]; rfl) hub⟩
          · exact ⟨hw, r5_deadUnder_of_uses_const hmin.1 σ00 hw hcc1_00 hu_c1_w⟩
        have hrm := mem_of_countTrue_le_length hnd5 hall5 hD_00 hr (r5_deadUnder_of_uses_const hmin.1 σ00 hr hcha_00 hur)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        have hr_eq : r = w := by
          rcases hrm with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · exact (hnab hur).elim
          · rfl
        subst hr_eq
        exact mon_min_no_absorption_gate hmin hc1_lt hha hr hu_c1_ha hu_c1_w hur
  have hc1_not_h0 : ¬ (C.gate h0).usesWire (.gate c1) :=
    hc1_not_h hxy hh0_pos hh0_lt hh1_pos hh1_lt hh0_ne_h1 h0_x h0_y hh0_op hh1_op hh0_x hh1_y hh0_not_h1 hh1_not_h0
      h0_not_h0 h0_not_h1 hc1_ne_h0 hc1_ne_h1 (by simp [σ00, r5Assign2]) (by simp [σ00, r5Assign2, hxy.symm])
  have hc1_not_h1 : ¬ (C.gate h1).usesWire (.gate c1) :=
    hc1_not_h hxy.symm hh1_pos hh1_lt hh0_pos hh0_lt hh0_ne_h1.symm h0_y h0_x hh1_op hh0_op hh1_y hh0_x hh1_not_h0 hh0_not_h1
      h0_not_h1 h0_not_h0 hc1_ne_h1 hc1_ne_h0 (by simp [σ00, r5Assign2, hxy.symm]) (by simp [σ00, r5Assign2])

  -- Step 2.4: `out(c1) = {q}` (OR gate), and `h0, h1` feed neither `c1` nor `q`!
  have hno_oc1_00 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcc1_00
  rcases mon_min_gate_live hmin hc1_lt with ho | ⟨q, hq_c1, hq_lt, hu_c1_q⟩
  · exact hno_oc1_00 ho
  have hq_ne_h0 : q ≠ h0 := fun e => hc1_not_h0 (e ▸ hu_c1_q)
  have hq_ne_h1 : q ≠ h1 := fun e => hc1_not_h1 (e ▸ hu_c1_q)
  have hndS5 : [0, h0, h1, c1, q].Nodup := by
    simp [Nat.ne_of_lt hh0_pos, Nat.ne_of_lt hh1_pos, Nat.ne_of_lt hc1_pos, show 0 ≠ q by omega,
          hh0_ne_h1, hc1_ne_h0.symm, hq_ne_h0.symm, hc1_ne_h1.symm, hq_ne_h1.symm, Nat.ne_of_lt hq_c1]
  have hallS5 : ∀ i ∈ [0, h0, h1, c1, q], i < C.size ∧ deadUnder C σ00 i = true := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hpos, by simp [deadUnder, hc0_00]⟩
    · exact ⟨hh0_lt, r5_deadUnder_of_uses_var σ00 (by simp [σ00, r5Assign2]) hh0_x⟩
    · exact ⟨hh1_lt, r5_deadUnder_of_uses_var σ00 (by simp [σ00, r5Assign2, hxy.symm]) hh1_y⟩
    · exact ⟨hc1_lt, by simp [deadUnder, hcc1_00]⟩
    · exact ⟨hq_lt, r5_deadUnder_of_uses_const hmin.1 σ00 hq_lt hcc1_00 hu_c1_q⟩
  have hS5_exact : ∀ j < C.size, deadUnder C σ00 j = true →
      j = 0 ∨ j = h0 ∨ j = h1 ∨ j = c1 ∨ j = q := by
    intro j hj hdj; have := mem_of_countTrue_le_length hndS5 hallS5 hD_00 hj hdj; simpa using this
  have hS5_count : countTrue (deadUnder C σ00) C.size = 5 := by
    have hge := list_length_le_countTrue hndS5 hallS5
    simp only [List.length_cons, List.length_nil] at hge; omega
  have honly_c1 : ∀ j < C.size, (C.gate j).usesWire (.gate c1) → j = q := by
    intro j hj huj
    rcases hS5_exact j hj (r5_deadUnder_of_uses_const hmin.1 σ00 hj hcc1_00 huj) with hj0 | hj0 | hj1 | hjc1 | hjq
    · subst j; have ⟨hl, hr⟩ := hmin.1.1 0 hpos
      have hlt0 : c1 < 0 := by rcases huj with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      omega
    · subst j; exact (hc1_not_h0 huj).elim
    · subst j; exact (hc1_not_h1 huj).elim
    · subst j; have ⟨hl, hr⟩ := hmin.1.1 c1 hc1_lt
      have hltc : c1 < c1 := by rcases huj with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      omega
    · exact hjq
  -- Prove `(C.gate q).op = .or` FIRST (uses only acyclicity + `hh0_not_h1` + `hh1_not_h0`)!
  have hq_op : (C.gate q).op = .or := by
    cases hopq : (C.gate q).op
    · exfalso
      have hcq_00 : constUnder C σ00 q = true :=
        (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hq_lt hu_c1_q
          (fun env => by simp only [Circuit.evalWire, hcc1_00_ev env, hopq, GateOp.ctrlVal])).1
      have hcq_00_ev : ∀ env, C.evalGate (applyPartial σ00 env) q = false := fun env => by
        simpa [hopq, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ00 hq_lt hu_c1_q
          (fun env => by simp only [Circuit.evalWire, hcc1_00_ev env, hopq, GateOp.ctrlVal])).2 env
      have hno_oq := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hcq_00
      rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, huqwq⟩
      · exact hno_oq ho
      rcases hS5_exact wq hwq (r5_deadUnder_of_uses_const hmin.1 σ00 hwq hcq_00 huqwq) with hw0 | hwh0 | hwh1 | hwc1 | hwqq
      · subst wq; omega
      · -- `q → h0`: then `h0 = x ∨ q = false` under `σ00`, and `out(h0)` lies outside `S5`!
        subst wq
        have hch0_00 : constUnder C σ00 h0 = true := by
          rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh0_lt (by intro h; cases h) hh0_x huqwq, hh0_op]
          simp only [Circuit.evalWire, applyPartial, σ00, r5Assign2, ite_true, hcq_00_ev env]; rfl
        have hno_oh0 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hch0_00
        rcases mon_min_gate_live hmin hh0_lt with ho | ⟨r, hh0r, hr, hur⟩
        · exact hno_oh0 ho
        rcases hS5_exact r hr (r5_deadUnder_of_uses_const hmin.1 σ00 hr hch0_00 hur) with hr0 | hrh0 | hrh1 | hrc1 | hrq
        · subst r; omega
        · subst r; omega
        · subst r; exact hh0_not_h1 hur
        · subst r; omega
        · subst r; omega
      · -- `q → h1`: symmetric!
        subst wq
        have hch1_00 : constUnder C σ00 h1 = true := by
          rw [constUnder_iff]; refine ⟨false, fun env => ?_⟩
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh1_lt (by intro h; cases h) hh1_y huqwq, hh1_op]
          simp only [Circuit.evalWire, applyPartial, σ00, r5Assign2, hxy.symm, ite_false, ite_true, hcq_00_ev env]; rfl
        have hno_oh1 := constUnder_not_out hmin.2.2.1 σ00 (by rw [r5_restrictPartial_r5Assign2 f hxy]; exact hnc_00) hch1_00
        rcases mon_min_gate_live hmin hh1_lt with ho | ⟨r, hh1r, hr, hur⟩
        · exact hno_oh1 ho
        rcases hS5_exact r hr (r5_deadUnder_of_uses_const hmin.1 σ00 hr hch1_00 hur) with hr0 | hrh0 | hrh1 | hrc1 | hrq
        · subst r; omega
        · subst r; exact hh1_not_h0 hur
        · subst r; omega
        · subst r; omega
        · subst r; omega
      · subst wq; omega
      · subst wq; omega
    · rfl
  -- Now prove `h0, h1` feed neither `c1` nor `q` (under `x=1` or `y=1`, gives `≥ 5` gates in `deadUnder`!)
  have hh_not_c1_q : ∀ {a : α} {ha : Nat}, 0 < ha → ha < C.size →
      (C.gate 0).usesWire (.var a) → (C.gate ha).op = .or → (C.gate ha).usesWire (.var a) →
      c1 ≠ ha → q ≠ ha → NonConst (restrictFn f a true) →
      countTrue (deadUnder C (assign1 a true)) C.size ≤ 4 →
      ¬ (C.gate c1).usesWire (.gate ha) ∧ ¬ (C.gate q).usesWire (.gate ha) := by
    intro a ha hha0 hha hu0a hopa hua hc1a hqa hnca hDa1
    have hc0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hpos hu0a
      (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).1
    have hc0_ev : ∀ env, C.evalGate (applyPartial (assign1 a true) env) 0 = true := fun env => by
      simpa [h0_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hpos hu0a
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, h0_op, GateOp.ctrlVal])).2 env
    have hcha := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hha hua
      (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hopa, GateOp.ctrlVal])).1
    have hcha_ev : ∀ env, C.evalGate (applyPartial (assign1 a true) env) ha = true := fun env => by
      simpa [hopa, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hha hua
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hopa, GateOp.ctrlVal])).2 env
    constructor
    · intro hu_ha_c1
      have hha_lt_c1 : ha < c1 := by
        have ⟨hl, hr⟩ := hmin.1.1 c1 hc1_lt; rcases hu_ha_c1 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      have hcc1 : constUnder C (assign1 a true) c1 = true := by
        rw [constUnder_iff]; refine ⟨true, fun env => ?_⟩
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hc1_lt (fun h => by have := Wire.gate.inj h; omega) hu_0_c1 hu_ha_c1, hc1_op]
        simp only [Circuit.evalWire, hc0_ev env, hcha_ev env]; rfl
      have hcc1_ev : ∀ env, C.evalGate (applyPartial (assign1 a true) env) c1 = true := by
        intro env
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hc1_lt (fun h => by have := Wire.gate.inj h; omega) hu_0_c1 hu_ha_c1, hc1_op]
        simp only [Circuit.evalWire, hc0_ev env, hcha_ev env]; rfl
      have hcq := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hq_lt hu_c1_q
        (fun env => by simp only [Circuit.evalWire, hcc1_ev env, hq_op, GateOp.ctrlVal])).1
      have hno_oq := constUnder_not_out hmin.2.2.1 (assign1 a true) (by rw [restrictPartial_assign1]; exact hnca) hcq
      rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, huqwq⟩
      · exact hno_oq ho
      have hnd5 : [0, ha, c1, q, wq].Nodup := by
        simp [Nat.ne_of_lt hha0, Nat.ne_of_lt hc1_pos, show 0 ≠ q by omega, show 0 ≠ wq by omega,
              Nat.ne_of_lt hha_lt_c1, show ha ≠ q by omega, show ha ≠ wq by omega,
              Nat.ne_of_lt hq_c1, show c1 ≠ wq by omega, Nat.ne_of_lt hqwq]
      have h5 := list_length_le_countTrue (P := deadUnder C (assign1 a true)) (L := [0, ha, c1, q, wq]) hnd5 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpos, by simp [deadUnder, hc0]⟩
        · exact ⟨hha, by simp [deadUnder, hcha]⟩
        · exact ⟨hc1_lt, by simp [deadUnder, hcc1]⟩
        · exact ⟨hq_lt, by simp [deadUnder, hcq]⟩
        · exact ⟨hwq, r5_deadUnder_of_uses_const hmin.1 (assign1 a true) hwq hcq huqwq⟩)
      simp only [List.length_cons, List.length_nil] at h5; omega
    · intro hu_ha_q
      have hha_lt_q : ha < q := by
        have ⟨hl, hr⟩ := hmin.1.1 q hq_lt; rcases hu_ha_q with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      have hcq := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hq_lt hu_ha_q
        (fun env => by simp only [Circuit.evalWire, hcha_ev env, hq_op, GateOp.ctrlVal])).1
      have hno_oq := constUnder_not_out hmin.2.2.1 (assign1 a true) (by rw [restrictPartial_assign1]; exact hnca) hcq
      rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, huqwq⟩
      · exact hno_oq ho
      have hnd5 : [0, ha, c1, q, wq].Nodup := by
        simp [Nat.ne_of_lt hha0, Nat.ne_of_lt hc1_pos, show 0 ≠ q by omega, show 0 ≠ wq by omega,
              hc1a.symm, Nat.ne_of_lt hha_lt_q, show ha ≠ wq by omega,
              Nat.ne_of_lt hq_c1, show c1 ≠ wq by omega, Nat.ne_of_lt hqwq]
      have h5 := list_length_le_countTrue (P := deadUnder C (assign1 a true)) (L := [0, ha, c1, q, wq]) hnd5 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpos, by simp [deadUnder, hc0]⟩
        · exact ⟨hha, by simp [deadUnder, hcha]⟩
        · exact ⟨hc1_lt, r5_deadUnder_of_uses_const hmin.1 (assign1 a true) hc1_lt hc0 hu_0_c1⟩
        · exact ⟨hq_lt, by simp [deadUnder, hcq]⟩
        · exact ⟨hwq, r5_deadUnder_of_uses_const hmin.1 (assign1 a true) hwq hcq huqwq⟩)
      simp only [List.length_cons, List.length_nil] at h5; omega
  have ⟨hh0_not_c1, hh0_not_q⟩ := hh_not_c1_q hh0_pos hh0_lt h0_x hh0_op hh0_x hc1_ne_h0 hq_ne_h0 hnc_x1 hD_x1
  have ⟨hh1_not_c1, hh1_not_q⟩ := hh_not_c1_q hh1_pos hh1_lt h0_y hh1_op hh1_y hc1_ne_h1 hq_ne_h1 hnc_y1 hD_y1

  /- ==========================================================================
     STEP 3: Locating `z` under `σ00 = (x=0, y=0)` and `σ001 = (x=0, y=0, z=1)`
     ========================================================================== -/
  have hext001 : ∀ t b, σ00 t = some b → σ001 t = some b := by
    intro t b h; simp only [σ00, r5Assign2] at h; split at h
    · rename_i ht; subst ht; simp [σ001, r5Assign3] at h ⊢; exact h
    · split at h
      · rename_i ht1 ht2; subst ht2; simp [σ001, r5Assign3, ht1] at h ⊢; exact h
      · cases h
  have hallS5_001 : ∀ i ∈ [0, h0, h1, c1, q], i < C.size ∧ deadUnder C σ001 i = true :=
    fun i hi => ⟨(hallS5 i hi).1, r5_deadUnder_mono hext001 (hallS5 i hi).2⟩
  -- Key consequence of `|deadUnder C σ001| ≤ 6`: at most ONE gate outside `S5` can be in `deadUnder C σ001`!
  have hS5_001_uniq : ∀ {a b : Nat}, a < C.size → b < C.size →
      a ∉ [0, h0, h1, c1, q] → b ∉ [0, h0, h1, c1, q] →
      deadUnder C σ001 a = true → deadUnder C σ001 b = true → a = b := by
    intro a b ha hb hna hnb hda hdb
    apply Classical.byContradiction; intro hne
    have hnd7 : (a :: b :: [0, h0, h1, c1, q]).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hne, hna], List.nodup_cons.mpr ⟨hnb, hndS5⟩⟩
    have h7 := list_length_le_countTrue (P := deadUnder C σ001) (L := a :: b :: [0, h0, h1, c1, q]) hnd7 (fun i hi => by
      rw [List.mem_cons] at hi; rcases hi with rfl | hi
      · exact ⟨ha, hda⟩
      · rw [List.mem_cons] at hi; rcases hi with rfl | hi
        · exact ⟨hb, hdb⟩
        · exact hallS5_001 i hi)
    simp only [List.length_cons, List.length_nil] at h7; omega
  -- Helper: any consumer of `h0` or `h1` lies outside `S5`!
  have hh0_cons_not_S5 : ∀ w < C.size, (C.gate w).usesWire (.gate h0) → w ∉ [0, h0, h1, c1, q] := by
    intro w hw hu hm
    have hh0w : h0 < w := by
      have ⟨hl, hr⟩ := hmin.1.1 w hw; rcases hu with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact hh0_not_h1 hu
    · exact hh0_not_c1 hu
    · exact hh0_not_q hu
  have hh1_cons_not_S5 : ∀ w < C.size, (C.gate w).usesWire (.gate h1) → w ∉ [0, h0, h1, c1, q] := by
    intro w hw hu hm
    have hh1w : h1 < w := by
      have ⟨hl, hr⟩ := hmin.1.1 w hw; rcases hu with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact hh1_not_h0 hu
    · omega
    · exact hh1_not_c1 hu
    · exact hh1_not_q hu
  -- Step 3.1: `z` does NOT feed `0` or `c1`!
  have hz_not_0 : ¬ (C.gate 0).usesWire (.var z) := fun hu => by
    rcases h0_only_xy _ hu with h | h
    · exact hxz (Wire.var.inj h).symm
    · exact hyz (Wire.var.inj h).symm
  have hz_not_c1 : ¬ (C.gate c1).usesWire (.var z) := fun hu => by
    -- Under `z = 0`: `c1` is const `false`, `q` is in `deadUnder`, and `0` is dead-code (`Pextra`) → 3 > 2!
    have hcc1_z0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 z false) hc1_lt hu
      (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hc1_op, GateOp.ctrlVal])).1
    have hd_c1 : deadUnder C (assign1 z false) c1 = true := by simp [deadUnder, hcc1_z0]
    have hd_q : deadUnder C (assign1 z false) q = true := r5_deadUnder_of_uses_const hmin.1 (assign1 z false) hq_lt hcc1_z0 hu_c1_q
    have h0_nd : deadUnder C (assign1 z false) 0 = false := by
      have h0_nc : constUnder C (assign1 z false) 0 = false := by
        cases h : constUnder C (assign1 z false) 0
        · rfl
        · rw [constUnder_iff] at h; rcases h with ⟨b, hb⟩
          have h1 := hb (fun _ => false); have h2 := hb (fun _ => true)
          rw [h0_eval] at h1 h2; simp [applyPartial, assign1, hxz, hyz] at h1 h2
          rw [h1] at h2; cases h2
      have hwl : wireConstUnder C (assign1 z false) (C.gate 0).lhs.wire = false := by
        rcases h0_only_xy _ (Or.inl rfl) with h | h <;> simp [wireConstUnder, h, assign1, hxz, hyz]
      have hwr : wireConstUnder C (assign1 z false) (C.gate 0).rhs.wire = false := by
        rcases h0_only_xy _ (Or.inr rfl) with h | h <;> simp [wireConstUnder, h, assign1, hxz, hyz]
      simp [deadUnder, frontierUnder, h0_nc, hwl, hwr]
    have h2 := list_length_le_countTrue (L := [c1, q]) (by simp [Nat.ne_of_lt hq_c1]) (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl; exact ⟨hc1_lt, hd_c1⟩; exact ⟨hq_lt, hd_q⟩)
    simp only [List.length_cons, List.length_nil] at h2
    have h1 := countTrue_pos_of_true (P := fun i => i == 0) hpos (by simp)
    have helim := hElim_w0 hlb_z0 (fun i => i == 0)
      (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact h0_nd)
      (fun i _ hi => by
        simp only [beq_iff_eq] at hi; subst hi
        exact ⟨hno_out0_00, fun j hj huj => Or.inl (by rw [honly_0 j hj huj]; exact hcc1_z0)⟩)
    omega
  -- Step 3.2: `z` does NOT feed `h0` (and symmetrically `h1`)!
  have hz_not_h : ∀ {a b : α} {ha hb : Nat}, a ≠ b → a ≠ z → b ≠ z →
      0 < ha → ha < C.size → 0 < hb → hb < C.size → ha ≠ hb →
      (C.gate ha).op = .or → (C.gate hb).op = .or →
      (C.gate ha).usesWire (.var a) → (C.gate hb).usesWire (.var b) →
      (∀ w < C.size, (C.gate w).usesWire (.gate ha) → w ∉ [0, h0, h1, c1, q]) →
      (∀ w < C.size, (C.gate w).usesWire (.gate hb) → w ∉ [0, h0, h1, c1, q]) →
      (∀ i, i ∈ [0, h0, h1, c1, q] ↔ i ∈ [0, ha, hb, c1, q]) →
      DependsOn (restrictFn f a true) z →
      σ00 a = some false → σ00 b = some false →
      ¬ (C.gate ha).usesWire (.var z) := by
    intro a b ha hb hab haz hbz hha0 hha hhb0 hhb hne hopa hopb hua hub hcons_a hcons_b hperm hz_a1 hσa hσb huz_ha
    -- Under `σ00`, `ha = a ∨ z = z`; under `σ001`, `ha = true`!
    have hha_00 : ∀ env, C.evalGate (applyPartial σ00 env) ha = env z := fun env => by
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (fun h => haz (Wire.var.inj h)) hua huz_ha, hopa]
      have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
      simp [Circuit.evalWire, applyPartial, hσa, hσz, GateOp.eval]
    have hcha_001 : constUnder C σ001 ha = true :=
      (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hha huz_ha
        (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hopa, GateOp.ctrlVal])).1
    have hno_oha := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hcha_001
    rcases mon_min_gate_live hmin hha with ho | ⟨w0, hhaw0, hw0, hu_ha_w0⟩
    · exact hno_oha ho
    have hw0_nS5 : w0 ∉ [0, h0, h1, c1, q] := hcons_a w0 hw0 hu_ha_w0
    have hdw0_001 : deadUnder C σ001 w0 = true := r5_deadUnder_of_uses_const hmin.1 σ001 hw0 hcha_001 hu_ha_w0
    -- Since `z ∈ ess(f|_{a=1})` and `a=1` makes `ha` const `true`, `z` must feed some `h2 ≠ ha`!
    have hex_h2 : ∃ h2 < C.size, h2 ≠ ha ∧ (C.gate h2).usesWire (.var z) := by
      apply Classical.byContradiction; intro hno
      have hca_a1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 a true) hha hua
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hopa, GateOp.ctrlVal])).1
      have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 a true) hha
        (fun j hj huj => by
          by_cases hja : j = ha; exact hja; exact (hno ⟨j, hj, hja, huj⟩).elim)
        (mon_min_out_ne_var hmin hpos z) hca_a1
      rw [hmin.2.2.1, restrictPartial_assign1] at hnd
      exact hnd hz_a1
    rcases hex_h2 with ⟨h2, hh2, hh2_ne_ha, huz_h2⟩
    have ⟨_, _, hh2_op⟩ := mon_fo2_or_of_dead2 hmin hha hh2 hh2_ne_ha.symm huz_ha huz_h2 hnc_z0 hD_z0
    -- `h2 ≠ w0` (else `h2 = z ∨ (a ∨ z) = ha`, duplicate gate)!
    have hh2_ne_w0 : h2 ≠ w0 := fun heq => by
      subst heq
      apply mon_min_no_reducible_gate hmin hh2 (r := Lit.gate ha false) hhaw0 rfl
      intro env
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh2 (by intro h; cases h) huz_h2 hu_ha_w0 env, hh2_op]
      simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
      rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hha (fun h => haz (Wire.var.inj h)) hua huz_ha env, hopa]
      simp only [Circuit.evalWire]
      cases env a <;> cases env z <;> rfl
    -- Therefore `h2 ∈ S5` (else both `w0` and `h2` are distinct gates in `deadUnder C σ001 \ S5`)!
    have hh2_in_S5 : h2 ∈ [0, h0, h1, c1, q] := by
      apply Classical.byContradiction; intro hnh2
      have hdh2_001 := r5_deadUnder_of_uses_var σ001 (by simp [σ001, r5Assign3, hxz.symm, hyz.symm]) huz_h2
      exact hh2_ne_w0 (hS5_001_uniq hh2 hw0 hnh2 hw0_nS5 hdh2_001 hdw0_001)
    rw [hperm] at hh2_in_S5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh2_in_S5
    -- Helper: if some gate `k ≠ ha` satisfies `k → w0` and `k|_{σ00} = z`, then `w0|_{σ00} = z` (6th elim gate)!
    have hkill_w0 : ∀ {k : Nat}, k < C.size → k ≠ ha → (C.gate w0).usesWire (.gate k) →
        (∀ env, C.evalGate (applyPartial σ00 env) k = env z) → False := by
      intro k hk hne_k hukw0 hk00
      have hw0_nd00 : deadUnder C σ00 w0 = false := by
        cases h : deadUnder C σ00 w0
        · rfl
        · exfalso; apply hw0_nS5; rcases hS5_exact w0 hw0 h with rfl | rfl | rfl | rfl | rfl <;> simp
      have hw0_ev00 : ∀ env, C.evalGate (applyPartial σ00 env) w0 = C.evalLit (applyPartial σ00 env) (Lit.var z false) := by
        intro env
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hw0 (fun h => hne_k.symm (Wire.gate.inj h)) hu_ha_w0 hukw0]
        simp only [Circuit.evalWire, hha_00 env, hk00 env, Circuit.evalLit, Lit.var, Bool.xor_false]
        have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
        simp only [applyPartial, hσz]
        cases (C.gate w0).op <;> cases env z <;> rfl
      have h6 := hRed_00 hw0 hw0_nd00 (r := Lit.var z false) trivial rfl hw0_ev00
      omega
    rcases hh2_in_S5 with hh20 | hh2a | hh2b | hh2c1 | hh2q
    · subst h2; exact hz_not_0 huz_h2
    · exact hh2_ne_ha hh2a
    · -- `h2 = hb`, so `hb = b ∨ z`!
      subst h2
      have hhb_00 : ∀ env, C.evalGate (applyPartial σ00 env) hb = env z := fun env => by
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (fun h => hbz (Wire.var.inj h)) hub huz_h2, hopb]
        have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
        simp [Circuit.evalWire, applyPartial, hσb, hσz, GateOp.eval]
      have hchb_001 : constUnder C σ001 hb = true :=
        (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hhb huz_h2
          (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hopb, GateOp.ctrlVal])).1
      have hno_ohb := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hchb_001
      rcases mon_min_gate_live hmin hhb with ho | ⟨wb, _, hwb, hu_hb_wb⟩
      · exact hno_ohb ho
      have hwb_eq : wb = w0 :=
        hS5_001_uniq hwb hw0 (hcons_b wb hwb hu_hb_wb) hw0_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hwb hchb_001 hu_hb_wb) hdw0_001
      subst hwb_eq
      exact hkill_w0 hhb hne.symm hu_hb_wb hhb_00
    · subst h2; exact hz_not_c1 huz_h2
    · -- `h2 = q`, so `q = c1 ∨ z`!
      subst h2
      have hq_00 : ∀ env, C.evalGate (applyPartial σ00 env) q = env z := fun env => by
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hq_lt (by intro h; cases h) hu_c1_q huz_h2, hq_op]
        have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
        simp [Circuit.evalWire, applyPartial, hcc1_00_ev env, hσz, GateOp.eval]
      have hcq_001 : constUnder C σ001 q = true :=
        (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt huz_h2
          (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hq_op, GateOp.ctrlVal])).1
      have hcq_001_ev : ∀ env, C.evalGate (applyPartial σ001 env) q = true := fun env => by
        simpa [hq_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt huz_h2
          (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hq_op, GateOp.ctrlVal])).2 env
      have hno_oq := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hcq_001
      rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, hu_q_wq⟩
      · exact hno_oq ho
      by_cases hwq_S5 : wq ∈ [0, h0, h1, c1, q]
      · rw [hperm] at hwq_S5; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq_S5
        rcases hwq_S5 with hw0 | hwa | hwb | hwc | hwq'
        · subst wq; omega
        · -- `wq = ha`: impossible since `ha`'s two inputs are `.var a` and `.var z`!
          subst wq
          have : Wire.gate q = .var a ∨ Wire.gate q = .var z := by
            rcases hua with h1' | h1' <;> rcases huz_ha with h2' | h2'
            · exact (haz (Wire.var.inj (h1'.symm.trans h2'))).elim
            · rcases hu_q_wq with h | h; exact Or.inl (h.symm.trans h1'); exact Or.inr (h.symm.trans h2')
            · rcases hu_q_wq with h | h; exact Or.inr (h.symm.trans h2'); exact Or.inl (h.symm.trans h1')
            · exact (haz (Wire.var.inj (h1'.symm.trans h2'))).elim
          rcases this with h | h <;> cases h
        · -- `wq = hb`: then `hb = b ∨ q`, so `hb|_{σ00} = z` and `hb|_{σ001} = true`!
          subst wq
          have hhb_00 : ∀ env, C.evalGate (applyPartial σ00 env) hb = env z := fun env => by
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hhb (by intro h; cases h) hub hu_q_wq, hopb]
            simp [Circuit.evalWire, applyPartial, hσb, hq_00 env, GateOp.eval]
          have hchb_001 : constUnder C σ001 hb = true :=
            (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hhb hu_q_wq
              (fun env => by simp [Circuit.evalWire, hcq_001_ev env, hopb, GateOp.ctrlVal])).1
          have hno_ohb := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hchb_001
          rcases mon_min_gate_live hmin hhb with ho | ⟨wb, _, hwb, hu_hb_wb⟩
          · exact hno_ohb ho
          have hwb_eq : wb = w0 :=
            hS5_001_uniq hwb hw0 (hcons_b wb hwb hu_hb_wb) hw0_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hwb hchb_001 hu_hb_wb) hdw0_001
          subst hwb_eq
          exact hkill_w0 hhb hne.symm hu_hb_wb hhb_00
        · subst wq; omega
        · subst wq; omega
      · have hwq_eq : wq = w0 :=
          hS5_001_uniq hwq hw0 hwq_S5 hw0_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hwq hcq_001 hu_q_wq) hdw0_001
        subst hwq_eq
        exact hkill_w0 hq_lt hh2_ne_ha hu_q_wq hq_00
  have hz_not_h0 : ¬ (C.gate h0).usesWire (.var z) :=
    hz_not_h hxy hxz hyz hh0_pos hh0_lt hh1_pos hh1_lt hh0_ne_h1 hh0_op hh1_op hh0_x hh1_y
      hh0_cons_not_S5 hh1_cons_not_S5 (fun _ => Iff.rfl) hess_z_x1
      (by simp [σ00, r5Assign2]) (by simp [σ00, r5Assign2, hxy.symm])
  have hz_not_h1 : ¬ (C.gate h1).usesWire (.var z) :=
    hz_not_h hxy.symm hyz hxz hh1_pos hh1_lt hh0_pos hh0_lt hh0_ne_h1.symm hh1_op hh0_op hh1_y hh0_x
      hh1_cons_not_S5 hh0_cons_not_S5 (fun i => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h | h) <;> simp [h])
      hess_z_y1 (by simp [σ00, r5Assign2, hxy.symm]) (by simp [σ00, r5Assign2])

  -- Step 3.3: Case split on `z → q` (Case A) vs `z ⊀ q` (Case B), obtaining the unified choke witness for Step 4!
  let αEnv : α → Bool := fun w => if w = u ∨ w = v then false else true
  have hα_x : αEnv x = true := by simp [αEnv, hxu, hxv]
  have hα_y : αEnv y = true := by simp [αEnv, hyu, hyv]
  -- Unified Step-3 output: `q = c1 ∨ Q_rhs`, and at `αEnv`: `q(α, z=0) = false ∧ q(α, z=1) = true`,
  -- AND `Q_rhs` is either `.var z` or `.gate a2` (with `a2(α, z=1) = true` and `a2 ∉ {u,v}`-direct input)!
  have hStep3 :
      (C.evalGate (update αEnv z false) q = false ∧ C.evalGate (update αEnv z true) q = true) ∧
      (∀ w : Wire α, (C.gate q).usesWire w →
        w = .gate c1 ∨ w = .var z ∨
        ∃ a2, a2 < C.size ∧ w = .gate a2 ∧ C.evalGate (update αEnv z true) a2 = true) ∧
      (∀ env, C.evalWire (update env z false) (otherWire (C.gate c1) (.gate 0)) =
              C.evalWire (update env z true) (otherWire (C.gate c1) (.gate 0))) := by
    by_cases hzq : (C.gate q).usesWire (.var z)
    · -- **Case A (`z → q`, so `q = c1 ∨ z`)**: prove `fo(z) = 1` (`out(z) = {q}`)!
      have hq_00 : ∀ env, C.evalGate (applyPartial σ00 env) q = env z := fun env => by
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hq_lt (by intro h; cases h) hu_c1_q hzq, hq_op]
        have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
        simp [Circuit.evalWire, applyPartial, hcc1_00_ev env, hσz, GateOp.eval]
      have hcq_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt hzq
        (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hq_op, GateOp.ctrlVal])).1
      have hcq_001_ev : ∀ env, C.evalGate (applyPartial σ001 env) q = true := fun env => by
        simpa [hq_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt hzq
          (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hq_op, GateOp.ctrlVal])).2 env
      have honly_z : ∀ j < C.size, (C.gate j).usesWire (.var z) → j = q := by
        intro j hj huj
        apply Classical.byContradiction; intro hjq
        have hj_nS5 : j ∉ [0, h0, h1, c1, q] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e => hz_not_0 (e ▸ huj), fun e => hz_not_h0 (e ▸ huj),
                 fun e => hz_not_h1 (e ▸ huj), fun e => hz_not_c1 (e ▸ huj), hjq⟩
        have hdj_001 : deadUnder C σ001 j = true := r5_deadUnder_of_uses_var σ001 (by simp [σ001, r5Assign3, hxz.symm, hyz.symm]) huj
        have hno_oq := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hcq_001
        rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, hu_q_wq⟩
        · exact hno_oq ho
        have hkill_j : ∀ {k : Nat}, k < C.size → (C.gate j).usesWire (.gate k) →
            (∀ env, C.evalGate (applyPartial σ00 env) k = env z) → False := by
          intro k _ hukj hk00
          have hj_nd00 : deadUnder C σ00 j = false := by
            cases h : deadUnder C σ00 j
            · rfl
            · exfalso; apply hj_nS5; rcases hS5_exact j hj h with rfl | rfl | rfl | rfl | rfl <;> simp
          have hj_ev00 : ∀ env, C.evalGate (applyPartial σ00 env) j = C.evalLit (applyPartial σ00 env) (Lit.var z false) := by
            intro env
            rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hj (by intro h; cases h) huj hukj]
            have hσz : σ00 z = none := by simp [σ00, r5Assign2, hxz.symm, hyz.symm]
            simp only [Circuit.evalWire, hk00 env, applyPartial, hσz, Circuit.evalLit, Lit.var, Bool.xor_false]
            cases (C.gate j).op <;> cases env z <;> rfl
          have h6 := hRed_00 hj hj_nd00 (r := Lit.var z false) trivial rfl hj_ev00
          omega
        by_cases hwq_S5 : wq ∈ [0, h0, h1, c1, q]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq_S5
          rcases hwq_S5 with hwq0 | hwqh0 | hwqh1 | hwqc1 | hwqq
          · subst wq; omega
          · subst wq
            have hh0_00 : ∀ env, C.evalGate (applyPartial σ00 env) h0 = env z := fun env => by
              rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh0_lt (by intro h; cases h) hh0_x hu_q_wq, hh0_op]
              simp [Circuit.evalWire, applyPartial, σ00, r5Assign2, hq_00 env, GateOp.eval]
            have hch0_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh0_lt hu_q_wq
              (fun env => by simp [Circuit.evalWire, hcq_001_ev env, hh0_op, GateOp.ctrlVal])).1
            have hno_oh0 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch0_001
            rcases mon_min_gate_live hmin hh0_lt with ho | ⟨w0, _, hw0, hu_h0_w0⟩
            · exact hno_oh0 ho
            have hw0_eq : w0 = j :=
              hS5_001_uniq hw0 hj (hh0_cons_not_S5 w0 hw0 hu_h0_w0) hj_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hw0 hch0_001 hu_h0_w0) hdj_001
            subst hw0_eq; exact hkill_j hh0_lt hu_h0_w0 hh0_00
          · subst wq
            have hh1_00 : ∀ env, C.evalGate (applyPartial σ00 env) h1 = env z := fun env => by
              rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hh1_lt (by intro h; cases h) hh1_y hu_q_wq, hh1_op]
              simp [Circuit.evalWire, applyPartial, σ00, r5Assign2, hxy.symm, hq_00 env, GateOp.eval]
            have hch1_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh1_lt hu_q_wq
              (fun env => by simp [Circuit.evalWire, hcq_001_ev env, hh1_op, GateOp.ctrlVal])).1
            have hno_oh1 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch1_001
            rcases mon_min_gate_live hmin hh1_lt with ho | ⟨w1, _, hw1, hu_h1_w1⟩
            · exact hno_oh1 ho
            have hw1_eq : w1 = j :=
              hS5_001_uniq hw1 hj (hh1_cons_not_S5 w1 hw1 hu_h1_w1) hj_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hw1 hch1_001 hu_h1_w1) hdj_001
            subst hw1_eq; exact hkill_j hh1_lt hu_h1_w1 hh1_00
          · subst wq; omega
          · subst wq; omega
        · have hwq_eq : wq = j :=
            hS5_001_uniq hwq hj hwq_S5 hj_nS5 (r5_deadUnder_of_uses_const hmin.1 σ001 hwq hcq_001 hu_q_wq) hdj_001
          subst hwq_eq; exact hkill_j hq_lt hu_q_wq hq_00
      -- `q` is the unique gate using `z`!
      have hq_α1 : C.evalGate (update αEnv z true) q = true := by
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hq_lt (by intro h; cases h) hu_c1_q hzq, hq_op]
        simp [Circuit.evalWire, update, GateOp.eval]
      have hq_α0 : C.evalGate (update αEnv z false) q = false := by
        cases hq0 : C.evalGate (update αEnv z false) q
        · rfl
        · exfalso
          have heq := (eval_eq_of_choke_set hmin.1 z (fun _ => false) (fun i => i == q)
            (e1 := update αEnv z false) (e2 := update αEnv z true)
            (fun w hw => by simp [update, hw]) (mon_min_out_ne_var hmin hpos z) (fun _ _ h => by cases h)
            (fun j hj huj => Or.inr (by rw [honly_z j hj huj]; simp))
            (fun _ _ h => by cases h)
            (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hq0, hq_α1])).2
          rw [hmin.2.2.1, hzuv.1, hzuv.2] at heq; cases heq
      have hq_in : ∀ w : Wire α, (C.gate q).usesWire w →
          w = .gate c1 ∨ w = .var z ∨ ∃ a2, a2 < C.size ∧ w = .gate a2 ∧ C.evalGate (update αEnv z true) a2 = true := by
        intro w hw
        rcases hu_c1_q with h1' | h1' <;> rcases hzq with h2' | h2'
        · rw [h1'] at h2'; cases h2'
        · rcases hw with h | h; exact Or.inl (h.symm.trans h1'); exact Or.inr (Or.inl (h.symm.trans h2'))
        · rcases hw with h | h; exact Or.inr (Or.inl (h.symm.trans h2')); exact Or.inl (h.symm.trans h1')
        · rw [h1'] at h2'; cases h2'
      have hZ_indep : ∀ env, C.evalWire (update env z false) (otherWire (C.gate c1) (.gate 0)) =
                             C.evalWire (update env z true) (otherWire (C.gate c1) (.gate 0)) := by
        intro env
        have hZ_lt := otherWire_lt hmin.1 hc1_lt (.gate 0)
        cases hZw : otherWire (C.gate c1) (.gate 0) with
        | const _ => rfl
        | var w =>
          have hwz : w ≠ z := fun e => hz_not_c1 (e ▸ hZw ▸ otherWire_uses)
          simp [Circuit.evalWire, update, hwz]
        | gate p =>
          rw [hZw] at hZ_lt
          have hlt_q : ∀ k < q, C.evalGate (update env z false) k = C.evalGate (update env z true) k := by
            intro k; induction k using Nat.strongRecOn with
            | _ k ih =>
              intro hkq
              have hk : k < C.size := Nat.lt_trans hkq hq_lt
              rw [Circuit.evalGate_eq hmin.1 _ hk, Circuit.evalGate_eq hmin.1 _ hk]
              have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w →
                  C.evalWire (update env z false) w = C.evalWire (update env z true) w := by
                intro w hw huse
                cases w with
                | const _ => rfl
                | var t =>
                  have htz : t ≠ z := fun e => by have := honly_z k hk (e ▸ huse); omega
                  simp [Circuit.evalWire, update, htz]
                | gate j => exact ih j hw (Nat.lt_trans hw hkq)
              have ⟨hl, hr⟩ := hmin.1.1 k hk
              simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
          exact hlt_q p (Nat.lt_trans hZ_lt hq_c1)
      exact ⟨⟨hq_α0, hq_α1⟩, hq_in, hZ_indep⟩
    · -- **Case B (`z` feeds NO gate in `S5`)**:
      -- First, `z ∈ ess(f00)` (from `hxyz` + `hnc_00z1`)!
      have hdep_z_00 : DependsOn (restrictFn (restrictFn f x false) y false) z := by
        rcases hnc_00z1 with ⟨e1, e2, hne⟩
        have hex_t : ∃ e, restrictFn (restrictFn (restrictFn f x false) y false) z true e = true := by
          cases h1' : restrictFn (restrictFn (restrictFn f x false) y false) z true e1
          · cases h2' : restrictFn (restrictFn (restrictFn f x false) y false) z true e2
            · exact (hne (h1'.trans h2'.symm)).elim
            · exact ⟨e2, h2'⟩
          · exact ⟨e1, h1'⟩
        rcases hex_t with ⟨e, he⟩
        refine ⟨e, ?_⟩
        rw [hxyz (update e z false), hxyz (update e z true)]
        have he1 : restrictFn (restrictFn (restrictFn f x false) y false) z true (update e z true) = true := by
          unfold restrictFn at he ⊢; rw [update_idem]; exact he
        simp [update, he1]
      -- So `z` must feed some gate `a2 ∉ S5`!
      have hex_a2 : ∃ a2 < C.size, (C.gate a2).usesWire (.var z) := by
        apply Classical.byContradiction; intro hno
        rcases hdep_z_00 with ⟨e, hne⟩
        have heq := (eval_eq_of_choke_set hmin.1 z (fun _ => false) (fun _ => false)
          (e1 := applyPartial σ00 (update e z false)) (e2 := applyPartial σ00 (update e z true))
          (fun w hw => by
            unfold applyPartial σ00 r5Assign2
            by_cases hwx : w = x; simp [hwx]
            by_cases hwy : w = y; simp [hwy]
            simp [hwx, hwy, update, hw])
          (mon_min_out_ne_var hmin hpos z) (fun _ _ h => by cases h)
          (fun j hj huj => (hno ⟨j, hj, huj⟩).elim) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).2
        rw [hmin.2.2.1] at heq
        change restrictPartial f σ00 (update e z false) = restrictPartial f σ00 (update e z true) at heq
        rw [r5_restrictPartial_r5Assign2 f hxy] at heq; exact hne heq
      rcases hex_a2 with ⟨a2, ha2_lt, huz_a2⟩
      have ha2_nS5 : a2 ∉ [0, h0, h1, c1, q] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hz_not_0 (e ▸ huz_a2), fun e => hz_not_h0 (e ▸ huz_a2),
               fun e => hz_not_h1 (e ▸ huz_a2), fun e => hz_not_c1 (e ▸ huz_a2), fun e => hzq (e ▸ huz_a2)⟩
      have hda2_001 : deadUnder C σ001 a2 = true := r5_deadUnder_of_uses_var σ001 (by simp [σ001, r5Assign3, hxz.symm, hyz.symm]) huz_a2
      -- Hence `fo(z) = 1` (`out(z) = {a2}`)!
      have honly_z : ∀ j < C.size, (C.gate j).usesWire (.var z) → j = a2 := by
        intro j hj huj
        have hj_nS5 : j ∉ [0, h0, h1, c1, q] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e => hz_not_0 (e ▸ huj), fun e => hz_not_h0 (e ▸ huj),
                 fun e => hz_not_h1 (e ▸ huj), fun e => hz_not_c1 (e ▸ huj), fun e => hzq (e ▸ huj)⟩
        exact hS5_001_uniq hj ha2_lt hj_nS5 ha2_nS5
          (r5_deadUnder_of_uses_var σ001 (by simp [σ001, r5Assign3, hxz.symm, hyz.symm]) huj) hda2_001
      -- Prove `(C.gate a2).op = .and`!
      have ha2_op : (C.gate a2).op = .and := by
        cases hopa2 : (C.gate a2).op
        · rfl
        · exfalso
          have hca2_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 ha2_lt huz_a2
            (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hopa2, GateOp.ctrlVal])).1
          have hca2_001_ev : ∀ env, C.evalGate (applyPartial σ001 env) a2 = true := fun env => by
            simpa [hopa2, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 ha2_lt huz_a2
              (fun env => by simp [Circuit.evalWire, applyPartial, σ001, r5Assign3, hxz.symm, hyz.symm, hopa2, GateOp.ctrlVal])).2 env
          have hno_oa2 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hca2_001
          -- `a2` cannot ONLY feed `c1` (else `c1 = false` under `σ00` kills `z ∈ ess(f00)`)!
          have hex_wa : ∃ wa < C.size, wa ≠ c1 ∧ (C.gate wa).usesWire (.gate a2) := by
            apply Classical.byContradiction; intro hno
            rcases hdep_z_00 with ⟨e, hne⟩
            have heq := (eval_eq_of_choke_set hmin.1 z (fun i => i == a2) (fun i => i == c1)
              (e1 := applyPartial σ00 (update e z false)) (e2 := applyPartial σ00 (update e z true))
              (fun w hw => by
                unfold applyPartial σ00 r5Assign2
                by_cases hwx : w = x; simp [hwx]
                by_cases hwy : w = y; simp [hwy]
                simp [hwx, hwy, update, hw])
              (mon_min_out_ne_var hmin hpos z)
              (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oa2)
              (fun j hj huj => Or.inl (by rw [honly_z j hj huj]; simp))
              (fun i _ hi j hj huj => by
                simp only [beq_iff_eq] at hi; subst hi
                by_cases hjc : j = c1; exact Or.inr (by simp [hjc]); exact (hno ⟨j, hj, hjc, huj⟩).elim)
              (fun k _ hk => by
                simp only [beq_iff_eq] at hk; subst hk
                rw [hcc1_00_ev, hcc1_00_ev])).2
            rw [hmin.2.2.1] at heq
            change restrictPartial f σ00 (update e z false) = restrictPartial f σ00 (update e z true) at heq
            rw [r5_restrictPartial_r5Assign2 f hxy] at heq; exact hne heq
          rcases hex_wa with ⟨wa, hwa, hwa_ne_c1, hu_a2_wa⟩
          have ha2_lt_wa : a2 < wa := by
            have ⟨hl, hr⟩ := hmin.1.1 wa hwa; rcases hu_a2_wa with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
          by_cases hwa_S5 : wa ∈ [0, h0, h1, c1, q]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwa_S5
            rcases hwa_S5 with hwa0 | hwah0 | hwah1 | hwac1 | hwaq
            · subst wa; omega
            · -- `a2 → h0`: `h0 = true` under `σ001`, so `out(h0)` gives a 7th gate (`> h0 > a2`)!
              subst wa
              have hch0_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh0_lt hu_a2_wa
                (fun env => by simp [Circuit.evalWire, hca2_001_ev env, hh0_op, GateOp.ctrlVal])).1
              have hno_oh0 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch0_001
              rcases mon_min_gate_live hmin hh0_lt with ho | ⟨r, hh0r, hr, hur⟩
              · exact hno_oh0 ho
              have hr_eq := hS5_001_uniq hr ha2_lt (hh0_cons_not_S5 r hr hur) ha2_nS5
                (r5_deadUnder_of_uses_const hmin.1 σ001 hr hch0_001 hur) hda2_001
              omega
            · -- `a2 → h1`: symmetric!
              subst wa
              have hch1_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh1_lt hu_a2_wa
                (fun env => by simp [Circuit.evalWire, hca2_001_ev env, hh1_op, GateOp.ctrlVal])).1
              have hno_oh1 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch1_001
              rcases mon_min_gate_live hmin hh1_lt with ho | ⟨r, hh1r, hr, hur⟩
              · exact hno_oh1 ho
              have hr_eq := hS5_001_uniq hr ha2_lt (hh1_cons_not_S5 r hr hur) ha2_nS5
                (r5_deadUnder_of_uses_const hmin.1 σ001 hr hch1_001 hur) hda2_001
              omega
            · exact hwa_ne_c1 hwac1
            · -- `a2 → q`: `q = true` under `σ001`, so `out(q)` (or `out(h0)`/`out(h1)` if `q → h0`/`h1`) gives a 7th gate!
              subst wa
              have hcq_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt hu_a2_wa
                (fun env => by simp [Circuit.evalWire, hca2_001_ev env, hq_op, GateOp.ctrlVal])).1
              have hcq_001_ev : ∀ env, C.evalGate (applyPartial σ001 env) q = true := fun env => by
                simpa [hq_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hq_lt hu_a2_wa
                  (fun env => by simp [Circuit.evalWire, hca2_001_ev env, hq_op, GateOp.ctrlVal])).2 env
              have hno_oq := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hcq_001
              rcases mon_min_gate_live hmin hq_lt with ho | ⟨wq, hqwq, hwq, huqwq⟩
              · exact hno_oq ho
              by_cases hwq_S5 : wq ∈ [0, h0, h1, c1, q]
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq_S5
                rcases hwq_S5 with hwq0 | hwqh0 | hwqh1 | hwqc1 | hwqq
                · subst wq; omega
                · subst wq
                  have hch0_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh0_lt huqwq
                    (fun env => by simp [Circuit.evalWire, hcq_001_ev env, hh0_op, GateOp.ctrlVal])).1
                  have hno_oh0 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch0_001
                  rcases mon_min_gate_live hmin hh0_lt with ho | ⟨r, hh0r, hr, hur⟩
                  · exact hno_oh0 ho
                  have hr_eq := hS5_001_uniq hr ha2_lt (hh0_cons_not_S5 r hr hur) ha2_nS5
                    (r5_deadUnder_of_uses_const hmin.1 σ001 hr hch0_001 hur) hda2_001
                  omega
                · subst wq
                  have hch1_001 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σ001 hh1_lt huqwq
                    (fun env => by simp [Circuit.evalWire, hcq_001_ev env, hh1_op, GateOp.ctrlVal])).1
                  have hno_oh1 := constUnder_not_out hmin.2.2.1 σ001 (by rw [r5_restrictPartial_r5Assign3 f hxy hxz hyz]; exact hnc_00z1) hch1_001
                  rcases mon_min_gate_live hmin hh1_lt with ho | ⟨r, hh1r, hr, hur⟩
                  · exact hno_oh1 ho
                  have hr_eq := hS5_001_uniq hr ha2_lt (hh1_cons_not_S5 r hr hur) ha2_nS5
                    (r5_deadUnder_of_uses_const hmin.1 σ001 hr hch1_001 hur) hda2_001
                  omega
                · subst wq; omega
                · subst wq; omega
              · have hwq_eq := hS5_001_uniq hwq ha2_lt hwq_S5 ha2_nS5
                  (r5_deadUnder_of_uses_const hmin.1 σ001 hwq hcq_001 huqwq) hda2_001
                omega
          · have hwa_eq := hS5_001_uniq hwa ha2_lt hwa_S5 ha2_nS5
              (r5_deadUnder_of_uses_const hmin.1 σ001 hwa hca2_001 hu_a2_wa) hda2_001
            omega
      -- Under `z = 0` (`|D| ≤ 2`): `a2` is const `false`, so `fo(a2) = 1` (`out(a2) = {r2}`, OR gate)!
      have hca2_z0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 z false) ha2_lt huz_a2
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, ha2_op, GateOp.ctrlVal])).1
      have hno_oa2_z0 := constUnder_not_out hmin.2.2.1 (assign1 z false) (by rw [restrictPartial_assign1]; exact hnc_z0) hca2_z0
      rcases mon_min_gate_live hmin ha2_lt with ho | ⟨r2, ha2r2, hr2, hu_a2_r2⟩
      · exact (hno_oa2_z0 ho).elim
      have hnd_a2r2 : [a2, r2].Nodup := by simp [Nat.ne_of_lt ha2r2]
      have hall_a2r2 : ∀ i ∈ [a2, r2], i < C.size ∧ deadUnder C (assign1 z false) i = true := by
        intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact ⟨ha2_lt, by simp [deadUnder, hca2_z0]⟩
        · exact ⟨hr2, r5_deadUnder_of_uses_const hmin.1 (assign1 z false) hr2 hca2_z0 hu_a2_r2⟩
      have honly_a2 : ∀ j < C.size, (C.gate j).usesWire (.gate a2) → j = r2 := by
        intro j hj huj
        have hm := mem_of_countTrue_le_length hnd_a2r2 hall_a2r2 hD_z0 hj (r5_deadUnder_of_uses_const hmin.1 (assign1 z false) hj hca2_z0 huj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hja | hjr
        · subst j; have ⟨hl, hr'⟩ := hmin.1.1 a2 ha2_lt
          have hlt0 : a2 < a2 := by rcases huj with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
          omega
        · exact hjr
      have hr2_op : (C.gate r2).op = .or := by
        cases hopr2 : (C.gate r2).op
        · exfalso
          have hca2_z0_ev : ∀ env, C.evalGate (applyPartial (assign1 z false) env) a2 = false := fun env => by
            simpa [ha2_op, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 z false) ha2_lt huz_a2
              (fun env => by simp [Circuit.evalWire, applyPartial, assign1, ha2_op, GateOp.ctrlVal])).2 env
          have hcr2_z0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 z false) hr2 hu_a2_r2
            (fun env => by simp [Circuit.evalWire, hca2_z0_ev env, hopr2, GateOp.ctrlVal])).1
          have hno_or2 := constUnder_not_out hmin.2.2.1 (assign1 z false) (by rw [restrictPartial_assign1]; exact hnc_z0) hcr2_z0
          rcases mon_min_gate_live hmin hr2 with ho | ⟨w, hr2w, hw, huw⟩
          · exact hno_or2 ho
          have hm := mem_of_countTrue_le_length hnd_a2r2 hall_a2r2 hD_z0 hw (r5_deadUnder_of_uses_const hmin.1 (assign1 z false) hw hcr2_z0 huw)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> omega
        · rfl
      -- Prove `r2 ∈ S5`!
      have hr2_in_S5 : r2 ∈ [0, h0, h1, c1, q] := by
        apply Classical.byContradiction; intro hnr2
        let Y2 := otherWire (C.gate r2) (.gate a2)
        have hY2_lt : Y2.lt r2 := otherWire_lt hmin.1 hr2 (.gate a2)
        have hY2_ne_a2 : Y2 ≠ .gate a2 := otherWire_ne hmin hr2 hu_a2_r2
        by_cases hY2_zero : ∀ env, C.evalWire (applyPartial σ00 env) Y2 = false
        · -- `r2` reduces to `.gate a2` under `σ00` → 6th eliminated gate!
          have hr2_nd00 : deadUnder C σ00 r2 = false := by
            cases h : deadUnder C σ00 r2
            · rfl
            · exfalso; apply hnr2; rcases hS5_exact r2 hr2 h with rfl | rfl | rfl | rfl | rfl <;> simp
          have hr2_ev00 : ∀ env, C.evalGate (applyPartial σ00 env) r2 = C.evalLit (applyPartial σ00 env) (Lit.gate a2 false) := fun env => by
            rw [mon_evalGate_with_other hmin hr2 hu_a2_r2, hr2_op]
            change (C.evalGate (applyPartial σ00 env) a2 || C.evalWire (applyPartial σ00 env) Y2) = _
            rw [hY2_zero env]; simp [Circuit.evalLit, Lit.gate, Circuit.evalWire]
          have h6 := hRed_00 hr2 hr2_nd00 (r := Lit.gate a2 false) ha2r2 rfl hr2_ev00
          omega
        · -- `∃ env, Y2(σ00 env) = true`: by monotonicity, `Y2(env1, z=0) = Y2(env1, z=1) = true`, killing `z`!
          have hex_Y2 : ∃ env, C.evalWire (applyPartial σ00 env) Y2 = true := by
            apply Classical.byContradiction; intro hno; apply hY2_zero
            intro env; cases h : C.evalWire (applyPartial σ00 env) Y2; rfl; exact (hno ⟨env, h⟩).elim
          rcases hex_Y2 with ⟨envY, henvY⟩
          let env1 : α → Bool := fun w => if w = x ∨ w = y then false else true
          have hle_env1 : ∀ w, applyPartial σ00 envY w = true → env1 w = true := by
            intro w hw; simp only [applyPartial, σ00, r5Assign2] at hw
            by_cases hwx : w = x; simp [hwx] at hw
            by_cases hwy : w = y; simp [hwy] at hw
            simp [env1, hwx, hwy]
          have hY2_env1 : C.evalWire env1 Y2 = true :=
            mon_evalWire_mono hmin.1 hmin.2.1 hle_env1 (Wire.lt_mono hY2_lt (Nat.le_of_lt hr2)) henvY
          -- `Y2` does NOT depend on `z` (since `Y2 < r2`, `Y2 ≠ a2`, `out(z) = {a2}`, `out(a2) = {r2}`)!
          have hlt_r2_indep : ∀ k < r2, k ≠ a2 →
              C.evalGate (update env1 z false) k = C.evalGate (update env1 z true) k := by
            intro k; induction k using Nat.strongRecOn with
            | _ k ih =>
              intro hkr2 hka2
              have hk : k < C.size := Nat.lt_trans hkr2 hr2
              rw [Circuit.evalGate_eq hmin.1 _ hk, Circuit.evalGate_eq hmin.1 _ hk]
              have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w →
                  C.evalWire (update env1 z false) w = C.evalWire (update env1 z true) w := by
                intro w hw huse
                cases w with
                | const _ => rfl
                | var t =>
                  have htz : t ≠ z := fun e => hka2 (honly_z k hk (e ▸ huse))
                  simp [Circuit.evalWire, update, htz]
                | gate j =>
                  have hja2 : j ≠ a2 := fun e => by have := honly_a2 k hk (e ▸ huse); omega
                  exact ih j hw (Nat.lt_trans hw hkr2) hja2
              have ⟨hl, hr'⟩ := hmin.1.1 k hk
              simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr' (Or.inr rfl)]
          have hY2_eq : C.evalWire (update env1 z false) Y2 = C.evalWire (update env1 z true) Y2 := by
            cases hYw : Y2 with
            | const _ => rfl
            | var t =>
              have htz : t ≠ z := fun e => by
                have := honly_z r2 hr2 (e ▸ hYw ▸ otherWire_uses); omega
              simp [Circuit.evalWire, update, htz]
            | gate p =>
              rw [hYw] at hY2_lt hY2_ne_a2
              exact hlt_r2_indep p hY2_lt (fun e => hY2_ne_a2 (congrArg Wire.gate e))
          have hupd_t : update env1 z true = env1 := by
            funext w; by_cases hwz : w = z
            · subst hwz; simp [update, env1, hxz.symm, hyz.symm]
            · simp [update, hwz]
          have hY2_0 : C.evalWire (update env1 z false) Y2 = true := by rw [hY2_eq, hupd_t]; exact hY2_env1
          have hr2_0 : C.evalGate (update env1 z false) r2 = true := by
            rw [mon_evalGate_with_other hmin hr2 hu_a2_r2, hr2_op]
            change (C.evalGate (update env1 z false) a2 || C.evalWire (update env1 z false) Y2) = true
            rw [hY2_0]; simp
          have hr2_1 : C.evalGate (update env1 z true) r2 = true := by
            rw [mon_evalGate_with_other hmin hr2 hu_a2_r2, hr2_op]
            change (C.evalGate (update env1 z true) a2 || C.evalWire (update env1 z true) Y2) = true
            rw [hupd_t, hY2_env1]; simp
          have heq := (eval_eq_of_choke_set hmin.1 z (fun i => i == a2) (fun i => i == r2)
            (e1 := update env1 z false) (e2 := update env1 z true)
            (fun w hw => by simp [update, hw]) (mon_min_out_ne_var hmin hpos z)
            (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oa2_z0)
            (fun j hj huj => Or.inl (by rw [honly_z j hj huj]; simp))
            (fun i _ hi j hj huj => by simp only [beq_iff_eq] at hi; subst hi; exact Or.inr (by rw [honly_a2 j hj huj]; simp))
            (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hr2_0, hr2_1])).2
          rw [hmin.2.2.1] at heq
          -- Compute `f (update env1 z false) = false` and `f (update env1 z true) = true`!
          have h00_eq : ∀ b, f (update env1 z b) = restrictFn (restrictFn f x false) y false (update env1 z b) := by
            intro b; unfold restrictFn; congr 1; funext w
            by_cases hwy : w = y; subst hwy; simp [update, env1, hyz]
            by_cases hwx : w = x; subst hwx; simp [update, env1, hxz, hxy]
            simp [update, hwx, hwy]
          have hf0 : f (update env1 z false) = false := by
            rw [h00_eq false, hxyz]; simp [update]
          have hf1 : f (update env1 z true) = true := by
            rw [h00_eq true, hxyz]; simp only [update, ite_true, Bool.true_and]
            -- `f00z1` is non-constant and monotone, so `f00z1 env1 = true`!
            rcases hnc_00z1 with ⟨e1, e2, hne⟩
            have hex_t : ∃ e, restrictFn (restrictFn (restrictFn f x false) y false) z true e = true := by
              cases h1' : restrictFn (restrictFn (restrictFn f x false) y false) z true e1
              · cases h2' : restrictFn (restrictFn (restrictFn f x false) y false) z true e2
                · exact (hne (h1'.trans h2'.symm)).elim
                · exact ⟨e2, h2'⟩
              · exact ⟨e1, h1'⟩
            rcases hex_t with ⟨et, het⟩
            unfold restrictFn at het ⊢
            rw [← hmin.2.2.1] at het ⊢
            simp only [Circuit.eval, Circuit.evalLit, hmin.2.1.2, Bool.xor_false] at het ⊢
            exact mon_evalWire_mono hmin.1 hmin.2.1 (fun w hw => by
              by_cases hwz : w = z
              · subst hwz; simp [update, hxz.symm, hyz.symm]
              · by_cases hwy : w = y
                · subst hwy; simp [update] at hw
                · by_cases hwx : w = x
                  · subst hwx; simp [update] at hw
                  · simp [update, env1, hwx, hwy, hwz]) hmin.1.2 het
          rw [hf0, hf1] at heq; cases heq
      -- Since `r2 ∈ S5`, `r2` is OR, and `a2 < r2`, we get `r2 ∈ {h0, h1, q}`; eliminate `h0, h1` via `αEnv`!
      have hr2_eq_q : r2 = q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2_in_S5
        rcases hr2_in_S5 with hr2_0 | hr2_h0 | hr2_h1 | hr2_c1 | hr2_q
        · subst r2; omega
        · exfalso; subst r2
          have hh0_b : ∀ b, C.evalGate (update αEnv z b) h0 = true := fun b => by
            rw [mon_evalGate_with_other hmin hh0_lt hh0_x, hh0_op]
            simp [Circuit.evalWire, update, hxz, hα_x, GateOp.eval]
          have heq := (eval_eq_of_choke_set hmin.1 z (fun i => i == a2) (fun i => i == h0)
            (e1 := update αEnv z false) (e2 := update αEnv z true)
            (fun w hw => by simp [update, hw]) (mon_min_out_ne_var hmin hpos z)
            (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oa2_z0)
            (fun j hj huj => Or.inl (by rw [honly_z j hj huj]; simp))
            (fun i _ hi j hj huj => by simp only [beq_iff_eq] at hi; subst hi; exact Or.inr (by rw [honly_a2 j hj huj]; simp))
            (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hh0_b false, hh0_b true])).2
          rw [hmin.2.2.1, hzuv.1, hzuv.2] at heq; cases heq
        · exfalso; subst r2
          have hh1_b : ∀ b, C.evalGate (update αEnv z b) h1 = true := fun b => by
            rw [mon_evalGate_with_other hmin hh1_lt hh1_y, hh1_op]
            simp [Circuit.evalWire, update, hyz, hα_y, GateOp.eval]
          have heq := (eval_eq_of_choke_set hmin.1 z (fun i => i == a2) (fun i => i == h1)
            (e1 := update αEnv z false) (e2 := update αEnv z true)
            (fun w hw => by simp [update, hw]) (mon_min_out_ne_var hmin hpos z)
            (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oa2_z0)
            (fun j hj huj => Or.inl (by rw [honly_z j hj huj]; simp))
            (fun i _ hi j hj huj => by simp only [beq_iff_eq] at hi; subst hi; exact Or.inr (by rw [honly_a2 j hj huj]; simp))
            (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hh1_b false, hh1_b true])).2
          rw [hmin.2.2.1, hzuv.1, hzuv.2] at heq; cases heq
        · subst r2; rw [hc1_op] at hr2_op; cases hr2_op
        · exact hr2_q
      subst r2
      -- Now `q = c1 ∨ a2`, `out(z) = {a2}`, `out(a2) = {q}`!
      have hq_ne_α : C.evalGate (update αEnv z false) q ≠ C.evalGate (update αEnv z true) q := by
        intro hqeq
        have heq := (eval_eq_of_choke_set hmin.1 z (fun i => i == a2) (fun i => i == q)
          (e1 := update αEnv z false) (e2 := update αEnv z true)
          (fun w hw => by simp [update, hw]) (mon_min_out_ne_var hmin hpos z)
          (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oa2_z0)
          (fun j hj huj => Or.inl (by rw [honly_z j hj huj]; simp))
          (fun i _ hi j hj huj => by simp only [beq_iff_eq] at hi; subst hi; exact Or.inr (by rw [honly_a2 j hj huj]; simp))
          (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; exact hqeq)).2
        rw [hmin.2.2.1, hzuv.1, hzuv.2] at heq; cases heq
      have hq_mono : C.evalGate (update αEnv z false) q = true → C.evalGate (update αEnv z true) q = true :=
        mon_evalGate_mono hmin.1 hmin.2.1 (fun w hw => by
          by_cases hwz : w = z; subst hwz; simp [update]; simp [update, hwz] at hw ⊢; exact hw) q hq_lt
      have hq_α0 : C.evalGate (update αEnv z false) q = false := by
        cases h : C.evalGate (update αEnv z false) q
        · rfl
        · exact (hq_ne_α (h.trans (hq_mono h).symm)).elim
      have hq_α1 : C.evalGate (update αEnv z true) q = true := by
        cases h : C.evalGate (update αEnv z true) q
        · exact (hq_ne_α (hq_α0.trans h.symm)).elim
        · rfl
      have ha2_ne_c1 : a2 ≠ c1 := fun e => ha2_nS5 (e ▸ by simp)
      have ha2_α1 : C.evalGate (update αEnv z true) a2 = true := by
        -- `c1(α, z=0) = c1(α, z=1)` (since `c1 < q`, `c1 ≠ a2`), and `q(α, z=0) = false ⟹ c1(α, z=0) = false`!
        have hc1_indep : ∀ k < q, k ≠ a2 →
            C.evalGate (update αEnv z false) k = C.evalGate (update αEnv z true) k := by
          intro k; induction k using Nat.strongRecOn with
          | _ k ih =>
            intro hkq hka2
            have hk : k < C.size := Nat.lt_trans hkq hq_lt
            rw [Circuit.evalGate_eq hmin.1 _ hk, Circuit.evalGate_eq hmin.1 _ hk]
            have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w →
                C.evalWire (update αEnv z false) w = C.evalWire (update αEnv z true) w := by
              intro w hw huse
              cases w with
              | const _ => rfl
              | var t =>
                have htz : t ≠ z := fun e => hka2 (honly_z k hk (e ▸ huse))
                simp [Circuit.evalWire, update, htz]
              | gate j =>
                have hja2 : j ≠ a2 := fun e => by have := honly_a2 k hk (e ▸ huse); omega
                exact ih j hw (Nat.lt_trans hw hkq) hja2
            have ⟨hl, hr'⟩ := hmin.1.1 k hk
            simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr' (Or.inr rfl)]
        have hc1_α0 : C.evalGate (update αEnv z false) c1 = false := by
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hq_lt (fun h => ha2_ne_c1 (Wire.gate.inj h).symm) hu_c1_q hu_a2_r2, hq_op] at hq_α0
          simp only [Circuit.evalWire, GateOp.eval, Bool.or_eq_false_iff] at hq_α0; exact hq_α0.1
        have hc1_α1 : C.evalGate (update αEnv z true) c1 = false := by
          rw [← hc1_indep c1 hq_c1 ha2_ne_c1.symm]; exact hc1_α0
        rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hq_lt (fun h => ha2_ne_c1 (Wire.gate.inj h).symm) hu_c1_q hu_a2_r2, hq_op] at hq_α1
        simp only [Circuit.evalWire, GateOp.eval, hc1_α1, Bool.false_or] at hq_α1; exact hq_α1
      have hq_in : ∀ w : Wire α, (C.gate q).usesWire w →
          w = .gate c1 ∨ w = .var z ∨ ∃ a2', a2' < C.size ∧ w = .gate a2' ∧ C.evalGate (update αEnv z true) a2' = true := by
        intro w hw
        rcases hu_c1_q with h1' | h1' <;> rcases hu_a2_r2 with h2' | h2'
        · exact (ha2_ne_c1 (Wire.gate.inj (h2'.symm.trans h1'))).elim
        · rcases hw with h | h; exact Or.inl (h.symm.trans h1'); exact Or.inr (Or.inr ⟨a2, ha2_lt, h.symm.trans h2', ha2_α1⟩)
        · rcases hw with h | h; exact Or.inr (Or.inr ⟨a2, ha2_lt, h.symm.trans h2', ha2_α1⟩); exact Or.inl (h.symm.trans h1')
        · exact (ha2_ne_c1 (Wire.gate.inj (h2'.symm.trans h1'))).elim
      have hZ_indep : ∀ env, C.evalWire (update env z false) (otherWire (C.gate c1) (.gate 0)) =
                             C.evalWire (update env z true) (otherWire (C.gate c1) (.gate 0)) := by
        intro env
        have hZ_lt := otherWire_lt hmin.1 hc1_lt (.gate 0)
        cases hZw : otherWire (C.gate c1) (.gate 0) with
        | const _ => rfl
        | var w =>
          have hwz : w ≠ z := fun e => hz_not_c1 (e ▸ hZw ▸ otherWire_uses)
          simp [Circuit.evalWire, update, hwz]
        | gate p =>
          rw [hZw] at hZ_lt
          have hpa2 : p ≠ a2 := fun e => by
            have := honly_a2 c1 hc1_lt (e ▸ hZw ▸ otherWire_uses); omega
          have hlt_q : ∀ k < q, k ≠ a2 →
              C.evalGate (update env z false) k = C.evalGate (update env z true) k := by
            intro k; induction k using Nat.strongRecOn with
            | _ k ih =>
              intro hkq hka2
              have hk : k < C.size := Nat.lt_trans hkq hq_lt
              rw [Circuit.evalGate_eq hmin.1 _ hk, Circuit.evalGate_eq hmin.1 _ hk]
              have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w →
                  C.evalWire (update env z false) w = C.evalWire (update env z true) w := by
                intro w hw huse
                cases w with
                | const _ => rfl
                | var t =>
                  have htz : t ≠ z := fun e => hka2 (honly_z k hk (e ▸ huse))
                  simp [Circuit.evalWire, update, htz]
                | gate j =>
                  have hja2 : j ≠ a2 := fun e => by have := honly_a2 k hk (e ▸ huse); omega
                  exact ih j hw (Nat.lt_trans hw hkq) hja2
              have ⟨hl, hr'⟩ := hmin.1.1 k hk
              simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr' (Or.inr rfl)]
          exact hlt_q p (Nat.lt_trans hZ_lt hq_c1) hpa2
      exact ⟨⟨hq_α0, hq_α1⟩, hq_in, hZ_indep⟩

  /- ==========================================================================
     STEP 4: Semantic pinning `Z|_{u=0, v=0} ≡ 0` and the 6-gate kill under `σuv`
     ========================================================================== -/
  rcases hStep3 with ⟨⟨hq_α0, hq_α1⟩, hq_in, hZ_indep⟩
  let Z := otherWire (C.gate c1) (.gate 0)
  have hZ_lt : Z.lt c1 := otherWire_lt hmin.1 hc1_lt (.gate 0)
  -- Step 4.2: `Z(update αEnv z false) = false`, hence `Z|_{u=0, v=0} ≡ false`!
  have hc1_α0 : C.evalGate (update αEnv z false) c1 = false := by
    rw [mon_evalGate_with_other hmin hq_lt hu_c1_q, hq_op] at hq_α0
    simp only [Circuit.evalWire, GateOp.eval, Bool.or_eq_false_iff] at hq_α0; exact hq_α0.1
  have hZ_α0 : C.evalWire (update αEnv z false) Z = false := by
    rw [mon_evalGate_with_other hmin hc1_lt hu_0_c1, hc1_op] at hc1_α0
    change (C.evalGate (update αEnv z false) 0 && C.evalWire (update αEnv z false) Z) = false at hc1_α0
    have h0_α0 : C.evalGate (update αEnv z false) 0 = true := by
      rw [h0_eval]; simp [update, hxz, hα_x]
    rw [h0_α0] at hc1_α0; simpa using hc1_α0
  have hZ_uv0 : ∀ env, C.evalWire (applyPartial σuv env) Z = false := by
    intro env
    cases h : C.evalWire (applyPartial σuv env) Z
    · rfl
    · exfalso
      have hupd0 : C.evalWire (update (applyPartial σuv env) z false) Z = true := by
        cases hze : applyPartial σuv env z
        · have : update (applyPartial σuv env) z false = applyPartial σuv env := by
            funext w; by_cases hwz : w = z; subst hwz; simp [update, hze]; simp [update, hwz]
          rw [this]; exact h
        · have : update (applyPartial σuv env) z true = applyPartial σuv env := by
            funext w; by_cases hwz : w = z; subst hwz; simp [update, hze]; simp [update, hwz]
          rw [hZ_indep (applyPartial σuv env), this]; exact h
      have hle : ∀ w, update (applyPartial σuv env) z false w = true → update αEnv z false w = true := by
        intro w hw
        by_cases hwz : w = z; subst hwz; simp [update] at hw
        by_cases hwu : w = u; subst hwu; simp [update, hzu.symm, applyPartial, σuv, r5Assign2] at hw
        by_cases hwv : w = v; subst hwv; simp [update, hzv.symm, applyPartial, σuv, r5Assign2, huv.symm] at hw
        simp [update, hwz, αEnv, hwu, hwv]
      have ht := mon_evalWire_mono hmin.1 hmin.2.1 hle (Wire.lt_mono hZ_lt (Nat.le_of_lt hc1_lt)) hupd0
      rw [hZ_α0] at ht; cases ht
  -- Step 4.3: `Z` MUST be a gate `.gate zG` (`zG < c1`)!
  have h0_nd_w0 : ∀ {w : α}, x ≠ w → y ≠ w → deadUnder C (assign1 w false) 0 = false := by
    intro w hxw hyw
    have h0_nc : constUnder C (assign1 w false) 0 = false := by
      cases h : constUnder C (assign1 w false) 0
      · rfl
      · rw [constUnder_iff] at h; rcases h with ⟨b, hb⟩
        have h1 := hb (fun _ => false); have h2 := hb (fun _ => true)
        rw [h0_eval] at h1 h2; simp [applyPartial, assign1, hxw, hyw] at h1 h2
        rw [h1] at h2; cases h2
    have hwl : wireConstUnder C (assign1 w false) (C.gate 0).lhs.wire = false := by
      rcases h0_only_xy _ (Or.inl rfl) with h | h <;> simp [wireConstUnder, h, assign1, hxw, hyw]
    have hwr : wireConstUnder C (assign1 w false) (C.gate 0).rhs.wire = false := by
      rcases h0_only_xy _ (Or.inr rfl) with h | h <;> simp [wireConstUnder, h, assign1, hxw, hyw]
    simp [deadUnder, frontierUnder, h0_nc, hwl, hwr]
  have h0_nd_uv : deadUnder C σuv 0 = false := by
    have h0_nc : constUnder C σuv 0 = false := by
      cases h : constUnder C σuv 0
      · rfl
      · rw [constUnder_iff] at h; rcases h with ⟨b, hb⟩
        have h1 := hb (fun _ => false); have h2 := hb (fun _ => true)
        rw [h0_eval] at h1 h2; simp [applyPartial, σuv, r5Assign2, hxu, hxv, hyu, hyv] at h1 h2
        rw [h1] at h2; cases h2
    have hwl : wireConstUnder C σuv (C.gate 0).lhs.wire = false := by
      rcases h0_only_xy _ (Or.inl rfl) with h | h <;> simp [wireConstUnder, h, σuv, r5Assign2, hxu, hxv, hyu, hyv]
    have hwr : wireConstUnder C σuv (C.gate 0).rhs.wire = false := by
      rcases h0_only_xy _ (Or.inr rfl) with h | h <;> simp [wireConstUnder, h, σuv, r5Assign2, hxu, hxv, hyu, hyv]
    simp [deadUnder, frontierUnder, h0_nc, hwl, hwr]
  have hZ_gate : ∃ zG, zG < c1 ∧ Z = .gate zG := by
    cases hZw : Z with
    | const b =>
      exfalso
      have huse : (C.gate c1).usesWire (.const b) := hZw ▸ otherWire_uses
      rcases huse with h | h
      · exact mon_min_no_const_lhs hmin hc1_lt b h
      · exact mon_min_no_const_rhs hmin hc1_lt b h
    | var w =>
      exfalso
      have hw_uv : w = u ∨ w = v := by
        have h := hZ_uv0 (fun _ => true); rw [hZw] at h
        simp only [Circuit.evalWire, applyPartial, σuv, r5Assign2] at h
        by_cases hwu : w = u; exact Or.inl hwu
        by_cases hwv : w = v; exact Or.inr hwv
        simp [hwu, hwv] at h
      have hkill_var : ∀ {w' : α}, x ≠ w' → y ≠ w' →
          MonLB (restrictFn f w' false) (T - 3) → Z = .var w' → False := by
        intro w' hxw' hyw' hlbw' hZw'
        have hu_w' : (C.gate c1).usesWire (.var w') := hZw' ▸ otherWire_uses
        have hcc1_w0 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w' false) hc1_lt hu_w'
          (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hc1_op, GateOp.ctrlVal])).1
        have h2 := list_length_le_countTrue (P := deadUnder C (assign1 w' false)) (L := [c1, q]) (by simp [Nat.ne_of_lt hq_c1]) (fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨hc1_lt, by simp [deadUnder, hcc1_w0]⟩
          · exact ⟨hq_lt, r5_deadUnder_of_uses_const hmin.1 (assign1 w' false) hq_lt hcc1_w0 hu_c1_q⟩)
        simp only [List.length_cons, List.length_nil] at h2
        have h1 := countTrue_pos_of_true (P := fun i => i == 0) hpos (by simp)
        have helim := hElim_w0 hlbw' (fun i => i == 0)
          (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact h0_nd_w0 hxw' hyw')
          (fun i _ hi => by
            simp only [beq_iff_eq] at hi; subst hi
            exact ⟨hno_out0_00, fun j hj huj => Or.inl (by rw [honly_0 j hj huj]; exact hcc1_w0)⟩)
        omega
      rcases hw_uv with rfl | rfl
      · exact hkill_var hxu hyu hlb_u0 hZw
      · exact hkill_var hxv hyv hlb_v0 hZw
    | gate zG =>
      rw [hZw] at hZ_lt; exact ⟨zG, hZ_lt, rfl⟩
  rcases hZ_gate with ⟨zG, hzG_lt_c1, hZ_eq⟩
  have hzG_lt : zG < C.size := Nat.lt_trans hzG_lt_c1 hc1_lt
  have hu_zG_c1 : (C.gate c1).usesWire (.gate zG) := hZ_eq ▸ otherWire_uses
  have hzG_uv0 : ∀ env, C.evalGate (applyPartial σuv env) zG = false := fun env => by
    have := hZ_uv0 env; rw [hZ_eq] at this; exact this
  have hczG_uv : constUnder C σuv zG = true := (constUnder_iff C σuv zG).mpr ⟨false, hzG_uv0⟩
  have hcc1_uv : constUnder C σuv c1 = true :=
    (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 σuv hc1_lt hu_zG_c1
      (fun env => by simp [Circuit.evalWire, hzG_uv0 env, hc1_op, GateOp.ctrlVal])).1
  have hd_c1_uv : deadUnder C σuv c1 = true := by simp [deadUnder, hcc1_uv]
  have hd_q_uv : deadUnder C σuv q = true := r5_deadUnder_of_uses_const hmin.1 σuv hq_lt hcc1_uv hu_c1_q
  -- Key consequence of `0` in `Pextra` under `σuv`: `|deadUnder C σuv| ≤ 4`!!
  have hD_uv_le4 : countTrue (deadUnder C σuv) C.size ≤ 4 := by
    have h1 := countTrue_pos_of_true (P := fun i => i == 0) hpos (by simp)
    have helim := hElim_uv (fun i => i == 0)
      (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact h0_nd_uv)
      (fun i _ hi => by
        simp only [beq_iff_eq] at hi; subst hi
        exact ⟨hno_out0_00, fun j hj huj => Or.inl (by rw [honly_0 j hj huj]; exact hcc1_uv)⟩)
    omega

  -- Step 4.4: Pick the topologically minimal ancestor `uG` of `zG` satisfying `uG|_{u=0, v=0} ≡ false`!
  let P_anc0 : Nat → Bool := fun i => decide (R5Anc C i zG ∧ ∀ env, C.evalGate (applyPartial σuv env) i = false)
  have hP_zG : P_anc0 zG = true := decide_eq_true ⟨R5Anc.refl zG, hzG_uv0⟩
  rcases exists_min_true (countTrue_pos_of_true hzG_lt hP_zG) with ⟨uG, huG_lt, huG_P, huG_min⟩
  have ⟨huG_anc, huG_uv0⟩ := of_decide_eq_true huG_P
  have huG_le_zG : uG ≤ zG := huG_anc.le hmin.1
  have hcuG_uv : constUnder C σuv uG = true := (constUnder_iff C σuv uG).mpr ⟨false, huG_uv0⟩
  -- Minimality: NO gate input `.gate j` of `uG` satisfies `j|_{u=0, v=0} ≡ false`!
  have huG_no_gate0 : ∀ j, (C.gate uG).usesWire (.gate j) →
      ¬ (∀ env, C.evalGate (applyPartial σuv env) j = false) := by
    intro j huj hj0
    have hj_lt_uG : j < uG := by
      have ⟨hl, hr⟩ := hmin.1.1 uG huG_lt; rcases huj with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
    have hPj : P_anc0 j = true := decide_eq_true ⟨R5Anc.step huG_lt huj huG_anc, hj0⟩
    rw [huG_min j hj_lt_uG] at hPj; cases hPj
  -- Helper: any wire `w` with `w|_{u=0,v=0} ≡ false` used by `uG` MUST be `.var u` or `.var v`!
  have huG_zero_wire_uv : ∀ w : Wire α, (C.gate uG).usesWire w →
      (∀ env, C.evalWire (applyPartial σuv env) w = false) → w = .var u ∨ w = .var v := by
    intro w huw hw0
    cases w with
    | const b =>
      rcases huw with h | h
      · exact (mon_min_no_const_lhs hmin huG_lt b h).elim
      · exact (mon_min_no_const_rhs hmin huG_lt b h).elim
    | gate j => exact (huG_no_gate0 j huw hw0).elim
    | var t =>
      have h := hw0 (fun _ => true)
      simp only [Circuit.evalWire, applyPartial, σuv, r5Assign2] at h
      by_cases htu : t = u; exact Or.inl (by rw [htu])
      by_cases htv : t = v; exact Or.inr (by rw [htv])
      simp [htu, htv] at h

  cases hop_uG : (C.gate uG).op
  · -- **Case (i): `uG` is an AND gate!**
    -- Evaluate at `env_uv1 := (u = v = 0, all others = 1)`: one of `lhs, rhs` is `false` there, hence `≡ false` under `σuv`!
    let env_uv1 : α → Bool := fun w => if w = u ∨ w = v then false else true
    have huG_1 : C.evalGate env_uv1 uG = false := by
      have h1 : applyPartial σuv env_uv1 = env_uv1 := by
        funext w; simp only [applyPartial, σuv, r5Assign2, env_uv1]
        by_cases hwu : w = u; simp [hwu]
        by_cases hwv : w = v; simp [hwv]
        simp [hwu, hwv]
      rw [← h1]; exact huG_uv0 env_uv1
    rw [Circuit.evalGate_eq hmin.1 env_uv1 huG_lt, hop_uG] at huG_1
    have ⟨hln, hrn⟩ := hmin.2.1.1 uG huG_lt
    simp only [Circuit.evalLit, hln, hrn, Bool.xor_false, GateOp.eval, Bool.and_eq_false_iff] at huG_1
    have hw_uv_and : (C.gate uG).usesWire (.var u) ∨ (C.gate uG).usesWire (.var v) := by
      have hmono_zero : ∀ w : Wire α, w.lt uG → C.evalWire env_uv1 w = false →
          ∀ env, C.evalWire (applyPartial σuv env) w = false := by
        intro w hw hwf env
        cases h : C.evalWire (applyPartial σuv env) w
        · rfl
        · exfalso
          have ht : C.evalWire env_uv1 w = true := mon_evalWire_mono hmin.1 hmin.2.1 (fun t ht => by
            simp only [applyPartial, σuv, r5Assign2] at ht
            by_cases htu : t = u
            · simp [htu] at ht
            · by_cases htv : t = v
              · simp [htv] at ht
              · simp [env_uv1, htu, htv]) (Wire.lt_mono hw (Nat.le_of_lt huG_lt)) h
          rw [hwf] at ht; cases ht
      have ⟨hl_lt, hr_lt⟩ := hmin.1.1 uG huG_lt
      rcases huG_1 with hl0 | hr0
      · rcases huG_zero_wire_uv _ (Or.inl rfl) (hmono_zero _ hl_lt hl0) with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases huG_zero_wire_uv _ (Or.inr rfl) (hmono_zero _ hr_lt hr0) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    -- Symmetric kill lemma for `uG = w1 ∧ R` with `(w1, w2) ∈ {(u, v), (v, u)}`!
    have hkill_and : ∀ {w1 w2 : α}, w1 ≠ w2 → x ≠ w1 → y ≠ w1 → z ≠ w1 →
        (w1 = u ∧ w2 = v ∨ w1 = v ∧ w2 = u) →
        (C.gate uG).usesWire (.var w1) →
        DependsOn (restrictFn (restrictFn f x false) y false) w1 →
        NonConst (restrictFn f w1 false) →
        MonLB (restrictFn f w1 false) (T - 3) →
        countTrue (deadUnder C (assign1 w1 false)) C.size ≤ 2 → False := by
      intro w1 w2 hw12 hxw1 hyw1 hzw1 hw12_uv hu_w1_uG hdep_w1_00 hnc_w1 hlb_w1 hD_w1
      have hcuG_w1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w1 false) huG_lt hu_w1_uG
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hop_uG, GateOp.ctrlVal])).1
      have hcuG_w1_ev : ∀ env, C.evalGate (applyPartial (assign1 w1 false) env) uG = false := fun env => by
        simpa [hop_uG, GateOp.ctrlVal] using (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w1 false) huG_lt hu_w1_uG
          (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hop_uG, GateOp.ctrlVal])).2 env
      -- First: `uG ≠ zG` (else under `w1 = 0`, `{zG, c1, q}` are 3 > 2 gates in `deadUnder`!)
      have huG_ne_zG : uG ≠ zG := by
        intro heq; subst uG
        have hcc1_w1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w1 false) hc1_lt hu_zG_c1
          (fun env => by simp [Circuit.evalWire, hcuG_w1_ev env, hc1_op, GateOp.ctrlVal])).1
        have h3 := list_length_le_countTrue (P := deadUnder C (assign1 w1 false)) (n := C.size) (L := [zG, c1, q])
          (by simp [Nat.ne_of_lt hzG_lt_c1, show zG ≠ q by omega, Nat.ne_of_lt hq_c1]) (fun i hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl
            · exact ⟨huG_lt, by simp [deadUnder, hcuG_w1]⟩
            · exact ⟨hc1_lt, by simp [deadUnder, hcc1_w1]⟩
            · exact ⟨hq_lt, r5_deadUnder_of_uses_const hmin.1 (assign1 w1 false) hq_lt hcc1_w1 hu_c1_q⟩)
        simp only [List.length_cons, List.length_nil] at h3; omega
      -- Under `w1 = 0` (`|D| ≤ 2`): `fo(uG) = 1` (`out(uG) = {vG}`, OR gate) and `fo(w1) = 1` (`out(w1) = {uG}`)!
      have hno_ouG := constUnder_not_out hmin.2.2.1 (assign1 w1 false) (by rw [restrictPartial_assign1]; exact hnc_w1) hcuG_w1
      rcases mon_min_gate_live hmin huG_lt with ho | ⟨vG, huGvG, hvG_lt, hu_uG_vG⟩
      · exact hno_ouG ho
      have hnd_uvG : [uG, vG].Nodup := by simp [Nat.ne_of_lt huGvG]
      have hall_uvG : ∀ i ∈ [uG, vG], i < C.size ∧ deadUnder C (assign1 w1 false) i = true := by
        intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact ⟨huG_lt, by simp [deadUnder, hcuG_w1]⟩
        · exact ⟨hvG_lt, r5_deadUnder_of_uses_const hmin.1 (assign1 w1 false) hvG_lt hcuG_w1 hu_uG_vG⟩
      have honly_uG : ∀ j < C.size, (C.gate j).usesWire (.gate uG) → j = vG := by
        intro j hj huj
        have hm := mem_of_countTrue_le_length hnd_uvG hall_uvG hD_w1 hj (r5_deadUnder_of_uses_const hmin.1 (assign1 w1 false) hj hcuG_w1 huj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hju | hjv
        · subst j; have ⟨hl, hr'⟩ := hmin.1.1 uG huG_lt
          have hlt0 : uG < uG := by rcases huj with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
          omega
        · exact hjv
      have hvG_op : (C.gate vG).op = .or := by
        cases hopv : (C.gate vG).op
        · exfalso
          have hcvG_w1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 w1 false) hvG_lt hu_uG_vG
            (fun env => by simp [Circuit.evalWire, hcuG_w1_ev env, hopv, GateOp.ctrlVal])).1
          have hno_ovG := constUnder_not_out hmin.2.2.1 (assign1 w1 false) (by rw [restrictPartial_assign1]; exact hnc_w1) hcvG_w1
          rcases mon_min_gate_live hmin hvG_lt with ho | ⟨r, hvGr, hr, hur⟩
          · exact hno_ovG ho
          have hm := mem_of_countTrue_le_length hnd_uvG hall_uvG hD_w1 hr (r5_deadUnder_of_uses_const hmin.1 (assign1 w1 false) hr hcvG_w1 hur)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> omega
        · rfl
      have honly_w1 : ∀ j < C.size, (C.gate j).usesWire (.var w1) → j = uG := by
        intro j hj huj
        have hm := mem_of_countTrue_le_length hnd_uvG hall_uvG hD_w1 hj (r5_deadUnder_of_uses_var (assign1 w1 false) (by simp [assign1]) huj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hju | hjv
        · exact hju
        · -- `vG` uses `.var w1` and `.gate uG` (`w1 ∧ R`) → `vG = w1 ∨ (w1 ∧ R) = w1`, contradiction!
          exfalso; subst j
          apply mon_min_no_reducible_gate hmin hvG_lt (r := Lit.var w1 false) trivial rfl
          intro env
          rw [mon_evalGate_two_wires hmin.1 hmin.2.1 hvG_lt (by intro h; cases h) huj hu_uG_vG env, hvG_op]
          simp only [Circuit.evalWire]
          rw [mon_evalGate_with_other hmin huG_lt hu_w1_uG env, hop_uG]
          simp only [Circuit.evalLit, Lit.var, Circuit.evalWire, Bool.xor_false]
          cases env w1 <;> cases C.evalWire env (otherWire (C.gate uG) (.var w1)) <;> rfl
      -- Since `R5Anc C uG zG`, `uG ≠ zG`, and `out(uG) = {vG}`, we get `R5Anc C vG zG` (`vG ≤ zG`)!
      have hvG_anc : R5Anc C vG zG := huG_anc.unique_consumer huG_ne_zG honly_uG
      have hvG_le_zG : vG ≤ zG := hvG_anc.le hmin.1
      by_cases hvG_eq_zG : vG = zG
      · -- Subcase `vG = zG` (`zG = uG ∨ W`):
        subst vG
        let W := otherWire (C.gate zG) (.gate uG)
        have hW_lt : W.lt zG := otherWire_lt hmin.1 hzG_lt (.gate uG)
        have hW_ne : W ≠ .gate uG := otherWire_ne hmin hzG_lt hu_uG_vG
        have hW_uv0 : ∀ env, C.evalWire (applyPartial σuv env) W = false := fun env => by
          have h := hzG_uv0 env
          rw [mon_evalGate_with_other hmin hzG_lt hu_uG_vG, hvG_op] at h
          change (C.evalGate (applyPartial σuv env) uG || C.evalWire (applyPartial σuv env) W) = false at h
          simp only [Bool.or_eq_false_iff] at h; exact h.2
        cases hWw : W with
        | const b =>
          have huW : (C.gate zG).usesWire (.const b) := hWw ▸ otherWire_uses
          rcases huW with h | h
          · exact mon_min_no_const_lhs hmin hzG_lt b h
          · exact mon_min_no_const_rhs hmin hzG_lt b h
        | gate wG =>
          -- `{uG, wG, zG, c1, q}` are 5 distinct gates in `deadUnder C σuv` (> 4)!
          rw [hWw] at hW_lt hW_ne
          have hwG_lt_zG : wG < zG := hW_lt
          have hwG_lt : wG < C.size := Nat.lt_trans hwG_lt_zG hzG_lt
          have hcwG_uv : constUnder C σuv wG = true :=
            (constUnder_iff C σuv wG).mpr ⟨false, fun env => by have := hW_uv0 env; rw [hWw] at this; exact this⟩
          have hwG_ne_uG : wG ≠ uG := fun e => hW_ne (congrArg Wire.gate e)
          have h5 := list_length_le_countTrue (P := deadUnder C σuv) (n := C.size) (L := [uG, wG, zG, c1, q])
            (by simp [hwG_ne_uG.symm, Nat.ne_of_lt huGvG, show uG ≠ c1 by omega, show uG ≠ q by omega,
                      Nat.ne_of_lt hwG_lt_zG, show wG ≠ c1 by omega, show wG ≠ q by omega,
                      Nat.ne_of_lt hzG_lt_c1, show zG ≠ q by omega, Nat.ne_of_lt hq_c1])
            (fun i hi => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl
              · exact ⟨huG_lt, by simp [deadUnder, hcuG_uv]⟩
              · exact ⟨hwG_lt, by simp [deadUnder, hcwG_uv]⟩
              · exact ⟨hzG_lt, by simp [deadUnder, hczG_uv]⟩
              · exact ⟨hc1_lt, hd_c1_uv⟩
              · exact ⟨hq_lt, hd_q_uv⟩)
          simp only [List.length_cons, List.length_nil] at h5; omega
        | var w' =>
          -- `zG` must have a consumer `w ≠ c1` (else `w1 → uG → zG → c1 = 0` kills `w1 ∈ ess(f00)`)!
          have hno_ozG : C.out.wire ≠ .gate zG :=
            constUnder_not_out hmin.2.2.1 σuv (by rw [r5_restrictPartial_r5Assign2 f huv]; exact hnc_uv0) hczG_uv
          have hex_w : ∃ w < C.size, w ≠ c1 ∧ (C.gate w).usesWire (.gate zG) := by
            apply Classical.byContradiction; intro hno
            rcases hdep_w1_00 with ⟨e, hne⟩
            have hno_ouG_0 : C.out.wire ≠ .gate uG := hno_ouG
            have heq := (eval_eq_of_choke_set hmin.1 w1 (fun i => (i == uG) || (i == zG)) (fun i => i == c1)
              (e1 := applyPartial σ00 (update e w1 false)) (e2 := applyPartial σ00 (update e w1 true))
              (fun t ht => by
                unfold applyPartial σ00 r5Assign2
                by_cases htx : t = x; simp [htx]
                by_cases hty : t = y; simp [hty]
                simp [htx, hty, update, ht])
              (mon_min_out_ne_var hmin hpos w1)
              (fun i _ hi => by
                simp only [Bool.or_eq_true, beq_iff_eq] at hi
                rcases hi with rfl | rfl; exact hno_ouG_0; exact hno_ozG)
              (fun j hj huj => Or.inl (by rw [honly_w1 j hj huj]; simp))
              (fun i _ hi j hj huj => by
                simp only [Bool.or_eq_true, beq_iff_eq] at hi
                rcases hi with rfl | rfl
                · exact Or.inl (by rw [honly_uG j hj huj]; simp)
                · by_cases hjc : j = c1; exact Or.inr (by simp [hjc]); exact (hno ⟨j, hj, hjc, huj⟩).elim)
              (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hcc1_00_ev, hcc1_00_ev])).2
            rw [hmin.2.2.1] at heq
            change restrictPartial f σ00 (update e w1 false) = restrictPartial f σ00 (update e w1 true) at heq
            rw [r5_restrictPartial_r5Assign2 f hxy] at heq; exact hne heq
          rcases hex_w with ⟨w, hw, hw_ne_c1, hu_zG_w⟩
          have hzG_lt_w : zG < w := by
            have ⟨hl, hr'⟩ := hmin.1.1 w hw; rcases hu_zG_w with h | h; rw [h] at hl; exact hl; rw [h] at hr'; exact hr'
          -- Show `w ≠ q`: `q`'s inputs are `c1` and (`z` or `a2` with `a2(α, z=1) = true ≠ false = zG(α, z=1)`)!
          have hw_ne_q : w ≠ q := by
            intro heq; subst heq
            rcases hq_in (.gate zG) hu_zG_w with h | h | ⟨a2, _, h, ha2_t⟩
            · have := Wire.gate.inj h; omega
            · cases h
            · have ha2_eq : zG = a2 := Wire.gate.inj h
              subst ha2_eq
              -- Yet `zG(update αEnv z true) = false` (since `update αEnv z true` has `u = v = 0`)!
              have hupd_uv : applyPartial σuv (update αEnv z true) = update αEnv z true := by
                funext t; simp only [applyPartial, σuv, r5Assign2]
                by_cases htu : t = u; subst htu; simp [update, hzu.symm, αEnv]
                by_cases htv : t = v; subst htv; simp [htu, update, hzv.symm, αEnv]
                simp [htu, htv]
              have hzG_f : C.evalGate (update αEnv z true) zG = false := by
                rw [← hupd_uv]; exact hzG_uv0 _
              rw [hzG_f] at ha2_t; cases ha2_t
          -- Now `{uG, zG, c1, q, w}` are 5 distinct gates in `deadUnder C σuv` (> 4)!
          have h5 := list_length_le_countTrue (P := deadUnder C σuv) (n := C.size) (L := [uG, zG, c1, q, w])
            (by simp [Nat.ne_of_lt huGvG, show uG ≠ c1 by omega, show uG ≠ q by omega, show uG ≠ w by omega,
                      Nat.ne_of_lt hzG_lt_c1, show zG ≠ q by omega, Nat.ne_of_lt hzG_lt_w,
                      Nat.ne_of_lt hq_c1, hw_ne_c1.symm, hw_ne_q.symm])
            (fun i hi => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl
              · exact ⟨huG_lt, by simp [deadUnder, hcuG_uv]⟩
              · exact ⟨hzG_lt, by simp [deadUnder, hczG_uv]⟩
              · exact ⟨hc1_lt, hd_c1_uv⟩
              · exact ⟨hq_lt, hd_q_uv⟩
              · exact ⟨hw, r5_deadUnder_of_uses_const hmin.1 σuv hw hczG_uv hu_zG_w⟩)
          simp only [List.length_cons, List.length_nil] at h5; omega
      · -- Subcase `vG ≠ zG`: `uG < vG < zG < c1 < q` are 5 distinct gates in `deadUnder C σuv` (> 4)!
        have h5 := list_length_le_countTrue (P := deadUnder C σuv) (n := C.size) (L := [uG, vG, zG, c1, q])
          (by simp [Nat.ne_of_lt huGvG, show uG ≠ zG by omega, show uG ≠ c1 by omega, show uG ≠ q by omega,
                    hvG_eq_zG, show vG ≠ c1 by omega, show vG ≠ q by omega,
                    Nat.ne_of_lt hzG_lt_c1, show zG ≠ q by omega, Nat.ne_of_lt hq_c1])
          (fun i hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · exact ⟨huG_lt, by simp [deadUnder, hcuG_uv]⟩
            · exact ⟨hvG_lt, r5_deadUnder_of_uses_const hmin.1 σuv hvG_lt hcuG_uv hu_uG_vG⟩
            · exact ⟨hzG_lt, by simp [deadUnder, hczG_uv]⟩
            · exact ⟨hc1_lt, hd_c1_uv⟩
            · exact ⟨hq_lt, hd_q_uv⟩)
        simp only [List.length_cons, List.length_nil] at h5; omega
    rcases hw_uv_and with hu | hv
    · exact hkill_and huv hxu hyu hzu (Or.inl ⟨rfl, rfl⟩) hu hess_u_00 hnc_u0 hlb_u0 hD_u0
    · exact hkill_and huv.symm hxv hyv hzv (Or.inr ⟨rfl, rfl⟩) hv hess_v_00 hnc_v0 hlb_v0 hD_v0

  · -- **Case (ii): `uG` is an OR gate (`uG = u ∨ v`)!**
    have hl0 : ∀ env, C.evalWire (applyPartial σuv env) (C.gate uG).lhs.wire = false := fun env => by
      have h := huG_uv0 env
      rw [Circuit.evalGate_eq hmin.1 _ huG_lt, hop_uG] at h
      have ⟨hln, hrn⟩ := hmin.2.1.1 uG huG_lt
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false, GateOp.eval, Bool.or_eq_false_iff] at h; exact h.1
    have hr0 : ∀ env, C.evalWire (applyPartial σuv env) (C.gate uG).rhs.wire = false := fun env => by
      have h := huG_uv0 env
      rw [Circuit.evalGate_eq hmin.1 _ huG_lt, hop_uG] at h
      have ⟨hln, hrn⟩ := hmin.2.1.1 uG huG_lt
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false, GateOp.eval, Bool.or_eq_false_iff] at h; exact h.2
    have hdis := mon_min_distinct_inputs hmin huG_lt
    have ⟨hu_uG, hv_uG⟩ : (C.gate uG).usesWire (.var u) ∧ (C.gate uG).usesWire (.var v) := by
      rcases huG_zero_wire_uv _ (Or.inl rfl) hl0 with hl | hl <;>
      rcases huG_zero_wire_uv _ (Or.inr rfl) hr0 with hr | hr
      · exact (hdis (hl.trans hr.symm)).elim
      · exact ⟨Or.inl hl, Or.inr hr⟩
      · exact ⟨Or.inr hr, Or.inl hl⟩
      · exact (hdis (hl.trans hr.symm)).elim
    -- Since `u ∈ ess(f|_{v=1})` and `v=1` forces `uG = true`, `u` feeds some `hu ≠ uG`; symmetrically `v` feeds `hv ≠ uG`!
    have hex_hu : ∃ hu < C.size, hu ≠ uG ∧ (C.gate hu).usesWire (.var u) := by
      apply Classical.byContradiction; intro hno
      have hcuG_v1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 v true) huG_lt hv_uG
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hop_uG, GateOp.ctrlVal])).1
      have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 v true) huG_lt
        (fun j hj huj => by
          by_cases hju : j = uG; exact hju; exact (hno ⟨j, hj, hju, huj⟩).elim)
        (mon_min_out_ne_var hmin hpos u) hcuG_v1
      rw [hmin.2.2.1, restrictPartial_assign1] at hnd
      exact hnd hess_u_v1
    rcases hex_hu with ⟨hu, hhu_lt, hhu_ne_uG, hu_u_hu⟩
    have ⟨_, _, hhu_op⟩ := mon_fo2_or_of_dead2 hmin huG_lt hhu_lt hhu_ne_uG.symm hu_uG hu_u_hu hnc_u0 hD_u0
    have hex_hv : ∃ hv < C.size, hv ≠ uG ∧ (C.gate hv).usesWire (.var v) := by
      apply Classical.byContradiction; intro hno
      have hcuG_u1 := (mon_constUnder_of_wire_ctrl hmin.1 hmin.2.1 (assign1 u true) huG_lt hu_uG
        (fun env => by simp [Circuit.evalWire, applyPartial, assign1, hop_uG, GateOp.ctrlVal])).1
      have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 u true) huG_lt
        (fun j hj huj => by
          by_cases hju : j = uG; exact hju; exact (hno ⟨j, hj, hju, huj⟩).elim)
        (mon_min_out_ne_var hmin hpos v) hcuG_u1
      rw [hmin.2.2.1, restrictPartial_assign1] at hnd
      exact hnd hess_v_u1
    rcases hex_hv with ⟨hv, hhv_lt, hhv_ne_uG, hu_v_hv⟩
    have ⟨_, _, hhv_op⟩ := mon_fo2_or_of_dead2 hmin huG_lt hhv_lt hhv_ne_uG.symm hv_uG hu_v_hv hnc_v0 hD_v0
    have hhu_ne_hv : hu ≠ hv := fun heq => by
      subst heq
      exact mon_min_no_dup_two_wires hmin huG_lt hhu_lt hhu_ne_uG.symm (fun h => huv (Wire.var.inj h))
        hop_uG hu_uG hv_uG hhu_op hu_u_hu hu_v_hv
    -- Neither `c1` (inputs `.gate 0, .gate zG`) nor `q` (inputs `.gate c1` and `.var z`/`.gate a2`) takes `.var u` or `.var v`!
    have hc1_no_var : ∀ t : α, ¬ (C.gate c1).usesWire (.var t) := fun t hut => by
      rcases hu_0_c1 with h1' | h1' <;> rcases hu_zG_c1 with h2' | h2'
      · have : Wire.gate 0 = .gate zG := h1'.symm.trans h2'
        exact otherWire_ne hmin hc1_lt (Or.inl h1') (hZ_eq.trans this.symm)
      · rcases hut with h | h; rw [h1'] at h; cases h; rw [h2'] at h; cases h
      · rcases hut with h | h; rw [h2'] at h; cases h; rw [h1'] at h; cases h
      · have : Wire.gate 0 = .gate zG := h1'.symm.trans h2'
        exact otherWire_ne hmin hc1_lt (Or.inr h1') (hZ_eq.trans this.symm)
    have hq_no_uv : ∀ t : α, t ≠ z → ¬ (C.gate q).usesWire (.var t) := fun t htz hut => by
      rcases hq_in (.var t) hut with h | h | ⟨_, _, h, _⟩
      · cases h
      · exact htz (Wire.var.inj h)
      · cases h
    have hhu_ne_c1 : hu ≠ c1 := fun e => hc1_no_var u (e ▸ hu_u_hu)
    have hhv_ne_c1 : hv ≠ c1 := fun e => hc1_no_var v (e ▸ hu_v_hv)
    have hhu_ne_q : hu ≠ q := fun e => hq_no_uv u hzu.symm (e ▸ hu_u_hu)
    have hhv_ne_q : hv ≠ q := fun e => hq_no_uv v hzv.symm (e ▸ hu_v_hv)
    -- Therefore `{c1, q, uG, hu, hv}` are 5 distinct gates in `deadUnder C σuv` (> 4)!
    have h5 := list_length_le_countTrue (P := deadUnder C σuv) (n := C.size) (L := [c1, q, uG, hu, hv])
      (by simp [Nat.ne_of_lt hq_c1, show c1 ≠ uG by omega, hhu_ne_c1.symm, hhv_ne_c1.symm,
                show q ≠ uG by omega, hhu_ne_q.symm, hhv_ne_q.symm,
                hhu_ne_uG.symm, hhv_ne_uG.symm, hhu_ne_hv])
      (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hc1_lt, hd_c1_uv⟩
        · exact ⟨hq_lt, hd_q_uv⟩
        · exact ⟨huG_lt, by simp [deadUnder, hcuG_uv]⟩
        · exact ⟨hhu_lt, r5_deadUnder_of_uses_var σuv (by simp [σuv, r5Assign2]) hu_u_hu⟩
        · exact ⟨hhv_lt, r5_deadUnder_of_uses_var σuv (by simp [σuv, r5Assign2, huv.symm]) hu_v_hv⟩)
    simp only [List.length_cons, List.length_nil] at h5; omega

/-! ============================================================================
    SECTION 3: Normalized Positive Monotone CNF Wrapper (`cnf_mon_or_unit_pivot_sound`)
    ============================================================================ -/

/-- Helper: if `cnf` contains a clause with elements `{x, y, z}`, then setting `x = y = false`
    makes `evalCNF cnf` factor through `z`: `f00 env = (env z && f00|_{z=true} env)`. -/
theorem evalCNF_unit_pivot_of_clause3 (cnf : CNF) {x y z : Nat}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc3 : ∃ c ∈ cnf, ∀ w, w ∈ c ↔ w = x ∨ w = y ∨ w = z) :
    ∀ env, restrictFn (restrictFn (evalCNF cnf) x false) y false env =
      (env z && restrictFn (restrictFn (restrictFn (evalCNF cnf) x false) y false) z true env) := by
  intro env
  cases hez : env z
  · simp only [Bool.false_and]
    rcases hc3 with ⟨c, hc_mem, hc_iff⟩
    unfold restrictFn evalCNF
    apply List.all_eq_false.mpr
    refine ⟨c, hc_mem, ?_⟩
    simp only [evalClause, Bool.not_eq_true, List.any_eq_false]
    intro w hw
    rcases (hc_iff w).mp hw with rfl | rfl | rfl
    · simp [update]
    · simp [update]
    · simp [update, hxz.symm, hyz.symm, hez]
  · simp only [Bool.true_and]
    unfold restrictFn
    have hself : update env z true = env := by
      funext w; by_cases hwz : w = z; subst hwz; simp [update, hez]; simp [update, hwz]
    rw [hself]

/-- Helper: in any normalized (irredundant) CNF `cnf` containing a clause with elements `{z, u, v}`,
    evaluating at `α := (u = v = 0, others = 1)` gives `evalCNF cnf (update α z false) = false`
    and `evalCNF cnf (update α z true) = true`! -/
theorem evalCNF_clause3_witness (cnf : CNF) (hnorm : isNormCNF cnf = true) {z u v : Nat}
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hc3 : ∃ c ∈ cnf, ∀ w, w ∈ c ↔ w = z ∨ w = u ∨ w = v) :
    evalCNF cnf (update (fun w => if w = u ∨ w = v then false else true) z false) = false ∧
    evalCNF cnf (update (fun w => if w = u ∨ w = v then false else true) z true) = true := by
  rcases hc3 with ⟨c3, hc3_mem, hc3_iff⟩
  constructor
  · unfold evalCNF
    apply List.all_eq_false.mpr
    refine ⟨c3, hc3_mem, ?_⟩
    simp only [evalClause, Bool.not_eq_true, List.any_eq_false]
    intro w hw
    rcases (hc3_iff w).mp hw with rfl | rfl | rfl
    · simp [update]
    · simp [update, hzu.symm]
    · simp [update, hzv.symm]
  · unfold evalCNF
    apply List.all_eq_true.mpr
    intro c hc
    simp only [evalClause, List.any_eq_true]
    by_cases hsub : ∀ w ∈ c, w = z ∨ w = u ∨ w = v
    · -- Since `cnf` is irredundant, `c ⊆ c3` forces `c = c3`, hence `z ∈ c`!
      have hc_sub : ∀ w ∈ c, w ∈ c3 := fun w hw => (hc3_iff w).mpr (hsub w hw)
      have hc_eq : c = c3 := by
        by_cases heq : c = c3
        · exact heq
        · exact (isNormCNF_irredundant hnorm c3 hc3_mem c hc heq hc_sub).elim
      refine ⟨z, hc_eq ▸ (hc3_iff z).mpr (Or.inl rfl), by simp [update]⟩
    · -- Some `w ∈ c` lies outside `{z, u, v}`, where `update α z true w = true`!
      have hex : ∃ w ∈ c, ¬ (w = z ∨ w = u ∨ w = v) := by
        apply Classical.byContradiction; intro hno; apply hsub
        intro w hw; apply Classical.byContradiction; intro hnot; exact hno ⟨w, hw, hnot⟩
      rcases hex with ⟨w, hwc, hwn⟩
      have hwz : w ≠ z := fun e => hwn (Or.inl e)
      have hwu : w ≠ u := fun e => hwn (Or.inr (Or.inl e))
      have hwv : w ≠ v := fun e => hwn (Or.inr (Or.inr e))
      exact ⟨w, hwc, by simp [update, hwz, hwu, hwv]⟩

/-- **CNF-Level Soundness Wrapper matching `verify_cert_v5_mon_pivot.py` lines 443–474:**
    For any normalized positive monotone CNF `cnf` with 5 distinct variables `x, y, z, u, v`,
    3-clauses `{x, y, z}` and `{z, u, v}` in `cnf`, the 8 essentialities, 12 non-constant cofactors,
    and 11 monotone lower bounds, NO minimum-size monotone circuit of size `< T` computing
    `evalCNF cnf` can contain the bottom OR gate `x ∨ y`. -/
theorem cnf_mon_or_unit_pivot_sound (cnf : CNF) (hnorm : isNormCNF cnf = true)
    {T x y z u v : Nat}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v)
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (hc_xyz : ∃ c ∈ cnf, ∀ w, w ∈ c ↔ w = x ∨ w = y ∨ w = z)
    (hc_zuv : ∃ c ∈ cnf, ∀ w, w ∈ c ↔ w = z ∨ w = u ∨ w = v)
    (hess_x_y1 : DependsOn (restrictFn (evalCNF cnf) y true) x)
    (hess_y_x1 : DependsOn (restrictFn (evalCNF cnf) x true) y)
    (hess_z_x1 : DependsOn (restrictFn (evalCNF cnf) x true) z)
    (hess_z_y1 : DependsOn (restrictFn (evalCNF cnf) y true) z)
    (hess_u_v1 : DependsOn (restrictFn (evalCNF cnf) v true) u)
    (hess_v_u1 : DependsOn (restrictFn (evalCNF cnf) u true) v)
    (hess_u_00 : DependsOn (restrictFn (restrictFn (evalCNF cnf) x false) y false) u)
    (hess_v_00 : DependsOn (restrictFn (restrictFn (evalCNF cnf) x false) y false) v)
    (hnc_x0 : NonConst (restrictFn (evalCNF cnf) x false))
    (hnc_y0 : NonConst (restrictFn (evalCNF cnf) y false))
    (hnc_z0 : NonConst (restrictFn (evalCNF cnf) z false))
    (hnc_u0 : NonConst (restrictFn (evalCNF cnf) u false))
    (hnc_v0 : NonConst (restrictFn (evalCNF cnf) v false))
    (hnc_x1 : NonConst (restrictFn (evalCNF cnf) x true))
    (hnc_y1 : NonConst (restrictFn (evalCNF cnf) y true))
    (hnc_00 : NonConst (restrictFn (restrictFn (evalCNF cnf) x false) y false))
    (hnc_10 : NonConst (restrictFn (restrictFn (evalCNF cnf) x true) y false))
    (hnc_01 : NonConst (restrictFn (restrictFn (evalCNF cnf) x false) y true))
    (hnc_uv0 : NonConst (restrictFn (restrictFn (evalCNF cnf) u false) v false))
    (hnc_00z1 : NonConst (restrictFn (restrictFn (restrictFn (evalCNF cnf) x false) y false) z true))
    (hlb_x0 : MonLB (restrictFn (evalCNF cnf) x false) (T - 3))
    (hlb_y0 : MonLB (restrictFn (evalCNF cnf) y false) (T - 3))
    (hlb_z0 : MonLB (restrictFn (evalCNF cnf) z false) (T - 3))
    (hlb_u0 : MonLB (restrictFn (evalCNF cnf) u false) (T - 3))
    (hlb_v0 : MonLB (restrictFn (evalCNF cnf) v false) (T - 3))
    (hlb_x1 : MonLB (restrictFn (evalCNF cnf) x true) (T - 5))
    (hlb_y1 : MonLB (restrictFn (evalCNF cnf) y true) (T - 5))
    (hlb_10 : MonLB (restrictFn (restrictFn (evalCNF cnf) x true) y false) (T - 6))
    (hlb_01 : MonLB (restrictFn (restrictFn (evalCNF cnf) x false) y true) (T - 6))
    (hlb_uv0 : MonLB (restrictFn (restrictFn (evalCNF cnf) u false) v false) (T - 6))
    (hlb_00z1 : MonLB (restrictFn (restrictFn (restrictFn (evalCNF cnf) x false) y false) z true) (T - 7))
    {C0 : Circuit Nat} (hmin0 : IsMinMonCircuit C0 (evalCNF cnf)) (hsz0 : C0.size < T)
    {gIdx : Nat} (hgIdx : gIdx < C0.size)
    (hg_op : (C0.gate gIdx).op = .or)
    (hg_x : (C0.gate gIdx).usesWire (.var x))
    (hg_y : (C0.gate gIdx).usesWire (.var y)) :
    False :=
  mon_or_unit_pivot_sound hxy hxz hxu hxv hyz hyu hyv hzu hzv huv
    (evalCNF_unit_pivot_of_clause3 cnf hxy hxz hyz hc_xyz)
    (evalCNF_clause3_witness cnf hnorm hzu hzv hc_zuv)
    hess_x_y1 hess_y_x1 hess_z_x1 hess_z_y1 hess_u_v1 hess_v_u1 hess_u_00 hess_v_00
    hnc_x0 hnc_y0 hnc_z0 hnc_u0 hnc_v0 hnc_x1 hnc_y1 hnc_00 hnc_10 hnc_01 hnc_uv0 hnc_00z1
    hlb_x0 hlb_y0 hlb_z0 hlb_u0 hlb_v0 hlb_x1 hlb_y1 hlb_10 hlb_01 hlb_uv0 hlb_00z1
    hmin0 hsz0 hgIdx hg_op hg_x hg_y

end FcKernel
