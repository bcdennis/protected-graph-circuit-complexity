/-
  FcKernel/DisjointNonRO.lean
  Pure Lean 4.36.0 formalization (ZERO sorry, ZERO native_decide, ZERO extra axioms) of:
    1. Universal Disjoint-ESS Conjunction Theorem (`disjoint_ess_conj_lb`)
    2. Universal Disjoint-NON_RO Conjunction Theorem (`disjoint_non_ro_conj_lb`)
    3. Theorem 6: Exact Disjoint-K(F_1) Conjunction (`theorem_6_disjoint_KF1_exact`,
       `theorem_6_KF1_exact`) and Exact Odd-Cycle COVER (`theorem_6_cover_odd_cycle_exact`)
    4. Universal NoFG+F1 Conjunction Lifting & Corollaries from `B_COVER_Q3_eq_19`:
       - `B_COVER_Q3_conj_Q3_ge_38`: `B(COVER(Q_3) ∧ COVER(Q_3)) ≥ 38`
       - `B_COVER_Q4_ge_47`: `B(COVER(Q_4)) ≥ 47`
-/

import FcKernel.Q3Cover19
import FcKernel.Theorem4

namespace FcKernel

open Classical FcKernel.Landmarks FcKernel.Q3Cover19

/-! ## Section 1: Universal Disjoint-`ESS` & Disjoint-`NON_RO` Conjunction Theorems -/

def assignVars {α : Type} [DecidableEq α] (vars : List α) (a : α → Bool) : α → Option Bool :=
  fun y => if y ∈ vars then some (a y) else none

theorem applyPartial_assignVars_mem {α : Type} [DecidableEq α] (vars : List α)
    (a env : α → Bool) {x : α} (hx : x ∈ vars) :
    applyPartial (assignVars vars a) env x = a x := by
  simp [applyPartial, assignVars, hx]

theorem applyPartial_assignVars_not_mem {α : Type} [DecidableEq α] (vars : List α)
    (a env : α → Bool) {x : α} (hx : x ∉ vars) :
    applyPartial (assignVars vars a) env x = env x := by
  simp [applyPartial, assignVars, hx]

theorem fn_eq_of_not_dependsOn_list {α : Type} [DecidableEq α] {h : BoolFn α} :
    ∀ (vars : List α), (∀ x ∈ vars, ¬ DependsOn h x) →
      ∀ (e1 e2 : α → Bool), (∀ y, y ∉ vars → e1 y = e2 y) → h e1 = h e2 := by
  intro vars
  induction vars with
  | nil =>
    intro _ e1 e2 hag
    have heq : e1 = e2 := funext (fun y => hag y (by simp))
    rw [heq]
  | cons x rest ih =>
    intro hnd e1 e2 hag
    have hnx : ¬ DependsOn h x := hnd x (List.mem_cons_self ..)
    have hnr : ∀ y ∈ rest, ¬ DependsOn h y := fun y hy => hnd y (List.mem_cons_of_mem _ hy)
    have hstep : h e1 = h (update e1 x (e2 x)) := (not_dependsOn_eq hnx e1 (e2 x)).symm
    rw [hstep]
    apply ih hnr (update e1 x (e2 x)) e2
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [update]
    · simp only [update, hyx, ite_false]
      exact hag y (fun hm => by rw [List.mem_cons] at hm; rcases hm with rfl | hr; exact hyx rfl; exact hy hr)

theorem exists_true_of_nonConst {α : Type} {h : BoolFn α} (hnc : NonConst h) :
    ∃ env, h env = true := by
  rcases hnc with ⟨e1, e2, hne⟩
  cases h1 : h e1
  · cases h2 : h e2
    · exact (hne (by rw [h1, h2])).elim
    · exact ⟨e2, h2⟩
  · exact ⟨e1, h1⟩

theorem exists_false_of_nonConst {α : Type} {h : BoolFn α} (hnc : NonConst h) :
    ∃ env, h env = false := by
  rcases hnc with ⟨e1, e2, hne⟩
  cases h1 : h e1
  · exact ⟨e1, h1⟩
  · cases h2 : h e2
    · exact ⟨e2, h2⟩
    · exact (hne (by rw [h1, h2])).elim

theorem restrictPartial_conj_assignVars {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α}
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    {a : α → Bool} (ha : f a = true) :
    restrictPartial (fun env => f env && h env) (assignVars vars a) = h := by
  funext env
  simp only [restrictPartial]
  have hf : f (applyPartial (assignVars vars a) env) = true := by
    rw [hsupp _ a (fun x hx => applyPartial_assignVars_mem vars a env hx), ha]
  have hh : h (applyPartial (assignVars vars a) env) = h env :=
    fn_eq_of_not_dependsOn_list vars hdisj _ _ (fun y hy => applyPartial_assignVars_not_mem vars a env hy)
  rw [hf, hh, Bool.true_and]

theorem dependsOn_conj_left {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α}
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hnc_h : NonConst h) {x : α} (hx : x ∈ vars) (hdep : DependsOn f x) :
    DependsOn (fun env => f env && h env) x := by
  rcases hdep with ⟨ef, hne⟩
  rcases exists_true_of_nonConst hnc_h with ⟨eh, heh⟩
  let env : α → Bool := fun y => if y ∈ vars then ef y else eh y
  refine ⟨env, ?_⟩
  have hfe : ∀ b : Bool, f (update env x b) = f (update ef x b) := fun b =>
    hsupp _ _ (fun y hy => by by_cases hyx : y = x <;> simp [update, env, hy, hyx])
  have hhe : ∀ b : Bool, h (update env x b) = true := fun b => by
    rw [fn_eq_of_not_dependsOn_list vars hdisj (update env x b) eh
      (fun y hy => by
        have hyx : y ≠ x := fun e => hy (e ▸ hx)
        simp [update, env, hy, hyx]), heh]
  simp only [hfe false, hfe true, hhe false, hhe true, Bool.and_true]
  exact hne

theorem nonConst_restrict_conj_left {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α}
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hnc_h : NonConst h) {a : α → Bool} (ha : f a = true) {x : α} (hx : x ∈ vars) :
    NonConst (restrictFn (fun env => f env && h env) x (a x)) := by
  rcases hnc_h with ⟨e1, e2, hne⟩
  let env1 := applyPartial (assignVars vars a) e1
  let env2 := applyPartial (assignVars vars a) e2
  refine ⟨env1, env2, ?_⟩
  simp only [restrictFn]
  have hupd : ∀ e : α → Bool, update (applyPartial (assignVars vars a) e) x (a x) =
      applyPartial (assignVars vars a) e := by
    intro e; funext y
    by_cases hyx : y = x
    · subst hyx; simp [update, applyPartial_assignVars_mem vars a e hx]
    · simp [update, hyx]
  rw [hupd e1, hupd e2]
  have heq := restrictPartial_conj_assignVars hsupp hdisj ha
  have h1 := congrFun heq e1
  have h2 := congrFun heq e2
  simp only [restrictPartial] at h1 h2
  rw [h1, h2]
  exact hne

/-- **Universal Disjoint-`ESS` Conjunction Theorem (Full `FC`, Arbitrary Disjoint `f, h`):**
    For any satisfiable (e.g. non-constant) Boolean function `f` supported on a nodup list
    `vars` of `N` essential variables, and any disjoint non-constant `h` with `FcLB h B_h`,
      `FcLB (fun env => f env && h env) (B_h + vars.length)`. -/
theorem disjoint_ess_conj_lb {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α} {B_h : Nat}
    (hnd : vars.Nodup)
    (hess : ∀ x ∈ vars, DependsOn f x)
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hfsat : ∃ a, f a = true)
    (hnc_h : NonConst h)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hlb_h : FcLB h B_h) :
    FcLB (fun env => f env && h env) (B_h + vars.length) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases hfsat with ⟨a, ha⟩
  let σ := assignVars vars a
  have hres : restrictPartial (fun env => f env && h env) σ = h :=
    restrictPartial_conj_assignVars hsupp hdisj ha
  have hfo : ∀ x ∈ vars, 1 ≤ fanout C (.var x) := by
    intro x hx
    have hdep := dependsOn_conj_left hsupp hdisj hnc_h hx (hess x hx)
    have hnc := nonConst_restrict_conj_left hsupp hdisj hnc_h ha hx
    rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨a x, hnc⟩ with ⟨g, hg, huse⟩
    exact fanout_pos_of_uses hg huse
  have hsum := list_sum_ge_len vars (fun x => fanout C (.var x)) hfo
  have hwc := master_wire_count_lb hmin σ (by rw [hres]; exact hnc_h)
    vars hnd (fun x hx => by simp [σ, assignVars, hx]) (by rw [hres]; exact hlb_h)
  omega

/-! ### Helper Infrastructure for Universal Disjoint-`NON_RO` Conjunction -/

def isPureA {α : Type} [DecidableEq α] (C : Circuit α) (vars : List α) (i : Nat) : Bool :=
  let g := C.gate i
  let pl := match g.lhs.wire with
    | .const _ => true
    | .var x   => decide (x ∈ vars)
    | .gate j  => if _h : j < i then isPureA C vars j else false
  let pr := match g.rhs.wire with
    | .const _ => true
    | .var x   => decide (x ∈ vars)
    | .gate j  => if _h : j < i then isPureA C vars j else false
  pl && pr
termination_by i

def wirePureA {α : Type} [DecidableEq α] (C : Circuit α) (vars : List α) : Wire α → Bool
  | .const _ => true
  | .var x   => decide (x ∈ vars)
  | .gate j  => decide (j < C.size) && isPureA C vars j

theorem isPureA_eq {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    (vars : List α) {i : Nat} (hi : i < C.size) :
    isPureA C vars i = (wirePureA C vars (C.gate i).lhs.wire && wirePureA C vars (C.gate i).rhs.wire) := by
  rw [isPureA]
  have ⟨hl, hr⟩ := hwf.1 i hi
  have haux : ∀ w : Wire α, w.lt i →
      (match w with
       | .const _ => true
       | .var x   => decide (x ∈ vars)
       | .gate j  => if _h : j < i then isPureA C vars j else false) = wirePureA C vars w := by
    intro w hlt
    cases w with
    | const _ => rfl
    | var _ => rfl
    | gate j =>
      have hj : j < i := hlt
      have hjC : j < C.size := Nat.lt_trans hj hi
      simp [wirePureA, hj, hjC]
  rw [haux _ hl, haux _ hr]

theorem evalGate_isPureA_eq {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    (vars : List α) {e1 e2 : α → Bool} (hag : ∀ x ∈ vars, e1 x = e2 x) :
    ∀ i < C.size, isPureA C vars i = true → C.evalGate e1 i = C.evalGate e2 i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hp
    rw [isPureA_eq hwf vars hi, Bool.and_eq_true] at hp
    rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hL : ∀ l : Lit α, l.wire.lt i → wirePureA C vars l.wire = true →
        C.evalLit e1 l = C.evalLit e2 l := by
      intro l hlt hwp
      simp only [Circuit.evalLit]
      cases hw : l.wire with
      | const _ => rfl
      | var x =>
        rw [hw] at hwp
        simp only [wirePureA, decide_eq_true_eq] at hwp
        simp [Circuit.evalWire, hag x hwp]
      | gate j =>
        rw [hw] at hlt hwp
        simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hwp
        simp only [Circuit.evalWire]
        rw [ih j hlt hwp.1 hwp.2]
    rw [hL _ hl hp.1, hL _ hr hp.2]

theorem evalLit_wirePureA_eq {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    (vars : List α) {e1 e2 : α → Bool} (hag : ∀ x ∈ vars, e1 x = e2 x)
    (l : Lit α) (hp : wirePureA C vars l.wire = true) :
    C.evalLit e1 l = C.evalLit e2 l := by
  simp only [Circuit.evalLit]
  cases hw : l.wire with
  | const _ => rfl
  | var x =>
    rw [hw] at hp
    simp only [wirePureA, decide_eq_true_eq] at hp
    simp [Circuit.evalWire, hag x hp]
  | gate j =>
    rw [hw] at hp
    simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [Circuit.evalWire]
    rw [evalGate_isPureA_eq hwf vars hag j hp.1 hp.2]

inductive PureGatePath {α : Type} [DecidableEq α] (C : Circuit α) (vars : List α) : Nat → Nat → Prop
  | refl {u : Nat} (hu : u < C.size) (hp : isPureA C vars u = true) : PureGatePath C vars u u
  | step {u v w : Nat} (hu : u < C.size) (hpu : isPureA C vars u = true)
      (huv : u < v) (huse : (C.gate v).usesWire (.gate u))
      (h : PureGatePath C vars v w) : PureGatePath C vars u w

theorem PureGatePath.trans {α : Type} [DecidableEq α] {C : Circuit α} {vars : List α} {u v w : Nat}
    (h1 : PureGatePath C vars u v) (h2 : PureGatePath C vars v w) : PureGatePath C vars u w := by
  induction h1 with
  | refl _ _ => exact h2
  | step hu hpu huv huse _ ih => exact PureGatePath.step hu hpu huv huse (ih h2)

theorem PureGatePath.le {α : Type} [DecidableEq α] {C : Circuit α} {vars : List α} {u v : Nat}
    (h : PureGatePath C vars u v) : u ≤ v := by
  induction h with
  | refl _ _ => exact Nat.le_refl _
  | step _ _ huv _ _ ih => omega

theorem PureGatePath.start_pure {α : Type} [DecidableEq α] {C : Circuit α} {vars : List α} {u v : Nat}
    (h : PureGatePath C vars u v) : u < C.size ∧ isPureA C vars u = true := by
  cases h with
  | refl hu hp => exact ⟨hu, hp⟩
  | step hu hp _ _ _ => exact ⟨hu, hp⟩

theorem pureGatePath_linear {α : Type} [DecidableEq α] {C : Circuit α} {vars : List α}
    (hfo : ∀ g < C.size, isPureA C vars g = true → fanout C (.gate g) ≤ 1) :
    ∀ k, ∀ u p q, C.size - u = k → p < C.size → q < C.size →
      PureGatePath C vars u p → PureGatePath C vars u q →
      PureGatePath C vars p q ∨ PureGatePath C vars q p := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro u p q hk hp hq hup huq
    cases hup with
    | refl _ _ => exact Or.inl huq
    | @step _ v1 _ hu hpu huv1 huse1 hv1p =>
      cases huq with
      | refl _ _ => exact Or.inr (PureGatePath.step hu hpu huv1 huse1 hv1p)
      | @step _ v2 _ _ _ huv2 huse2 hv2q =>
        have hv1_lt : v1 < C.size := Nat.lt_of_le_of_lt hv1p.le hp
        have hv2_lt : v2 < C.size := Nat.lt_of_le_of_lt hv2q.le hq
        have hv_eq : v1 = v2 := unique_consumer_of_fanout_le_one (hfo u hu hpu) hv1_lt hv2_lt huse1 huse2
        subst hv_eq
        exact ih (C.size - v1) (by omega) v1 p q rfl hp hq hv1p hv2q

theorem mem_gateToFormula_purePath {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (vars : List α) :
    ∀ i < C.size, isPureA C vars i = true → ∀ T : DMFormula α, C.gateToFormula i = some T →
      ∀ x ∈ T.vars, x ∈ vars ∧ ∃ g ≤ i, isPureA C vars g = true ∧
        (C.gate g).usesWire (.var x) ∧ PureGatePath C vars g i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hpi T hT x hx
    rw [Circuit.gateToFormula] at hT
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
    have hpi_lr := hpi
    rw [isPureA_eq hmin.1 vars hi, Bool.and_eq_true] at hpi_lr
    have hlit : ∀ (l : Lit α) (Tl : DMFormula α), l.wire.lt i → wirePureA C vars l.wire = true →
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
        x ∈ Tl.vars →
        x ∈ vars ∧ ∃ g ≤ i, isPureA C vars g = true ∧ (C.gate g).usesWire (.var x) ∧ PureGatePath C vars g i := by
      intro l Tl hlt hwp hEq huse hxT
      cases hw : l.wire with
      | const _ => simp [hw] at hEq
      | var y =>
        rw [hw] at hwp huse
        simp only [hw, Option.some.injEq] at hEq; subst hEq
        simp only [DMFormula.vars, List.mem_singleton] at hxT; subst hxT
        simp only [wirePureA, decide_eq_true_eq] at hwp
        exact ⟨hwp, i, Nat.le_refl i, hpi, huse, PureGatePath.refl hi hpi⟩
      | gate j =>
        rw [hw] at hlt hwp huse
        have hj : j < i := hlt
        simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hwp
        simp only [hw, hj, dite_true] at hEq
        cases hgj : C.gateToFormula j with
        | none => simp [hgj] at hEq
        | some Tj =>
          rw [hgj] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
          rw [DMFormula.vars_flip] at hxT
          rcases ih j hj (Nat.lt_trans hj hi) hwp.2 Tj hgj x hxT with ⟨hxv, g, hgj_le, hpg, huse_g, hgp⟩
          exact ⟨hxv, g, Nat.le_trans hgj_le (Nat.le_of_lt hj), hpg, huse_g,
                 hgp.trans (PureGatePath.step hwp.1 hwp.2 hj huse (PureGatePath.refl hi hpi))⟩
    split at hT
    · next Tl Tr hTl hTr =>
      simp only [Option.some.injEq] at hT; subst hT
      simp only [DMFormula.vars, List.mem_append] at hx
      rcases hx with hxl | hxr
      · exact hlit (C.gate i).lhs Tl hl_lt hpi_lr.1 hTl (Or.inl rfl) hxl
      · exact hlit (C.gate i).rhs Tr hr_lt hpi_lr.2 hTr (Or.inr rfl) hxr
    · cases hT

theorem gateToFormula_pureA_nodup {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (vars : List α)
    (hfo_g : ∀ u < C.size, isPureA C vars u = true → fanout C (.gate u) ≤ 1)
    (hfo_v : ∀ x ∈ vars, fanout C (.var x) ≤ 1) :
    ∀ i < C.size, isPureA C vars i = true → ∀ T : DMFormula α, C.gateToFormula i = some T → T.vars.Nodup := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hpi T hT
    rw [Circuit.gateToFormula] at hT
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
    have hdis := min_distinct_inputs hmin hi
    have hpi_lr := hpi
    rw [isPureA_eq hmin.1 vars hi, Bool.and_eq_true] at hpi_lr
    split at hT
    · next Tl Tr hTl hTr =>
      simp only [Option.some.injEq] at hT; subst hT
      simp only [DMFormula.vars]
      have hsub_nd : ∀ (l : Lit α) (Ts : DMFormula α), l.wire.lt i → wirePureA C vars l.wire = true →
          (match l.wire with
           | .const _ => none
           | .var y   => some (DMFormula.var y l.neg)
           | .gate j  =>
             if _h : j < i then
               match C.gateToFormula j with
               | some Tj => some (Tj.flip l.neg)
               | none => none
             else none) = some Ts → Ts.vars.Nodup := by
        intro l Ts hlt hwp hEq
        cases hw : l.wire with
        | const _ => simp [hw] at hEq
        | var y =>
          simp only [hw, Option.some.injEq] at hEq; subst hEq
          exact nodup_singleton y
        | gate j =>
          rw [hw] at hlt hwp
          have hj : j < i := hlt
          simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hwp
          simp only [hw, hj, dite_true] at hEq
          cases hgj : C.gateToFormula j with
          | none => simp [hgj] at hEq
          | some Tj =>
            rw [hgj] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
            rw [DMFormula.vars_flip]
            exact ih j hj (Nat.lt_trans hj hi) hwp.2 Tj hgj
      have hndL := hsub_nd (C.gate i).lhs Tl hl_lt hpi_lr.1 hTl
      have hndR := hsub_nd (C.gate i).rhs Tr hr_lt hpi_lr.2 hTr
      rw [List.nodup_append]
      refine ⟨hndL, hndR, fun x hxl y hyr hxy => ?_⟩
      subst hxy
      have hextr : ∀ (l : Lit α) (Ts : DMFormula α), l.wire.lt i → wirePureA C vars l.wire = true →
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
          x ∈ vars ∧
          ((l.wire = .var x) ∨
           (∃ j < i, l.wire = .gate j ∧ isPureA C vars j = true ∧
             ∃ g ≤ j, (C.gate g).usesWire (.var x) ∧ PureGatePath C vars g j)) := by
        intro l Ts hlt hwp hEq hxTs
        cases hw : l.wire with
        | const _ => simp [hw] at hEq
        | var z =>
          rw [hw] at hwp
          simp only [hw, Option.some.injEq] at hEq; subst hEq
          simp only [DMFormula.vars, List.mem_singleton] at hxTs; subst hxTs
          simp only [wirePureA, decide_eq_true_eq] at hwp
          exact ⟨hwp, Or.inl rfl⟩
        | gate j =>
          rw [hw] at hlt hwp
          have hj : j < i := hlt
          simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hwp
          simp only [hw, hj, dite_true] at hEq
          cases hgj : C.gateToFormula j with
          | none => simp [hgj] at hEq
          | some Tj =>
            rw [hgj] at hEq; simp only [Option.some.injEq] at hEq; subst hEq
            rw [DMFormula.vars_flip] at hxTs
            rcases mem_gateToFormula_purePath hmin vars j (Nat.lt_trans hj hi) hwp.2 Tj hgj x hxTs
              with ⟨hxv, g, hgj_le, _, huse_g, hgp⟩
            exact ⟨hxv, Or.inr ⟨j, hj, rfl, hwp.2, g, hgj_le, huse_g, hgp⟩⟩
      rcases hextr (C.gate i).lhs Tl hl_lt hpi_lr.1 hTl hxl with ⟨hxv, hL⟩
      rcases hextr (C.gate i).rhs Tr hr_lt hpi_lr.2 hTr hyr with ⟨_, hR⟩
      rcases hL with hLvar | ⟨jl, hjl, hLgate, hpjl, gl, hgl_le, huse_gl, hpl⟩ <;>
      rcases hR with hRvar | ⟨jr, hjr, hRgate, hpjr, gr, hgr_le, huse_gr, hpr⟩
      · exact hdis (by rw [hLvar, hRvar])
      · have hgr_lt : gr < i := Nat.lt_of_le_of_lt hgr_le hjr
        have heq := unique_consumer_of_fanout_le_one (hfo_v x hxv) (Nat.lt_trans hgr_lt hi) hi huse_gr (Or.inl hLvar)
        omega
      · have hgl_lt : gl < i := Nat.lt_of_le_of_lt hgl_le hjl
        have heq := unique_consumer_of_fanout_le_one (hfo_v x hxv) (Nat.lt_trans hgl_lt hi) hi huse_gl (Or.inr hRvar)
        omega
      · have hgl_lt : gl < C.size := Nat.lt_trans (Nat.lt_of_le_of_lt hgl_le hjl) hi
        have hgr_lt : gr < C.size := Nat.lt_trans (Nat.lt_of_le_of_lt hgr_le hjr) hi
        have hgeq : gl = gr := unique_consumer_of_fanout_le_one (hfo_v x hxv) hgl_lt hgr_lt huse_gl huse_gr
        subst hgeq
        have hne : jl ≠ jr := fun h => hdis (by rw [hLgate, hRgate, h])
        have hlin := pureGatePath_linear hfo_g (C.size - gl) gl jl jr rfl (Nat.lt_trans hjl hi) (Nat.lt_trans hjr hi) hpl hpr
        rcases hlin with hlr | hrl
        · cases hlr with
          | refl _ _ => exact hne rfl
          | @step _ v _ _ _ hjlv huse_v hvr =>
            have hv_lt : v < i := Nat.lt_of_le_of_lt hvr.le hjr
            have heq := unique_consumer_of_fanout_le_one (hfo_g jl (Nat.lt_trans hjl hi) hpjl)
              (Nat.lt_trans hv_lt hi) hi huse_v (Or.inl hLgate)
            omega
        · cases hrl with
          | refl _ _ => exact hne rfl
          | @step _ v _ _ _ hjrv huse_v hvl =>
            have hv_lt : v < i := Nat.lt_of_le_of_lt hvl.le hjl
            have heq := unique_consumer_of_fanout_le_one (hfo_g jr (Nat.lt_trans hjr hi) hpjr)
              (Nat.lt_trans hv_lt hi) hi huse_v (Or.inr hRgate)
            omega
    · cases hT

/-- Conjoin a non-empty list of `DMFormula`s. -/
def dmAndList {α : Type} : (ts : List (DMFormula α)) → ts ≠ [] → DMFormula α
  | [T], _ => T
  | T :: U :: rest, _ => DMFormula.op .and T (dmAndList (U :: rest) (by simp)) false

theorem dmAndList_eval {α : Type} (env : α → Bool) :
    ∀ (ts : List (DMFormula α)) (hne : ts ≠ []),
      (dmAndList ts hne).eval env = ts.all (fun T => T.eval env) := by
  intro ts
  induction ts with
  | nil => intro h; exact (h rfl).elim
  | cons T rest ih =>
    intro hne
    cases rest with
    | nil => simp [dmAndList]
    | cons U tail =>
      simp only [dmAndList, DMFormula.eval, GateOp.eval, Bool.xor_false, List.all_cons, ih (by simp)]

theorem dmAndList_vars_mem {α : Type} :
    ∀ (ts : List (DMFormula α)) (hne : ts ≠ []) (x : α),
      x ∈ (dmAndList ts hne).vars ↔ ∃ T ∈ ts, x ∈ T.vars := by
  intro ts
  induction ts with
  | nil => intro h; exact (h rfl).elim
  | cons T rest ih =>
    intro hne x
    cases rest with
    | nil => simp [dmAndList]
    | cons U tail =>
      simp only [dmAndList, DMFormula.vars, List.mem_append, List.mem_cons, ih (by simp)]
      constructor
      · rintro (h | ⟨T', hT', hx⟩)
        · exact ⟨T, Or.inl rfl, h⟩
        · exact ⟨T', Or.inr hT', hx⟩
      · rintro ⟨T', rfl | hT', hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨T', hT', hx⟩

theorem dmAndList_vars_nodup {α : Type} :
    ∀ (ts : List (DMFormula α)) (hne : ts ≠ []),
      (∀ T ∈ ts, T.vars.Nodup) →
      (∀ i j (hi : i < ts.length) (hj : j < ts.length), i ≠ j →
        ∀ x ∈ ts[i].vars, x ∉ ts[j].vars) →
      (dmAndList ts hne).vars.Nodup := by
  intro ts
  induction ts with
  | nil => intro h; exact (h rfl).elim
  | cons T rest ih =>
    intro hne hnd hdisj
    cases rest with
    | nil => exact hnd T (List.mem_cons_self ..)
    | cons U tail =>
      simp only [dmAndList, DMFormula.vars]
      rw [List.nodup_append]
      refine ⟨hnd T (List.mem_cons_self ..), ?_, ?_⟩
      · apply ih (by simp) (fun T' hT' => hnd T' (List.mem_cons_of_mem _ hT'))
        intro i j hi hj hij x hxi hxj
        exact hdisj (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega)
          (by omega) x hxi hxj
      · intro x hx y hy hxy
        subst hxy
        rw [dmAndList_vars_mem (U :: tail) (by simp) x] at hy
        rcases hy with ⟨T', hT', hxT'⟩
        rcases List.getElem_of_mem hT' with ⟨j, hj, rfl⟩
        exact hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) x hx hxT'

/-- **Universal Disjoint-`NON_RO` Conjunction Theorem (Full `FC`, Arbitrary Disjoint `f, h`):**
    For any non-constant Boolean function `f` supported on a nodup list `vars` of `N` essential
    variables that is NOT read-once (`¬ IsReadOnce f vars`), and any disjoint non-constant `h`
    with `FcLB h B_h`:
      `FcLB (fun env => f env && h env) (B_h + vars.length + 1)`. -/
theorem disjoint_non_ro_conj_lb {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α} {B_h : Nat}
    (hnd : vars.Nodup)
    (hess : ∀ x ∈ vars, DependsOn f x)
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hnc_f : NonConst f)
    (hnro : ¬ IsReadOnce f vars)
    (hnc_h : NonConst h)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hlb_h : FcLB h B_h) :
    FcLB (fun env => f env && h env) (B_h + vars.length + 1) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  -- `vars` is non-empty since `f` is non-constant and supported on `vars`.
  have hvars_ne : vars ≠ [] := by
    intro hemp
    rcases hnc_f with ⟨e1, e2, hne⟩
    exact hne (hsupp e1 e2 (fun x hx => by rw [hemp] at hx; simp at hx))
  rcases exists_true_of_nonConst hnc_f with ⟨a0, ha0⟩
  -- Every `x ∈ vars` has `1 ≤ fanout C (.var x)`.
  have hfo_ge1 : ∀ x ∈ vars, 1 ≤ fanout C (.var x) := by
    intro x hx
    have hdep := dependsOn_conj_left hsupp hdisj hnc_h hx (hess x hx)
    have hnc := nonConst_restrict_conj_left hsupp hdisj hnc_h ha0 hx
    rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨a0 x, hnc⟩ with ⟨g, hg, huse⟩
    exact fanout_pos_of_uses hg huse
  have hsum_fo : vars.length ≤ (vars.map (fun x => fanout C (.var x))).sum :=
    list_sum_ge_len vars (fun x => fanout C (.var x)) hfo_ge1
  -- Zero-slack consequences for EVERY `a` with `f a = true`!
  have hzero_slack : ∀ (a : α → Bool), f a = true →
      (∀ x ∈ vars, fanout C (.var x) = 1) ∧
      (∀ u < C.size, constUnder C (assignVars vars a) u = true → fanout C (.gate u) = 1) ∧
      (∀ u < C.size, constUnder C (assignVars vars a) u = true → slackUnder C (assignVars vars a) u = 0) := by
    intro a ha
    let σ := assignVars vars a
    have hres : restrictPartial (fun env => f env && h env) σ = h :=
      restrictPartial_conj_assignVars hsupp hdisj ha
    have hwc := master_wire_count_lb hmin σ (by rw [hres]; exact hnc_h)
      vars hnd (fun x hx => by simp [σ, assignVars, hx]) (by rw [hres]; exact hlb_h)
    have hfo_sum_eq : (vars.map (fun x => fanout C (.var x))).sum = vars.length := by omega
    have hfo_g_zero : sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size = 0 := by omega
    have hsl_zero : sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size = 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have h1 := hfo_ge1 x hx
      apply Classical.byContradiction
      intro hne
      have hbig := list_sum_ge_len_succ vars (fun z => fanout C (.var z)) hfo_ge1 hx (by omega)
      omega
    · intro u hu hcu
      have hpos := constUnder_fanout_pos hmin σ (by rw [hres]; exact hnc_h) hu hcu
      have h0 := (sumNat_eq_zero_iff _ C.size).mp hfo_g_zero u hu
      dsimp only [σ] at h0
      rw [hcu] at h0
      simp only [ite_true] at h0
      omega
    · intro u hu hcu
      have h0 := (sumNat_eq_zero_iff _ C.size).mp hsl_zero u hu
      dsimp only [σ] at h0
      rw [hcu] at h0
      simp only [ite_true] at h0
      exact h0
  -- Claim A: For every `a` with `f a = true` and every `u < C.size`, `constUnder C (assignVars vars a) u = isPureA C vars u`!
  have hconst_eq_pureA : ∀ (a : α → Bool), f a = true → ∀ u < C.size,
      constUnder C (assignVars vars a) u = isPureA C vars u := by
    intro a ha u
    have ⟨_, _, hsl0⟩ := hzero_slack a ha
    let σ := assignVars vars a
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu
      have hwire_iff : ∀ w : Wire α, w.lt u → (wireConstUnder C σ w = true ↔ wirePureA C vars w = true) := by
        intro w hlt
        cases w with
        | const _ => simp [wireConstUnder, wirePureA]
        | var x =>
          simp only [wireConstUnder, wirePureA, σ, assignVars, decide_eq_true_eq]
          by_cases hx : x ∈ vars <;> simp [hx]
        | gate j =>
          have hj : j < u := hlt
          have hjC : j < C.size := Nat.lt_trans hj hu
          simp only [wireConstUnder, wirePureA, hjC, decide_true, Bool.true_and]
          rw [ih j hj hjC]
      have ⟨hl_lt, hr_lt⟩ := hmin.1.1 u hu
      apply Bool.eq_iff_iff.mpr
      rw [isPureA_eq hmin.1 vars hu, Bool.and_eq_true]
      constructor
      · intro hcu
        have hs0 : slackUnder C σ u = 0 := hsl0 u hu hcu
        unfold slackUnder inConst at hs0
        have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate u).lhs.wire = true ∧
                            wireConstUnder C σ (C.gate u).rhs.wire = true := by
          cases hl : wireConstUnder C σ (C.gate u).lhs.wire <;>
          cases hr : wireConstUnder C σ (C.gate u).rhs.wire <;> simp_all
        exact ⟨(hwire_iff _ hl_lt).mp hl_c, (hwire_iff _ hr_lt).mp hr_c⟩
      · rintro ⟨hl_p, hr_p⟩
        exact constUnder_of_both_wireConst hmin.1 σ hu
          ((hwire_iff _ hl_lt).mpr hl_p) ((hwire_iff _ hr_lt).mpr hr_p)
  -- Fanout = 1 on all `vars` and all pure-A gates, and no pure-A gate is `C.out.wire`.
  have hfo_v1 : ∀ x ∈ vars, fanout C (.var x) = 1 := (hzero_slack a0 ha0).1
  have hfo_g1 : ∀ u < C.size, isPureA C vars u = true → fanout C (.gate u) = 1 := by
    intro u hu hp
    exact (hzero_slack a0 ha0).2.1 u hu (by rw [hconst_eq_pureA a0 ha0 u hu]; exact hp)
  have hpure_not_out : ∀ u < C.size, isPureA C vars u = true → C.out.wire ≠ .gate u := by
    intro u hu hp
    have hres : restrictPartial (fun env => f env && h env) (assignVars vars a0) = h :=
      restrictPartial_conj_assignVars hsupp hdisj ha0
    exact constUnder_not_out hmin.2.1 (assignVars vars a0) (by rw [hres]; exact hnc_h)
      (by rw [hconst_eq_pureA a0 ha0 u hu]; exact hp)
  -- Frontier set `W0`: all gates `w < C.size` with `isPureA w = false` and at least one pure-A input!
  let isW0 : Nat → Bool := fun w =>
    !isPureA C vars w && (wirePureA C vars (C.gate w).lhs.wire || wirePureA C vars (C.gate w).rhs.wire)
  let W0 : List Nat := (List.range C.size).filter isW0
  have hW0_nd : W0.Nodup := nodup_filter _ List.nodup_range
  have hW0_mem : ∀ w, w ∈ W0 ↔ w < C.size ∧ isW0 w = true := by
    intro w; simp [W0, List.mem_filter, List.mem_range]
  -- Every `w ∈ W0` has EXACTLY ONE pure-A input (`pureLit w`) and ONE non-pure-A input (`otherLit w`)!
  let pureLit (w : Nat) : Lit α :=
    if wirePureA C vars (C.gate w).lhs.wire then (C.gate w).lhs else (C.gate w).rhs
  let otherLit (w : Nat) : Lit α :=
    if wirePureA C vars (C.gate w).lhs.wire then (C.gate w).rhs else (C.gate w).lhs
  have hW0_split : ∀ w ∈ W0,
      wirePureA C vars (pureLit w).wire = true ∧
      wirePureA C vars (otherLit w).wire = false ∧
      (pureLit w).wire.lt w ∧ (otherLit w).wire.lt w ∧
      (C.gate w).usesWire (pureLit w).wire ∧
      ∀ env, C.evalGate env w = (C.gate w).op.eval (C.evalLit env (pureLit w)) (C.evalLit env (otherLit w)) := by
    intro w hw
    rcases (hW0_mem w).mp hw with ⟨hw_lt, hW0w⟩
    simp only [isW0, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hW0w
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 w hw_lt
    have hnot_both : ¬ (wirePureA C vars (C.gate w).lhs.wire = true ∧
                        wirePureA C vars (C.gate w).rhs.wire = true) := by
      rintro ⟨hlp, hrp⟩
      have := isPureA_eq hmin.1 vars hw_lt
      rw [hlp, hrp] at this
      simp [hW0w.1] at this
    cases hlp : wirePureA C vars (C.gate w).lhs.wire
    · have hrp : wirePureA C vars (C.gate w).rhs.wire = true := by
        rcases hW0w.2 with h1 | h2; simp [hlp] at h1; exact h2
      refine ⟨by simp [pureLit, hlp, hrp], by simp [otherLit, hlp], by simp [pureLit, hlp, hr_lt],
              by simp [otherLit, hlp, hl_lt], by simp [pureLit, hlp]; exact Or.inr rfl, fun env => ?_⟩
      rw [Circuit.evalGate_eq hmin.1 env hw_lt]
      simp only [pureLit, otherLit, hlp, Bool.false_eq_true, ite_false]
      cases (C.gate w).op <;> cases C.evalLit env (C.gate w).lhs <;> cases C.evalLit env (C.gate w).rhs <;> rfl
    · have hrp : wirePureA C vars (C.gate w).rhs.wire = false := by
        cases hr : wirePureA C vars (C.gate w).rhs.wire
        · rfl
        · exact (hnot_both ⟨hlp, hr⟩).elim
      refine ⟨by simp [pureLit, hlp], by simp [otherLit, hlp, hrp], by simp [pureLit, hlp, hl_lt],
              by simp [otherLit, hlp, hr_lt], by simp [pureLit, hlp]; exact Or.inl rfl, fun env => ?_⟩
      rw [Circuit.evalGate_eq hmin.1 env hw_lt]
      simp only [pureLit, otherLit, hlp, ite_true]
  -- `W0` is non-empty: pick `x0 ∈ vars`, follow unique consumers until exiting `isPureA`!
  have hW0_ne : W0 ≠ [] := by
    cases hvs : vars with
    | nil => exact (hvars_ne hvs).elim
    | cons x0 _ =>
      have hx0 : x0 ∈ vars := by rw [hvs]; exact List.mem_cons_self ..
      have hfo_x0 := hfo_ge1 x0 hx0
      have hex_g0 : ∃ g0 < C.size, (C.gate g0).usesWire (.var x0) := by
        apply Classical.byContradiction
        intro hno
        have hzero : fanout C (.var x0) = 0 := by
          unfold fanout
          rw [sumNat_eq_zero_iff]
          intro i hi
          rw [slotUses_min hmin hi]
          have hnu : ¬ (C.gate i).usesWire (.var x0) := fun hu => hno ⟨i, hi, hu⟩
          simp [hnu]
        omega
      rcases hex_g0 with ⟨g0, hg0, huse0⟩
      have hex_exit : ∀ k, ∀ g < C.size, C.size - g = k →
          (wirePureA C vars (C.gate g).lhs.wire || wirePureA C vars (C.gate g).rhs.wire) = true →
          ∃ w ∈ W0, True := by
        intro k
        induction k using Nat.strongRecOn with
        | _ k ih =>
          intro g hg hk hhas
          cases hpg : isPureA C vars g
          · exact ⟨g, (hW0_mem g).mpr ⟨hg, by simp [isW0, hpg, hhas]⟩, trivial⟩
          · rcases min_gate_live hmin hg with ho | ⟨j, hgj, hj, husej⟩
            · exact (hpure_not_out g hg hpg ho).elim
            · have hhas_j : (wirePureA C vars (C.gate j).lhs.wire || wirePureA C vars (C.gate j).rhs.wire) = true := by
                rcases husej with hl | hr
                · simp [hl, wirePureA, hg, hpg]
                · simp [hr, wirePureA, hg, hpg]
              exact ih (C.size - j) (by omega) j hj rfl hhas_j
      have hhas0 : (wirePureA C vars (C.gate g0).lhs.wire || wirePureA C vars (C.gate g0).rhs.wire) = true := by
        rcases huse0 with hl | hr
        · simp [hl, wirePureA, hx0]
        · simp [hr, wirePureA, hx0]
      rcases hex_exit (C.size - g0) g0 hg0 rfl hhas0 with ⟨w, hw, _⟩
      intro hemp; rw [hemp] at hw; simp at hw
  -- Build a read-once `DMFormula` `Fw` for each `w ∈ W0`!
  have hFw_exists : ∀ w ∈ W0, ∃ Fw : DMFormula α,
      (∀ env, Fw.eval env = xor (C.evalLit env (pureLit w)) (C.gate w).op.ctrlVal) ∧
      Fw.vars.Nodup ∧
      (∀ x ∈ Fw.vars, x ∈ vars) ∧
      (∀ x ∈ Fw.vars,
        ((pureLit w).wire = .var x) ∨
        (∃ u < C.size, (pureLit w).wire = .gate u ∧ isPureA C vars u = true ∧
          ∃ g ≤ u, isPureA C vars g = true ∧ (C.gate g).usesWire (.var x) ∧ PureGatePath C vars g u)) := by
    intro w hw
    rcases (hW0_mem w).mp hw with ⟨hw_lt, _⟩
    have ⟨hwp, _, hplt, _, huse_p, _⟩ := hW0_split w hw
    cases hpw : (pureLit w).wire with
    | const b =>
      exfalso
      rcases huse_p with hl | hr
      · exact min_no_const_lhs hmin hw_lt b (hl.trans hpw)
      · exact min_no_const_rhs hmin hw_lt b (hr.trans hpw)
    | var x =>
      rw [hpw] at hwp
      simp only [wirePureA, decide_eq_true_eq] at hwp
      refine ⟨(DMFormula.var x (pureLit w).neg).flip (C.gate w).op.ctrlVal, ?_, ?_, ?_, ?_⟩
      · intro env
        rw [DMFormula.eval_flip]
        simp [DMFormula.eval, Circuit.evalLit, Circuit.evalWire, hpw]
      · rw [DMFormula.vars_flip]; exact nodup_singleton x
      · intro z hz; rw [DMFormula.vars_flip] at hz; simp only [DMFormula.vars, List.mem_singleton] at hz; subst hz; exact hwp
      · intro z hz; rw [DMFormula.vars_flip] at hz; simp only [DMFormula.vars, List.mem_singleton] at hz; subst hz; exact Or.inl rfl
    | gate u =>
      rw [hpw] at hwp hplt
      simp only [wirePureA, Bool.and_eq_true, decide_eq_true_eq] at hwp
      rcases min_gateToFormula_some hmin u hwp.1 with ⟨Tu, hTu_eq, hTu_ev⟩
      have hTu_nd := gateToFormula_pureA_nodup hmin vars
        (fun g hg hpg => by have := hfo_g1 g hg hpg; omega)
        (fun x hx => by have := hfo_v1 x hx; omega) u hwp.1 hwp.2 Tu hTu_eq
      refine ⟨(Tu.flip (pureLit w).neg).flip (C.gate w).op.ctrlVal, ?_, ?_, ?_, ?_⟩
      · intro env
        rw [DMFormula.eval_flip, DMFormula.eval_flip, hTu_ev env]
        simp [Circuit.evalLit, Circuit.evalWire, hpw]
      · rw [DMFormula.vars_flip, DMFormula.vars_flip]; exact hTu_nd
      · intro z hz
        rw [DMFormula.vars_flip, DMFormula.vars_flip] at hz
        exact (mem_gateToFormula_purePath hmin vars u hwp.1 hwp.2 Tu hTu_eq z hz).1
      · intro z hz
        rw [DMFormula.vars_flip, DMFormula.vars_flip] at hz
        rcases mem_gateToFormula_purePath hmin vars u hwp.1 hwp.2 Tu hTu_eq z hz
          with ⟨_, g, hgu, hpg, huse_g, hgp⟩
        exact Or.inr ⟨u, hwp.1, rfl, hwp.2, g, hgu, hpg, huse_g, hgp⟩
  -- Assemble the chosen formulas `F_w` across `W0`!
  let F_of (w : Nat) : DMFormula α :=
    if hw : w ∈ W0 then Classical.choose (hFw_exists w hw) else DMFormula.var (vars.head hvars_ne) false
  have hF_spec : ∀ w (hw : w ∈ W0),
      (∀ env, (F_of w).eval env = xor (C.evalLit env (pureLit w)) (C.gate w).op.ctrlVal) ∧
      (F_of w).vars.Nodup ∧
      (∀ x ∈ (F_of w).vars, x ∈ vars) ∧
      (∀ x ∈ (F_of w).vars,
        ((pureLit w).wire = .var x) ∨
        (∃ u < C.size, (pureLit w).wire = .gate u ∧ isPureA C vars u = true ∧
          ∃ g ≤ u, isPureA C vars g = true ∧ (C.gate g).usesWire (.var x) ∧ PureGatePath C vars g u)) := by
    intro w hw; simp only [F_of, hw, dite_true]; exact Classical.choose_spec (hFw_exists w hw)
  -- Distinct `w1 ≠ w2` in `W0` have DISJOINT variable sets!
  have hF_disj : ∀ w1 ∈ W0, ∀ w2 ∈ W0, w1 ≠ w2 → ∀ x ∈ (F_of w1).vars, x ∉ (F_of w2).vars := by
    intro w1 hw1 w2 hw2 hne x hx1 hx2
    rcases (hW0_mem w1).mp hw1 with ⟨hw1_lt, hW0_1⟩
    rcases (hW0_mem w2).mp hw2 with ⟨hw2_lt, hW0_2⟩
    have hnp1 : isPureA C vars w1 = false := by simp [isW0] at hW0_1; exact hW0_1.1
    have hnp2 : isPureA C vars w2 = false := by simp [isW0] at hW0_2; exact hW0_2.1
    have huse1 := (hW0_split w1 hw1).2.2.2.2.1
    have huse2 := (hW0_split w2 hw2).2.2.2.2.1
    have hxv : x ∈ vars := (hF_spec w1 hw1).2.2.1 x hx1
    have hfo_x : fanout C (.var x) ≤ 1 := by have := hfo_v1 x hxv; omega
    rcases (hF_spec w1 hw1).2.2.2 x hx1 with h1v | ⟨u1, hu1_lt, h1g, hpu1, g1, hg1_le, hpg1, huse_g1, hp1⟩ <;>
    rcases (hF_spec w2 hw2).2.2.2 x hx2 with h2v | ⟨u2, hu2_lt, h2g, hpu2, g2, hg2_le, hpg2, huse_g2, hp2⟩
    · rw [h1v] at huse1; rw [h2v] at huse2
      exact hne (unique_consumer_of_fanout_le_one hfo_x hw1_lt hw2_lt huse1 huse2)
    · rw [h1v] at huse1
      have hg2_lt : g2 < C.size := Nat.lt_of_le_of_lt hg2_le hu2_lt
      have heq := unique_consumer_of_fanout_le_one hfo_x hw1_lt hg2_lt huse1 huse_g2
      rw [heq, hpg2] at hnp1; cases hnp1
    · rw [h2v] at huse2
      have hg1_lt : g1 < C.size := Nat.lt_of_le_of_lt hg1_le hu1_lt
      have heq := unique_consumer_of_fanout_le_one hfo_x hg1_lt hw2_lt huse_g1 huse2
      rw [← heq, hpg1] at hnp2; cases hnp2
    · have hg1_lt : g1 < C.size := Nat.lt_of_le_of_lt hg1_le hu1_lt
      have hg2_lt : g2 < C.size := Nat.lt_of_le_of_lt hg2_le hu2_lt
      have hgeq : g1 = g2 := unique_consumer_of_fanout_le_one hfo_x hg1_lt hg2_lt huse_g1 huse_g2
      subst hgeq
      rw [h1g] at huse1; rw [h2g] at huse2
      have hlin := pureGatePath_linear
        (fun g hg hpg => by have := hfo_g1 g hg hpg; omega)
        (C.size - g1) g1 u1 u2 rfl hu1_lt hu2_lt hp1 hp2
      rcases hlin with h12 | h21
      · cases h12 with
        | refl _ _ =>
          exact hne (unique_consumer_of_fanout_le_one
            (by have := hfo_g1 u1 hu1_lt hpu1; omega) hw1_lt hw2_lt huse1 huse2)
        | @step _ v _ _ _ _ huse_v hvu2 =>
          have ⟨hv_lt, hpv⟩ := hvu2.start_pure
          have heq := unique_consumer_of_fanout_le_one
            (by have := hfo_g1 u1 hu1_lt hpu1; omega) hv_lt hw1_lt huse_v huse1
          rw [heq, hnp1] at hpv; cases hpv
      · cases h21 with
        | refl _ _ =>
          exact hne (unique_consumer_of_fanout_le_one
            (by have := hfo_g1 u1 hu1_lt hpu1; omega) hw1_lt hw2_lt huse1 huse2)
        | @step _ v _ _ _ _ huse_v hvu1 =>
          have ⟨hv_lt, hpv⟩ := hvu1.start_pure
          have heq := unique_consumer_of_fanout_le_one
            (by have := hfo_g1 u2 hu2_lt hpu2; omega) hv_lt hw2_lt huse_v huse2
          rw [heq, hnp2] at hpv; cases hpv
  let ts := W0.map F_of
  have hts_ne : ts ≠ [] := by intro h; exact hW0_ne (List.map_eq_nil_iff.mp h)
  let T := dmAndList ts hts_ne
  -- Show `T` is a read-once formula on `vars` computing `f`, contradicting `hnro`!
  apply hnro
  refine ⟨T, ?_, ?_, ?_⟩
  · -- Key semantic equivalence: `∀ env, T.eval env = f env`!
    have hT_iff : ∀ env, T.eval env = true ↔
        ∀ w ∈ W0, C.evalLit env (pureLit w) = !(C.gate w).op.ctrlVal := by
      intro env
      simp only [T, dmAndList_eval, ts, List.all_map, List.all_eq_true, Function.comp_def]
      constructor
      · intro hall w hw
        have h1 := hall w hw
        rw [(hF_spec w hw).1 env] at h1
        cases hcv : (C.gate w).op.ctrlVal <;> cases hl : C.evalLit env (pureLit w) <;> simp_all
      · intro hall w hw
        rw [(hF_spec w hw).1 env, hall w hw]
        cases (C.gate w).op.ctrlVal <;> rfl
    have hT_of_f : ∀ env, f env = true → T.eval env = true := by
      intro env hfe
      rw [hT_iff]
      intro w hw
      rcases (hW0_mem w).mp hw with ⟨hw_lt, hW0w⟩
      have hnpw : isPureA C vars w = false := by simp [isW0] at hW0w; exact hW0w.1
      have hncw : constUnder C (assignVars vars env) w = false := by
        rw [hconst_eq_pureA env hfe w hw_lt]; exact hnpw
      have ⟨hwp, _, _, _, _, hevw⟩ := hW0_split w hw
      cases hl : C.evalLit env (pureLit w) with
      | false =>
        cases hc : (C.gate w).op.ctrlVal with
        | true => rfl
        | false =>
          exfalso
          have hconst : constUnder C (assignVars vars env) w = true := by
            rw [constUnder_iff]
            refine ⟨false, fun e => ?_⟩
            rw [hevw, evalLit_wirePureA_eq hmin.1 vars
              (fun x hx => applyPartial_assignVars_mem vars env e hx) (pureLit w) hwp, hl]
            rw [← hc]; exact GateOp.eval_ctrl_left _ _
          rw [hconst] at hncw; cases hncw
      | true =>
        cases hc : (C.gate w).op.ctrlVal with
        | false => rfl
        | true =>
          exfalso
          have hconst : constUnder C (assignVars vars env) w = true := by
            rw [constUnder_iff]
            refine ⟨true, fun e => ?_⟩
            rw [hevw, evalLit_wirePureA_eq hmin.1 vars
              (fun x hx => applyPartial_assignVars_mem vars env e hx) (pureLit w) hwp, hl]
            rw [← hc]; exact GateOp.eval_ctrl_left _ _
          rw [hconst] at hncw; cases hncw
    intro env
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hTe
      have hTa0 : T.eval a0 = true := hT_of_f a0 ha0
      have hTe_all := (hT_iff env).mp hTe
      have hTa0_all := (hT_iff a0).mp hTa0
      -- Claim B: Every non-pure-A gate evaluates identically under `σ_env` and `σ_a0`!
      have hgate_eq : ∀ e : α → Bool, ∀ i < C.size, isPureA C vars i = false →
          C.evalGate (applyPartial (assignVars vars env) e) i =
          C.evalGate (applyPartial (assignVars vars a0) e) i := by
        intro e i
        induction i using Nat.strongRecOn with
        | _ i ih =>
          intro hi hnpi
          have hwire_np : ∀ l : Lit α, l.wire.lt i → wirePureA C vars l.wire = false →
              C.evalLit (applyPartial (assignVars vars env) e) l =
              C.evalLit (applyPartial (assignVars vars a0) e) l := by
            intro l hlt hwnp
            simp only [Circuit.evalLit]
            cases hw : l.wire with
            | const _ => rw [hw] at hwnp; simp [wirePureA] at hwnp
            | var y =>
              rw [hw] at hwnp
              have hny : y ∉ vars := by simp [wirePureA] at hwnp; exact hwnp
              simp [Circuit.evalWire, applyPartial_assignVars_not_mem vars _ e hny]
            | gate j =>
              rw [hw] at hlt hwnp
              have hj : j < i := hlt
              have hjC : j < C.size := Nat.lt_trans hj hi
              have hnpj : isPureA C vars j = false := by simp [wirePureA, hjC] at hwnp; exact hwnp
              simp only [Circuit.evalWire]
              rw [ih j hj hjC hnpj]
          by_cases hiW : i ∈ W0
          · have ⟨hwp, hwnp, _, holt, _, hevi⟩ := hW0_split i hiW
            rw [hevi, hevi]
            have hp1 : C.evalLit (applyPartial (assignVars vars env) e) (pureLit i) = !(C.gate i).op.ctrlVal := by
              rw [evalLit_wirePureA_eq hmin.1 vars (fun x hx => applyPartial_assignVars_mem vars env e hx) (pureLit i) hwp]
              exact hTe_all i hiW
            have hp2 : C.evalLit (applyPartial (assignVars vars a0) e) (pureLit i) = !(C.gate i).op.ctrlVal := by
              rw [evalLit_wirePureA_eq hmin.1 vars (fun x hx => applyPartial_assignVars_mem vars a0 e hx) (pureLit i) hwp]
              exact hTa0_all i hiW
            rw [hp1, hp2, GateOp.eval_nonctrl_left, GateOp.eval_nonctrl_left]
            exact hwire_np (otherLit i) holt hwnp
          · have hnotW : isW0 i = false := by
              cases hc : isW0 i; rfl; exact (hiW ((hW0_mem i).mpr ⟨hi, hc⟩)).elim
            simp only [isW0, hnpi, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hnotW
            have ⟨hl_lt, hr_lt⟩ := hmin.1.1 i hi
            rw [Circuit.evalGate_eq hmin.1 _ hi, Circuit.evalGate_eq hmin.1 _ hi]
            rw [hwire_np _ hl_lt hnotW.1, hwire_np _ hr_lt hnotW.2]
      rcases exists_true_of_nonConst hnc_h with ⟨eh, heh⟩
      have heval_eq : C.eval (applyPartial (assignVars vars env) eh) =
                      C.eval (applyPartial (assignVars vars a0) eh) := by
        simp only [Circuit.eval, Circuit.evalLit]
        have hwf2 := hmin.1.2
        cases ho : C.out.wire with
        | const _ => rfl
        | var y =>
          by_cases hy : y ∈ vars
          · exfalso
            have hres : restrictPartial (fun e => f e && h e) (assignVars vars a0) = h :=
              restrictPartial_conj_assignVars hsupp hdisj ha0
            have hCev : ∀ e, (f e && h e) = C.eval e := fun e => (congrFun hmin.2.1 e).symm
            rcases hnc_h with ⟨e1, e2, hne⟩
            apply hne
            rw [← hres]
            simp only [restrictPartial, hCev, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire,
                       applyPartial_assignVars_mem vars a0 _ hy]
          · simp [Circuit.evalWire, applyPartial_assignVars_not_mem vars _ eh hy]
        | gate o =>
          rw [ho] at hwf2
          have hnpo : isPureA C vars o = false := by
            cases hc : isPureA C vars o; rfl; exact (hpure_not_out o hwf2 hc ho).elim
          simp only [Circuit.evalWire]
          rw [hgate_eq eh o hwf2 hnpo]
      rw [hmin.2.1] at heval_eq
      dsimp only at heval_eq
      have hR : (f (applyPartial (assignVars vars a0) eh) && h (applyPartial (assignVars vars a0) eh)) = true := by
        have hres := congrFun (restrictPartial_conj_assignVars hsupp hdisj ha0) eh
        simp only [restrictPartial] at hres
        rw [hres, heh]
      rw [hR, Bool.and_eq_true] at heval_eq
      rw [hsupp env (applyPartial (assignVars vars env) eh)
        (fun x hx => (applyPartial_assignVars_mem vars env eh hx).symm)]
      exact heval_eq.1
    · exact hT_of_f env
  · -- `T.vars.Nodup`
    apply dmAndList_vars_nodup ts hts_ne
    · intro Ti hTi
      rcases List.mem_map.mp hTi with ⟨w, hw, rfl⟩
      exact (hF_spec w hw).2.1
    · intro i j hi hj hij x hxi hxj
      have hi' : i < W0.length := by simpa [ts] using hi
      have hj' : j < W0.length := by simpa [ts] using hj
      have hwi : W0[i]'hi' ∈ W0 := List.getElem_mem hi'
      have hwj : W0[j]'hj' ∈ W0 := List.getElem_mem hj'
      have hne_w : W0[i]'hi' ≠ W0[j]'hj' := by
        intro heq
        have hidx : ∀ (L : List Nat), L.Nodup → ∀ (a b : Nat) (ha : a < L.length) (hb : b < L.length),
            L[a]'ha = L[b]'hb → a = b := by
          intro L; induction L with
          | nil => intro _ _ _ ha; simp at ha
          | cons u rest ih =>
            intro hnd' a b ha hb heq'
            rw [List.nodup_cons] at hnd'
            cases a with
            | zero =>
              cases b with
              | zero => rfl
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq'
                exact (hnd'.1 (heq' ▸ List.getElem_mem (by simp at hb; omega))).elim
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq'
                exact (hnd'.1 (heq'.symm ▸ List.getElem_mem (by simp at ha; omega))).elim
              | succ b' =>
                simp only [List.getElem_cons_succ] at heq'
                exact congrArg Nat.succ (ih hnd'.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq')
        exact hij (hidx W0 hW0_nd i j hi' hj' heq)
      simp only [ts, List.getElem_map] at hxi hxj
      exact hF_disj _ hwi _ hwj hne_w x hxi hxj
  · -- `∀ x ∈ T.vars, x ∈ vars`
    intro x hx
    rcases (dmAndList_vars_mem ts hts_ne x).mp hx with ⟨Ti, hTi, hxTi⟩
    rcases List.mem_map.mp hTi with ⟨w, hw, rfl⟩
    exact (hF_spec w hw).2.2.1 x hxTi

/-- Helper: `evalCNF f` is determined by `essVars f`. -/
theorem evalCNF_supp_essVars (f : CNF) (e1 e2 : Nat → Bool)
    (hag : ∀ x ∈ essVars f, e1 x = e2 x) :
    evalCNF f e1 = evalCNF f e2 := by
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  have hcl : ∀ c ∈ f, evalClause c e1 = evalClause c e2 := by
    intro c hc
    apply Bool.eq_iff_iff.mpr
    rw [evalClause_iff, evalClause_iff]
    constructor
    · rintro ⟨v, hvc, hv1⟩
      exact ⟨v, hvc, by rw [← hag v ((mem_essVars_iff f v).mpr ⟨c, hc, hvc⟩)]; exact hv1⟩
    · rintro ⟨v, hvc, hv2⟩
      exact ⟨v, hvc, by rw [hag v ((mem_essVars_iff f v).mpr ⟨c, hc, hvc⟩)]; exact hv2⟩
  constructor
  · intro h c hc; rw [← hcl c hc]; exact h c hc
  · intro h c hc; rw [hcl c hc]; exact h c hc

theorem not_isReadOnce_of_isReadOnceCNF_false {f : CNF} (hn : isNormCNF f = true)
    (hro : isReadOnceCNF f = false) :
    ¬ IsReadOnce (evalCNF f) (essVars f) := by
  intro hIsRO
  rcases monRO_of_isReadOnce hn hIsRO with ⟨M, hMev, hMnd, _⟩
  have ht := isReadOnceAux_of_monRO (essVars f).length f M hn hMnd (fun env => (hMev env).symm) (Nat.le_refl _)
  unfold isReadOnceCNF at hro
  simp_all

/-- CNF specialization of Universal Disjoint-`NON_RO` Conjunction! -/
theorem disjoint_non_ro_cnf_conj_lb {f : CNF} {h : BoolFn Nat} {B_h : Nat}
    (hn : isNormCNF f = true) (hnc_f : cnfNonConst f = true)
    (hro : isReadOnceCNF f = false)
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hlb_h : FcLB h B_h) :
    FcLB (fun env => evalCNF f env && h env) (B_h + (essVars f).length + 1) :=
  disjoint_non_ro_conj_lb (essVars_nodup f)
    (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)
    (evalCNF_supp_essVars f)
    (cnfNonConst_sound hnc_f)
    (not_isReadOnce_of_isReadOnceCNF_false hn hro)
    hnc_h hdisj hlb_h

/-! ## Section 2: Theorem 6 — Exact Disjoint-`K(F_1)` Conjunction & Odd-Cycle `COVER` -/

/-- The 6-variable kernel `K(F_1) = (r ∨ t) ∧ (r ∨ b) ∧ (x1 ∨ r1 ∨ t) ∧ (x2 ∨ r1 ∨ b)`. -/
def kf1Fn {α : Type} (r t b r1 x1 x2 : α) : BoolFn α :=
  fun env => (env r || env t) && (env r || env b) &&
             (env x1 || env r1 || env t) && (env x2 || env r1 || env b)

theorem kf1Fn_monUB {α : Type} (r t b r1 x1 x2 : α) :
    MonUB (kf1Fn r t b r1 x1 x2) 7 := by
  have h1 : MonUB (fun env : α → Bool =>
      (env r || (env t && env b)) &&
      (env r1 || ((env x1 || env t) && (env x2 || env b)))) 7 :=
    monUB_and
      (monUB_or (monUB_var r) (monUB_and (monUB_var t) (monUB_var b)))
      (monUB_or (monUB_var r1) (monUB_and (monUB_or (monUB_var x1) (monUB_var t))
                                          (monUB_or (monUB_var x2) (monUB_var b))))
  apply monUB_eq h1
  intro env
  simp only [kf1Fn]
  cases env r <;> cases env t <;> cases env b <;> cases env r1 <;> cases env x1 <;> cases env x2 <;> rfl

theorem fcUB_and {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : FcUB f m) (hg : FcUB g n) :
    FcUB (fun env => f env && g env) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hev2, hsz2⟩
  refine ⟨combineCircuit .and C1 C2, combineCircuit_wf hwf1 hwf2, ?_, ?_⟩
  · funext env; rw [combineCircuit_eval hwf1 hwf2 env, hev1, hev2]; rfl
  · show C1.size + C2.size + 1 ≤ m + n + 1; omega

/-- Helper `Q(h; t, r, b, x2) := h ∧ (t ∨ r) ∧ (r ∨ b) ∧ (x2 ∨ b)` has `B ≥ B_h + 5`! -/
theorem disjoint_Q_kf1_lb {α : Type} [DecidableEq α] {h : BoolFn α} {B_h : Nat}
    {t r b x2 : α}
    (htr : t ≠ r) (htb : t ≠ b) (htx2 : t ≠ x2) (hrb : r ≠ b) (hrx2 : r ≠ x2) (hbx2 : b ≠ x2)
    (hnc : NonConst h)
    (hnt : ¬ DependsOn h t) (hnr : ¬ DependsOn h r) (hnb : ¬ DependsOn h b) (hnx2 : ¬ DependsOn h x2)
    (hlb : FcLB h B_h) :
    FcLB (fun env => h env && (env t || env r) && (env r || env b) && (env x2 || env b)) (B_h + 5) := by
  let Q : BoolFn α := fun env => h env && (env t || env r) && (env r || env b) && (env x2 || env b)
  rcases exists_true_of_nonConst hnc with ⟨eh, heh⟩
  have hdep_t : DependsOn Q t := by
    let env := update (update (update eh r false) b true) x2 true
    refine ⟨env, ?_⟩
    have hh : ∀ v, h (update env t v) = true := fun v => by
      simp only [env]
      rw [not_dependsOn_eq hnt, not_dependsOn_eq hnx2, not_dependsOn_eq hnb, not_dependsOn_eq hnr, heh]
    simp [Q, hh, env, update_same, update_other _ htr.symm, update_other _ htb.symm,
          update_other _ htx2.symm, update_other _ hrb, update_other _ hrx2, update_other _ hbx2]
  -- Branch `t = false`: `h ∧ r ∧ (x2 ∨ b)` → `PIN_1(r = true)` + `lemma_P1_clause` gives `B_h + 3`!
  have hres0 : restrictFn Q t false = fun env => h env && env r && (env x2 || env b) := by
    funext env
    simp only [Q, restrictFn, update_same, update_other _ htr.symm, update_other _ htb.symm,
               update_other _ htx2.symm, not_dependsOn_eq hnt]
    cases h env <;> cases env r <;> cases env b <;> cases env x2 <;> rfl
  have hdep_r0 : DependsOn (restrictFn Q t false) r := by
    rw [hres0]
    refine ⟨update (update eh b true) x2 true, ?_⟩
    have hh : ∀ v, h (update (update (update eh b true) x2 true) r v) = true := fun v => by
      rw [not_dependsOn_eq hnr, not_dependsOn_eq hnx2, not_dependsOn_eq hnb, heh]
    simp [hh, update_same, update_other _ hrb.symm, update_other _ hrx2.symm]
  have hlb0 : FcLB (restrictFn Q t false) (B_h + 3) := by
    have hre : restrictFn (restrictFn Q t false) r true =
        fun env => h env && (env x2 || env b) := by
      rw [hres0]; funext env
      simp [restrictFn, not_dependsOn_eq hnr, update_same, update_other _ hrx2.symm, update_other _ hrb.symm]
    have hnc_re : NonConst (fun env => h env && (env x2 || env b)) := by
      apply dependsOn_nonConst (x := x2)
      refine ⟨update eh b false, ?_⟩
      have hh : ∀ v, h (update (update eh b false) x2 v) = true := fun v => by
        rw [not_dependsOn_eq hnx2, not_dependsOn_eq hnb, heh]
      simp [hh, update_same, update_other _ hbx2]
    apply pin1_add hdep_r0 (by rw [hre]; exact hnc_re)
    rw [hre]
    exact lemma_P1_clause hbx2.symm hnc hnx2 hnb hlb
  -- Branch `t = true`: `h ∧ (r ∨ b) ∧ (x2 ∨ b)` → `lemma_P1_K2` gives `B_h + 3`!
  have hres1 : restrictFn Q t true = fun env => h env && (env r || env b) && (env x2 || env b) := by
    funext env
    simp [Q, restrictFn, update_same, update_other _ htr.symm, update_other _ htb.symm,
          update_other _ htx2.symm, not_dependsOn_eq hnt]
  have hnc1 : NonConst (restrictFn Q t true) := by
    rw [hres1]
    apply dependsOn_nonConst (x := r)
    refine ⟨update (update eh b false) x2 true, ?_⟩
    have hh : ∀ v, h (update (update (update eh b false) x2 true) r v) = true := fun v => by
      rw [not_dependsOn_eq hnr, not_dependsOn_eq hnx2, not_dependsOn_eq hnb, heh]
    simp [hh, update_same, update_other _ hrb.symm, update_other _ hrx2.symm, update_other _ hbx2]
  have hlb1 : FcLB (restrictFn Q t true) (B_h + 3) := by
    rw [hres1]
    exact lemma_P1_K2 hrx2 hrb hbx2.symm hnc hnr hnx2 hnb hlb
  exact split2_add hdep_t (dependsOn_nonConst hdep_r0) hnc1 hlb0 hlb1

/-- **Theorem 6(1) Lower Bound (Elementary 6-Line Proof, ZERO `NON_RO`):**
    For every non-constant `h` disjoint from `{r, t, b, r1, x1, x2}`,
      `B(h ∧ K(F_1)) ≥ B(h) + 8`. -/
theorem theorem_6_disjoint_KF1_lb {α : Type} [DecidableEq α] {h : BoolFn α} {B_h : Nat}
    {r t b r1 x1 x2 : α}
    (hrt : r ≠ t) (hrb : r ≠ b) (hrr1 : r ≠ r1) (hrx1 : r ≠ x1) (hrx2 : r ≠ x2)
    (htb : t ≠ b) (htr1 : t ≠ r1) (htx1 : t ≠ x1) (htx2 : t ≠ x2)
    (hbr1 : b ≠ r1) (hbx1 : b ≠ x1) (hbx2 : b ≠ x2)
    (hr1x1 : r1 ≠ x1) (hr1x2 : r1 ≠ x2) (hx1x2 : x1 ≠ x2)
    (hnc : NonConst h)
    (hnr : ¬ DependsOn h r) (hnt : ¬ DependsOn h t) (hnb : ¬ DependsOn h b)
    (hnr1 : ¬ DependsOn h r1) (hnx1 : ¬ DependsOn h x1) (hnx2 : ¬ DependsOn h x2)
    (hlb : FcLB h B_h) :
    FcLB (fun env => h env && kf1Fn r t b r1 x1 x2 env) (B_h + 8) := by
  let H : BoolFn α := fun env => h env && kf1Fn r t b r1 x1 x2 env
  rcases exists_true_of_nonConst hnc with ⟨eh, heh⟩
  have hdep_x1 : DependsOn H x1 := by
    let env := update (update (update (update (update eh r true) t false) b true) r1 false) x2 true
    refine ⟨env, ?_⟩
    have hh : ∀ v, h (update env x1 v) = true := fun v => by
      simp only [env]
      rw [not_dependsOn_eq hnx1, not_dependsOn_eq hnx2, not_dependsOn_eq hnr1,
          not_dependsOn_eq hnb, not_dependsOn_eq hnt, not_dependsOn_eq hnr, heh]
    simp [H, kf1Fn, hh, env, update_same,
          update_other _ hrx1, update_other _ htx1, update_other _ hbx1, update_other _ hr1x1,
          update_other _ hx1x2.symm, update_other _ hrt, update_other _ hrb, update_other _ hrr1,
          update_other _ hrx2, update_other _ htb, update_other _ htr1, update_other _ htx2,
          update_other _ hbr1, update_other _ hbx2, update_other _ hr1x2]
  -- Branch `x1 = true`: `PIN_1(r1 = false)` leaves `Q(h; t, r, b, x2)` (`≥ B_h + 5`), so `≥ B_h + 6`!
  have hdep_r1_1 : DependsOn (restrictFn H x1 true) r1 := by
    let env := update (update (update (update eh r true) t false) b false) x2 false
    refine ⟨env, ?_⟩
    have hh : ∀ v, h (update (update env r1 v) x1 true) = true := fun v => by
      simp only [env]
      rw [not_dependsOn_eq hnx1, not_dependsOn_eq hnr1, not_dependsOn_eq hnx2,
          not_dependsOn_eq hnb, not_dependsOn_eq hnt, not_dependsOn_eq hnr, heh]
    simp [H, kf1Fn, restrictFn, hh, env, update_same,
          update_other _ hrx1, update_other _ htx1, update_other _ hbx1, update_other _ hr1x1,
          update_other _ hx1x2.symm, update_other _ hrr1, update_other _ htr1, update_other _ hbr1,
          update_other _ hr1x2.symm, update_other _ hrt, update_other _ hrb, update_other _ hrx2,
          update_other _ htb, update_other _ htx2, update_other _ hbx2]
  have hres1_r0 : restrictFn (restrictFn H x1 true) r1 false =
      fun env => h env && (env t || env r) && (env r || env b) && (env x2 || env b) := by
    funext env
    simp only [H, kf1Fn, restrictFn, not_dependsOn_eq hnx1, not_dependsOn_eq hnr1,
               update_same, update_other _ hrx1, update_other _ htx1, update_other _ hbx1,
               update_other _ hr1x1, update_other _ hx1x2.symm, update_other _ hrr1,
               update_other _ htr1, update_other _ hbr1, update_other _ hr1x2.symm]
    cases h env <;> cases env r <;> cases env t <;> cases env b <;> cases env x2 <;> rfl
  have hnc1_r0 : NonConst (restrictFn (restrictFn H x1 true) r1 false) := by
    rw [hres1_r0]
    apply dependsOn_nonConst (x := x2)
    refine ⟨update (update eh r true) b false, ?_⟩
    have hh : ∀ v, h (update (update (update eh r true) b false) x2 v) = true := fun v => by
      rw [not_dependsOn_eq hnx2, not_dependsOn_eq hnb, not_dependsOn_eq hnr, heh]
    simp [hh, update_same, update_other _ hrx2, update_other _ hbx2, update_other _ hrb]
  have hlb1 : FcLB (restrictFn H x1 true) (B_h + 6) := by
    apply pin1_add hdep_r1_1 hnc1_r0
    rw [hres1_r0]
    exact disjoint_Q_kf1_lb hrt.symm htb htx2 hrb hrx2 hbx2 hnc hnt hnr hnb hnx2 hlb
  -- Branch `x1 = false`: `PIN_1(x2 = true)` leaves `Q(h; b, r, t, r1)` (`≥ B_h + 5`), so `≥ B_h + 6`!
  have hdep_x2_0 : DependsOn (restrictFn H x1 false) x2 := by
    let env := update (update (update (update eh r true) t true) b false) r1 false
    refine ⟨env, ?_⟩
    have hh : ∀ v, h (update (update env x2 v) x1 false) = true := fun v => by
      simp only [env]
      rw [not_dependsOn_eq hnx1, not_dependsOn_eq hnx2, not_dependsOn_eq hnr1,
          not_dependsOn_eq hnb, not_dependsOn_eq hnt, not_dependsOn_eq hnr, heh]
    simp [H, kf1Fn, restrictFn, hh, env, update_same,
          update_other _ hrx1, update_other _ htx1, update_other _ hbx1, update_other _ hr1x1,
          update_other _ hx1x2.symm, update_other _ hrx2, update_other _ htx2, update_other _ hbx2,
          update_other _ hr1x2, update_other _ hrt, update_other _ hrb, update_other _ hrr1,
          update_other _ htb, update_other _ htr1, update_other _ hbr1]
  have hres0_x21 : restrictFn (restrictFn H x1 false) x2 true =
      fun env => h env && (env b || env r) && (env r || env t) && (env r1 || env t) := by
    funext env
    simp only [H, kf1Fn, restrictFn, not_dependsOn_eq hnx1, not_dependsOn_eq hnx2,
               update_same, update_other _ hrx1, update_other _ htx1, update_other _ hbx1,
               update_other _ hr1x1, update_other _ hx1x2.symm, update_other _ hrx2,
               update_other _ htx2, update_other _ hbx2, update_other _ hr1x2]
    cases h env <;> cases env r <;> cases env t <;> cases env b <;> cases env r1 <;> rfl
  have hnc0_x21 : NonConst (restrictFn (restrictFn H x1 false) x2 true) := by
    rw [hres0_x21]
    apply dependsOn_nonConst (x := r1)
    refine ⟨update (update eh r true) t false, ?_⟩
    have hh : ∀ v, h (update (update (update eh r true) t false) r1 v) = true := fun v => by
      rw [not_dependsOn_eq hnr1, not_dependsOn_eq hnt, not_dependsOn_eq hnr, heh]
    simp [hh, update_same, update_other _ hrr1, update_other _ htr1, update_other _ hrt]
  have hlb0 : FcLB (restrictFn H x1 false) (B_h + 6) := by
    apply pin1_add hdep_x2_0 hnc0_x21
    rw [hres0_x21]
    exact disjoint_Q_kf1_lb hrb.symm htb.symm hbr1 hrt hrr1 htr1 hnc hnb hnr hnt hnr1 hlb
  exact split2_add hdep_x1 (dependsOn_nonConst hdep_x2_0) (dependsOn_nonConst hdep_r1_1) hlb0 hlb1

/-- **Theorem 6(1) Exactness (`B(h ∧ K(F_1)) = B(h) + 8`):**
    Combines `theorem_6_disjoint_KF1_lb` with the 7-gate monotone circuit for `K(F_1)`. -/
theorem theorem_6_disjoint_KF1_exact {α : Type} [DecidableEq α] {h : BoolFn α} {B_h : Nat}
    {r t b r1 x1 x2 : α}
    (hrt : r ≠ t) (hrb : r ≠ b) (hrr1 : r ≠ r1) (hrx1 : r ≠ x1) (hrx2 : r ≠ x2)
    (htb : t ≠ b) (htr1 : t ≠ r1) (htx1 : t ≠ x1) (htx2 : t ≠ x2)
    (hbr1 : b ≠ r1) (hbx1 : b ≠ x1) (hbx2 : b ≠ x2)
    (hr1x1 : r1 ≠ x1) (hr1x2 : r1 ≠ x2) (hx1x2 : x1 ≠ x2)
    (hnc : NonConst h)
    (hnr : ¬ DependsOn h r) (hnt : ¬ DependsOn h t) (hnb : ¬ DependsOn h b)
    (hnr1 : ¬ DependsOn h r1) (hnx1 : ¬ DependsOn h x1) (hnx2 : ¬ DependsOn h x2)
    (hex : ExactComplexity h B_h) :
    ExactComplexity (fun env => h env && kf1Fn r t b r1 x1 x2 env) (B_h + 8) := by
  apply exactComplexity_of_bounds
  · exact theorem_6_disjoint_KF1_lb hrt hrb hrr1 hrx1 hrx2 htb htr1 htx1 htx2
      hbr1 hbx1 hbx2 hr1x1 hr1x2 hx1x2 hnc hnr hnt hnb hnr1 hnx1 hnx2 hex.1
  · exact monUB_and hex.2.2.2.2 (kf1Fn_monUB r t b r1 x1 x2)

/-- Standalone `B(K(F_1)) = C(K(F_1)) = B_mon(K(F_1)) = 7` (4-line elementary proof!). -/
theorem theorem_6_KF1_exact {α : Type} [DecidableEq α]
    {r t b r1 x1 x2 : α}
    (hrt : r ≠ t) (hrb : r ≠ b) (hrr1 : r ≠ r1) (hrx1 : r ≠ x1) (hrx2 : r ≠ x2)
    (htb : t ≠ b) (htr1 : t ≠ r1) (htx1 : t ≠ x1) (htx2 : t ≠ x2)
    (hbr1 : b ≠ r1) (hbx1 : b ≠ x1) (hbx2 : b ≠ x2)
    (hr1x1 : r1 ≠ x1) (hr1x2 : r1 ≠ x2) (hx1x2 : x1 ≠ x2) :
    ExactComplexity (kf1Fn r t b r1 x1 x2) 7 := by
  have hQ0 : ∀ (a c d e : α), a ≠ c → a ≠ d → a ≠ e → c ≠ d → c ≠ e → d ≠ e →
      FcLB (fun env => (env a || env c) && (env c || env d) && (env e || env d)) 4 := by
    intro a c d e hac had hae hcd hce hde
    let Q0 : BoolFn α := fun env => (env a || env c) && (env c || env d) && (env e || env d)
    have hdep_a : DependsOn Q0 a := by
      refine ⟨fun z => z == d || z == e, ?_⟩
      simp [Q0, update, hac.symm, had.symm, hae.symm, hcd, hce]
    have hres0 : restrictFn Q0 a false = fun env => env c && (env e || env d) := by
      funext env
      simp only [Q0, restrictFn, update_same, update_other _ hac.symm, update_other _ had.symm, update_other _ hae.symm]
      cases env c <;> cases env d <;> cases env e <;> rfl
    have hres1 : restrictFn Q0 a true = fun env => (env c || env d) && (env e || env d) := by
      funext env
      simp [Q0, restrictFn, update_same, update_other _ hac.symm, update_other _ had.symm, update_other _ hae.symm]
    have hlb0 : FcLB (restrictFn Q0 a false) 2 := by
      rw [hres0]
      have hess : ∀ x ∈ [c, d, e], DependsOn (fun env => env c && (env e || env d)) x := by
        intro x hx; simp at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨fun _ => true, by simp [update]⟩
        · refine ⟨fun z => z == c, by simp [update, hcd, hce.symm]⟩
        · refine ⟨fun z => z == c, by simp [update, hcd.symm, hce]⟩
      simpa using ess_rule (vars := [c, d, e]) (by simp [hcd, hce, hde]) hess
    have hlb1 : FcLB (restrictFn Q0 a true) 2 := by
      rw [hres1]
      have hess : ∀ x ∈ [c, d, e], DependsOn (fun env => (env c || env d) && (env e || env d)) x := by
        intro x hx; simp at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨fun z => z == e, by simp [update, hcd.symm, hce.symm, hde]⟩
        · refine ⟨fun _ => false, by simp [update, hcd]⟩
        · refine ⟨fun z => z == c, by simp [update, hcd.symm, hce]⟩
      simpa using ess_rule (vars := [c, d, e]) (by simp [hcd, hce, hde]) hess
    have hnc0 : NonConst (restrictFn Q0 a false) := by
      rw [hres0]; exact ⟨fun _ => false, fun _ => true, by simp⟩
    have hnc1 : NonConst (restrictFn Q0 a true) := by
      rw [hres1]; exact ⟨fun _ => false, fun _ => true, by simp⟩
    exact split2_add hdep_a hnc0 hnc1 hlb0 hlb1
  apply exactComplexity_of_bounds _ (kf1Fn_monUB r t b r1 x1 x2)
  have hdep_x1 : DependsOn (kf1Fn r t b r1 x1 x2) x1 := by
    refine ⟨fun z => z == r || z == b || z == x2, ?_⟩
    simp [kf1Fn, update, hrx1, htx1, hbx1, hr1x1, hx1x2.symm, hrt.symm, htb, htx2, hrr1.symm, hbr1.symm, hr1x2]
  have hdep_r1 : DependsOn (restrictFn (kf1Fn r t b r1 x1 x2) x1 true) r1 := by
    refine ⟨fun z => z == r, ?_⟩
    simp [kf1Fn, restrictFn, update, hrx1, htx1, hbx1, hr1x1, hx1x2.symm,
          hrr1, htr1, hbr1, hr1x2.symm, hrb.symm, hrx2.symm]
  have hres1 : restrictFn (restrictFn (kf1Fn r t b r1 x1 x2) x1 true) r1 false =
      fun env => (env t || env r) && (env r || env b) && (env x2 || env b) := by
    funext env
    simp only [kf1Fn, restrictFn, update_same, update_other _ hrx1, update_other _ htx1,
               update_other _ hbx1, update_other _ hr1x1, update_other _ hx1x2.symm,
               update_other _ hrr1, update_other _ htr1, update_other _ hbr1, update_other _ hr1x2.symm]
    cases env r <;> cases env t <;> cases env b <;> cases env x2 <;> rfl
  have hlb1 : FcLB (restrictFn (kf1Fn r t b r1 x1 x2) x1 true) 5 := by
    apply pin1_add hdep_r1 (by rw [hres1]; exact ⟨fun _ => false, fun _ => true, by simp⟩)
    rw [hres1]; exact hQ0 t r b x2 hrt.symm htb htx2 hrb hrx2 hbx2
  have hdep_x2 : DependsOn (restrictFn (kf1Fn r t b r1 x1 x2) x1 false) x2 := by
    refine ⟨fun z => z == r || z == t, ?_⟩
    simp [kf1Fn, restrictFn, update, hrx1, htx1, hbx1, hr1x1, hx1x2.symm,
          hrx2, htx2, hbx2, hr1x2, hrb.symm, htb.symm, hrr1.symm, htr1.symm]
  have hres0 : restrictFn (restrictFn (kf1Fn r t b r1 x1 x2) x1 false) x2 true =
      fun env => (env b || env r) && (env r || env t) && (env r1 || env t) := by
    funext env
    simp only [kf1Fn, restrictFn, update_same, update_other _ hrx1, update_other _ htx1,
               update_other _ hbx1, update_other _ hr1x1, update_other _ hx1x2.symm,
               update_other _ hrx2, update_other _ htx2, update_other _ hbx2, update_other _ hr1x2]
    cases env r <;> cases env t <;> cases env b <;> cases env r1 <;> rfl
  have hlb0 : FcLB (restrictFn (kf1Fn r t b r1 x1 x2) x1 false) 5 := by
    apply pin1_add hdep_x2 (by rw [hres0]; exact ⟨fun _ => false, fun _ => true, by simp⟩)
    rw [hres0]; exact hQ0 b r t r1 hrb.symm htb.symm hbr1 hrt hrr1 htr1
  exact split2_add hdep_x1 (dependsOn_nonConst hdep_x2) (dependsOn_nonConst hdep_r1) hlb0 hlb1

/-! ### Theorem 6(2): Exact Path-Cover `Q_m` and Odd-Cycle `COVER(C_{2k+1})` (`3k + 1`) -/

/-- Path-cover function `Q_m := ⋀_{i < m - 1} (e_i ∨ e_{i+1})` on variables `0 .. m - 1`. -/
def pathCoverFn (m : Nat) : BoolFn Nat :=
  fun env => (List.range (m - 1)).all (fun i => env i || env (i + 1))

theorem pathCoverFn_iff (m : Nat) (env : Nat → Bool) :
    pathCoverFn m env = true ↔ ∀ i < m - 1, env i = true ∨ env (i + 1) = true := by
  simp [pathCoverFn, List.all_eq_true]

theorem pathCoverFn_nonConst {m : Nat} (hm : 2 ≤ m) : NonConst (pathCoverFn m) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hf : pathCoverFn m (fun _ => false) = false := by
    cases hc : pathCoverFn m (fun _ => false)
    · rfl
    · have := (pathCoverFn_iff m _).mp hc 0 (by omega); simp at this
  have ht : pathCoverFn m (fun _ => true) = true :=
    (pathCoverFn_iff m _).mpr (fun _ _ => Or.inl rfl)
  rw [hf, ht]; decide

theorem pathCoverFn_dependsOn_zero {m : Nat} (hm : 2 ≤ m) : DependsOn (pathCoverFn m) 0 := by
  refine ⟨fun z => z != 1, ?_⟩
  have hf : pathCoverFn m (update (fun z => z != 1) 0 false) = false := by
    cases hc : pathCoverFn m (update (fun z => z != 1) 0 false)
    · rfl
    · have := (pathCoverFn_iff m _).mp hc 0 (by omega); simp [update] at this
  have ht : pathCoverFn m (update (fun z => z != 1) 0 true) = true := by
    apply (pathCoverFn_iff m _).mpr
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; left; simp [update]
    · right; simp [update, hi0]
  rw [hf, ht]; decide

theorem pathCoverFn_lb_pair :
    ∀ k, 1 ≤ k →
      FcLB (pathCoverFn (2 * k)) (3 * k - 2) ∧ FcLB (pathCoverFn (2 * k + 1)) (3 * k - 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      constructor
      · -- `Q_2 = e_0 ∨ e_1` has 2 essential vars → `FcLB ≥ 1`
        have hess : ∀ x ∈ [0, 1], DependsOn (pathCoverFn 2) x := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl
          · exact pathCoverFn_dependsOn_zero (by omega)
          · refine ⟨fun _ => false, ?_⟩
            simp [pathCoverFn, update]
        simpa using ess_rule (vars := [0, 1]) (by decide) hess
      · -- `Q_3 = (e_0 ∨ e_1) ∧ (e_1 ∨ e_2)` has 3 essential vars → `FcLB ≥ 2`
        have hess : ∀ x ∈ [0, 1, 2], DependsOn (pathCoverFn 3) x := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl
          · exact pathCoverFn_dependsOn_zero (by omega)
          · refine ⟨fun _ => false, ?_⟩
            simp [pathCoverFn, List.range_succ, update]
          · refine ⟨fun z => z == 0, ?_⟩
            simp [pathCoverFn, List.range_succ, update]
        simpa using ess_rule (vars := [0, 1, 2]) (by decide) hess
    · have hk1 : 1 ≤ k := by omega
      have ⟨hEven, hOdd⟩ := ih hk1
      -- Prove `FcLB (pathCoverFn (2 * k + 2)) (3 * k + 1)` via `SPLIT_2(0)`!
      have hEven' : FcLB (pathCoverFn (2 * (k + 1))) (3 * (k + 1) - 2) := by
        -- `e_0 = true` leaves `pathCoverFn (2*k + 1)` shifted by `+1`
        have hres1 : ∀ env, restrictFn (pathCoverFn (2 * (k + 1))) 0 true (fun j => env (j - 1)) =
            pathCoverFn (2 * k + 1) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          simp only [restrictFn]; rw [pathCoverFn_iff, pathCoverFn_iff]
          constructor
          · intro h i hi
            have h' := h (i + 1) (by omega)
            simp only [update, show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false,
                       Nat.add_sub_cancel] at h'
            exact h'
          · intro h i hi
            by_cases hi0 : i = 0
            · subst hi0; left; simp [update]
            · have h' := h (i - 1) (by omega)
              have h1 : i - 1 + 1 = i := by omega
              simp only [update, hi0, show i + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
              rw [← h1]; simpa [h1] using h'
        have hlb1 : FcLB (restrictFn (pathCoverFn (2 * (k + 1))) 0 true) (3 * k - 1) :=
          fcLB_of_var_equiv (fun j => j - 1) hOdd hres1
        have hnc1 : NonConst (restrictFn (pathCoverFn (2 * (k + 1))) 0 true) :=
          nonConst_of_var_equiv (fun j => j - 1) (pathCoverFn_nonConst (by omega)) hres1
        -- `e_0 = false`: `PIN_1(1 = true)` leaves `pathCoverFn (2 * k)` shifted by `+2`!
        have hdep1 : DependsOn (restrictFn (pathCoverFn (2 * (k + 1))) 0 false) 1 := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : pathCoverFn (2 * (k + 1)) (update (update (fun _ => true) 1 false) 0 false) = false := by
            cases hc : pathCoverFn (2 * (k + 1)) (update (update (fun _ => true) 1 false) 0 false)
            · rfl
            · have := (pathCoverFn_iff _ _).mp hc 0 (by omega); simp [update] at this
          have ht : pathCoverFn (2 * (k + 1)) (update (update (fun _ => true) 1 true) 0 false) = true := by
            apply (pathCoverFn_iff _ _).mpr
            intro i hi
            by_cases hi0 : i = 0
            · subst hi0; right; simp [update]
            · right; simp [update]
          rw [hf, ht]; decide
        have hres01 : ∀ env, restrictFn (restrictFn (pathCoverFn (2 * (k + 1))) 0 false) 1 true
            (fun j => env (j - 2)) = pathCoverFn (2 * k) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          simp only [restrictFn]; rw [pathCoverFn_iff, pathCoverFn_iff]
          constructor
          · intro h i hi
            have h' := h (i + 2) (by omega)
            simp only [update, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega,
                       show i + 2 + 1 ≠ 0 by omega, show i + 2 + 1 ≠ 1 by omega, ite_false,
                       show i + 2 - 2 = i by omega, show i + 2 + 1 - 2 = i + 1 by omega] at h'
            exact h'
          · intro h i hi
            by_cases hi0 : i = 0
            · subst hi0; right; simp [update]
            · by_cases hi1 : i = 1
              · subst hi1; left; simp [update]
              · have h' := h (i - 2) (by omega)
                simp only [update, hi0, hi1, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
                           ite_false, show i + 1 - 2 = i - 2 + 1 by omega]
                exact h'
        have hlb0 : FcLB (restrictFn (pathCoverFn (2 * (k + 1))) 0 false) (3 * k - 1) := by
          have h := pin1_add hdep1
            (nonConst_of_var_equiv (fun j => j - 2) (pathCoverFn_nonConst (by omega)) hres01)
            (fcLB_of_var_equiv (fun j => j - 2) hEven hres01)
          exact fcLB_mono h (by omega)
        have hsp := split2_add (pathCoverFn_dependsOn_zero (by omega)) (dependsOn_nonConst hdep1) hnc1 hlb0 hlb1
        exact fcLB_mono hsp (by omega)
      -- Now `FcLB (pathCoverFn (2*(k+1) + 1)) (3*(k+1) - 1)` via `PIN_1(0 = true)`!
      have hOdd' : FcLB (pathCoverFn (2 * (k + 1) + 1)) (3 * (k + 1) - 1) := by
        have hres1 : ∀ env, restrictFn (pathCoverFn (2 * (k + 1) + 1)) 0 true (fun j => env (j - 1)) =
            pathCoverFn (2 * (k + 1)) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          simp only [restrictFn]; rw [pathCoverFn_iff, pathCoverFn_iff]
          constructor
          · intro h i hi
            have h' := h (i + 1) (by omega)
            simp only [update, show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, ite_false,
                       Nat.add_sub_cancel] at h'
            exact h'
          · intro h i hi
            by_cases hi0 : i = 0
            · subst hi0; left; simp [update]
            · have h' := h (i - 1) (by omega)
              have h1 : i - 1 + 1 = i := by omega
              simp only [update, hi0, show i + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
              rw [← h1]; simpa [h1] using h'
        have hp := pin1_add (pathCoverFn_dependsOn_zero (by omega))
          (nonConst_of_var_equiv (fun j => j - 1) (pathCoverFn_nonConst (by omega)) hres1)
          (fcLB_of_var_equiv (fun j => j - 1) hEven' hres1)
        exact fcLB_mono hp (by omega)
      exact ⟨hEven', hOdd'⟩

/-- Direct semantic characterization of `coverFn (cycleGraph m)`. -/
theorem coverFn_cycleGraph_iff {m : Nat} (hm : 3 ≤ m) (env : Nat → Bool) :
    coverFn (cycleGraph m) env = true ↔
      ∀ v < m, env v = true ∨ env ((v + m - 1) % m) = true := by
  rw [coverFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with ⟨j, hj, hinc, henv⟩
    have hjm : j < m := by rw [cycleGraph_edges_length hm] at hj; exact hj
    rw [cycleGraph_edge hm hjm hj, cycleGraph_edge_incident_iff hm hjm hv] at hinc
    rcases hinc with rfl | rfl
    · exact Or.inl henv
    · exact Or.inr henv
  · intro h v hv
    rcases h v hv with h1 | h2
    · refine ⟨v, by rw [cycleGraph_edges_length hm]; exact hv, ?_, h1⟩
      rw [cycleGraph_edge hm hv, cycleGraph_edge_incident_iff hm hv hv]; exact Or.inl rfl
    · have hp : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      refine ⟨(v + m - 1) % m, by rw [cycleGraph_edges_length hm]; exact hp, ?_, h2⟩
      rw [cycleGraph_edge hm hp, cycleGraph_edge_incident_iff hm hp hv]; exact Or.inr rfl

theorem coverFn_cycleGraph_not_dependsOn_ge {m : Nat} (hm : 3 ≤ m) {x : Nat} (hx : m ≤ x) :
    ¬ DependsOn (coverFn (cycleGraph m)) x := by
  rintro ⟨env, hne⟩
  apply hne
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_cycleGraph_iff hm, coverFn_cycleGraph_iff hm]
  have h1 : ∀ y < m, update env x false y = update env x true y := fun y hy => by
    simp [update, show y ≠ x by omega]
  constructor <;> intro h v hv
  · rcases h v hv with a | b
    · exact Or.inl (h1 v hv ▸ a)
    · exact Or.inr (h1 _ (Nat.mod_lt _ (by omega)) ▸ b)
  · rcases h v hv with a | b
    · exact Or.inl ((h1 v hv).symm ▸ a)
    · exact Or.inr ((h1 _ (Nat.mod_lt _ (by omega))).symm ▸ b)

/-- **Theorem 6(2) (`B(COVER(C_{2k+1})) = C(COVER(C_{2k+1})) = B_mon(COVER(C_{2k+1})) = 3k + 1`):**
    Exact 3-basis circuit complexity of bare odd-cycle edge cover for ALL `k ≥ 1`! -/
theorem theorem_6_cover_odd_cycle_exact (k : Nat) (hk : 1 ≤ k) :
    ExactComplexity (coverFn (cycleGraph (2 * k + 1))) (3 * k + 1) := by
  let m := 2 * k + 1
  have hm3 : 3 ≤ m := by omega
  -- Upper bound via `coverFn_monUB_of_matching`!
  have hub : MonUB (coverFn (cycleGraph m)) (3 * k + 1) := by
    rcases exists_max_matching (cycleGraph m) with ⟨M, hM, hlen⟩
    have hnu := cycleGraph_nu hm3
    have h := coverFn_monUB_of_matching (G := cycleGraph m) (by rw [cycleGraph_n]; omega)
      (fun v hv => by rw [cycleGraph_deg hm3 hv]; exact Nat.le_refl 2) hM
    rw [cycleGraph_edges_length hm3, hlen, hnu] at h
    exact monUB_mono h (by omega)
  -- Lower bound via rotational symmetry + `lemma_P2_general` + `lemma_P4_both`!
  have hlb : FcLB (coverFn (cycleGraph m)) (3 * k + 1) := by
    -- Rotational invariance: shifting edges by `+r (mod m)` preserves `coverFn (cycleGraph m)`!
    have hrot : ∀ r < m, ∀ env : Nat → Bool,
        coverFn (cycleGraph m) (fun j => env ((j + m - r) % m)) = coverFn (cycleGraph m) env := by
      intro r hr env
      apply Bool.eq_iff_iff.mpr
      rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
      constructor
      · intro h v hv
        have hv' : (v + r) % m < m := Nat.mod_lt _ (by omega)
        have h1 := h ((v + r) % m) hv'
        have heq1 : ((v + r) % m + m - r) % m = v := by
          by_cases hlt : v + r < m
          · rw [Nat.mod_eq_of_lt hlt, show v + r + m - r = m + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
          · have hsub : (v + r) % m = v + r - m := by
              calc (v + r) % m = (m + (v + r - m)) % m := by congr 1; omega
              _ = (v + r - m) % m := Nat.add_mod_left _ _
              _ = v + r - m := Nat.mod_eq_of_lt (by omega)
            rw [hsub, show v + r - m + m - r = v by omega, Nat.mod_eq_of_lt hv]
        have heq2 : (((v + r) % m + m - 1) % m + m - r) % m = (v + m - 1) % m := by
          have hstep1 : ((v + r) % m + m - 1) % m = (v + r + m - 1) % m := by
            by_cases hlt : v + r < m
            · rw [Nat.mod_eq_of_lt hlt]
            · have hsub : (v + r) % m = v + r - m := by
                calc (v + r) % m = (m + (v + r - m)) % m := by congr 1; omega
                _ = (v + r - m) % m := Nat.add_mod_left _ _
                _ = v + r - m := Nat.mod_eq_of_lt (by omega)
              rw [hsub, show v + r + m - 1 = m + (v + r - m + m - 1) by omega, Nat.add_mod_left]
          rw [hstep1]
          by_cases hv0 : v = 0
          · subst hv0
            rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            by_cases hr0 : r = 0
            · subst hr0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            · have h1' : (r + m - 1) % m = r - 1 := by
                calc (r + m - 1) % m = (m + (r - 1)) % m := by congr 1; omega
                _ = (r - 1) % m := Nat.add_mod_left _ _
                _ = r - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1', show r - 1 + m - r = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · have hvm : (v + m - 1) % m = v - 1 := by
              calc (v + m - 1) % m = (m + (v - 1)) % m := by congr 1; omega
              _ = (v - 1) % m := Nat.add_mod_left _ _
              _ = v - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hvm]
            by_cases hlt : v + r - 1 < m
            · have h1' : (v + r + m - 1) % m = v + r - 1 := by
                calc (v + r + m - 1) % m = (m + (v + r - 1)) % m := by congr 1; omega
                _ = (v + r - 1) % m := Nat.add_mod_left _ _
                _ = v + r - 1 := Nat.mod_eq_of_lt hlt
              rw [h1', show v + r - 1 + m - r = m + (v - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · have h1' : (v + r + m - 1) % m = v + r - 1 - m := by
                calc (v + r + m - 1) % m = (m + (m + (v + r - 1 - m))) % m := by congr 1; omega
                _ = (m + (v + r - 1 - m)) % m := Nat.add_mod_left _ _
                _ = (v + r - 1 - m) % m := Nat.add_mod_left _ _
                _ = v + r - 1 - m := Nat.mod_eq_of_lt (by omega)
              rw [h1', show v + r - 1 - m + m - r = v - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [heq1, heq2] at h1; exact h1
      · intro h v hv
        have hv' : (v + m - r) % m < m := Nat.mod_lt _ (by omega)
        have h1 := h ((v + m - r) % m) hv'
        have heq2 : ((v + m - r) % m + m - 1) % m = ((v + m - 1) % m + m - r) % m := by
          have hL : ((v + m - r) % m + m - 1) % m = (v + 2 * m - r - 1) % m := by
            by_cases hvr : r ≤ v
            · have : (v + m - r) % m = v - r := by
                have : v + m - r = m + (v - r) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show v + 2 * m - r - 1 = m + (v - r + m - 1) by omega, Nat.add_mod_left]
            · rw [Nat.mod_eq_of_lt (by omega : v + m - r < m), show v + 2 * m - r - 1 = v + m - r + m - 1 by omega]
          have hR : ((v + m - 1) % m + m - r) % m = (v + 2 * m - r - 1) % m := by
            by_cases hv0 : v = 0
            · subst hv0
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              have : m - 1 + m - r = 0 + 2 * m - r - 1 := by omega
              rw [this]
            · have : (v + m - 1) % m = v - 1 := by
                have : v + m - 1 = m + (v - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show v + 2 * m - r - 1 = m + (v - 1 + m - r) by omega, Nat.add_mod_left]
          rw [hL, hR]
        rw [← heq2]; exact h1
    -- For edge `0`, `f|_{0 = true} ≅ pathCoverFn (2 * k)` (`FcLB ≥ 3 * k - 2`, `NonConst`)!
    have h0_true : NonConst (restrictFn (coverFn (cycleGraph m)) 0 true) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) 0 true) (3 * k - 2) := by
      have heq : ∀ env, restrictFn (coverFn (cycleGraph m)) 0 true (fun j => env (j - 1)) =
          pathCoverFn (2 * k) env := by
        intro env
        apply Bool.eq_iff_iff.mpr
        simp only [restrictFn]
        rw [coverFn_cycleGraph_iff hm3, pathCoverFn_iff]
        constructor
        · intro h i hi
          have h1 := h (i + 1) (by omega)
          have hprev : (i + 1 + m - 1) % m = i := by
            have : i + 1 + m - 1 = m + i := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h1
          have h1' := h (i + 2) (by omega)
          have hprev2 : (i + 2 + m - 1) % m = i + 1 := by
            have : i + 2 + m - 1 = m + (i + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hprev2] at h1'
          simp only [update, show i + 2 ≠ 0 by omega, show i + 1 ≠ 0 by omega, ite_false,
                     Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega] at h1'
          rcases h1' with a | b; exact Or.inr a; exact Or.inl b
        · intro h v hv
          by_cases hv0 : v = 0
          · subst hv0; left; simp [update]
          · by_cases hv1 : v = 1
            · subst hv1; right
              have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
              rw [hprev]; simp [update]
            · have hprev : (v + m - 1) % m = v - 1 := by
                have : v + m - 1 = m + (v - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hprev]
              have h' := h (v - 2) (by omega)
              simp only [update, hv0, ite_false, show v - 1 = v - 2 + 1 by omega]
              rcases h' with a | b; exact Or.inr a; exact Or.inl (by simpa [show v - 2 + 1 = v - 1 by omega] using b)
      exact ⟨nonConst_of_var_equiv (fun j => j - 1) (pathCoverFn_nonConst (by omega)) heq,
             fcLB_of_var_equiv (fun j => j - 1) (pathCoverFn_lb_pair k hk).1 heq⟩
    -- For edge `0`, `f|_{0 = false}` is `NonConst` and has `FcLB ≥ 3 * k - 3` (`= (3*k+1) - 4`)!
    have h0_false : NonConst (restrictFn (coverFn (cycleGraph m)) 0 false) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) 0 false) (3 * k + 1 - 4) := by
      have hnc0 : NonConst (restrictFn (coverFn (cycleGraph m)) 0 false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : coverFn (cycleGraph m) (update (fun _ => false) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun _ => false) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega); simp [update] at this
        have ht : coverFn (cycleGraph m) (update (fun _ => true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 0 by omega]
          · left; simp [update, hv0]
        rw [hf, ht]; decide
      refine ⟨hnc0, ?_⟩
      by_cases hk1 : k = 1
      · subst hk1; exact fcLB_zero _
      · have hk2 : 2 ≤ k := by omega
        -- `PIN_1(1 = true)` + `PIN_1(m - 1 = true)` leaves `pathCoverFn (2 * (k - 1))` shifted by `+2`!
        have hdep1 : DependsOn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : coverFn (cycleGraph m) (update (update (fun _ => true) 1 false) 0 false) = false := by
            cases hc : coverFn (cycleGraph m) (update (update (fun _ => true) 1 false) 0 false)
            · rfl
            · have := (coverFn_cycleGraph_iff hm3 _).mp hc 1 (by omega)
              rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self]] at this
              simp [update] at this
          have ht : coverFn (cycleGraph m) (update (update (fun _ => true) 1 true) 0 false) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro v hv
            by_cases hv0 : v = 0
            · subst hv0; right
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              simp [update, show m - 1 ≠ 0 by omega]
            · left; simp [update, hv0]
          rw [hf, ht]; decide
        have hdep_last : DependsOn (restrictFn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 true) (m - 1) := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false) = false := by
            cases hc : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false)
            · rfl
            · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega)
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this
              simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega] at this
          have ht : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) true) 1 true) 0 false) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro v hv
            by_cases hv0 : v = 0
            · subst hv0; right
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
            · left; simp [update, hv0]
          rw [hf, ht]; decide
        have heq_sub : ∀ env,
            restrictFn (restrictFn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 true) (m - 1) true
              (fun j => env (j - 2)) =
            pathCoverFn (2 * (k - 1)) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          simp only [restrictFn]
          rw [coverFn_cycleGraph_iff hm3, pathCoverFn_iff]
          constructor
          · intro h i hi
            have h' := h (i + 3) (by omega)
            have hprev : (i + 3 + m - 1) % m = i + 2 := by
              have : i + 3 + m - 1 = m + (i + 2) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hprev] at h'
            simp only [update, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
                       show i + 3 ≠ m - 1 by omega, show i + 2 ≠ 0 by omega,
                       show i + 2 ≠ 1 by omega, show i + 2 ≠ m - 1 by omega, ite_false,
                       show i + 3 - 2 = i + 1 by omega, show i + 2 - 2 = i by omega] at h'
            rcases h' with a | b; exact Or.inr a; exact Or.inl b
          · intro h v hv
            by_cases hv0 : v = 0
            · subst hv0; right
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
            · by_cases hv1 : v = 1
              · subst hv1; left; simp [update]
              · by_cases hv2 : v = 2
                · subst hv2; right
                  have hprev : (2 + m - 1) % m = 1 := by
                    have : 2 + m - 1 = m + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hprev]; simp [update]
                · by_cases hvl : v = m - 1
                  · subst hvl; left; simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
                  · have hprev : (v + m - 1) % m = v - 1 := by
                      have : v + m - 1 = m + (v - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hprev]
                    have h' := h (v - 3) (by omega)
                    simp only [update, hv0, hv1, hvl, show v - 1 ≠ 0 by omega,
                               show v - 1 ≠ 1 by omega, show v - 1 ≠ m - 1 by omega, ite_false,
                               show v - 2 = v - 3 + 1 by omega, show v - 1 - 2 = v - 3 by omega]
                    rcases h' with a | b; exact Or.inr a; exact Or.inl b
        have hbase := (pathCoverFn_lb_pair (k - 1) (by omega)).1
        have hp := pin1_add hdep1 (dependsOn_nonConst hdep_last)
          (pin1_add hdep_last
            (nonConst_of_var_equiv (fun j => j - 2) (pathCoverFn_nonConst (by omega)) heq_sub)
            (fcLB_of_var_equiv (fun j => j - 2) hbase heq_sub))
        exact fcLB_mono hp (by omega)
    -- Lift `h0_true` and `h0_false` to ANY edge `r < m` via rotation!
    have hr_bounds : ∀ r < m,
        NonConst (restrictFn (coverFn (cycleGraph m)) r true) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) r true) (3 * k + 1 - 3) ∧
        NonConst (restrictFn (coverFn (cycleGraph m)) r false) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) r false) (3 * k + 1 - 4) := by
      intro r hr
      let φ : Nat → Nat := fun j => if j < m then (j + m - r) % m else j
      have hres_rot : ∀ b env, restrictFn (coverFn (cycleGraph m)) r b (fun j => env (φ j)) =
          restrictFn (coverFn (cycleGraph m)) 0 b env := by
        intro b env
        simp only [restrictFn]
        have hrot' := hrot r hr (update env 0 b)
        rw [← hrot']
        apply Bool.eq_iff_iff.mpr
        rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
        have hpt : ∀ j < m, update (fun y => env (φ y)) r b j = update env 0 b ((j + m - r) % m) := by
          intro j hj
          by_cases hjr : j = r
          · subst hjr
            have h0 : (j + m - j) % m = 0 := by
              rw [show j + m - j = m by omega, Nat.mod_self]
            simp [update]
          · have hne0 : (j + m - r) % m ≠ 0 := by
              by_cases h1 : r ≤ j
              · have : j + m - r = m + (j - r) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [update, hjr, hne0, φ, hj]
        constructor <;> intro h v hv
        · rcases h v hv with h1 | h2
          · exact Or.inl (hpt v hv ▸ h1)
          · exact Or.inr (hpt _ (Nat.mod_lt _ (by omega)) ▸ h2)
        · rcases h v hv with h1 | h2
          · exact Or.inl ((hpt v hv).symm ▸ h1)
          · exact Or.inr ((hpt _ (Nat.mod_lt _ (by omega))).symm ▸ h2)
      refine ⟨nonConst_of_var_equiv φ h0_true.1 (hres_rot true),
              fcLB_of_var_equiv φ (fcLB_mono h0_true.2 (by omega)) (hres_rot true),
              nonConst_of_var_equiv φ h0_false.1 (hres_rot false),
              fcLB_of_var_equiv φ h0_false.2 (hres_rot false)⟩
    -- No 3 equal 2-variable cofactors on `coverFn (cycleGraph m)` for any `p ≠ q < m`!
    have hno3 : ∀ {p q : Nat}, p < m → q < m → p ≠ q →
        let f := coverFn (cycleGraph m)
        ∀ a b : Bool,
          ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
             restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b) := by
      intro p q hp hq hpq f
      -- Helper 1: `f|_{p=0, q=0} ≠ f|_{p=0, q=1}`
      have h00_ne_01 : ∀ {u v : Nat}, u < m → v < m → u ≠ v →
          restrictFn (restrictFn f u false) v false ≠ restrictFn (restrictFn f u false) v true := by
        intro u v hu hv huv heq
        -- Either `u` and `v` share a vertex on `C_m` (adjacent), or `m ≥ 5` and some neighbor of `v` is non-adjacent to `u`.
        let vNext := (v + 1) % m
        let vPrev := (v + m - 1) % m
        have hvNext_lt : vNext < m := Nat.mod_lt _ (by omega)
        have hvPrev_lt : vPrev < m := Nat.mod_lt _ (by omega)
        have hcyc_next : (vNext + m - 1) % m = v := by
          dsimp only [vNext]
          by_cases h1 : v + 1 < m
          · rw [Nat.mod_eq_of_lt h1, show v + 1 + m - 1 = m + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
          · have : v + 1 = m := by omega
            rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hcyc_prev : (vPrev + 1) % m = v := by
          dsimp only [vPrev]
          by_cases hv0 : v = 0
          · subst hv0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
          · have : v + m - 1 = m + (v - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 1 < m),
                show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]
        by_cases hadj1 : u = vPrev
        · -- Vertex `v` has edges `v` and `vPrev = u`; set all edges `∉ {u, v}` to `true`!
          have h1 := congrFun heq (fun _ => true)
          simp only [restrictFn] at h1
          have hL : f (update (update (fun _ => true) v false) u false) = false := by
            cases hc : f (update (update (fun _ => true) v false) u false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc v hv
              rw [show (v + m - 1) % m = u from hadj1.symm] at hcv
              simp [update, huv.symm] at hcv
          have hR : f (update (update (fun _ => true) v true) u false) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwu : w = u
            · subst hwu; right
              have hne : (w + m - 1) % m ≠ w := by
                by_cases hw0 : w = 0
                · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                · have : w + m - 1 = m + (w - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              simp only [update, hne, ite_false]
              split <;> rfl
            · left
              simp only [update, hwu, ite_false]
              split <;> rfl
          rw [hL, hR] at h1; cases h1
        · by_cases hadj2 : u = vNext
          · -- Vertex `vNext` has edges `vNext = u` and `v`; set all edges `∉ {u, v}` to `true`!
            have h1 := congrFun heq (fun _ => true)
            simp only [restrictFn] at h1
            have hL : f (update (update (fun _ => true) v false) u false) = false := by
              cases hc : f (update (update (fun _ => true) v false) u false)
              · rfl
              · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc vNext hvNext_lt
                rw [hcyc_next] at hcv
                simp [update, hadj2] at hcv
            have hR : f (update (update (fun _ => true) v true) u false) = true := by
              apply (coverFn_cycleGraph_iff hm3 _).mpr
              intro w hw
              by_cases hwu : w = u
              · subst hwu; right
                have hne : (w + m - 1) % m ≠ w := by
                  by_cases hw0 : w = 0
                  · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : w + m - 1 = m + (w - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                simp only [update, hne, ite_false]
                split <;> rfl
              · left
                simp only [update, hwu, ite_false]
                split <;> rfl
            rw [hL, hR] at h1; cases h1
          · -- `u` is non-adjacent to `v` (`u ∉ {v, vPrev, vNext}`). Since `m = 2*k + 1` is ODD (`≥ 5`),
            -- we CANNOT have BOTH `u = (vPrev + m - 1) % m` AND `u = (vNext + 1) % m` (that would force `m = 4`)!
            have hm5 : 5 ≤ m := by
              apply Classical.byContradiction
              intro hlt5
              have hm3eq : m = 3 := by omega
              dsimp only [vPrev, vNext] at hadj1 hadj2
              rw [hm3eq] at hu hv hadj1 hadj2
              omega
            let vPrev2 := (vPrev + m - 1) % m
            let vNext2 := (vNext + 1) % m
            have hnot_both : u ≠ vPrev2 ∨ u ≠ vNext2 := by
              by_cases h1 : u = vPrev2
              · right; intro h2
                -- `vPrev2 = vNext2` means `(v + m - 2) % m = (v + 2) % m`, so `m ∣ 4`, impossible for odd `m = 2*k+1 ≥ 5`!
                have hmod : (v + 2) % m = (v + m - 2) % m := by
                  have hA : vNext2 = (v + 2) % m := by
                    dsimp only [vNext2, vNext]
                    by_cases hlt : v + 1 < m
                    · rw [Nat.mod_eq_of_lt hlt]
                    · have hvm : v + 1 = m := by omega
                      rw [hvm, Nat.mod_self, Nat.zero_add, show v + 2 = m + 1 by omega, Nat.add_mod_left]
                  have hB : vPrev2 = (v + m - 2) % m := by
                    dsimp only [vPrev2, vPrev]
                    by_cases hv0 : v = 0
                    · subst hv0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                                     show m - 1 + m - 1 = m + (m - 2) by omega, Nat.add_mod_left]
                    · have hvm : v + m - 1 = m + (v - 1) := by omega
                      rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 1 < m),
                          show v - 1 + m - 1 = v + m - 2 by omega]
                  rw [← hA, ← hB, ← h2, h1]
                by_cases hvlt2 : v + 2 < m
                · rw [Nat.mod_eq_of_lt hvlt2] at hmod
                  by_cases hvge2 : 2 ≤ v
                  · have hvm : v + m - 2 = m + (v - 2) := by omega
                    rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 2 < m)] at hmod; omega
                  · rw [Nat.mod_eq_of_lt (by omega : v + m - 2 < m)] at hmod; omega
                · have h1' : (v + 2) % m = v + 2 - m := by
                    have hvm : v + 2 = m + (v + 2 - m) := by omega
                    have hmod1 : (m + (v + 2 - m)) % m = v + 2 - m := by
                      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v + 2 - m < m)]
                    exact Eq.trans (congrArg (· % m) hvm) hmod1
                  have h2' : (v + m - 2) % m = v - 2 := by
                    have hvm : v + m - 2 = m + (v - 2) := by omega
                    rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 2 < m)]
                  rw [h1', h2'] at hmod; omega
              · exact Or.inl h1
            -- Pick `q' ∈ {vPrev, vNext}` whose other neighbor is NOT `u`!
            rcases hnot_both with hnp | hnn
            · -- Set `vPrev = false`, all other edges `∉ {u, v, vPrev}` to `true`!
              let env : Nat → Bool := fun z => z != vPrev
              have h1 := congrFun heq env
              simp only [restrictFn] at h1
              have hL : f (update (update env v false) u false) = false := by
                cases hc : f (update (update env v false) u false)
                · rfl
                · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc v hv
                  change update (update env v false) u false v = true ∨
                         update (update env v false) u false vPrev = true at hcv
                  have hvne : vPrev ≠ v := by
                    dsimp only [vPrev]
                    by_cases hv0 : v = 0
                    · subst hv0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                    · have : v + m - 1 = m + (v - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                  simp [update, env, huv.symm, Ne.symm hadj1, hvne] at hcv
              have hR : f (update (update env v true) u false) = true := by
                apply (coverFn_cycleGraph_iff hm3 _).mpr
                intro w hw
                by_cases hwv : w = v
                · subst hwv; left; simp [update, huv.symm]
                · by_cases hwu : w = u
                  · subst hwu; right
                    have hne_u : (w + m - 1) % m ≠ w := by
                      by_cases hw0 : w = 0
                      · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · have : w + m - 1 = m + (w - 1) := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                    have hne_vp : (w + m - 1) % m ≠ vPrev := by
                      intro he
                      -- `(w + m - 1) % m = vPrev` implies `w = (vPrev + 1) % m = v`, contradicting `w = u ≠ v`!
                      have hstep : ((w + m - 1) % m + 1) % m = w := by
                        by_cases hw0 : w = 0
                        · subst hw0
                          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
                        · have hwm : w + m - 1 = m + (w - 1) := by omega
                          rw [hwm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : w - 1 < m),
                              show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hw]
                      rw [he, hcyc_prev] at hstep; exact huv hstep.symm
                    simp only [update, hne_u, ite_false]
                    split
                    · rfl
                    · simp [env, hne_vp]
                  · by_cases hwvp : w = vPrev
                    · subst hwvp; right
                      have hne_vp : vPrev2 ≠ vPrev := by
                        dsimp only [vPrev2]
                        by_cases h0 : vPrev = 0
                        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                        · have : vPrev + m - 1 = m + (vPrev - 1) := by omega
                          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                      change update (update env v true) u false vPrev2 = true
                      simp only [update, Ne.symm hnp, ite_false]
                      split
                      · rfl
                      · simp [env, hne_vp]
                    · left; simp [update, env, hwu, hwv, hwvp]
              rw [hL, hR] at h1; cases h1
            · -- Symmetric: set `vNext = false`, all other edges `∉ {u, v, vNext}` to `true`!
              let env : Nat → Bool := fun z => z != vNext
              have h1 := congrFun heq env
              simp only [restrictFn] at h1
              have hvne : vNext ≠ v := by
                dsimp only [vNext]
                by_cases h1 : v + 1 < m
                · rw [Nat.mod_eq_of_lt h1]; omega
                · have hvm : v + 1 = m := by omega
                  rw [hvm, Nat.mod_self]; omega
              have hL : f (update (update env v false) u false) = false := by
                cases hc : f (update (update env v false) u false)
                · rfl
                · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc vNext hvNext_lt
                  rw [hcyc_next] at hcv
                  simp [update, env, Ne.symm hadj2, hvne, huv.symm] at hcv
              have hR : f (update (update env v true) u false) = true := by
                apply (coverFn_cycleGraph_iff hm3 _).mpr
                intro w hw
                by_cases hwvn : w = vNext
                · subst hwvn; right; rw [hcyc_next]; simp [update, huv.symm]
                · by_cases hwu : w = u
                  · subst hwu; right
                    have hne_u : (w + m - 1) % m ≠ w := by
                      by_cases hw0 : w = 0
                      · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · have : w + m - 1 = m + (w - 1) := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                    have hne_vn : (w + m - 1) % m ≠ vNext := by
                      intro he
                      have hstep : ((w + m - 1) % m + 1) % m = w := by
                        by_cases hw0 : w = 0
                        · subst hw0
                          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
                        · have hwm : w + m - 1 = m + (w - 1) := by omega
                          rw [hwm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : w - 1 < m),
                              show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hw]
                      rw [he] at hstep; exact hnn hstep.symm
                    simp only [update, hne_u, ite_false]
                    split
                    · rfl
                    · simp [env, hne_vn]
                  · left
                    simp only [update, hwu, ite_false]
                    split
                    · rfl
                    · simp [env, hwvn]
              rw [hL, hR] at h1; cases h1
      -- Helper 2: `f|_{p=0, q=1} ≠ f|_{p=1, q=1}`!
      have h01_ne_11 : restrictFn (restrictFn f p false) q true ≠ restrictFn (restrictFn f p true) q true := by
        intro heq
        let pPrev := (p + m - 1) % m
        let pNext := (p + 1) % m
        have hpPrev_lt : pPrev < m := Nat.mod_lt _ (by omega)
        have hpNext_lt : pNext < m := Nat.mod_lt _ (by omega)
        have hpPrev_ne : pPrev ≠ p := by
          dsimp only [pPrev]
          by_cases h0 : p = 0
          · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have : p + m - 1 = m + (p - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        have hpNext_ne : pNext ≠ p := by
          dsimp only [pNext]
          by_cases h1 : p + 1 < m
          · rw [Nat.mod_eq_of_lt h1]; omega
          · have hpm : p + 1 = m := by omega
            rw [hpm, Nat.mod_self]; omega
        have hpPrev_ne_next : pPrev ≠ pNext := by
          intro hpn
          dsimp only [pPrev, pNext] at hpn
          by_cases h0 : p = 0
          · subst h0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hpn; omega
          · have hA : (p + m - 1) % m = p - 1 := by
              have : p + m - 1 = m + (p - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hA] at hpn
            by_cases h1 : p + 1 < m
            · rw [Nat.mod_eq_of_lt h1] at hpn; omega
            · have hpm : p + 1 = m := by omega
              rw [hpm, Nat.mod_self] at hpn; omega
        have hcyc_pNext : (pNext + m - 1) % m = p := by
          dsimp only [pNext]
          by_cases h1 : p + 1 < m
          · rw [Nat.mod_eq_of_lt h1, show p + 1 + m - 1 = m + p by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hp]
          · have hpm : p + 1 = m := by omega
            rw [hpm, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hqp : q ≠ pPrev
        · -- Vertex `p` has edges `{p, pPrev}` (`q ∉ {p, pPrev}`): set `pPrev = false`, all else `true`!
          let env : Nat → Bool := fun z => z != pPrev
          have h1 := congrFun heq env
          simp only [restrictFn] at h1
          have hL : f (update (update env q true) p false) = false := by
            cases hc : f (update (update env q true) p false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc p hp
              change update (update env q true) p false p = true ∨
                     update (update env q true) p false pPrev = true at hcv
              simp [update, env, hpPrev_ne, Ne.symm hqp] at hcv
          have hR : f (update (update env q true) p true) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwp : w = p
            · subst hwp; left; simp [update]
            · by_cases hwpp : w = pPrev
              · subst hwpp; right
                have hne_pp : (pPrev + m - 1) % m ≠ pPrev := by
                  by_cases h0 : pPrev = 0
                  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : pPrev + m - 1 = m + (pPrev - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                simp only [update]
                split
                · rfl
                · split
                  · rfl
                  · simp [env, hne_pp]
              · left
                simp only [update, hwp, ite_false]
                split
                · rfl
                · simp [env, hwpp]
          rw [hL, hR] at h1; cases h1
        · -- `q = pPrev`, so `q ≠ pNext`! Vertex `pNext` has edges `{p, pNext}` (`q ∉ {p, pNext}`)!
          have hqn : q ≠ pNext := fun e => hpPrev_ne_next ((Classical.not_not.mp hqp).symm.trans e)
          let env : Nat → Bool := fun z => z != pNext
          have h1 := congrFun heq env
          simp only [restrictFn] at h1
          have hL : f (update (update env q true) p false) = false := by
            cases hc : f (update (update env q true) p false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc pNext hpNext_lt
              rw [hcyc_pNext] at hcv
              simp [update, env, hpNext_ne, Ne.symm hqn] at hcv
          have hR : f (update (update env q true) p true) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwpn : w = pNext
            · subst hwpn; right; rw [hcyc_pNext]; simp [update]
            · left
              simp only [update]
              split
              · rfl
              · split
                · rfl
                · simp [env, hwpn]
          rw [hL, hR] at h1; cases h1
      have h00_01 := h00_ne_01 hp hq hpq
      have h00_10 : restrictFn (restrictFn f p false) q false ≠ restrictFn (restrictFn f p true) q false := by
        intro heq
        apply h00_ne_01 hq hp hpq.symm
        rw [restrictFn_comm f hpq.symm false false, restrictFn_comm f hpq.symm false true]
        exact heq
      intro a b ⟨h1, h2⟩
      cases a <;> cases b <;> simp at h1 h2
      · exact h00_01 h1
      · exact h00_01 h1
      · exact h00_10 h2.symm
      · exact h01_ne_11 h2.symm
    -- Now assemble `FcLB (coverFn (cycleGraph m)) (3 * k + 1)` via `lemma_P2_general` + `lemma_P4_both`!
    apply Classical.byContradiction
    intro hnot
    rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
    have hpos : 0 < C.size := by
      have hdep0 : DependsOn (coverFn (cycleGraph m)) 0 := by
        refine ⟨fun z => z != m - 1, ?_⟩
        have hf : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega)
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this
            simp [update, show m - 1 ≠ 0 by omega] at this
        have ht : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 true) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; left; simp [update]
          · by_cases hvl : v = m - 1
            · subst hvl; right
              have : (m - 1 + m - 1) % m = m - 2 := by
                have : m - 1 + m - 1 = m + (m - 2) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this]; simp [update, show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega]
            · left; simp [update, hv0, hvl]
        rw [hf, ht]; decide
      have hdep1 : DependsOn (coverFn (cycleGraph m)) 1 := by
        refine ⟨fun z => z != 0, ?_⟩
        have hf : coverFn (cycleGraph m) (update (fun z => z != 0) 1 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun z => z != 0) 1 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 1 (by omega)
            rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self]] at this
            simp [update] at this
        have ht : coverFn (cycleGraph m) (update (fun z => z != 0) 1 true) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 1 by omega, show m - 1 ≠ 0 by omega]
          · left; by_cases hv1 : v = 1 <;> simp [update, hv0, hv1]
        rw [hf, ht]; decide
      have hess := ess_rule (f := coverFn (cycleGraph m)) (vars := [0, 1]) (by decide)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hdep0; exact hdep1)
      have hle := hess C hmin.1 hmin.2.1
      simp at hle; omega
    rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
    have hp_lt : p < m := Classical.byContradiction fun hge =>
      coverFn_cycleGraph_not_dependsOn_ge hm3 (by omega) (min_var_in_gate_essential hmin hpos (Or.inl hlp))
    have hq_lt : q < m := Classical.byContradiction fun hge =>
      coverFn_cycleGraph_not_dependsOn_ge hm3 (by omega) (min_var_in_gate_essential hmin hpos (Or.inr hrq))
    have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) (hno3 hp_lt hq_lt hpq)
    rcases hfo with hfop | hfoq
    · have ⟨hnc1, hlb1, hnc0, hlb0⟩ := hr_bounds p hp_lt
      exact lemma_P4_both hmin hsz hpos hpq (Or.inl hlp) (Or.inr hrq) hfop hnc0 hnc1 (Or.inr ⟨hlb1, hlb0⟩)
    · have ⟨hnc1, hlb1, hnc0, hlb0⟩ := hr_bounds q hq_lt
      exact lemma_P4_both hmin hsz hpos hpq.symm (Or.inr hrq) (Or.inl hlp) hfoq hnc0 hnc1 (Or.inr ⟨hlb1, hlb0⟩)
  exact exactComplexity_of_bounds hlb hub

/-! ## Section 3: Universal `NoFG+F1` Conjunction Lifting & `B(COVER(Q_3) ∧ COVER(Q_3)) ≥ 38` -/

theorem nonConst_conj_of_disjoint {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α}
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hnc_f : NonConst f) (hnc_h : NonConst h) :
    NonConst (fun env => f env && h env) := by
  rcases exists_true_of_nonConst hnc_f with ⟨af, haf⟩
  rcases hnc_h with ⟨e1, e2, hne⟩
  have hres := restrictPartial_conj_assignVars hsupp hdisj haf
  refine ⟨applyPartial (assignVars vars af) e1, applyPartial (assignVars vars af) e2, ?_⟩
  have h1 := congrFun hres e1
  have h2 := congrFun hres e2
  simp only [restrictPartial] at h1 h2
  dsimp only
  rw [h1, h2]; exact hne

theorem filterSubsumed_mem_subset : ∀ (cs kept : CNF) (c : Clause),
    c ∈ filterSubsumed cs kept → c ∈ cs ∨ c ∈ kept := by
  intro cs
  induction cs with
  | nil => intro kept c hc; exact Or.inr (List.mem_reverse.mp hc)
  | cons a rest ih =>
    intro kept c hc
    simp only [filterSubsumed] at hc
    split at hc
    · rcases ih kept c hc with hr | hk
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · exact Or.inr hk
    · rcases ih (a :: kept) c hc with hr | hk
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hk'

theorem essVars_restrictCNF_subset {f : CNF} (hn : isNormCNF f = true) (v : Nat) (val : Bool) :
    ∀ x ∈ essVars (restrictCNF f v val), x ∈ essVars f := by
  intro x hx
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  rw [mem_essVars_iff] at hx ⊢
  rcases hx with ⟨c', hc', hxc'⟩
  unfold restrictCNF at hc'
  cases val
  · simp only [Bool.false_eq_true, ite_false] at hc'
    unfold normalizeCNF at hc'
    split at hc'
    · simp only [List.mem_singleton] at hc'; subst hc'; simp at hxc'
    · rcases filterSubsumed_mem_subset _ [] c' hc' with hm | hm
      · have hm' := (mem_sortClauses_iff _ _).mp hm
        rcases List.mem_map.mp hm' with ⟨c, hcf, rfl⟩
        exact ⟨c, hcf, ((mem_clauseErase_iff (hs c hcf) v x).mp hxc').1⟩
      · simp at hm
  · simp only [ite_true] at hc'
    exact ⟨c', (List.mem_filter.mp hc').1, hxc'⟩

theorem restrictFn_conj_cnf {f : CNF} {h : BoolFn Nat} (hn : isNormCNF f = true)
    {v : Nat} (hvh : ¬ DependsOn h v) (val : Bool) :
    restrictFn (fun env => evalCNF f env && h env) v val =
    fun env => evalCNF (restrictCNF f v val) env && h env := by
  funext env
  simp only [restrictFn, not_dependsOn_eq hvh]
  have h1 := evalCNF_restrictCNF (fun c hc => (isNormCNF_clauses hn c hc).2) v val env
  simp only [restrictFn] at h1
  rw [h1]

theorem conj_cnf_ess {f : CNF} {h : BoolFn Nat} {B_h need : Nat}
    (hn : isNormCNF f = true) (hnc_f : cnfNonConst f = true)
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hlb_h : FcLB h B_h) (hle : need ≤ B_h + (essVars f).length) :
    FcLB (fun env => evalCNF f env && h env) need := by
  apply fcLB_mono _ hle
  exact disjoint_ess_conj_lb (essVars_nodup f)
    (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)
    (evalCNF_supp_essVars f)
    (exists_true_of_nonConst (cnfNonConst_sound hnc_f))
    hnc_h hdisj hlb_h

theorem conj_cnf_non_ro {f : CNF} {h : BoolFn Nat} {B_h need : Nat}
    (hn : isNormCNF f = true) (hnc_f : cnfNonConst f = true)
    (hro : isReadOnceCNF f = false)
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hlb_h : FcLB h B_h) (hle : need ≤ B_h + (essVars f).length + 1) :
    FcLB (fun env => evalCNF f env && h env) need :=
  fcLB_mono (disjoint_non_ro_cnf_conj_lb hn hnc_f hro hnc_h hdisj hlb_h) hle

theorem conj_cnf_pin1 {f f' : CNF} {h : BoolFn Nat} {v : Nat} {val : Bool} {need n' : Nat}
    (hn : isNormCNF f = true) (hdep : cnfDependsOn f v = true)
    (hnc' : cnfNonConst f' = true) (hreq : restrictCNF f v val = f')
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hle : need - 1 ≤ n')
    (hsub : FcLB (fun env => evalCNF f' env && h env) n') :
    FcLB (fun env => evalCNF f env && h env) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hv_mem : v ∈ essVars f := (cnfDependsOn_iff_mem_essVars hs v).mp hdep
  have hdep_conj := dependsOn_conj_left (evalCNF_supp_essVars f) hdisj hnc_h hv_mem
    ((isNormCNF_dependsOn_iff hn v).mpr hv_mem)
  have hres : restrictFn (fun env => evalCNF f env && h env) v val =
      fun env => evalCNF f' env && h env := by
    rw [restrictFn_conj_cnf hn (hdisj v hv_mem) val, hreq]
  have hdisj' : ∀ x ∈ essVars f', ¬ DependsOn h x := fun x hx =>
    hdisj x (essVars_restrictCNF_subset hn v val x (hreq ▸ hx))
  apply pin1_rule hdep_conj
  · rw [hres]
    exact nonConst_conj_of_disjoint (evalCNF_supp_essVars f') hdisj' (cnfNonConst_sound hnc') hnc_h
  · rw [hres]; exact fcLB_mono hsub hle

theorem conj_cnf_split2 {f f0 f1 : CNF} {h : BoolFn Nat} {v : Nat} {need n0 n1 : Nat}
    (hn : isNormCNF f = true) (hdep : cnfDependsOn f v = true)
    (hnc0 : cnfNonConst f0 = true) (hnc1 : cnfNonConst f1 = true)
    (hr0 : restrictCNF f v false = f0) (hr1 : restrictCNF f v true = f1)
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hle0 : need - 2 ≤ n0) (hle1 : need - 2 ≤ n1)
    (h0 : FcLB (fun env => evalCNF f0 env && h env) n0)
    (h1 : FcLB (fun env => evalCNF f1 env && h env) n1) :
    FcLB (fun env => evalCNF f env && h env) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hv_mem : v ∈ essVars f := (cnfDependsOn_iff_mem_essVars hs v).mp hdep
  have hdep_conj := dependsOn_conj_left (evalCNF_supp_essVars f) hdisj hnc_h hv_mem
    ((isNormCNF_dependsOn_iff hn v).mpr hv_mem)
  have hres0 : restrictFn (fun env => evalCNF f env && h env) v false =
      fun env => evalCNF f0 env && h env := by
    rw [restrictFn_conj_cnf hn (hdisj v hv_mem) false, hr0]
  have hres1 : restrictFn (fun env => evalCNF f env && h env) v true =
      fun env => evalCNF f1 env && h env := by
    rw [restrictFn_conj_cnf hn (hdisj v hv_mem) true, hr1]
  have hdisj0 : ∀ x ∈ essVars f0, ¬ DependsOn h x := fun x hx =>
    hdisj x (essVars_restrictCNF_subset hn v false x (hr0 ▸ hx))
  have hdisj1 : ∀ x ∈ essVars f1, ¬ DependsOn h x := fun x hx =>
    hdisj x (essVars_restrictCNF_subset hn v true x (hr1 ▸ hx))
  apply split2_rule hdep_conj
  · rw [hres0]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars f0) hdisj0 (cnfNonConst_sound hnc0) hnc_h
  · rw [hres1]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars f1) hdisj1 (cnfNonConst_sound hnc1) hnc_h
  · rw [hres0]; exact fcLB_mono h0 hle0
  · rw [hres1]; exact fcLB_mono h1 hle1

theorem conj_cnf_f1_cc {f fn1 fn2 fc1 fc2 fcc : CNF} {h : BoolFn Nat}
    {v1 v2 : Nat} {a1 a2 : Bool} {need nn1 nn2 nc1 nc2 ncc : Nat}
    (hvne : v1 ≠ v2)
    (hn : isNormCNF f = true) (hnc1_n : isNormCNF fc1 = true) (hnc2_n : isNormCNF fc2 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrc2 : restrictCNF f v2 a2 = fc2)
    (hrcc : restrictCNF fc1 v2 a2 = fcc)
    (hgd1 : cnfDependsOn fc1 v2 = true) (hgd2 : cnfDependsOn fc2 v1 = true)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true)
    (hnc_c1 : cnfNonConst fc1 = true) (hnc_c2 : cnfNonConst fc2 = true)
    (hnc_cc : cnfNonConst fcc = true)
    (hnc_h : NonConst h) (hdisj : ∀ x ∈ essVars f, ¬ DependsOn h x)
    (hlen1 : need - 2 ≤ nn1) (hlen2 : need - 2 ≤ nn2)
    (hlec1 : need - 3 ≤ nc1) (hlec2 : need - 3 ≤ nc2) (hlecc : need - 4 ≤ ncc)
    (hpr1 : FcLB (fun env => evalCNF fn1 env && h env) nn1)
    (hpr2 : FcLB (fun env => evalCNF fn2 env && h env) nn2)
    (hc1 : FcLB (fun env => evalCNF fc1 env && h env) nc1)
    (hc2 : FcLB (fun env => evalCNF fc2 env && h env) nc2)
    (hcc : FcLB (fun env => evalCNF fcc env && h env) ncc) :
    FcLB (fun env => evalCNF f env && h env) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hs1 := fun c hc => (isNormCNF_clauses hnc1_n c hc).2
  have hs2 := fun c hc => (isNormCNF_clauses hnc2_n c hc).2
  have hv1 : v1 ∈ essVars f := (cnfDependsOn_iff_mem_essVars hs v1).mp hdep1
  have hv2 : v2 ∈ essVars f := (cnfDependsOn_iff_mem_essVars hs v2).mp hdep2
  have hdisj_sub : ∀ (g : CNF) (v : Nat) (val : Bool), restrictCNF f v val = g →
      ∀ x ∈ essVars g, ¬ DependsOn h x := fun g v val hreq x hx =>
    hdisj x (essVars_restrictCNF_subset hn v val x (hreq ▸ hx))
  have hdisj_cc : ∀ x ∈ essVars fcc, ¬ DependsOn h x := fun x hx =>
    hdisj_sub fc1 v1 a1 hrc1 x (essVars_restrictCNF_subset hnc1_n v2 a2 x (hrcc ▸ hx))
  have heq_n1 : restrictFn (fun env => evalCNF f env && h env) v1 (!a1) =
      fun env => evalCNF fn1 env && h env := by rw [restrictFn_conj_cnf hn (hdisj v1 hv1) (!a1), hrn1]
  have heq_n2 : restrictFn (fun env => evalCNF f env && h env) v2 (!a2) =
      fun env => evalCNF fn2 env && h env := by rw [restrictFn_conj_cnf hn (hdisj v2 hv2) (!a2), hrn2]
  have heq_c1 : restrictFn (fun env => evalCNF f env && h env) v1 a1 =
      fun env => evalCNF fc1 env && h env := by rw [restrictFn_conj_cnf hn (hdisj v1 hv1) a1, hrc1]
  have heq_c2 : restrictFn (fun env => evalCNF f env && h env) v2 a2 =
      fun env => evalCNF fc2 env && h env := by rw [restrictFn_conj_cnf hn (hdisj v2 hv2) a2, hrc2]
  have heq_cc : restrictFn (restrictFn (fun env => evalCNF f env && h env) v1 a1) v2 a2 =
      fun env => evalCNF fcc env && h env := by
    rw [heq_c1, restrictFn_conj_cnf hnc1_n (hdisj v2 hv2) a2, hrcc]
  apply f1_pair_cc_rule hvne
    (dependsOn_conj_left (evalCNF_supp_essVars f) hdisj hnc_h hv1 ((isNormCNF_dependsOn_iff hn v1).mpr hv1))
    (dependsOn_conj_left (evalCNF_supp_essVars f) hdisj hnc_h hv2 ((isNormCNF_dependsOn_iff hn v2).mpr hv2))
  · rw [heq_n1]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars fn1) (hdisj_sub fn1 v1 (!a1) hrn1) (cnfNonConst_sound hnc_n1) hnc_h
  · rw [heq_n1]; exact fcLB_mono hpr1 hlen1
  · rw [heq_n2]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars fn2) (hdisj_sub fn2 v2 (!a2) hrn2) (cnfNonConst_sound hnc_n2) hnc_h
  · rw [heq_n2]; exact fcLB_mono hpr2 hlen2
  · rw [heq_c1]
    have hm2 := (cnfDependsOn_iff_mem_essVars hs1 v2).mp hgd1
    exact dependsOn_conj_left (evalCNF_supp_essVars fc1) (hdisj_sub fc1 v1 a1 hrc1) hnc_h hm2
      ((isNormCNF_dependsOn_iff hnc1_n v2).mpr hm2)
  · rw [heq_c2]
    have hm1 := (cnfDependsOn_iff_mem_essVars hs2 v1).mp hgd2
    exact dependsOn_conj_left (evalCNF_supp_essVars fc2) (hdisj_sub fc2 v2 a2 hrc2) hnc_h hm1
      ((isNormCNF_dependsOn_iff hnc2_n v1).mpr hm1)
  · rw [heq_c1]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars fc1) (hdisj_sub fc1 v1 a1 hrc1) (cnfNonConst_sound hnc_c1) hnc_h
  · rw [heq_c1]; exact fcLB_mono hc1 hlec1
  · rw [heq_c2]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars fc2) (hdisj_sub fc2 v2 a2 hrc2) (cnfNonConst_sound hnc_c2) hnc_h
  · rw [heq_c2]; exact fcLB_mono hc2 hlec2
  · rw [heq_cc]; exact nonConst_conj_of_disjoint (evalCNF_supp_essVars fcc) hdisj_cc (cnfNonConst_sound hnc_cc) hnc_h
  · rw [heq_cc]; exact fcLB_mono hcc hlecc

/-- 19-node pure-kernel `NoFG+F1` lifted proof for the 9-variable core `base9`
    (`[[3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]`):
    For ANY disjoint non-constant `h` (not depending on `0..11`) with `FcLB h B_h`,
      `FcLB (evalCNF base9 ∧ h) (B_h + 13)`. -/
theorem conj_base9_lb {h : BoolFn Nat} {B_h : Nat}
    (hnc_h : NonConst h) (hdisj : ∀ v < 12, ¬ DependsOn h v) (hlb_h : FcLB h B_h) :
    FcLB (fun env => evalCNF [[3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env)
         (B_h + 13) := by
  have hd : ∀ f : CNF, (essVars f).all (fun v => v < 12) = true → ∀ x ∈ essVars f, ¬ DependsOn h x := by
    intro f hall x hx
    have hlt := List.all_eq_true.mp hall x hx
    exact hdisj x (decide_eq_true_eq.mp hlt)
  have n0 : FcLB (fun env => evalCNF [[4], [5, 6], [5, 7], [6, 11], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n1 : FcLB (fun env => evalCNF [[4, 10], [5, 6], [6, 11], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n2 : FcLB (fun env => evalCNF [[3, 4], [4, 10], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 9) :=
    conj_cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n0 n1
  have n3 : FcLB (fun env => evalCNF [[5], [3, 4], [4, 10], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n4 : FcLB (fun env => evalCNF [[3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n5 : FcLB (fun env => evalCNF [[3, 4], [4, 10], [5, 6], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 9) :=
    conj_cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n3 n4
  have n6 : FcLB (fun env => evalCNF [[3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 11) :=
    conj_cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n2 n5
  have n7 : FcLB (fun env => evalCNF [[3], [5, 6], [6, 11], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n8 : FcLB (fun env => evalCNF [[5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 7) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n9 : FcLB (fun env => evalCNF [[3, 4], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 9) :=
    conj_cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n7 n8
  have n10 : FcLB (fun env => evalCNF [[5, 6], [7, 11], [3, 5, 7]] env && h env) (B_h + 6) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n11 : FcLB (fun env => evalCNF [[3, 4], [7, 11], [3, 5, 7]] env && h env) (B_h + 6) :=
    conj_cnf_non_ro rfl rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n12 : FcLB (fun env => evalCNF [[3], [5, 6], [7, 11]] env && h env) (B_h + 5) :=
    conj_cnf_ess rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n13 : FcLB (fun env => evalCNF [[5], [3, 4], [7, 11]] env && h env) (B_h + 5) :=
    conj_cnf_ess rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n14 : FcLB (fun env => evalCNF [[3], [5], [7, 11]] env && h env) (B_h + 4) :=
    conj_cnf_ess rfl rfl hnc_h (hd _ rfl) hlb_h (Nat.le_refl _)
  have n15 : FcLB (fun env => evalCNF [[3, 4], [5, 6], [7, 11], [3, 5, 7]] env && h env) (B_h + 8) :=
    conj_cnf_f1_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hnc_h (hd _ rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
      n10 n11 n12 n13 n14
  have n16 : FcLB (fun env => evalCNF [[3, 4], [5, 6], [3, 5, 7], [7, 10, 11]] env && h env) (B_h + 9) :=
    conj_cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) n15
  have n17 : FcLB (fun env => evalCNF [[3, 4], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 11) :=
    conj_cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n9 n16
  exact conj_cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) n6 n17

/-- Lifted `Q3_e0` bound: for ANY disjoint non-constant `h` (`¬ DependsOn h v` for `v < 12`),
      `B(COVER(Q_3)|_{e_0 = 0} ∧ h) ≥ B(h) + 16`. -/
theorem conj_Q3_e0_lb {h : BoolFn Nat} {B_h : Nat}
    (hnc_h : NonConst h) (hdisj : ∀ v < 12, ¬ DependsOn h v) (hlb_h : FcLB h B_h) :
    FcLB (fun env => restrictFn (coverFn graph_Q3) 0 false env && h env) (B_h + 16) := by
  have hcov : coverCNF graph_Q3 =
      [[0, 1, 2], [0, 3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have heq_e0 : restrictFn (coverFn graph_Q3) 0 false =
      evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := by
    unfold coverFn; rw [hcov]; exact restrictFn_eq_evalCNF rfl rfl
  rw [heq_e0]
  have hd : ∀ f : CNF, (essVars f).all (fun v => v < 12) = true → ∀ x ∈ essVars f, ¬ DependsOn h x := fun f hall x hx =>
    hdisj x (decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx))
  have hbase := conj_base9_lb hnc_h hdisj hlb_h
  have h19 : FcLB (fun env => evalCNF [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 14) :=
    conj_cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) hbase
  -- Node 38 is variable-relabeling of `base9` via `φ38`: `4↔3, 8↔5, 9↔6, 10↔7` (fixing `<3` and `≥11`)!
  let φ38 : Nat → Nat := fun v =>
    match v with
    | 3 => 4 | 4 => 3 | 5 => 8 | 8 => 5 | 6 => 9 | 9 => 6 | 7 => 10 | 10 => 7 | x => x
  have h38 : FcLB (fun env => evalCNF [[3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 13) := by
    apply fcLB_of_var_equiv φ38 hbase
    intro env
    have hh : h (fun y => env (φ38 y)) = h env :=
      fn_eq_of_not_dependsOn_list (List.range 12) (fun x hx => hdisj x (List.mem_range.mp hx)) _ _
        (fun y hy => by
          have hge : 12 ≤ y := by simp [List.mem_range] at hy; omega
          have : φ38 y = y := by unfold φ38; split <;> omega
          rw [this])
    rw [hh]
    congr 1
    simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
               Bool.or_false, Bool.and_true, φ38]
    cases env 3 <;> cases env 4 <;> cases env 5 <;> cases env 6 <;>
    cases env 7 <;> cases env 8 <;> cases env 9 <;> cases env 10 <;> cases env 11 <;> rfl
  have h39 : FcLB (fun env => evalCNF [[3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 14) :=
    conj_cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) h38
  exact conj_cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) (by omega) h19 h39

/-- Lifted `Q3_e1` bound: for ANY disjoint non-constant `h` (`¬ DependsOn h v` for `v < 12`),
      `B(COVER(Q_3)|_{e_0 = 1} ∧ h) ≥ B(h) + 15`. -/
theorem conj_Q3_e1_lb {h : BoolFn Nat} {B_h : Nat}
    (hnc_h : NonConst h) (hdisj : ∀ v < 12, ¬ DependsOn h v) (hlb_h : FcLB h B_h) :
    FcLB (fun env => restrictFn (coverFn graph_Q3) 0 true env && h env) (B_h + 15) := by
  have hcov : coverCNF graph_Q3 =
      [[0, 1, 2], [0, 3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have heq_e1 : restrictFn (coverFn graph_Q3) 0 true =
      evalCNF [[1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := by
    unfold coverFn; rw [hcov]; exact restrictFn_eq_evalCNF rfl rfl
  rw [heq_e1]
  have hd : ∀ f : CNF, (essVars f).all (fun v => v < 12) = true → ∀ x ∈ essVars f, ¬ DependsOn h x := fun f hall x hx =>
    hdisj x (decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx))
  have hbase := conj_base9_lb hnc_h hdisj hlb_h
  -- Node 59 is variable-relabeling of `base9` via `φ59`: `6↦3, 5↦4, 9↦5, 8↦6, 11↦7, 3↦8, 4↦9, 7↦10, 10↦11`!
  let φ59 : Nat → Nat := fun v =>
    match v with
    | 3 => 8 | 4 => 9 | 5 => 4 | 6 => 3 | 7 => 10 | 8 => 6 | 9 => 5 | 10 => 11 | 11 => 7 | x => x
  have h59 : FcLB (fun env => evalCNF [[5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 13) := by
    apply fcLB_of_var_equiv φ59 hbase
    intro env
    have hh : h (fun y => env (φ59 y)) = h env :=
      fn_eq_of_not_dependsOn_list (List.range 12) (fun x hx => hdisj x (List.mem_range.mp hx)) _ _
        (fun y hy => by
          have hge : 12 ≤ y := by simp [List.mem_range] at hy; omega
          have : φ59 y = y := by unfold φ59; split <;> omega
          rw [this])
    rw [hh]
    congr 1
    simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
               Bool.or_false, Bool.and_true, φ59]
    cases env 3 <;> cases env 4 <;> cases env 5 <;> cases env 6 <;>
    cases env 7 <;> cases env 8 <;> cases env 9 <;> cases env 10 <;> cases env 11 <;> rfl
  have h60 : FcLB (fun env => evalCNF [[5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] env && h env) (B_h + 14) :=
    conj_cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) h59
  exact conj_cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl hnc_h (hd _ rfl) (by omega) h60

/-! ### Universal Zero 3-Cofactor Violations for Bare `coverFn G` When `δ(G) ≥ 3` -/

theorem coverFn_not_dependsOn_ge (G : FinGraph) {x : Nat} (hx : G.edges.length ≤ x) :
    ¬ DependsOn (coverFn G) x := by
  rintro ⟨env, hne⟩
  apply hne
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff, coverFn_iff]
  have hpt : ∀ j < G.edges.length, update env x false j = update env x true j := fun j hj => by
    simp [update, show j ≠ x by omega]
  constructor <;> intro h v hv
  · rcases h v hv with ⟨j, hj, hi, he⟩; exact ⟨j, hj, hi, hpt j hj ▸ he⟩
  · rcases h v hv with ⟨j, hj, hi, he⟩; exact ⟨j, hj, hi, (hpt j hj).symm ▸ he⟩

theorem coverFn_exists_incident_avoiding_two {G : FinGraph} {v : Nat} (hdeg : 3 ≤ G.deg v)
    {j1 j2 : Nat} :
    ∃ (k : Nat) (hk : k < G.edges.length),
      edgeIncident G.edges[k] v = true ∧ k ≠ j1 ∧ k ≠ j2 := by
  have hnd := incidentEdgeIdxs_nodup G.edges v
  cases hinc : incidentEdgeIdxs G.edges v with
  | nil => unfold FinGraph.deg at hdeg; rw [hinc] at hdeg; simp at hdeg
  | cons a rest =>
    cases rest with
    | nil => unfold FinGraph.deg at hdeg; rw [hinc] at hdeg; simp at hdeg
    | cons b tail =>
      cases tail with
      | nil => unfold FinGraph.deg at hdeg; rw [hinc] at hdeg; simp at hdeg
      | cons c _ =>
        rw [hinc] at hnd
        rw [List.nodup_cons] at hnd
        have hnd2 := hnd.2; rw [List.nodup_cons] at hnd2
        have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
        have hac : a ≠ c := fun e => hnd.1 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hbc : b ≠ c := fun e => hnd2.1 (e ▸ List.mem_cons_self ..)
        have hget : ∀ z, z ∈ incidentEdgeIdxs G.edges v →
            ∃ (hz : z < G.edges.length), edgeIncident G.edges[z] v = true := fun z hz =>
          (mem_incidentEdgeIdxs_iff G.edges v z).mp hz
        by_cases ha : a ≠ j1 ∧ a ≠ j2
        · rcases hget a (by rw [hinc]; exact List.mem_cons_self ..) with ⟨h, hi⟩; exact ⟨a, h, hi, ha.1, ha.2⟩
        · by_cases hb : b ≠ j1 ∧ b ≠ j2
          · rcases hget b (by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨h, hi⟩
            exact ⟨b, h, hi, hb.1, hb.2⟩
          · rcases hget c (by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with ⟨h, hi⟩
            refine ⟨c, h, hi, ?_, ?_⟩ <;> omega

/-- **Universal `δ(G) ≥ 3` Bare-Cover Cofactor Lemma:**
    For EVERY simple graph `G` with `∀ v < G.n, 3 ≤ G.deg v` and EVERY distinct pair of edges
    `p ≠ q < |E|`, `f00 ≠ f01`, `f00 ≠ f10`, and `f01 ≠ f11` (hence NO 3 equal cofactors!). -/
theorem coverFn_cofactors_distinct_of_deg_ge_3 {G : FinGraph}
    (hdeg : ∀ v < G.n, 3 ≤ G.deg v) {p q : Nat}
    (hp : p < G.edges.length) (hq : q < G.edges.length) (hpq : p ≠ q) :
    let f := coverFn G
    (∃ env, restrictFn (restrictFn f p false) q false env = false ∧
            restrictFn (restrictFn f p false) q true env = true) ∧
    (∃ env, restrictFn (restrictFn f p false) q false env = false ∧
            restrictFn (restrictFn f p true) q false env = true) ∧
    (∃ env, restrictFn (restrictFn f p false) q true env = false ∧
            restrictFn (restrictFn f p true) q true env = true) := by
  intro f
  have h00_01 : ∀ {u v : Nat} (hu : u < G.edges.length) (hv : v < G.edges.length), u ≠ v →
      ∃ env, restrictFn (restrictFn f u false) v false env = false ∧
             restrictFn (restrictFn f u false) v true env = true := by
    intro u v hu hv huv
    let x := G.edges[v].1
    have hx : x < G.n := (G.wf_lt G.edges[v] (List.getElem_mem hv)).1
    let env : Nat → Bool := fun j => !(incidentEdgeIdxs G.edges x).contains j
    refine ⟨env, ?_, ?_⟩
    · simp only [restrictFn]
      cases hc : f (update (update env v false) u false)
      · rfl
      · exfalso
        rcases (coverFn_iff G _).mp hc x hx with ⟨j, hj, hinc, hje⟩
        by_cases hju : j = u
        · subst hju; simp [update] at hje
        · by_cases hjv : j = v
          · subst hjv; simp [update, huv.symm] at hje
          · have hmem : j ∈ incidentEdgeIdxs G.edges x := (mem_incidentEdgeIdxs_iff G.edges x j).mpr ⟨hj, hinc⟩
            simp [update, env, hju, hjv, hmem] at hje
    · simp only [restrictFn]
      apply (coverFn_iff G _).mpr
      intro w hw
      by_cases hwx : w = x
      · subst hwx
        exact ⟨v, hv, by simp [edgeIncident, x], by simp [update, huv.symm]⟩
      · -- At most 1 edge connects `w` and `x`; avoid that edge (if any) AND `u`!
        have hex_e : ∃ (k : Nat) (hk : k < G.edges.length),
            edgeIncident G.edges[k] w = true ∧ edgeIncident G.edges[k] x = false ∧ k ≠ u := by
          by_cases hlink : ∃ (j0 : Nat) (hj0 : j0 < G.edges.length),
              edgeIncident G.edges[j0] w = true ∧ edgeIncident G.edges[j0] x = true
          · rcases hlink with ⟨j0, hj0, hlw, hlx⟩
            rcases coverFn_exists_incident_avoiding_two (hdeg w hw) (j1 := j0) (j2 := u) with ⟨k, hk, hkw, hkj0, hku⟩
            refine ⟨k, hk, hkw, ?_, hku⟩
            cases hkx : edgeIncident G.edges[k] x
            · rfl
            · exact (edges_diff_endpoints hk hj0 hkj0 hkw hkx hlw hlx hwx).elim
          · rcases coverFn_exists_incident_avoiding_two (hdeg w hw) (j1 := u) (j2 := u) with ⟨k, hk, hkw, hku, _⟩
            refine ⟨k, hk, hkw, ?_, hku⟩
            cases hkx : edgeIncident G.edges[k] x
            · rfl
            · exact (hlink ⟨k, hk, hkw, hkx⟩).elim
        rcases hex_e with ⟨k, hk, hkw, hnotx, hku⟩
        have hnot_mem : k ∉ incidentEdgeIdxs G.edges x := by
          intro hm; rcases (mem_incidentEdgeIdxs_iff G.edges x k).mp hm with ⟨_, hinc⟩
          rw [hnotx] at hinc; cases hinc
        refine ⟨k, hk, hkw, ?_⟩
        simp only [update, hku, ite_false]
        split
        · rfl
        · simp [env, hnot_mem]
  have h1 := h00_01 hp hq hpq
  have h2' := h00_01 hq hp hpq.symm
  have h2 : ∃ env, restrictFn (restrictFn f p false) q false env = false ∧
                   restrictFn (restrictFn f p true) q false env = true := by
    rcases h2' with ⟨env, ha, hb⟩
    refine ⟨env, ?_, ?_⟩
    · rw [restrictFn_comm f hpq]; exact ha
    · rw [restrictFn_comm f hpq]; exact hb
  have h3 : ∃ env, restrictFn (restrictFn f p false) q true env = false ∧
                   restrictFn (restrictFn f p true) q true env = true := by
    -- Pick an endpoint `x` of `p` NOT incident to `q`!
    have hp_lt := G.wf_lt G.edges[p] (List.getElem_mem hp)
    have hex_x : ∃ x < G.n, edgeIncident G.edges[p] x = true ∧ edgeIncident G.edges[q] x = false := by
      cases hq1 : edgeIncident G.edges[q] G.edges[p].1
      · exact ⟨G.edges[p].1, hp_lt.1, by simp [edgeIncident], hq1⟩
      · cases hq2 : edgeIncident G.edges[q] G.edges[p].2
        · exact ⟨G.edges[p].2, hp_lt.2.1, by simp [edgeIncident], hq2⟩
        · exact (edges_diff_endpoints hp hq hpq (by simp [edgeIncident]) (by simp [edgeIncident]) hq1 hq2 hp_lt.2.2).elim
    rcases hex_x with ⟨x, hx, hpx, hnot_qx⟩
    let env : Nat → Bool := fun j => !(incidentEdgeIdxs G.edges x).contains j
    refine ⟨env, ?_, ?_⟩
    · simp only [restrictFn]
      cases hc : f (update (update env q true) p false)
      · rfl
      · exfalso
        rcases (coverFn_iff G _).mp hc x hx with ⟨j, hj, hinc, hje⟩
        by_cases hjp : j = p
        · subst hjp; simp [update] at hje
        · by_cases hjq : j = q
          · subst hjq; rw [hnot_qx] at hinc; cases hinc
          · have hmem : j ∈ incidentEdgeIdxs G.edges x := (mem_incidentEdgeIdxs_iff G.edges x j).mpr ⟨hj, hinc⟩
            simp [update, env, hjp, hjq, hmem] at hje
    · simp only [restrictFn]
      apply (coverFn_iff G _).mpr
      intro w hw
      by_cases hwx : w = x
      · subst hwx; exact ⟨p, hp, hpx, by simp [update]⟩
      · rcases exists_incident_not_to (G := G) (Ne.symm hwx) (by have := hdeg w hw; omega) with ⟨k, hk, hkw, hnotx⟩
        have hnot_mem : k ∉ incidentEdgeIdxs G.edges x := by
          intro hm; rcases (mem_incidentEdgeIdxs_iff G.edges x k).mp hm with ⟨_, hinc⟩
          rw [hnotx] at hinc; cases hinc
        refine ⟨k, hk, hkw, ?_⟩
        by_cases hkp : k = p <;> by_cases hkq : k = q <;> simp [update, env, hkp, hkq, hnot_mem]
  exact ⟨h1, h2, h3⟩

theorem coverFn_no_three_equal_of_deg_ge_3 {G : FinGraph}
    (hdeg : ∀ v < G.n, 3 ≤ G.deg v) {p q : Nat}
    (hp : p < G.edges.length) (hq : q < G.edges.length) (hpq : p ≠ q) :
    let f := coverFn G
    ∀ a b : Bool,
      ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
         restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b) := by
  intro f a b ⟨h1, h2⟩
  rcases coverFn_cofactors_distinct_of_deg_ge_3 hdeg hp hq hpq with
    ⟨⟨e1, h1a, h1b⟩, ⟨e2, h2a, h2b⟩, ⟨e3, h3a, h3b⟩⟩
  cases a <;> cases b <;> simp at h1 h2
  · have := congrFun h1 e1; rw [h1a, h1b] at this; cases this
  · have := congrFun h1 e1; rw [h1a, h1b] at this; cases this
  · have := congrFun h2 e2; rw [h2b, h2a] at this; cases this
  · have := congrFun h2.symm e3; rw [h3a, h3b] at this; cases this

theorem coverFn_restrict_nonConst_of_deg_ge_3 {G : FinGraph}
    (hdeg : ∀ v < G.n, 3 ≤ G.deg v) {p : Nat} (hp : p < G.edges.length) (b : Bool) :
    NonConst (restrictFn (coverFn G) p b) := by
  -- Any graph with `1 ≤ |E|` and `δ ≥ 3` has `≥ 2` edges (`0` and `1` or some `q ≠ p`)!
  have hex_q : ∃ q < G.edges.length, q ≠ p := by
    let u := G.edges[p].1
    have hu : u < G.n := (G.wf_lt G.edges[p] (List.getElem_mem hp)).1
    rcases coverFn_exists_incident_avoiding_two (hdeg u hu) (j1 := p) (j2 := p) with ⟨q, hq, _, hqp, _⟩
    exact ⟨q, hq, hqp⟩
  rcases hex_q with ⟨q, hq, hqp⟩
  rcases coverFn_cofactors_distinct_of_deg_ge_3 hdeg hp hq hqp.symm with ⟨⟨e1, h1a, h1b⟩, _, _⟩
  cases b
  · exact ⟨update e1 q false, update e1 q true, by simp only [restrictFn] at h1a h1b ⊢; rw [h1a, h1b]; decide⟩
  · rcases coverFn_cofactors_distinct_of_deg_ge_3 hdeg hq hp hqp with ⟨_, _, ⟨e3, h3a, h3b⟩⟩
    refine ⟨update e3 q false, update e3 q true, ?_⟩
    simp only [restrictFn] at h3a h3b ⊢
    rw [update_comm e3 hqp false true, update_comm e3 hqp true true, h3a, h3b]; decide

/-! ### Graph Automorphisms & `B(COVER(Q_3) ∧ COVER(Q_3)) ≥ 38` -/

theorem fcLB_cover_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) {k : Nat}
    (hlb : FcLB (coverFn G1) k) : FcLB (coverFn G2) k := by
  apply fcLB_of_var_equiv iso.ebwd hlb
  intro env
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff, coverFn_iff]
  constructor
  · intro h v hv
    rcases h (iso.vfwd v) (iso.vfwd_lt v hv) with ⟨j2, hj2, hinc2, henv⟩
    let j1 := iso.ebwd j2
    have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
    have hinc1 : edgeIncident G1.edges[j1] v = true := by
      have h0 := iso.inc_iff j1 hj1 v hv
      simp only [j1, iso.e_right j2 hj2] at h0
      rw [h0]; exact hinc2
    exact ⟨j1, hj1, hinc1, henv⟩
  · intro h w hw
    let v := iso.vbwd w
    have hv : v < G1.n := iso.vbwd_lt w hw
    rcases h v hv with ⟨j1, hj1, hinc1, henv⟩
    have hj2 : iso.efwd j1 < G2.edges.length := iso.efwd_lt j1 hj1
    have hinc2 : edgeIncident G2.edges[iso.efwd j1] w = true := by
      have h0 := iso.inc_iff j1 hj1 v hv
      simp only [v, iso.v_right w hw] at h0
      rw [← h0]; exact hinc1
    exact ⟨iso.efwd j1, hj2, hinc2, by rw [iso.e_left j1 hj1]; exact henv⟩

theorem coverFn_of_graphIso_eval {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (env : Nat → Bool) :
    coverFn G2 (fun j => env (iso.ebwd j)) = coverFn G1 env := by
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff, coverFn_iff]
  constructor
  · intro h v hv
    rcases h (iso.vfwd v) (iso.vfwd_lt v hv) with ⟨j2, hj2, hinc2, henv⟩
    let j1 := iso.ebwd j2
    have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
    have hinc1 : edgeIncident G1.edges[j1] v = true := by
      have h0 := iso.inc_iff j1 hj1 v hv
      simp only [j1, iso.e_right j2 hj2] at h0
      rw [h0]; exact hinc2
    exact ⟨j1, hj1, hinc1, henv⟩
  · intro h w hw
    let v := iso.vbwd w
    have hv : v < G1.n := iso.vbwd_lt w hw
    rcases h v hv with ⟨j1, hj1, hinc1, henv⟩
    have hj2 : iso.efwd j1 < G2.edges.length := iso.efwd_lt j1 hj1
    have hinc2 : edgeIncident G2.edges[iso.efwd j1] w = true := by
      have h0 := iso.inc_iff j1 hj1 v hv
      simp only [v, iso.v_right w hw] at h0
      rw [← h0]; exact hinc1
    exact ⟨iso.efwd j1, hj2, hinc2, by rw [iso.e_left j1 hj1]; exact henv⟩

/-- Bit-swap helper for hypercube automorphisms. -/
def swapBits (v b1 b2 : Nat) : Nat :=
  if b1 == b2 then v
  else
    let x1 := (v / (2 ^ b1)) % 2
    let x2 := (v / (2 ^ b2)) % 2
    if x1 == x2 then v else (v ^^^ (2 ^ b1)) ^^^ (2 ^ b2)

def diffBit (d : Nat) : Nat :=
  if d == 1 then 0 else if d == 2 then 1 else if d == 4 then 2 else 3

def findEdgeIdx (edges : List (Nat × Nat)) (u v : Nat) : Nat :=
  let rec go : List (Nat × Nat) → Nat → Nat
    | [], _ => 0
    | e :: rest, i => if (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u) then i else go rest (i + 1)
  go edges 0

def invertPerm (p : List Nat) (n : Nat) : List Nat :=
  (List.range n).map (fun y => findPosAux p 0 y)

def mkCubeAuto (G : FinGraph) (targetBit : Nat) (j : Nat) :
    List Nat × List Nat × List Nat × List Nat :=
  let e := G.edges.getD j (0, 0)
  let a := e.1
  let d := diffBit (a ^^^ e.2)
  let vfwd := (List.range G.n).map (fun v => swapBits (v ^^^ a) d targetBit)
  let vbwd := invertPerm vfwd G.n
  let efwd := G.edges.map (fun (u, w) => findEdgeIdx G.edges (vfwd.getD u 0) (vfwd.getD w 0))
  let ebwd := invertPerm efwd G.edges.length
  (vfwd, vbwd, efwd, ebwd)

theorem check_all_q3_autos :
    (List.range 12).all (fun j =>
      let (vf, vb, ef, eb) := mkCubeAuto graph_Q3 0 j
      checkGraphIso graph_Q3 graph_Q3 vf vb ef eb && (ef.getD j 0 == 0)) = true := rfl

def q3AutoToEdge0 (j : Nat) (hj : j < 12) :
    Σ' (iso : GraphIso graph_Q3 graph_Q3), iso.efwd j = 0 := by
  have h := List.all_eq_true.mp check_all_q3_autos j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨graphIso_of_check h.1, h.2⟩

theorem graph_Q3_deg_eq_3 : ∀ v < graph_Q3.n, 3 ≤ graph_Q3.deg v := by
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 3 (graph_Q3.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_Q3, mkFinGraph])

/-- Disjoint conjunction `COVER(Q_3)(0..11) ∧ COVER(Q_3)(12..23)`. -/
def coverQ3ConjQ3 : BoolFn Nat :=
  fun env => coverFn graph_Q3 env && coverFn graph_Q3 (fun i => env (12 + i))

/-- **Phase-3 Corollary 1 (`B(COVER(Q_3) ∧ COVER(Q_3)) ≥ 38`):**
    Combines `B_COVER_Q3_eq_19` (`19`), Universal Disjoint-`NON_RO` + `NoFG+F1` lifting
    (`Q3_e0 ∧ Q3 ≥ 35`, `Q3_e1 ∧ Q3 ≥ 34`), `Q_3` edge-transitivity, and `lemma_P2_general`
    + `lemma_P4_both`! -/
theorem B_COVER_Q3_conj_Q3_ge_38 : FcLB coverQ3ConjQ3 38 := by
  let hRight : BoolFn Nat := fun env => coverFn graph_Q3 (fun i => env (12 + i))
  have hRight_disj : ∀ v < 12, ¬ DependsOn hRight v := by
    intro v hv ⟨env, hne⟩
    apply hne
    simp only [hRight]
    congr 1; funext i
    simp [update, show 12 + i ≠ v by omega]
  have hRight_lb : FcLB hRight 19 := by
    apply fcLB_of_var_equiv (fun y => y - 12) lb_COVER_Q3_19
    intro env; simp [hRight]
  have hRight_nc : NonConst hRight :=
    nonConst_of_var_equiv (f := coverFn graph_Q3) (fun y => y - 12)
      (⟨fun _ => false, fun _ => true, by
        have h0 : coverFn graph_Q3 (fun _ => false) = false := by
          cases hc : coverFn graph_Q3 (fun _ => false); rfl
          rcases (coverFn_iff graph_Q3 _).mp hc 0 (by decide) with ⟨_, _, _, h1⟩; cases h1
        have h1 : coverFn graph_Q3 (fun _ => true) = true := by
          apply (coverFn_iff graph_Q3 _).mpr; intro v hv
          rcases coverFn_exists_incident_avoiding_two (graph_Q3_deg_eq_3 v hv) (j1 := 99) (j2 := 99) with ⟨k, hk, hi, _, _⟩
          exact ⟨k, hk, hi, rfl⟩
        rw [h0, h1]; decide⟩)
      (fun env => by simp [hRight])
  have h0_e0 : FcLB (restrictFn coverQ3ConjQ3 0 false) 35 := by
    have h := conj_Q3_e0_lb hRight_nc hRight_disj hRight_lb
    apply fcLB_of_eq h
    intro env; simp [coverQ3ConjQ3, restrictFn, hRight, not_dependsOn_eq (hRight_disj 0 (by omega))]
  have h0_e1 : FcLB (restrictFn coverQ3ConjQ3 0 true) 34 := by
    have h := conj_Q3_e1_lb hRight_nc hRight_disj hRight_lb
    apply fcLB_of_eq h
    intro env; simp [coverQ3ConjQ3, restrictFn, hRight, not_dependsOn_eq (hRight_disj 0 (by omega))]
  -- Lift to ANY `j < 12` via `q3AutoToEdge0`!
  have hleft_bounds : ∀ j < 12,
      NonConst (restrictFn coverQ3ConjQ3 j false) ∧
      FcLB (restrictFn coverQ3ConjQ3 j false) 35 ∧
      NonConst (restrictFn coverQ3ConjQ3 j true) ∧
      FcLB (restrictFn coverQ3ConjQ3 j true) 34 := by
    intro j hj
    rcases q3AutoToEdge0 j hj with ⟨iso, hiso_j⟩
    let φ : Nat → Nat := fun y => if y < 12 then iso.efwd y else y
    have hres : ∀ b env, restrictFn coverQ3ConjQ3 j b (fun y => env (φ y)) =
        restrictFn coverQ3ConjQ3 0 b env := by
      intro b env
      simp only [coverQ3ConjQ3, restrictFn]
      have hR : coverFn graph_Q3 (fun i => update (fun y => env (φ y)) j b (12 + i)) =
                coverFn graph_Q3 (fun i => update env 0 b (12 + i)) := by
        congr 1; funext i
        simp [update, show 12 + i ≠ j by omega, φ, show ¬ (12 + i < 12) by omega]
      have hL : coverFn graph_Q3 (update (fun y => env (φ y)) j b) =
                coverFn graph_Q3 (update env 0 b) := by
        rw [← coverFn_of_graphIso_eval (graphIso_symm iso) (update env 0 b)]
        apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
        have hpt : ∀ k < graph_Q3.edges.length,
            update (fun y => env (φ y)) j b k = update env 0 b ((graphIso_symm iso).ebwd k) := by
          intro k hk
          have hk12 : k < 12 := hk
          change update (fun y => env (φ y)) j b k = update env 0 b (iso.efwd k)
          by_cases hkj : k = j
          · subst hkj; simp [update, hiso_j]
          · have hne0 : iso.efwd k ≠ 0 := by
              intro heq
              have := congrArg iso.ebwd heq
              rw [iso.e_left k hk, ← hiso_j, iso.e_left j hj] at this
              exact hkj this
            simp [update, hkj, hne0, φ, hk12]
        constructor <;> intro h v hv
        · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
        · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
      rw [hL, hR]
    have hnc0 : NonConst (restrictFn coverQ3ConjQ3 0 false) := by
      have hncL := coverFn_restrict_nonConst_of_deg_ge_3 graph_Q3_deg_eq_3 (p := 0) (by decide) false
      have heq : restrictFn coverQ3ConjQ3 0 false = fun env => restrictFn (coverFn graph_Q3) 0 false env && hRight env := by
        funext env; simp [coverQ3ConjQ3, restrictFn, hRight, not_dependsOn_eq (hRight_disj 0 (by omega))]
      rw [heq]
      refine nonConst_conj_of_disjoint (vars := List.range 12) ?_ (fun x hx => hRight_disj x (List.mem_range.mp hx)) hncL hRight_nc
      intro e1 e2 hag; simp only [restrictFn]
      apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
      have hpt : ∀ k < graph_Q3.edges.length, update e1 0 false k = update e2 0 false k := fun k hk => by
        by_cases hk0 : k = 0; simp [update, hk0]; simp [update, hk0, hag k (List.mem_range.mpr hk)]
      constructor <;> intro h v hv
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
    have hnc1 : NonConst (restrictFn coverQ3ConjQ3 0 true) := by
      have hncL := coverFn_restrict_nonConst_of_deg_ge_3 graph_Q3_deg_eq_3 (p := 0) (by decide) true
      have heq : restrictFn coverQ3ConjQ3 0 true = fun env => restrictFn (coverFn graph_Q3) 0 true env && hRight env := by
        funext env; simp [coverQ3ConjQ3, restrictFn, hRight, not_dependsOn_eq (hRight_disj 0 (by omega))]
      rw [heq]
      refine nonConst_conj_of_disjoint (vars := List.range 12) ?_ (fun x hx => hRight_disj x (List.mem_range.mp hx)) hncL hRight_nc
      intro e1 e2 hag; simp only [restrictFn]
      apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
      have hpt : ∀ k < graph_Q3.edges.length, update e1 0 true k = update e2 0 true k := fun k hk => by
        by_cases hk0 : k = 0; simp [update, hk0]; simp [update, hk0, hag k (List.mem_range.mpr hk)]
      constructor <;> intro h v hv
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
    exact ⟨nonConst_of_var_equiv φ hnc0 (hres false), fcLB_of_var_equiv φ h0_e0 (hres false),
           nonConst_of_var_equiv φ hnc1 (hres true), fcLB_of_var_equiv φ h0_e1 (hres true)⟩
  -- Lift to ALL `x < 24` by swapping `0..11 ↔ 12..23`!
  have hall_bounds : ∀ x < 24,
      NonConst (restrictFn coverQ3ConjQ3 x false) ∧
      FcLB (restrictFn coverQ3ConjQ3 x false) 35 ∧
      NonConst (restrictFn coverQ3ConjQ3 x true) ∧
      FcLB (restrictFn coverQ3ConjQ3 x true) 34 := by
    intro x hx
    by_cases hx12 : x < 12
    · exact hleft_bounds x hx12
    · let j := x - 12
      have hj : j < 12 := by omega
      have hxj : x = 12 + j := by omega
      let ψ : Nat → Nat := fun y => if y < 12 then 12 + y else if y < 24 then y - 12 else y
      have hswap : ∀ b env, restrictFn coverQ3ConjQ3 x b (fun y => env (ψ y)) =
          restrictFn coverQ3ConjQ3 j b env := by
        intro b env
        simp only [coverQ3ConjQ3, restrictFn]
        rw [Bool.and_comm]
        congr 1
        · apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
          have hpt : ∀ k < graph_Q3.edges.length,
              update (fun y => env (ψ y)) x b (12 + k) = update env j b k := fun k hk => by
            have hk12 : k < 12 := hk
            by_cases hkj : k = j
            · subst hkj; simp [update, hxj]
            · simp [update, show 12 + k ≠ x by omega, hkj, ψ, show ¬ (12 + k < 12) by omega, show 12 + k < 24 by omega]
          constructor <;> intro h v hv
          · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
          · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
        · apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
          have hpt : ∀ k < graph_Q3.edges.length,
              update (fun y => env (ψ y)) x b k = update env j b (12 + k) := fun k hk => by
            have hk12 : k < 12 := hk
            simp [update, show k ≠ x by omega, show 12 + k ≠ j by omega, ψ, hk12]
          constructor <;> intro h v hv
          · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
          · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
      have ⟨hnc0, hlb0, hnc1, hlb1⟩ := hleft_bounds j hj
      exact ⟨nonConst_of_var_equiv ψ hnc0 (hswap false), fcLB_of_var_equiv ψ hlb0 (hswap false),
             nonConst_of_var_equiv ψ hnc1 (hswap true), fcLB_of_var_equiv ψ hlb1 (hswap true)⟩
  -- No 3 equal 2-variable cofactors for any `p ≠ q < 24`!
  have hQ3_alltrue : coverFn graph_Q3 (fun _ => true) = true := by
    apply (coverFn_iff graph_Q3 _).mpr; intro v hv
    rcases coverFn_exists_incident_avoiding_two (graph_Q3_deg_eq_3 v hv) (j1 := 99) (j2 := 99) with ⟨k, hk, hi, _, _⟩
    exact ⟨k, hk, hi, rfl⟩
  have hno3 : ∀ {p q : Nat}, p < 24 → q < 24 → p ≠ q →
      ∀ a b : Bool,
        ¬ (restrictFn (restrictFn coverQ3ConjQ3 p a) q false = restrictFn (restrictFn coverQ3ConjQ3 p a) q true ∧
           restrictFn (restrictFn coverQ3ConjQ3 p a) q b = restrictFn (restrictFn coverQ3ConjQ3 p (!a)) q b) := by
    intro p q hp hq hpq
    -- First show `f00 ≠ f01`, `f00 ≠ f10`, `f01 ≠ f11` in all 4 quadrant cases!
    have hdiff3 :
        restrictFn (restrictFn coverQ3ConjQ3 p false) q false ≠ restrictFn (restrictFn coverQ3ConjQ3 p false) q true ∧
        restrictFn (restrictFn coverQ3ConjQ3 p false) q false ≠ restrictFn (restrictFn coverQ3ConjQ3 p true) q false ∧
        restrictFn (restrictFn coverQ3ConjQ3 p false) q true ≠ restrictFn (restrictFn coverQ3ConjQ3 p true) q true := by
      have hQ3_dep : ∀ u < 12, ∃ env,
          coverFn graph_Q3 (update env u false) = false ∧ coverFn graph_Q3 (update env u true) = true := by
        intro u hu
        have hnc := coverFn_restrict_nonConst_of_deg_ge_3 graph_Q3_deg_eq_3 (p := u) hu false
        rcases coverFn_cofactors_distinct_of_deg_ge_3 graph_Q3_deg_eq_3 hu (show (if u = 0 then 1 else 0) < 12 by split <;> omega)
          (by split <;> omega) with ⟨_, ⟨env, ha, hb⟩, _⟩
        simp only [restrictFn] at ha hb
        exact ⟨update env (if u = 0 then 1 else 0) false, ha, hb⟩
      have hQ3_sat0 : ∀ u < 12, ∃ env, coverFn graph_Q3 (update env u false) = true := by
        intro u hu
        exact exists_true_of_nonConst (coverFn_restrict_nonConst_of_deg_ge_3 graph_Q3_deg_eq_3 (p := u) hu false)
      have hQ3_sat1 : ∀ u < 12, ∃ env, coverFn graph_Q3 (update env u true) = true := by
        intro u hu
        exact exists_true_of_nonConst (coverFn_restrict_nonConst_of_deg_ge_3 graph_Q3_deg_eq_3 (p := u) hu true)
      by_cases hp12 : p < 12 <;> by_cases hq12 : q < 12
      · -- Both in copy 0: lift witnesses from `coverFn_cofactors_distinct_of_deg_ge_3`, set copy 1 to `true`!
        rcases coverFn_cofactors_distinct_of_deg_ge_3 graph_Q3_deg_eq_3 hp12 hq12 hpq with
          ⟨⟨e1, h1a, h1b⟩, ⟨e2, h2a, h2b⟩, ⟨e3, h3a, h3b⟩⟩
        have hlift : ∀ (e : Nat → Bool) (a b : Bool),
            coverQ3ConjQ3 (update (update (fun i => if i < 12 then e i else true) q b) p a) =
            coverFn graph_Q3 (update (update e q b) p a) := by
          intro e a b
          simp only [coverQ3ConjQ3]
          have hR : coverFn graph_Q3 (fun i => update (update (fun y => if y < 12 then e y else true) q b) p a (12 + i)) = true := by
            have heq : (fun i => update (update (fun y => if y < 12 then e y else true) q b) p a (12 + i)) = fun _ => true := by
              funext i; simp [update, show 12 + i ≠ p by omega, show 12 + i ≠ q by omega, show ¬ (12 + i < 12) by omega]
            rw [heq, hQ3_alltrue]
          have hL : coverFn graph_Q3 (update (update (fun y => if y < 12 then e y else true) q b) p a) =
                    coverFn graph_Q3 (update (update e q b) p a) := by
            apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
            have hpt : ∀ k < graph_Q3.edges.length,
                update (update (fun y => if y < 12 then e y else true) q b) p a k = update (update e q b) p a k := by
              intro k hk; by_cases h1 : k = p <;> by_cases h2 : k = q <;> simp [update, h1, h2, show k < 12 from hk]
            constructor <;> intro h v hv
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
          rw [hL, hR, Bool.and_true]
        refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
        · have h := congrFun heq (fun i => if i < 12 then e1 i else true)
          simp only [restrictFn] at h h1a h1b; rw [hlift, hlift, h1a, h1b] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then e2 i else true)
          simp only [restrictFn] at h h2a h2b; rw [hlift, hlift, h2a, h2b] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then e3 i else true)
          simp only [restrictFn] at h h3a h3b; rw [hlift, hlift, h3a, h3b] at h; cases h
      · -- `p < 12`, `12 ≤ q < 24`: disjoint copies!
        let q' := q - 12
        have hq' : q' < 12 := by omega
        have hqq' : q = 12 + q' := by omega
        rcases hQ3_dep p hp12 with ⟨ep, hp0, hp1⟩
        rcases hQ3_dep q' hq' with ⟨eq_, hq0, hq1⟩
        rcases hQ3_sat0 p hp12 with ⟨sp0, hsp0⟩
        rcases hQ3_sat0 q' hq' with ⟨sq0, hsq0⟩
        rcases hQ3_sat1 q' hq' with ⟨sq1, hsq1⟩
        have heval_mix : ∀ (eL eR : Nat → Bool) (a b : Bool),
            coverQ3ConjQ3 (update (update (fun i => if i < 12 then eL i else eR (i - 12)) q b) p a) =
            (coverFn graph_Q3 (update eL p a) && coverFn graph_Q3 (update eR q' b)) := by
          intro eL eR a b
          simp only [coverQ3ConjQ3]
          congr 1
          · apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
            have hpt : ∀ k < graph_Q3.edges.length,
                update (update (fun i => if i < 12 then eL i else eR (i - 12)) q b) p a k = update eL p a k := by
              intro k hk
              have hk12 : k < 12 := hk
              by_cases hkp : k = p <;> simp [update, hkp, show k ≠ q by omega, hk12]
            constructor <;> intro h v hv
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
          · congr 1; funext k
            by_cases hkq : k = q'
            · subst hkq; simp [update, show 12 + q' ≠ p by omega, hqq']
            · simp [update, show 12 + k ≠ p by omega, show 12 + k ≠ q by omega, show ¬ (12 + k < 12) by omega, hkq]
        refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
        · have h := congrFun heq (fun i => if i < 12 then sp0 i else eq_ (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hsp0, hq0, hq1] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then ep i else sq0 (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hp0, hp1, hsq0] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then ep i else sq1 (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hp0, hp1, hsq1] at h; cases h
      · -- `12 ≤ p < 24`, `q < 12`: symmetric disjoint copies!
        let p' := p - 12
        have hp' : p' < 12 := by omega
        have hpp' : p = 12 + p' := by omega
        rcases hQ3_dep p' hp' with ⟨ep, hp0, hp1⟩
        rcases hQ3_dep q hq12 with ⟨eq_, hq0, hq1⟩
        rcases hQ3_sat0 p' hp' with ⟨sp0, hsp0⟩
        rcases hQ3_sat0 q hq12 with ⟨sq0, hsq0⟩
        rcases hQ3_sat1 q hq12 with ⟨sq1, hsq1⟩
        have heval_mix : ∀ (eL eR : Nat → Bool) (a b : Bool),
            coverQ3ConjQ3 (update (update (fun i => if i < 12 then eL i else eR (i - 12)) q b) p a) =
            (coverFn graph_Q3 (update eL q b) && coverFn graph_Q3 (update eR p' a)) := by
          intro eL eR a b
          simp only [coverQ3ConjQ3]
          congr 1
          · apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
            have hpt : ∀ k < graph_Q3.edges.length,
                update (update (fun i => if i < 12 then eL i else eR (i - 12)) q b) p a k = update eL q b k := by
              intro k hk
              have hk12 : k < 12 := hk
              simp only [update, show k ≠ p by omega, ite_false]
              by_cases hkq : k = q
              · simp [hkq]
              · simp [hkq, hk12]
            constructor <;> intro h v hv
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
            · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
          · congr 1; funext k
            by_cases hkp : k = p'
            · subst hkp; simp [update, hpp']
            · simp [update, show 12 + k ≠ p by omega, show 12 + k ≠ q by omega, show ¬ (12 + k < 12) by omega, hkp]
        refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
        · have h := congrFun heq (fun i => if i < 12 then eq_ i else sp0 (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hq0, hq1, hsp0] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then sq0 i else ep (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hsq0, hp0, hp1] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then sq1 i else ep (i - 12))
          simp only [restrictFn] at h; rw [heval_mix, heval_mix, hsq1, hp0, hp1] at h; cases h
      · -- Both in copy 1 (`12 ≤ p, q < 24`)!
        let p' := p - 12
        let q' := q - 12
        have hp' : p' < 12 := by omega
        have hq' : q' < 12 := by omega
        have hpq' : p' ≠ q' := by omega
        have hpp' : p = 12 + p' := by omega
        have hqq' : q = 12 + q' := by omega
        rcases coverFn_cofactors_distinct_of_deg_ge_3 graph_Q3_deg_eq_3 hp' hq' hpq' with
          ⟨⟨e1, h1a, h1b⟩, ⟨e2, h2a, h2b⟩, ⟨e3, h3a, h3b⟩⟩
        have hlift : ∀ (e : Nat → Bool) (a b : Bool),
            coverQ3ConjQ3 (update (update (fun i => if i < 12 then true else e (i - 12)) q b) p a) =
            coverFn graph_Q3 (update (update e q' b) p' a) := by
          intro e a b
          simp only [coverQ3ConjQ3]
          have hL : coverFn graph_Q3 (update (update (fun i => if i < 12 then true else e (i - 12)) q b) p a) = true := by
            rw [← hQ3_alltrue]; apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
            have hpt : ∀ k < graph_Q3.edges.length,
                update (update (fun i => if i < 12 then true else e (i - 12)) q b) p a k = true := fun k hk => by
              have hk12 : k < 12 := hk
              simp [update, show k ≠ p by omega, show k ≠ q by omega, hk12]
            constructor <;> intro h v hv
            · rcases h v hv with ⟨k, hk, hi, _⟩; exact ⟨k, hk, hi, rfl⟩
            · rcases h v hv with ⟨k, hk, hi, _⟩; exact ⟨k, hk, hi, hpt k hk⟩
          have hR : coverFn graph_Q3 (fun i => update (update (fun y => if y < 12 then true else e (y - 12)) q b) p a (12 + i)) =
                    coverFn graph_Q3 (update (update e q' b) p' a) := by
            congr 1; funext k
            by_cases hkp : k = p'
            · subst hkp; simp [update, hpp']
            · by_cases hkq : k = q'
              · subst hkq; simp [update, show 12 + q' ≠ p by omega, hqq', hkp]
              · simp [update, show 12 + k ≠ p by omega, show 12 + k ≠ q by omega, show ¬ (12 + k < 12) by omega, hkp, hkq]
          rw [hL, hR, Bool.true_and]
        refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
        · have h := congrFun heq (fun i => if i < 12 then true else e1 (i - 12))
          simp only [restrictFn] at h h1a h1b; rw [hlift, hlift, h1a, h1b] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then true else e2 (i - 12))
          simp only [restrictFn] at h h2a h2b; rw [hlift, hlift, h2a, h2b] at h; cases h
        · have h := congrFun heq (fun i => if i < 12 then true else e3 (i - 12))
          simp only [restrictFn] at h h3a h3b; rw [hlift, hlift, h3a, h3b] at h; cases h
    intro a b ⟨h1, h2⟩
    cases a <;> cases b <;> simp at h1 h2
    · exact hdiff3.1 h1
    · exact hdiff3.1 h1
    · exact hdiff3.2.1 h2.symm
    · exact hdiff3.2.2 h2.symm
  -- Final assembly via `lemma_P2_general` + `lemma_P4_both`!
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    rcases coverFn_cofactors_distinct_of_deg_ge_3 graph_Q3_deg_eq_3 (p := 0) (q := 1) (by decide) (by decide) (by decide)
      with ⟨⟨e1, h1a, h1b⟩, ⟨e2, h2a, h2b⟩, _⟩
    have hlift_1 : ∀ (e : Nat → Bool) (x : Nat) (b : Bool), x < 12 →
        coverQ3ConjQ3 (update (fun i => if i < 12 then e i else true) x b) =
        coverFn graph_Q3 (update e x b) := by
      intro e x b hx
      simp only [coverQ3ConjQ3]
      have hR : coverFn graph_Q3 (fun i => update (fun y => if y < 12 then e y else true) x b (12 + i)) = true := by
        have heq : (fun i => update (fun y => if y < 12 then e y else true) x b (12 + i)) = fun _ => true := by
          funext i; simp [update, show 12 + i ≠ x by omega, show ¬ (12 + i < 12) by omega]
        rw [heq, hQ3_alltrue]
      have hL : coverFn graph_Q3 (update (fun y => if y < 12 then e y else true) x b) =
                coverFn graph_Q3 (update e x b) := by
        apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
        have hpt : ∀ k < graph_Q3.edges.length,
            update (fun y => if y < 12 then e y else true) x b k = update e x b k := by
          intro k hk; by_cases hkx : k = x <;> simp [update, hkx, show k < 12 from hk]
        constructor <;> intro h v hv
        · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
        · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
      rw [hL, hR, Bool.and_true]
    have hd0 : DependsOn coverQ3ConjQ3 0 := by
      simp only [restrictFn] at h2a h2b
      refine ⟨fun i => if i < 12 then update e2 1 false i else true, ?_⟩
      rw [hlift_1 _ 0 false (by decide), hlift_1 _ 0 true (by decide), h2a, h2b]; decide
    have hd1 : DependsOn coverQ3ConjQ3 1 := by
      simp only [restrictFn] at h1a h1b
      refine ⟨fun i => if i < 12 then update e1 0 false i else true, ?_⟩
      rw [hlift_1 _ 1 false (by decide), hlift_1 _ 1 true (by decide),
          update_comm e1 (by decide : 0 ≠ 1) false false,
          update_comm e1 (by decide : 0 ≠ 1) false true, h1a, h1b]; decide
    have hess := ess_rule (f := coverQ3ConjQ3) (vars := [0, 1]) (by decide)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hd0; exact hd1)
    have := hess C hmin.1 hmin.2.1; simp at this; omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hnot_ge : ∀ x, 24 ≤ x → ¬ DependsOn coverQ3ConjQ3 x := by
    intro x hx ⟨env, hne⟩; apply hne
    simp only [coverQ3ConjQ3]
    have h1 : coverFn graph_Q3 (update env x false) = coverFn graph_Q3 (update env x true) := by
      have hnd := coverFn_not_dependsOn_ge graph_Q3 (x := x) (by simp [graph_Q3, mkFinGraph]; omega)
      rw [not_dependsOn_eq hnd, not_dependsOn_eq hnd]
    have h2 : coverFn graph_Q3 (fun i => update env x false (12 + i)) =
              coverFn graph_Q3 (fun i => update env x true (12 + i)) := by
      apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
      have hpt : ∀ k < graph_Q3.edges.length,
          update env x false (12 + k) = update env x true (12 + k) := fun k hk => by
        have : k < 12 := hk; simp [update, show 12 + k ≠ x by omega]
      constructor <;> intro h v hv
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
      · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
    rw [h1, h2]
  have hp_lt : p < 24 := Classical.byContradiction fun hge =>
    hnot_ge p (by omega) (min_var_in_gate_essential hmin hpos (Or.inl hlp))
  have hq_lt : q < 24 := Classical.byContradiction fun hge =>
    hnot_ge q (by omega) (min_var_in_gate_essential hmin hpos (Or.inr hrq))
  have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) (hno3 hp_lt hq_lt hpq)
  rcases hfo with hfop | hfoq
  · have ⟨hnc0, hlb0, hnc1, hlb1⟩ := hall_bounds p hp_lt
    exact lemma_P4_both hmin hsz hpos hpq (Or.inl hlp) (Or.inr hrq) hfop hnc0 hnc1 (Or.inl ⟨hlb0, hlb1⟩)
  · have ⟨hnc0, hlb0, hnc1, hlb1⟩ := hall_bounds q hq_lt
    exact lemma_P4_both hmin hsz hpos hpq.symm (Or.inr hrq) (Or.inl hlp) hfoq hnc0 hnc1 (Or.inl ⟨hlb0, hlb1⟩)

/-! ## Section 4: The 4-Cube `graph_Q4` & `B(COVER(Q_4)) ≥ 47` -/

/-- The 4-dimensional hypercube `Q_4` (16 vertices `0..15`, 32 edges):
    - Edges `0..11`: lower 3-cube `Q_3` on `0..7`
    - Edges `12..23`: upper 3-cube `Q_3` on `8..15`
    - Edges `24..31`: crossing edges `(i, i + 8)` for `i = 0..7`. -/
def graph_Q4 : FinGraph :=
  mkFinGraph 16
    [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7),
     (8, 9), (8, 10), (8, 12), (9, 11), (9, 13), (10, 11), (10, 14), (11, 15), (12, 13), (12, 14), (13, 15), (14, 15),
     (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)]
    rfl

theorem graph_Q4_deg_ge_4 : ∀ v < graph_Q4.n, 4 ≤ graph_Q4.deg v := by
  have hall : (List.range 16).all (fun v => Nat.ble 4 (graph_Q4.deg v)) = true := rfl
  intro v hv
  exact le_of_ble (List.all_eq_true.mp hall v (List.mem_range.mpr hv))

theorem check_all_q4_autos :
    (List.range 32).all (fun j =>
      let (vf, vb, ef, eb) := mkCubeAuto graph_Q4 3 j
      checkGraphIso graph_Q4 graph_Q4 vf vb ef eb && (ef.getD j 0 == 24)) = true := rfl

def q4AutoToEdge24 (j : Nat) (hj : j < 32) :
    Σ' (iso : GraphIso graph_Q4 graph_Q4), iso.efwd j = 24 := by
  have h := List.all_eq_true.mp check_all_q4_autos j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨graphIso_of_check h.1, h.2⟩

/-- Helper: checking `Q_4` edge incidences relative to `Q_3` for edges `0..11`, `12..23`, `24..31`. -/
theorem graph_Q4_pin_crossing_eq_Q3_conj (env : Nat → Bool) :
    restrictFalseList (restrictFn (coverFn graph_Q4) 24 false) [25, 26, 27, 28, 29, 30, 31] env =
    coverQ3ConjQ3 env := by
  rw [restrictFalseList_eval]
  simp only [restrictFn, coverQ3ConjQ3]
  -- Both sides evaluate 16 clauses on `0..23` (crossing edges `24..31` are all `false`).
  have hcheck_low : ∀ v < 8,
      (incidentEdgeIdxs graph_Q4.edges v).filter (fun j => j < 24) = incidentEdgeIdxs graph_Q3.edges v := by
    have hall : (List.range 8).all (fun v =>
      (incidentEdgeIdxs graph_Q4.edges v).filter (fun j => j < 24) == incidentEdgeIdxs graph_Q3.edges v) = true := rfl
    intro v hv
    exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_range.mpr hv))
  have hcheck_high : ∀ v < 8,
      (incidentEdgeIdxs graph_Q4.edges (8 + v)).filter (fun j => j < 24) =
      (incidentEdgeIdxs graph_Q3.edges v).map (fun j => 12 + j) := by
    have hall : (List.range 8).all (fun v =>
      (incidentEdgeIdxs graph_Q4.edges (8 + v)).filter (fun j => j < 24) ==
      (incidentEdgeIdxs graph_Q3.edges v).map (fun j => 12 + j)) = true := rfl
    intro v hv
    exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_range.mpr hv))
  have he'_lt : ∀ j < 24, update (fun y => if y ∈ [25, 26, 27, 28, 29, 30, 31] then false else env y) 24 false j = env j :=
    fun j hj => by
      simp only [update, show j ≠ 24 by omega, ite_false]
      have hnot : j ∉ [25, 26, 27, 28, 29, 30, 31] := by simp; omega
      simp [hnot]
  have he'_ge : ∀ j, 24 ≤ j → j < 32 →
      update (fun y => if y ∈ [25, 26, 27, 28, 29, 30, 31] then false else env y) 24 false j = false :=
    fun j hj1 hj2 => by
      by_cases hj24 : j = 24
      · subst hj24; simp [update]
      · have hmem : j ∈ [25, 26, 27, 28, 29, 30, 31] := by simp; omega
        simp only [update, hj24, ite_false, hmem, ite_true]
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff, Bool.and_eq_true, coverFn_iff, coverFn_iff]
  constructor
  · intro h
    constructor
    · intro v hv
      have hv8 : v < 8 := hv
      rcases h v (by simp [graph_Q4, mkFinGraph]; omega) with ⟨j, hj, hinc, hje⟩
      have hj24 : j < 24 := by
        apply Classical.byContradiction; intro hge
        have hj32 : j < 32 := hj
        rw [he'_ge j (by omega) hj32] at hje; cases hje
      have hmem_f : j ∈ (incidentEdgeIdxs graph_Q4.edges v).filter (fun k => k < 24) :=
        List.mem_filter.mpr ⟨(mem_incidentEdgeIdxs_iff graph_Q4.edges v j).mpr ⟨hj, hinc⟩, decide_eq_true hj24⟩
      rw [hcheck_low v hv8] at hmem_f
      rcases (mem_incidentEdgeIdxs_iff graph_Q3.edges v j).mp hmem_f with ⟨hj3, hi3⟩
      exact ⟨j, hj3, hi3, by rw [← he'_lt j hj24]; exact hje⟩
    · intro v hv
      have hv8 : v < 8 := hv
      rcases h (8 + v) (by simp [graph_Q4, mkFinGraph]; omega) with ⟨j, hj, hinc, hje⟩
      have hj24 : j < 24 := by
        apply Classical.byContradiction; intro hge
        have hj32 : j < 32 := hj
        rw [he'_ge j (by omega) hj32] at hje; cases hje
      have hmem_f : j ∈ (incidentEdgeIdxs graph_Q4.edges (8 + v)).filter (fun k => k < 24) :=
        List.mem_filter.mpr ⟨(mem_incidentEdgeIdxs_iff graph_Q4.edges (8 + v) j).mpr ⟨hj, hinc⟩, decide_eq_true hj24⟩
      rw [hcheck_high v hv8] at hmem_f
      rcases List.mem_map.mp hmem_f with ⟨k, hk_mem, rfl⟩
      rcases (mem_incidentEdgeIdxs_iff graph_Q3.edges v k).mp hk_mem with ⟨hk3, hi3⟩
      exact ⟨k, hk3, hi3, by rw [← he'_lt (12 + k) hj24]; exact hje⟩
  · rintro ⟨hL, hR⟩ v hv
    by_cases hv8 : v < 8
    · rcases hL v hv8 with ⟨j, hj, hi, hje⟩
      have hmem : j ∈ (incidentEdgeIdxs graph_Q4.edges v).filter (fun k => k < 24) := by
        rw [hcheck_low v hv8]; exact (mem_incidentEdgeIdxs_iff graph_Q3.edges v j).mpr ⟨hj, hi⟩
      rcases List.mem_filter.mp hmem with ⟨hm4, hlt24⟩
      rcases (mem_incidentEdgeIdxs_iff graph_Q4.edges v j).mp hm4 with ⟨hj4, hi4⟩
      exact ⟨j, hj4, hi4, by rw [he'_lt j (decide_eq_true_eq.mp hlt24)]; exact hje⟩
    · have hv' : v - 8 < 8 := by simp [graph_Q4, mkFinGraph] at hv; omega
      rcases hR (v - 8) hv' with ⟨k, hk, hi, hke⟩
      have hv_eq : 8 + (v - 8) = v := by omega
      have hmem : 12 + k ∈ (incidentEdgeIdxs graph_Q4.edges v).filter (fun j => j < 24) := by
        rw [← hv_eq, hcheck_high (v - 8) hv']
        exact List.mem_map_of_mem ((mem_incidentEdgeIdxs_iff graph_Q3.edges (v - 8) k).mpr ⟨hk, hi⟩)
      rcases List.mem_filter.mp hmem with ⟨hm4, hlt24⟩
      rcases (mem_incidentEdgeIdxs_iff graph_Q4.edges v (12 + k)).mp hm4 with ⟨hj4, hi4⟩
      exact ⟨12 + k, hj4, hi4, by rw [he'_lt (12 + k) (decide_eq_true_eq.mp hlt24)]; exact hke⟩

/-- **Phase-3 Corollary 2 (`B(COVER(Q_4)) ≥ 47`):**
    Pinning 7 of the 8 crossing edges of `Q_4` leaves `COVER(Q_3) ∧ COVER(Q_3)` (`≥ 38`),
    giving `B(COVER(Q_4)|_{e = 0}) ≥ 45` for every edge `e` (by `Q_4` edge-transitivity),
    and `coverFn_no_three_equal_of_deg_ge_3` + `lemma_P2_general` + `no_fo2_of_restrict_N_sub_2`
    immediately yields `B(COVER(Q_4)) ≥ 47`! -/
theorem B_COVER_Q4_ge_47 : FcLB (coverFn graph_Q4) 47 := by
  -- Step 1: `B(COVER(Q_4)|_{e_{24} = 0}) ≥ 45` via 7-step `pin1_false_list` on `[25..31]`!
  have h24_lb : FcLB (restrictFn (coverFn graph_Q4) 24 false) 45 := by
    have h := pin1_false_list [25, 26, 27, 28, 29, 30, 31] (restrictFn (coverFn graph_Q4) 24 false) 38 ?_ ?_ ?_
    · simpa using h
    · -- Each `x ∈ [25..31]` is essential in `restrictFalseList (coverFn Q_4|_{24=0}) pre`:
      intro pre suf x hsplit
      have hx_mem : x ∈ [25, 26, 27, 28, 29, 30, 31] := by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hx_not_pre : x ∉ pre := by
        have hnd : ([25, 26, 27, 28, 29, 30, 31] : List Nat).Nodup := by decide
        rw [hsplit, List.nodup_append] at hnd
        intro hm; exact hnd.2.2 x hm x (List.mem_cons_self ..) rfl
      have hx_lt : x < 32 := by simp at hx_mem; omega
      have hx_ge : 25 ≤ x := by simp at hx_mem; omega
      -- Vertex `u := x - 24 < 8` has incident edges: 3 edges in `0..11` plus crossing edge `x = 24 + u`!
      let u := x - 24
      have hu : u < 8 := by omega
      -- Witness `env`: set the 3 `Q_3`-edges at `u` to `false`, all other edges `< 24` to `true`, all `≥ 24` to `false`!
      let env : Nat → Bool := fun j => (j < 24) && !(incidentEdgeIdxs graph_Q4.edges u).contains j
      have hx_inc_u : edgeIncident (graph_Q4.edges[x]'(by simp [graph_Q4, mkFinGraph]; omega)) u = true := by
        have hall : (List.range 8).all (fun i =>
            edgeIncident (graph_Q4.edges.getD (24 + i) (0, 0)) i) = true := rfl
        have h1 := List.all_eq_true.mp hall u (List.mem_range.mpr hu)
        have hx_eq : 24 + u = x := by omega
        rw [hx_eq, getD_eq_getElem graph_Q4.edges x (0, 0) (by simp [graph_Q4, mkFinGraph]; omega)] at h1
        exact h1
      refine ⟨env, ?_⟩
      rw [restrictFalseList_eval, restrictFalseList_eval]
      simp only [restrictFn]
      have hf : coverFn graph_Q4 (update (fun y => if y ∈ pre then false else update env x false y) 24 false) = false := by
        cases hc : coverFn graph_Q4 (update (fun y => if y ∈ pre then false else update env x false y) 24 false)
        · rfl
        · exfalso
          rcases (coverFn_iff graph_Q4 _).mp hc u (by simp [graph_Q4, mkFinGraph]; omega) with ⟨j, hj, hinc, hje⟩
          by_cases hj24 : j = 24
          · subst hj24; simp [update] at hje
          · by_cases hjp : j ∈ pre
            · simp [update, hj24, hjp] at hje
            · by_cases hjx : j = x
              · subst hjx; simp [update, hj24, hjp] at hje
              · have hmem : j ∈ incidentEdgeIdxs graph_Q4.edges u := (mem_incidentEdgeIdxs_iff graph_Q4.edges u j).mpr ⟨hj, hinc⟩
                simp [update, env, hj24, hjp, hjx, hmem] at hje
      have ht : coverFn graph_Q4 (update (fun y => if y ∈ pre then false else update env x true y) 24 false) = true := by
        apply (coverFn_iff graph_Q4 _).mpr
        intro w hw
        by_cases hwu : w = u
        · subst hwu
          refine ⟨x, by simp [graph_Q4, mkFinGraph]; omega, hx_inc_u, ?_⟩
          simp [update, show x ≠ 24 by omega, hx_not_pre]
        · -- Every `w ≠ u` (`w < 16`) has at least one edge `k < 24` incident to `w` and NOT incident to `u`!
          have hex_k : ∃ (k : Nat) (hk : k < graph_Q4.edges.length),
              k < 24 ∧ edgeIncident graph_Q4.edges[k] w = true ∧ edgeIncident graph_Q4.edges[k] u = false := by
            have hall : (List.range 8).all (fun u0 =>
              (List.range 16).all (fun w0 =>
                (w0 == u0) ||
                (incidentEdgeIdxs graph_Q4.edges w0).any (fun k =>
                  (k < 24) && !edgeIncident (graph_Q4.edges.getD k (0, 0)) u0))) = true := rfl
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall u (List.mem_range.mpr hu)) w (List.mem_range.mpr hw)
            simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                       Bool.not_eq_true'] at h1
            rcases h1 with heq | ⟨k, hk_mem, hk24, hnotu⟩
            · exact (hwu heq).elim
            · rcases (mem_incidentEdgeIdxs_iff graph_Q4.edges w k).mp hk_mem with ⟨hk, hkw⟩
              rw [getD_eq_getElem graph_Q4.edges k (0, 0) hk] at hnotu
              exact ⟨k, hk, hk24, hkw, hnotu⟩
          rcases hex_k with ⟨k, hk, hk24, hkw, hnotu⟩
          have hk_not_pre : k ∉ pre := by
            intro hm
            have : k ∈ [25, 26, 27, 28, 29, 30, 31] := by rw [hsplit]; exact List.mem_append_left _ hm
            simp at this; omega
          have hk_not_u : k ∉ incidentEdgeIdxs graph_Q4.edges u := by
            intro hm; rcases (mem_incidentEdgeIdxs_iff graph_Q4.edges u k).mp hm with ⟨_, hi⟩
            rw [hnotu] at hi; cases hi
          exact ⟨k, hk, hkw, by simp [update, env, show k ≠ 24 by omega, hk_not_pre, show k ≠ x by omega, hk24, hk_not_u]⟩
      rw [hf, ht]; decide
    · -- `NonConst` of `restrictFalseList ...` = `coverQ3ConjQ3`
      intro _
      have heq : restrictFalseList (restrictFn (coverFn graph_Q4) 24 false) [25, 26, 27, 28, 29, 30, 31] = coverQ3ConjQ3 :=
        funext graph_Q4_pin_crossing_eq_Q3_conj
      rw [heq]
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      have h0 : coverQ3ConjQ3 (fun _ => false) = false := by
        cases hc : coverFn graph_Q3 (fun _ => false)
        · simp [coverQ3ConjQ3, hc]
        · rcases (coverFn_iff graph_Q3 _).mp hc 0 (by decide) with ⟨_, _, _, h1⟩; cases h1
      have h1 : coverQ3ConjQ3 (fun _ => true) = true := by
        have ht : coverFn graph_Q3 (fun _ => true) = true := by
          apply (coverFn_iff graph_Q3 _).mpr; intro v hv
          rcases coverFn_exists_incident_avoiding_two (graph_Q3_deg_eq_3 v hv) (j1 := 99) (j2 := 99) with ⟨k, hk, hi, _, _⟩
          exact ⟨k, hk, hi, rfl⟩
        simp [coverQ3ConjQ3, ht]
      rw [h0, h1]; decide
    · exact fcLB_of_eq B_COVER_Q3_conj_Q3_ge_38 (fun env => (graph_Q4_pin_crossing_eq_Q3_conj env).symm)
  -- Step 2: Lift `h24_lb` to EVERY edge `j < 32` via `q4AutoToEdge24`!
  have hall_edge_lb : ∀ j < 32, FcLB (restrictFn (coverFn graph_Q4) j false) 45 := by
    intro j hj
    rcases q4AutoToEdge24 j hj with ⟨iso, hiso_j⟩
    apply fcLB_of_var_equiv iso.efwd h24_lb
    intro env
    simp only [restrictFn]
    rw [← coverFn_of_graphIso_eval (graphIso_symm iso) (update env 24 false)]
    apply Bool.eq_iff_iff.mpr; rw [coverFn_iff, coverFn_iff]
    have hpt : ∀ k < graph_Q4.edges.length,
        update (fun y => env (iso.efwd y)) j false k = update env 24 false ((graphIso_symm iso).ebwd k) := by
      intro k hk
      change update (fun y => env (iso.efwd y)) j false k = update env 24 false (iso.efwd k)
      by_cases hkj : k = j
      · subst hkj; simp [update, hiso_j]
      · have hne24 : iso.efwd k ≠ 24 := by
          intro heq
          have := congrArg iso.ebwd heq
          rw [iso.e_left k hk, ← hiso_j, iso.e_left j hj] at this
          exact hkj this
        simp [update, hkj, hne24]
    constructor <;> intro h v hv
    · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, hpt k hk ▸ he⟩
    · rcases h v hv with ⟨k, hk, hi, he⟩; exact ⟨k, hk, hi, (hpt k hk).symm ▸ he⟩
  -- Step 3: Kill any `< 47` circuit via `lemma_P2_general` + `no_fo2_of_restrict_N_sub_2`!
  have hdeg3 : ∀ v < graph_Q4.n, 3 ≤ graph_Q4.deg v := fun v hv => by have := graph_Q4_deg_ge_4 v hv; omega
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    rcases coverFn_cofactors_distinct_of_deg_ge_3 hdeg3 (p := 0) (q := 1) (by decide) (by decide) (by decide)
      with ⟨⟨e1, h1a, h1b⟩, ⟨e2, h2a, h2b⟩, _⟩
    have hd0 : DependsOn (coverFn graph_Q4) 0 := by
      simp only [restrictFn] at h2a h2b; exact ⟨update e2 1 false, by rw [h2a, h2b]; decide⟩
    have hd1 : DependsOn (coverFn graph_Q4) 1 := by
      simp only [restrictFn] at h1a h1b
      refine ⟨update e1 0 false, ?_⟩
      rw [update_comm e1 (by decide : 0 ≠ 1) false false,
          update_comm e1 (by decide : 0 ≠ 1) false true, h1a, h1b]
      decide
    have hess := ess_rule (f := coverFn graph_Q4) (vars := [0, 1]) (by decide)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hd0; exact hd1)
    have := hess C hmin.1 hmin.2.1; simp at this; omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hp_lt : p < 32 := Classical.byContradiction fun hge =>
    coverFn_not_dependsOn_ge graph_Q4 (by simp [graph_Q4, mkFinGraph]; omega)
      (min_var_in_gate_essential hmin hpos (Or.inl hlp))
  have hq_lt : q < 32 := Classical.byContradiction fun hge =>
    coverFn_not_dependsOn_ge graph_Q4 (by simp [graph_Q4, mkFinGraph]; omega)
      (min_var_in_gate_essential hmin hpos (Or.inr hrq))
  have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq)
    (coverFn_no_three_equal_of_deg_ge_3 hdeg3 hp_lt hq_lt hpq)
  rcases hfo with hfop | hfoq
  · exact no_fo2_of_restrict_N_sub_2 hmin hsz
      (coverFn_restrict_nonConst_of_deg_ge_3 hdeg3 hp_lt false) (hall_edge_lb p hp_lt) hfop
  · exact no_fo2_of_restrict_N_sub_2 hmin hsz
      (coverFn_restrict_nonConst_of_deg_ge_3 hdeg3 hq_lt false) (hall_edge_lb q hq_lt) hfoq

end FcKernel
