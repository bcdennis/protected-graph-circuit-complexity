/-
  FcKernel/Certs/P6C_MonRules.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) shared rule library for:
    1. Complete Monotone (`MonLB`) circuit lower-bound rules:
       - `monLB_zero`, `monLB_mono`, `monLB_of_var_map`, `exists_min_mon_circuit`
       - `mon_pin1_rule`, `mon_split2_rule`, `mon_disjoint_ess_conj_lb`, `mon_f1_xess_pair_rule`
       - `MonFirstGateKill`, `mon_first_gate_rule` (covering ALL 9 monotone first-gate kill modes:
         `CTRL_X`, `CTRL_Y`, `NCTRL_X`, `NCTRL_Y`, `SPLIT_POL_X`, `SPLIT_POL_Y`,
         `PAIR_XY`, `MON_DICHOT_5` both sides, and `MON_OR_UNIT_PIVOT`)
    2. Pure-kernel CNF term-mode wrappers (`rfl`-discharged) for both `FcLB` and `MonLB`:
       - Variable relabeling (`p6c_fc_relabel`, `p6c_mon_relabel`)
       - `BASE_E2_COLLAPSE` (`p6c_fc_e2_collapse`, `p6c_mon_e2_collapse`)
       - `REDUCE_RO_COMP` (`p6c_fc_ro_comp`, `p6c_mon_ro_comp`)
       - `F1_XESS_PAIR` (`p6c_mon_f1_xess_pair`)
       - `FIRST_GATE` monotone wrappers (`p6c_mon_first_gate`, `mfg_*`)
-/

import FcKernel.R5_MonOrUnitPivot
import FcKernel.R5_Cascade
import FcKernel.R34_E2Collapse

namespace FcKernel.P6C

open Classical FcKernel

/-! ============================================================================
    SECTION 1: Core Monotone Circuit Lower-Bound Combinators & Minimality
    ============================================================================ -/

theorem monLB_zero {α : Type} (f : BoolFn α) : MonLB f 0 :=
  fun _ _ _ _ => Nat.zero_le _

theorem monLB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : MonLB f n) (hmn : m ≤ n) :
    MonLB f m :=
  fun C hwf hmon hev => Nat.le_trans hmn (h C hwf hmon hev)

theorem mapCircuit_mon {α β : Type} (ψ : β → α) {C : Circuit β} (hmon : C.IsMonotone) :
    (mapCircuit ψ C).IsMonotone := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have ⟨hl, hr⟩ := hmon.1 i hi
    exact ⟨hl, hr⟩
  · exact hmon.2

theorem monLB_of_var_map {α β : Type} {f : BoolFn α} {g : BoolFn β} {k : Nat}
    (ψ : β → α) (heq : ∀ env, g (fun b => env (ψ b)) = f env) (hlb : MonLB f k) :
    MonLB g k := by
  intro C hwf hmon hev
  let D := mapCircuit ψ C
  have hDwf : D.WellFormed := mapCircuit_wf ψ hwf
  have hDmon : D.IsMonotone := mapCircuit_mon ψ hmon
  have hDev : D.eval = f := by
    funext env
    rw [mapCircuit_eval ψ hwf env, hev, heq env]
  exact hlb D hDwf hDmon hDev

theorem exists_min_mon_circuit {α : Type} {f : BoolFn α} {n : Nat} (h : ¬ MonLB f n) :
    ∃ C : Circuit α, IsMinMonCircuit C f ∧ C.size < n := by
  have hex : ∃ s, s < n ∧ ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size = s := by
    apply Classical.byContradiction
    intro hno
    apply h
    intro C hwf hmon hev
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨C.size, by omega, C, hwf, hmon, hev, rfl⟩
  have hmin_aux : ∀ k, (∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size = k) →
      ∃ m ≤ k, (∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size = m) ∧
        ∀ s < m, ¬ ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size = s := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      by_cases hlt : ∃ s < k, ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size = s
      · rcases hlt with ⟨s, hsk, hs⟩
        rcases ih s hsk hs with ⟨m, hms, hm, hmin⟩
        exact ⟨m, Nat.le_trans hms (Nat.le_of_lt hsk), hm, hmin⟩
      · exact ⟨k, Nat.le_refl k, hk, fun s hsk hs => hlt ⟨s, hsk, hs⟩⟩
  rcases hex with ⟨k, hkn, hk⟩
  rcases hmin_aux k hk with ⟨m, hmk, ⟨C, hwf, hmon, hev, hsz⟩, hmin⟩
  refine ⟨C, ⟨hwf, hmon, hev, fun C' hwf' hmon' hev' => ?_⟩, by omega⟩
  apply Classical.byContradiction
  intro hlt
  exact hmin C'.size (by omega) ⟨C', hwf', hmon', hev', rfl⟩

theorem mon_min_out_is_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size) :
    ∃ o < C.size, C.out.wire = .gate o := by
  have hwf2 := hmin.1.2
  cases ho : C.out.wire with
  | gate o => rw [ho] at hwf2; exact ⟨o, hwf2, rfl⟩
  | const b =>
    let C0 : Circuit α := ⟨0, C.gate, C.out⟩
    have hwf0 : C0.WellFormed := ⟨fun i hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
    have hmon0 : C0.IsMonotone := ⟨fun i hi => by simp only [C0] at hi; omega, hmin.2.1.2⟩
    have hev0 : C0.eval = f := by
      funext env; rw [← hmin.2.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0]
    have hle := hmin.2.2.2 C0 hwf0 hmon0 hev0
    simp only [C0] at hle; omega
  | var y =>
    exact (mon_min_out_ne_var hmin hpos y ho).elim

theorem mon_ctrlOfWire_eq {α : Type} [DecidableEq α] {C : Circuit α} (hmon : C.IsMonotone)
    {i : Nat} (hi : i < C.size) (w : Wire α) :
    (C.gate i).ctrlOfWire w = (C.gate i).op.ctrlVal := by
  have ⟨hln, hrn⟩ := hmon.1 i hi
  unfold Gate.ctrlOfWire ctrlOfLit
  split <;> simp [hln, hrn]

/-! ============================================================================
    SECTION 2: Monotone `PIN_1`, `SPLIT_2`, `REDUCE_RO_COMP`, `F1_XESS_PAIR`
    ============================================================================ -/

theorem mon_pin1_rule {α : Type} [DecidableEq α] {f : BoolFn α} {v : α} {val : Bool} {need : Nat}
    (hdep : DependsOn f v) (hnc : NonConst (restrictFn f v val))
    (hlb : MonLB (restrictFn f v val) (need - 1)) :
    MonLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_mon_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.2.1 hdep ⟨val, hnc⟩ with ⟨g, hg, huse⟩
  have hfo := fanout_pos_of_uses hg huse
  have hwc := mon_master_wire_count_lb hmin (assign1 v val)
    (by rw [restrictPartial_assign1]; exact hnc)
    [v] (nodup_singleton v)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

theorem mon_split2_rule {α : Type} [DecidableEq α] {f : BoolFn α} {v : α} {need : Nat}
    (hdep : DependsOn f v)
    (hnc0 : NonConst (restrictFn f v false)) (hnc1 : NonConst (restrictFn f v true))
    (hlb0 : MonLB (restrictFn f v false) (need - 2))
    (hlb1 : MonLB (restrictFn f v true) (need - 2)) :
    MonLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_mon_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.2.1 hdep ⟨false, hnc0⟩ with ⟨g, hg, huse⟩
  have hfo := fanout_pos_of_uses hg huse
  let a := (C.gate g).op.ctrlVal
  have hlb_a : MonLB (restrictFn f v a) (need - 2) := by cases a <;> assumption
  have hnc_a : NonConst (restrictFn f v a) := by cases a <;> assumption
  have hcg : constUnder C (assign1 v a) g = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 v a) hg huse
      (by rw [mon_ctrlOfWire_eq hmin.2.1 hg]; simp [assign1, a])
  rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨k, hk, hck, hmin_k⟩
  have hsl := mon_min_constUnder_slack_pos_assign1 hmin v a hk hmin_k
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C (assign1 v a) u then slackUnder C (assign1 v a) u else 0) hk
  simp only [hck, ite_true] at hsum
  have hwc := mon_master_wire_count_lb hmin (assign1 v a)
    (by rw [restrictPartial_assign1]; exact hnc_a)
    [v] (nodup_singleton v)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_a)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

theorem mon_disjoint_ess_conj_lb {α : Type} [DecidableEq α]
    {f h : BoolFn α} {vars : List α} {B_h : Nat}
    (hnd : vars.Nodup)
    (hess : ∀ x ∈ vars, DependsOn f x)
    (hsupp : ∀ e1 e2, (∀ x ∈ vars, e1 x = e2 x) → f e1 = f e2)
    (hfsat : ∃ a, f a = true)
    (hnc_h : NonConst h)
    (hdisj : ∀ x ∈ vars, ¬ DependsOn h x)
    (hlb_h : MonLB h B_h) :
    MonLB (fun env => f env && h env) (B_h + vars.length) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_mon_circuit hnot with ⟨C, hmin, hsz⟩
  rcases hfsat with ⟨a, ha⟩
  let σ := assignVars vars a
  have hres : restrictPartial (fun env => f env && h env) σ = h :=
    restrictPartial_conj_assignVars hsupp hdisj ha
  have hfo : ∀ x ∈ vars, 1 ≤ fanout C (.var x) := by
    intro x hx
    have hdep := dependsOn_conj_left hsupp hdisj hnc_h hx (hess x hx)
    have hnc := nonConst_restrict_conj_left hsupp hdisj hnc_h ha hx
    rcases essential_var_in_gate hmin.1 hmin.2.2.1 hdep ⟨a x, hnc⟩ with ⟨g, hg, huse⟩
    exact fanout_pos_of_uses hg huse
  have hsum := list_sum_ge_len vars (fun x => fanout C (.var x)) hfo
  have hwc := mon_master_wire_count_lb hmin σ (by rw [hres]; exact hnc_h)
    vars hnd (fun x hx => by simp [σ, assignVars, hx]) (by rw [hres]; exact hlb_h)
  omega

theorem mon_fanout1_of_restrict_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {need : Nat} (hsz : C.size < need)
    {v : α} {a : Bool}
    (hdep : DependsOn f v)
    (hnc : NonConst (restrictFn f v (!a)))
    (hlb : MonLB (restrictFn f v (!a)) (need - 2)) :
    ∃ g < C.size,
      fanout C (.var v) = 1 ∧
      C.out.wire ≠ .var v ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a := by
  rcases essential_var_in_gate hmin.1 hmin.2.2.1 hdep ⟨!a, hnc⟩ with ⟨g, hg, huse⟩
  have hfo_ge1 : 1 ≤ fanout C (.var v) := fanout_pos_of_uses hg huse
  have hwc := mon_master_wire_count_lb hmin (assign1 v (!a))
    (by rw [restrictPartial_assign1]; exact hnc)
    [v] (nodup_singleton v)
    (fun y hy => by simp at hy; subst hy; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo1 : fanout C (.var v) = 1 := by omega
  have hno_out : C.out.wire ≠ .var v := mon_min_out_ne_var hmin (by omega) v
  have hctrl : (C.gate g).ctrlOfWire (.var v) = a := by
    apply Classical.byContradiction
    intro hne
    have hca : (C.gate g).ctrlOfWire (.var v) = !a := by
      cases h : (C.gate g).ctrlOfWire (.var v) <;> cases a <;> simp_all
    have hcg : constUnder C (assign1 v (!a)) g = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 v (!a)) hg huse (by simp [assign1, hca])
    rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨k, hk, hck, hmin_k⟩
    have hsl := mon_min_constUnder_slack_pos_assign1 hmin v (!a) hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 v (!a)) u then slackUnder C (assign1 v (!a)) u else 0) hk
    simp only [hck, ite_true] at hsum
    omega
  exact ⟨g, hg, hfo1, hno_out, huse, hctrl⟩

/-- Monotone `F1_XESS_PAIR` rule (exact mirror of `f1_xess_pair_rule` for `MonLB`). -/
theorem mon_f1_xess_pair_rule {α : Type} [DecidableEq α] {f : BoolFn α}
    {v1 v2 : α} {a1 a2 : Bool} {need lb_aa : Nat}
    (hvne : v1 ≠ v2)
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc1 : NonConst (restrictFn f v1 (!a1))) (hnc2 : NonConst (restrictFn f v2 (!a2)))
    (hlb1 : MonLB (restrictFn f v1 (!a1)) (need - 2))
    (hlb2 : MonLB (restrictFn f v2 (!a2)) (need - 2))
    (hx12 : DependsOn (restrictFn f v1 a1) v2) (hx21 : DependsOn (restrictFn f v2 a2) v1)
    (hnc_aa : NonConst (restrictFn (restrictFn f v1 a1) v2 a2))
    (hlb_aa : MonLB (restrictFn (restrictFn f v1 a1) v2 a2) lb_aa)
    (hle : need ≤ lb_aa + 4) :
    MonLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_mon_circuit hnot with ⟨C, hmin, hsz⟩
  rcases mon_fanout1_of_restrict_lb hmin hsz hdep1 hnc1 hlb1 with ⟨g1, hg1, hfo1, hno1, hu1, hc1⟩
  rcases mon_fanout1_of_restrict_lb hmin hsz hdep2 hnc2 hlb2 with ⟨g2, hg2, hfo2, hno2, hu2, hc2⟩
  have hcg1_a1 : constUnder C (assign1 v1 a1) g1 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 hu1 (by simp [assign1, hc1])
  have hcg2_a2 : constUnder C (assign1 v2 a2) g2 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg2 hu2 (by simp [assign1, hc2])
  have hne_g : g1 ≠ g2 := by
    intro heq; subst g2
    have honly2 : ∀ j < C.size, (C.gate j).usesWire (.var v2) → j = g1 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu hu2
    have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 v1 a1) hg1 honly2 hno2 hcg1_a1
    rw [hmin.2.2.1, restrictPartial_assign1] at hnd
    exact hnd hx12
  let σ := assign2 v1 a1 v2 a2
  have hnc_σ : NonConst (restrictPartial f σ) := by rw [restrictPartial_assign2 f hvne]; exact hnc_aa
  have hcg1 : constUnder C σ g1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg1 hu1 (by simp [σ, assign2, hc1])
  have hcg2 : constUnder C σ g2 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg2 hu2 (by simp [σ, assign2, hvne.symm, hc2])
  have hno_og1 : C.out.wire ≠ .gate g1 := constUnder_not_out hmin.2.2.1 σ hnc_σ hcg1
  have hno_og2 : C.out.wire ≠ .gate g2 := constUnder_not_out hmin.2.2.1 σ hnc_σ hcg2
  have hex_out : ∀ {a b : α} {va vb : Bool} {ga gb : Nat},
      ga < C.size → gb < C.size → ga ≠ gb →
      fanout C (.var a) = 1 → C.out.wire ≠ .var a → (C.gate ga).usesWire (.var a) →
      C.out.wire ≠ .gate ga → constUnder C (assign1 b vb) gb = true →
      DependsOn (restrictFn f b vb) a →
      ∃ h < C.size, h ≠ gb ∧ (C.gate h).usesWire (.gate ga) := by
    intro a b va vb ga gb hga hgb hne hfoa hnoa hua hno_oga hcgb hxab
    apply Classical.byContradiction; intro hno
    rcases hxab with ⟨env, hne_ev⟩
    have honlya : ∀ j < C.size, (C.gate j).usesWire (.var a) → j = ga :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hga hu hua
    rw [constUnder_iff] at hcgb
    rcases hcgb with ⟨cb, hcb⟩
    have heq := (fc_eval_eq_of_choke hmin.1 a (fun i => i == ga) (fun i => i == gb)
      (e1 := applyPartial (assign1 b vb) (update env a false))
      (e2 := applyPartial (assign1 b vb) (update env a true))
      (fun w hw => by simp [applyPartial, assign1, update, hw])
      hnoa
      (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oga)
      (fun j hj hu => Or.inl (by rw [honlya j hj hu]; simp))
      (fun i _ hi j hj hu => by
        simp only [beq_iff_eq] at hi; subst hi
        by_cases hjb : j = gb; exact Or.inr (by simp [hjb]); exact (hno ⟨j, hj, hjb, hu⟩).elim)
      (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hcb, hcb])).2
    rw [hmin.2.2.1] at heq
    change restrictPartial f (assign1 b vb) (update env a false) =
           restrictPartial f (assign1 b vb) (update env a true) at heq
    rw [restrictPartial_assign1] at heq; exact hne_ev heq
  rcases hex_out (va := a1) hg1 hg2 hne_g hfo1 hno1 hu1 hno_og1 hcg2_a2 hx21 with ⟨h1, hh1, hh1_ne_g2, hu_g1_h1⟩
  rcases hex_out (va := a2) hg2 hg1 hne_g.symm hfo2 hno2 hu2 hno_og2 hcg1_a1 hx12 with ⟨h2, hh2, hh2_ne_g1, hu_g2_h2⟩
  have hg1_lt_h1 : g1 < h1 := by
    have ⟨hl, hr⟩ := hmin.1.1 h1 hh1; rcases hu_g1_h1 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
  have hg2_lt_h2 : g2 < h2 := by
    have ⟨hl, hr⟩ := hmin.1.1 h2 hh2; rcases hu_g2_h2 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
  have h4 : 4 ≤ countTrue (deadUnder C σ) C.size := by
    by_cases hh12 : h1 = h2
    · subst h2
      have hch1 : constUnder C σ h1 = true := by
        have hwl : wireConstUnder C σ (C.gate h1).lhs.wire = true := by
          rcases hu_g1_h1 with hl | hr <;> rcases hu_g2_h2 with hl2 | hr2
          · rw [hl]; simp [wireConstUnder, hg1, hcg1]
          · rw [hl]; simp [wireConstUnder, hg1, hcg1]
          · rw [hl2]; simp [wireConstUnder, hg2, hcg2]
          · exact (hne_g (Wire.gate.inj (hr.symm.trans hr2))).elim
        have hwr : wireConstUnder C σ (C.gate h1).rhs.wire = true := by
          rcases hu_g1_h1 with hl | hr <;> rcases hu_g2_h2 with hl2 | hr2
          · exact (hne_g (Wire.gate.inj (hl.symm.trans hl2))).elim
          · rw [hr2]; simp [wireConstUnder, hg2, hcg2]
          · rw [hr]; simp [wireConstUnder, hg1, hcg1]
          · exact (hne_g (Wire.gate.inj (hr.symm.trans hr2))).elim
        exact constUnder_of_both_wireConst hmin.1 σ hh1 hwl hwr
      have hno_oh1 := constUnder_not_out hmin.2.2.1 σ hnc_σ hch1
      rcases mon_min_gate_live hmin hh1 with ho | ⟨q, hh1q, hq, huq⟩
      · exact (hno_oh1 ho).elim
      have hnd4 : [g1, g2, h1, q].Nodup := by
        simp [hne_g, Nat.ne_of_lt hg1_lt_h1, show g1 ≠ q by omega,
              hh1_ne_g2.symm, show g2 ≠ q by omega, Nat.ne_of_lt hh1q]
      have hlen := list_length_le_countTrue (P := deadUnder C σ) (n := C.size) hnd4 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hg1, by simp [deadUnder, hcg1]⟩
        · exact ⟨hg2, by simp [deadUnder, hcg2]⟩
        · exact ⟨hh1, by simp [deadUnder, hch1]⟩
        · exact ⟨hq, r5_fc_deadUnder_of_uses_const σ hh1 hch1 huq⟩)
      simpa using hlen
    · have hnd4 : [g1, g2, h1, h2].Nodup := by
        simp [hne_g, Nat.ne_of_lt hg1_lt_h1, hh2_ne_g1.symm,
              hh1_ne_g2.symm, Nat.ne_of_lt hg2_lt_h2, hh12]
      have hlen := list_length_le_countTrue (P := deadUnder C σ) (n := C.size) hnd4 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hg1, by simp [deadUnder, hcg1]⟩
        · exact ⟨hg2, by simp [deadUnder, hcg2]⟩
        · exact ⟨hh1, r5_fc_deadUnder_of_uses_const σ hg1 hcg1 hu_g1_h1⟩
        · exact ⟨hh2, r5_fc_deadUnder_of_uses_const σ hg2 hcg2 hu_g2_h2⟩)
      simpa using hlen
  have hlb_dead := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 σ
    (by rw [restrictPartial_assign2 f hvne]; exact hlb_aa)
  omega

/-! ============================================================================
    SECTION 3: Monotone `FIRST_GATE` Rule (All 9 Monotone Kill Modes!)
    ============================================================================ -/

theorem mon_gate0_fo_ge_two {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size)
    {x y : α} {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hop0 : (C.gate 0).op.ctrlVal = a)
    (hdep : DependsOn (restrictFn f y a) x) :
    2 ≤ fanout C (.var x) := by
  have h1 := fanout_pos_of_uses hpos huse_x
  apply Classical.byContradiction
  intro hlt
  have hcg0 : constUnder C (assign1 y a) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 y a) hpos huse_y
      (by rw [mon_ctrlOfWire_eq hmin.2.1 hpos, hop0]; simp [assign1])
  have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 y a) hpos
    (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hpos hu huse_x)
    (mon_min_out_ne_var hmin hpos x) hcg0
  rw [hmin.2.2.1, restrictPartial_assign1] at hnd
  exact hnd hdep

theorem mon_gate0_ctrl_elim {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) (hpos : 0 < C.size)
    {x : α} {a : Bool} {m : Nat}
    (huse_x : (C.gate 0).usesWire (.var x))
    (hop0 : (C.gate 0).op.ctrlVal = a)
    (hnc : NonConst (restrictFn f x a))
    (hlb : MonLB (restrictFn f x a) m) :
    m + fanout C (.var x) + 1 ≤ C.size := by
  have hcg0 : constUnder C (assign1 x a) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x a) hpos huse_x
      (by rw [mon_ctrlOfWire_eq hmin.2.1 hpos, hop0]; simp [assign1])
  have hsl0 : 1 ≤ slackUnder C (assign1 x a) 0 :=
    mon_min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C (assign1 x a) u then slackUnder C (assign1 x a) u else 0) hpos
  simp only [hcg0, ite_true] at hsum
  have hwc := mon_master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-- Monotone Split-Polarity Fanout-2 Lemma (`SPLIT_POL_X` / `SPLIT_POL_Y`):
    uses pure monotone absorption `op_m (op x y) x ∈ {x, g0}` instead of general 2-var collapse! -/
theorem mon_firstGate_split_pol_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hop0 : (C.gate 0).op.ctrlVal = a)
    (hdx : DependsOn (restrictFn f y a) x)
    (hnc_c : NonConst (restrictFn f x a)) (hlb_c : MonLB (restrictFn f x a) (need - 4))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : MonLB (restrictFn f x (!a)) (need - 3)) :
    False := by
  have hfo2 := mon_gate0_fo_ge_two hmin hpos huse_x huse_y hop0 hdx
  have hwc_nc := mon_master_wire_count_lb hmin (assign1 x (!a))
    (by rw [restrictPartial_assign1]; exact hnc_nc)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_nc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_nc
  have hfo_eq2 : fanout C (.var x) = 2 := by omega
  rcases mon_fo2_second_gate hmin hpos huse_x hfo_eq2 with ⟨h, hh0, hh_lt, huse_h, _⟩
  have hop_h : (C.gate h).op.ctrlVal = a := by
    apply Classical.byContradiction
    intro hne
    have hna : (C.gate h).op.ctrlVal = !a := by cases hv : (C.gate h).op.ctrlVal <;> cases a <;> simp_all
    have hch : constUnder C (assign1 x (!a)) h = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x (!a)) hh_lt huse_h
        (by rw [mon_ctrlOfWire_eq hmin.2.1 hh_lt, hna]; simp [assign1])
    rcases exists_min_true (countTrue_pos_of_true hh_lt hch) with ⟨k, hk, hck, hmin_k⟩
    have hsl := mon_min_constUnder_slack_pos_assign1 hmin x (!a) hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x (!a)) u then slackUnder C (assign1 x (!a)) u else 0) hk
    simp only [hck, ite_true] at hsum
    omega
  let σ := assign1 x a
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos huse_x
      (by rw [mon_ctrlOfWire_eq hmin.2.1 hpos, hop0]; simp [σ, assign1])
  have hcgh : constUnder C σ h = true :=
    constUnder_of_ctrl_var hmin.1 σ hh_lt huse_h
      (by rw [mon_ctrlOfWire_eq hmin.2.1 hh_lt, hop_h]; simp [σ, assign1])
  have hsl0 : 1 ≤ slackUnder C σ 0 :=
    mon_min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  have hwc_c := mon_master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign1]; exact hnc_c)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [σ, assign1])
    (by rw [restrictPartial_assign1]; exact hlb_c)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_c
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
    have htwo := sumNat_ge_two_elems
      (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hpos hm_lt (Ne.symm hS'm_ne0)
    simp only [hcg0, hS'm_c, ite_true] at htwo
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
  have hdis := mon_min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (fun c => mon_min_no_const_lhs hmin hm_lt c)
  have hR := hmem _ hr_lt hr_c (fun c => mon_min_no_const_rhs hmin hm_lt c)
  have hm_uses0 : (C.gate m).usesWire (.gate 0) := by
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact (hdis (by rw [h1, h2])).elim
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hdis (by rw [h1, h2])).elim
  have hm_usesx : (C.gate m).usesWire (.var x) := by
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact (hdis (by rw [h1, h2])).elim
    · exact Or.inr h2
    · exact Or.inl h1
    · exact (hdis (by rw [h1, h2])).elim
  -- Monotone absorption: `op_m (op_0 x y) x` ALWAYS equals either `x` or `g0`!
  have h0_ev : ∀ env, C.evalGate env 0 = (C.gate 0).op.eval (env x) (env y) := fun env =>
    mon_evalGate_two_wires hmin.1 hmin.2.1 hpos (fun h => hxy (Wire.var.inj h)) huse_x huse_y env
  have hm_ev : ∀ env, C.evalGate env m = (C.gate m).op.eval (C.evalGate env 0) (env x) := fun env =>
    mon_evalGate_two_wires hmin.1 hmin.2.1 hm_lt (by simp) hm_uses0 hm_usesx env
  cases hop_0 : (C.gate 0).op <;> cases hop_m : (C.gate m).op
  · apply mon_min_no_reducible_gate hmin hm_lt (r := Lit.gate 0 false) hm0 rfl
    intro env; rw [hm_ev env, hop_m]; simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [h0_ev env, hop_0]; cases env x <;> cases env y <;> rfl
  · apply mon_min_no_reducible_gate hmin hm_lt (r := Lit.var x false) trivial rfl
    intro env; rw [hm_ev env, hop_m]; simp only [Circuit.evalLit, Lit.var, Circuit.evalWire, Bool.xor_false]
    rw [h0_ev env, hop_0]; cases env x <;> cases env y <;> rfl
  · apply mon_min_no_reducible_gate hmin hm_lt (r := Lit.var x false) trivial rfl
    intro env; rw [hm_ev env, hop_m]; simp only [Circuit.evalLit, Lit.var, Circuit.evalWire, Bool.xor_false]
    rw [h0_ev env, hop_0]; cases env x <;> cases env y <;> rfl
  · apply mon_min_no_reducible_gate hmin hm_lt (r := Lit.gate 0 false) hm0 rfl
    intro env; rw [hm_ev env, hop_m]; simp only [Circuit.evalLit, Lit.gate, Circuit.evalWire, Bool.xor_false]
    rw [h0_ev env, hop_0]; cases env x <;> cases env y <;> rfl

/-- Complete inductive witness for eliminating a monotone first gate `x op y` (with `a = op.ctrlVal`). -/
inductive MonFirstGateKill {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (x y : α) (a : Bool) : Prop
  | ctrl_x (dx : Nat) (hdx : dx = 1 ∨ (dx = 2 ∧ DependsOn (restrictFn f y a) x))
      (hnc : NonConst (restrictFn f x a)) (hlb : MonLB (restrictFn f x a) (need - (dx + 1)))
  | ctrl_y (dy : Nat) (hdy : dy = 1 ∨ (dy = 2 ∧ DependsOn (restrictFn f x a) y))
      (hnc : NonConst (restrictFn f y a)) (hlb : MonLB (restrictFn f y a) (need - (dy + 1)))
  | nctrl_x (hdx : DependsOn (restrictFn f y a) x)
      (hnc : NonConst (restrictFn f x (!a))) (hlb : MonLB (restrictFn f x (!a)) (need - 2))
  | nctrl_y (hdy : DependsOn (restrictFn f x a) y)
      (hnc : NonConst (restrictFn f y (!a))) (hlb : MonLB (restrictFn f y (!a)) (need - 2))
  | split_pol_x (hdx : DependsOn (restrictFn f y a) x)
      (hnc_c : NonConst (restrictFn f x a)) (hlb_c : MonLB (restrictFn f x a) (need - 4))
      (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : MonLB (restrictFn f x (!a)) (need - 3))
  | split_pol_y (hdy : DependsOn (restrictFn f x a) y)
      (hnc_c : NonConst (restrictFn f y a)) (hlb_c : MonLB (restrictFn f y a) (need - 4))
      (hnc_nc : NonConst (restrictFn f y (!a))) (hlb_nc : MonLB (restrictFn f y (!a)) (need - 3))
  | pair_xy (dx dy : Nat)
      (hdx : dx = 1 ∨ (dx = 2 ∧ DependsOn (restrictFn f y a) x))
      (hdy : dy = 1 ∨ (dy = 2 ∧ DependsOn (restrictFn f x a) y))
      (cx cy : Bool)
      (hnc : NonConst (restrictFn (restrictFn f x cx) y cy))
      (hlb : MonLB (restrictFn (restrictFn f x cx) y cy) (need - (dx + dy)))
  | dichot5_x (hdx : DependsOn (restrictFn f y a) x) (hdy : DependsOn (restrictFn f x a) y)
      (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : MonLB (restrictFn f x (!a)) (need - 3))
      (hnc_ync : NonConst (restrictFn f y (!a))) (hlb_ync : MonLB (restrictFn f y (!a)) (need - 3))
      (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : MonLB (restrictFn f x a) (need - 5))
      (hnc_nc2 : NonConst (restrictFn (restrictFn f x (!a)) y (!a)))
      (hlb_nc2 : MonLB (restrictFn (restrictFn f x (!a)) y (!a)) (need - 5))
  | dichot5_y (hdx : DependsOn (restrictFn f y a) x) (hdy : DependsOn (restrictFn f x a) y)
      (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : MonLB (restrictFn f x (!a)) (need - 3))
      (hnc_ync : NonConst (restrictFn f y (!a))) (hlb_ync : MonLB (restrictFn f y (!a)) (need - 3))
      (hnc_yc : NonConst (restrictFn f y a)) (hlb_yc : MonLB (restrictFn f y a) (need - 5))
      (hnc_nc2 : NonConst (restrictFn (restrictFn f x (!a)) y (!a)))
      (hlb_nc2 : MonLB (restrictFn (restrictFn f x (!a)) y (!a)) (need - 5))
  | custom (hcontra : ∀ {C : Circuit α}, IsMinMonCircuit C f → C.size < need →
      0 < C.size → (C.gate 0).op.ctrlVal = a →
      (C.gate 0).usesWire (.var x) → (C.gate 0).usesWire (.var y) → False)

theorem monFirstGateKill_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinMonCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hop0 : (C.gate 0).op.ctrlVal = a)
    (hkill : MonFirstGateKill f need x y a) : False := by
  cases hkill with
  | ctrl_x dx hdx hnc hlb =>
    have hfox : dx ≤ fanout C (.var x) := by
      rcases hdx with rfl | ⟨rfl, hd⟩
      · exact fanout_pos_of_uses hpos huse_x
      · exact mon_gate0_fo_ge_two hmin hpos huse_x huse_y hop0 hd
    have h := mon_gate0_ctrl_elim hmin hpos huse_x hop0 hnc hlb
    omega
  | ctrl_y dy hdy hnc hlb =>
    have hfoy : dy ≤ fanout C (.var y) := by
      rcases hdy with rfl | ⟨rfl, hd⟩
      · exact fanout_pos_of_uses hpos huse_y
      · exact mon_gate0_fo_ge_two hmin hpos huse_y huse_x hop0 hd
    have h := mon_gate0_ctrl_elim hmin hpos huse_y hop0 hnc hlb
    omega
  | nctrl_x hdx hnc hlb =>
    have hfox := mon_gate0_fo_ge_two hmin hpos huse_x huse_y hop0 hdx
    have hwc := mon_master_wire_count_lb hmin (assign1 x (!a))
      (by rw [restrictPartial_assign1]; exact hnc)
      [x] (nodup_singleton x)
      (fun z hz => by simp at hz; subst hz; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  | nctrl_y hdy hnc hlb =>
    have hfoy := mon_gate0_fo_ge_two hmin hpos huse_y huse_x hop0 hdy
    have hwc := mon_master_wire_count_lb hmin (assign1 y (!a))
      (by rw [restrictPartial_assign1]; exact hnc)
      [y] (nodup_singleton y)
      (fun z hz => by simp at hz; subst hz; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  | split_pol_x hdx hnc_c hlb_c hnc_nc hlb_nc =>
    exact mon_firstGate_split_pol_sound hmin hsz hpos hxy huse_x huse_y hop0 hdx hnc_c hlb_c hnc_nc hlb_nc
  | split_pol_y hdy hnc_c hlb_c hnc_nc hlb_nc =>
    exact mon_firstGate_split_pol_sound hmin hsz hpos hxy.symm huse_y huse_x hop0 hdy hnc_c hlb_c hnc_nc hlb_nc
  | pair_xy dx dy hdx hdy cx cy hnc hlb =>
    have hfox : dx ≤ fanout C (.var x) := by
      rcases hdx with rfl | ⟨rfl, hd⟩
      · exact fanout_pos_of_uses hpos huse_x
      · exact mon_gate0_fo_ge_two hmin hpos huse_x huse_y hop0 hd
    have hfoy : dy ≤ fanout C (.var y) := by
      rcases hdy with rfl | ⟨rfl, hd⟩
      · exact fanout_pos_of_uses hpos huse_y
      · exact mon_gate0_fo_ge_two hmin hpos huse_y huse_x hop0 hd
    have hwc := mon_master_wire_count_lb hmin (assign2 x cx y cy)
      (by rw [restrictPartial_assign2 f hxy]; exact hnc)
      [x, y] (by simp [hxy])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [assign2, Ne.symm hxy])
      (by rw [restrictPartial_assign2 f hxy]; exact hlb)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
    omega
  | dichot5_x hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync _ hlb_xc hnc_nc2 hlb_nc2 =>
    have h := monotone_5gate_dichotomy_op (op := (C.gate 0).op) hmin hpos rfl hxy huse_x huse_y
      (hop0 ▸ hdx) (hop0 ▸ hdy) (hop0 ▸ hnc_xnc) (hop0 ▸ hnc_ync) (hop0 ▸ hnc_nc2)
      (hop0 ▸ hlb_xnc) (hop0 ▸ hlb_ync) (hop0 ▸ hlb_xc) (hop0 ▸ hlb_nc2)
    omega
  | dichot5_y hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync _ hlb_yc hnc_nc2 hlb_nc2 =>
    have hcomm : restrictFn (restrictFn f y (!a)) x (!a) = restrictFn (restrictFn f x (!a)) y (!a) := by
      funext env; simp only [restrictFn]; rw [update_comm env hxy.symm]
    have h := monotone_5gate_dichotomy_op (op := (C.gate 0).op) hmin hpos rfl hxy.symm huse_y huse_x
      (hop0 ▸ hdy) (hop0 ▸ hdx) (hop0 ▸ hnc_ync) (hop0 ▸ hnc_xnc) (hop0 ▸ (hcomm.symm ▸ hnc_nc2))
      (hop0 ▸ hlb_ync) (hop0 ▸ hlb_xnc) (hop0 ▸ hlb_yc) (hop0 ▸ (hcomm.symm ▸ hlb_nc2))
    omega
  | custom hcontra =>
    exact hcontra hmin hsz hpos hop0 huse_x huse_y

/-- **Monotone `FIRST_GATE` Rule:** if `f` has essential variable list `V` (`|V| ≥ 2`) and every
    ordered pair `(x, y)` with `x < y` and `a ∈ {false, true}` is killed, then `MonLB f need`. -/
theorem mon_first_gate_rule {f : BoolFn Nat} {V : List Nat} {need : Nat}
    (_hnd : V.Nodup)
    (hess : ∀ x ∈ V, DependsOn f x)
    (hsupp : ∀ x, DependsOn f x → x ∈ V)
    (hge2 : 2 ≤ V.length)
    (hkills : ∀ x ∈ V, ∀ y ∈ V, x < y → ∀ a : Bool, MonFirstGateKill f need x y a) :
    MonLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_mon_circuit hnot with ⟨C, hmin, hsz⟩
  -- `0 < C.size`: otherwise `C` depends on at most 1 variable, contradicting `|V| ≥ 2`!
  have hpos : 0 < C.size := by
    apply Classical.byContradiction
    intro h0
    have hsz0 : C.size = 0 := by omega
    have hwf2 := hmin.1.2
    rw [hsz0] at hwf2
    cases hV : V with
    | nil => simp [hV] at hge2
    | cons v1 rest =>
      cases rest with
      | nil => simp [hV] at hge2
      | cons v2 tail =>
        rw [hV, List.nodup_cons] at _hnd
        have hv12 : v1 ≠ v2 := fun e => _hnd.1 (e ▸ List.mem_cons_self ..)
        have hd1 := hess v1 (by rw [hV]; exact List.mem_cons_self ..)
        have hd2 := hess v2 (by rw [hV]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        cases ho : C.out.wire with
        | const _ =>
          rcases hd1 with ⟨env, hne⟩
          apply hne; simp [← hmin.2.2.1, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire]
        | var z =>
          by_cases hz1 : z = v1
          · subst hz1
            rcases hd2 with ⟨env, hne⟩
            apply hne; simp [← hmin.2.2.1, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_other env hv12]
          · rcases hd1 with ⟨env, hne⟩
            apply hne; simp [← hmin.2.2.1, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_other env hz1]
        | gate j => rw [ho] at hwf2; exact Nat.not_lt_zero j hwf2
  -- Gate `0` has two distinct variable inputs `u ≠ v`, both essential!
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 0 hpos
  have hdis := mon_min_distinct_inputs hmin hpos
  have hvar_ess : ∀ w : Nat, (C.gate 0).usesWire (.var w) → DependsOn f w := by
    intro w huw
    apply Classical.byContradiction
    intro hndep
    have hres : restrictPartial f (assign1 w false) = f := by
      rw [restrictPartial_assign1]; funext env; exact not_dependsOn_eq hndep env false
    have hd0 : deadUnder C (assign1 w false) 0 = true :=
      r5_deadUnder_of_uses_var (assign1 w false) (by simp [assign1]) huw
    have hge1 : 1 ≤ countTrue (deadUnder C (assign1 w false)) C.size := by
      have h := sumNat_ge_of_elem (f := fun i => if deadUnder C (assign1 w false) i then 1 else 0) hpos
      rw [sumNat_eq_countTrue] at h; simp [hd0] at h; omega
    have hlb := mon_deadUnder_lb hmin.1 hmin.2.1 hmin.2.2.1 (assign1 w false) (by rw [hres]; exact hmin.2.2.2)
    omega
  cases hlw : (C.gate 0).lhs.wire with
  | const b => exact mon_min_no_const_lhs hmin hpos b hlw
  | gate j => rw [hlw] at hl_lt; exact Nat.not_lt_zero j hl_lt
  | var u =>
    cases hrw : (C.gate 0).rhs.wire with
    | const b => exact mon_min_no_const_rhs hmin hpos b hrw
    | gate j => rw [hrw] at hr_lt; exact Nat.not_lt_zero j hr_lt
    | var v =>
      have huv : u ≠ v := fun e => hdis (by rw [hlw, hrw, e])
      have huV : u ∈ V := hsupp u (hvar_ess u (Or.inl hlw))
      have hvV : v ∈ V := hsupp v (hvar_ess v (Or.inr hrw))
      by_cases hlt : u < v
      · exact monFirstGateKill_sound hmin hsz hpos huv (Or.inl hlw) (Or.inr hrw) rfl
          (hkills u huV v hvV hlt (C.gate 0).op.ctrlVal)
      · have hgt : v < u := by omega
        exact monFirstGateKill_sound hmin hsz hpos huv.symm (Or.inr hrw) (Or.inl hlw) rfl
          (hkills v hvV u huV hgt (C.gate 0).op.ctrlVal)

/-! ============================================================================
    SECTION 4: Fast Pure-Kernel CNF Wrappers (Both `FcLB` and `MonLB`)
    ============================================================================ -/

/-- Fast lookup-table variable map (defaults to identity outside list bounds). -/
def mapVar (m : List Nat) (x : Nat) : Nat :=
  m.getD x x

/-- Sort and deduplicate a clause using `insertVar`. -/
def sortClause (c : Clause) : Clause :=
  c.foldl (fun acc v => insertVar v acc) []

/-- Map every variable in every clause via `mapVar m` and canonically sort each clause. -/
def mapClauses (m : List Nat) (f : CNF) : CNF :=
  f.map (fun c => sortClause (c.map (mapVar m)))

theorem mem_sortClause_iff (c : Clause) (y : Nat) :
    y ∈ sortClause c ↔ y ∈ c := by
  unfold sortClause
  suffices ∀ acc, y ∈ c.foldl (fun acc v => insertVar v acc) acc ↔ y ∈ acc ∨ y ∈ c by
    simpa using this []
  induction c with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_insertVar_iff, List.mem_cons]
    constructor
    · rintro ((rfl | ha) | hr)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inr hr)
    · rintro (ha | rfl | hr)
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr

theorem evalClause_sortClause (c : Clause) (env : Nat → Bool) :
    evalClause (sortClause c) env = evalClause c env := by
  apply Bool.eq_iff_iff.mpr
  rw [evalClause_iff, evalClause_iff]
  constructor
  · rintro ⟨v, hv, hev⟩; exact ⟨v, (mem_sortClause_iff c v).mp hv, hev⟩
  · rintro ⟨v, hv, hev⟩; exact ⟨v, (mem_sortClause_iff c v).mpr hv, hev⟩

theorem evalClause_map (φ : Nat → Nat) (c : Clause) (env : Nat → Bool) :
    evalClause (c.map φ) env = evalClause c (fun y => env (φ y)) := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalClause, List.any_cons]
    rw [← evalClause, ← evalClause, ih]

theorem evalCNF_mapClauses (m : List Nat) (f : CNF) (env : Nat → Bool) :
    evalCNF (mapClauses m f) env = evalCNF f (fun y => env (mapVar m y)) := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [mapClauses, List.map_cons, evalCNF, List.all_cons]
    rw [evalClause_sortClause, evalClause_map]
    change (evalClause c (fun y => env (mapVar m y)) && evalCNF (mapClauses m cs) env) =
           (evalClause c (fun y => env (mapVar m y)) && evalCNF cs (fun y => env (mapVar m y)))
    rw [ih]

theorem p6c_fc_relabel {f_src f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m f_src).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m f_src).contains c) = true)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (evalCNF f_src) k := by
  apply fcLB_of_var_map (mapVar m) _ hlb
  intro env
  rw [← evalCNF_mapClauses m f_src env]
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  rw [List.all_eq_true] at h12 h21
  constructor
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h21 c hc))
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h12 c hc))

theorem p6c_mon_relabel {f_src f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m f_src).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m f_src).contains c) = true)
    (hlb : MonLB (evalCNF f_tgt) k) :
    MonLB (evalCNF f_src) k := by
  apply monLB_of_var_map (mapVar m) _ hlb
  intro env
  rw [← evalCNF_mapClauses m f_src env]
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  rw [List.all_eq_true] at h12 h21
  constructor
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h21 c hc))
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h12 c hc))

/-- Computable checker for `BASE_E2_COLLAPSE` (`n ≥ 5`, every 1-variable cofactor depends on all `n - 1` remaining vars). -/
def checkE2CollapseCNF (f : CNF) : Bool :=
  let vs := essVars f
  isNormCNF f && Nat.ble 5 vs.length &&
  vs.all (fun v =>
    let f0 := restrictCNF f v false
    let f1 := restrictCNF f v true
    isNormCNF f0 && isNormCNF f1 &&
    vs.all (fun w => (w == v) || (cnfDependsOn f0 w && cnfDependsOn f1 w)))

theorem p6c_fc_e2_collapse {f : CNF} {need : Nat}
    (hchk : checkE2CollapseCNF f = true)
    (hle : need ≤ (essVars f).length + 2) :
    FcLB (evalCNF f) need := by
  unfold checkE2CollapseCNF at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  have hn : isNormCNF f = true := hchk.1.1
  have hlen : 5 ≤ (essVars f).length := Nat.le_of_ble_eq_true hchk.1.2
  have hbase : FcLB (evalCNF f) ((essVars f).length + 2) := by
    apply base_e2_collapse_ge_n_plus_2 (essVars_nodup f) hlen
      (fun v hv => (isNormCNF_dependsOn_iff hn v).mpr hv)
      (fun v hv => (isNormCNF_dependsOn_iff hn v).mp hv)
    intro v hv b w hw hwv
    have hv_ok := hchk.2 v hv
    have hn0 : isNormCNF (restrictCNF f v false) = true := hv_ok.1.1
    have hn1 : isNormCNF (restrictCNF f v true) = true := hv_ok.1.2
    have hw_ok := hv_ok.2 w hw
    rcases hw_ok with rfl | ⟨hd0, hd1⟩
    · exact (hwv rfl).elim
    · cases b
      · rw [restrictFn_eq_evalCNF hn rfl]
        have hs0 := fun c hc => (isNormCNF_clauses hn0 c hc).2
        exact (isNormCNF_dependsOn_iff hn0 w).mpr ((cnfDependsOn_iff_mem_essVars hs0 w).mp hd0)
      · rw [restrictFn_eq_evalCNF hn rfl]
        have hs1 := fun c hc => (isNormCNF_clauses hn1 c hc).2
        exact (isNormCNF_dependsOn_iff hn1 w).mpr ((cnfDependsOn_iff_mem_essVars hs1 w).mp hd1)
  exact fcLB_mono hbase hle

theorem p6c_mon_e2_collapse {f : CNF} {need : Nat}
    (hchk : checkE2CollapseCNF f = true)
    (hle : need ≤ (essVars f).length + 2) :
    MonLB (evalCNF f) need :=
  fcLB_implies_monLB (p6c_fc_e2_collapse hchk hle)

theorem p6c_mon_triv (f : CNF) : MonLB (evalCNF f) 0 :=
  monLB_zero (evalCNF f)

theorem p6c_mon_ess {f : CNF} {need : Nat}
    (hn : isNormCNF f = true) (hle : need ≤ (essVars f).length - 1) :
    MonLB (evalCNF f) need :=
  fcLB_implies_monLB (cnf_ess hn hle)

theorem p6c_mon_non_ro {f : CNF} {need : Nat}
    (hn : isNormCNF f = true) (hle : need ≤ (essVars f).length) (hro : isReadOnceCNF f = false) :
    MonLB (evalCNF f) need :=
  fcLB_implies_monLB (cnf_non_ro hn hle hro)

theorem p6c_mon_pin1 {f f' : CNF} {v : Nat} {val : Bool} {need n' : Nat}
    (hn : isNormCNF f = true)
    (hdep : cnfDependsOn f v = true)
    (hnc : cnfNonConst f' = true)
    (hreq : restrictCNF f v val = f')
    (hle : need - 1 ≤ n')
    (hsub : MonLB (evalCNF f') n') :
    MonLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq_fn := restrictFn_eq_evalCNF hn hreq
  apply mon_pin1_rule ((isNormCNF_dependsOn_iff hn v).mpr ((cnfDependsOn_iff_mem_essVars hs v).mp hdep))
  · rw [heq_fn]; exact cnfNonConst_sound hnc
  · rw [heq_fn]; exact monLB_mono hsub hle

theorem p6c_mon_split2 {f f0 f1 : CNF} {v : Nat} {need n0 n1 : Nat}
    (hn : isNormCNF f = true)
    (hdep : cnfDependsOn f v = true)
    (hnc0 : cnfNonConst f0 = true) (hnc1 : cnfNonConst f1 = true)
    (hr0 : restrictCNF f v false = f0) (hr1 : restrictCNF f v true = f1)
    (hle0 : need - 2 ≤ n0) (hle1 : need - 2 ≤ n1)
    (hsub0 : MonLB (evalCNF f0) n0) (hsub1 : MonLB (evalCNF f1) n1) :
    MonLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq0 := restrictFn_eq_evalCNF hn hr0
  have heq1 := restrictFn_eq_evalCNF hn hr1
  apply mon_split2_rule ((isNormCNF_dependsOn_iff hn v).mpr ((cnfDependsOn_iff_mem_essVars hs v).mp hdep))
  · rw [heq0]; exact cnfNonConst_sound hnc0
  · rw [heq1]; exact cnfNonConst_sound hnc1
  · rw [heq0]; exact monLB_mono hsub0 hle0
  · rw [heq1]; exact monLB_mono hsub1 hle1

/-- Disjoint component peeling (`REDUCE_RO_COMP`) helper: splits `f` into `f_comp` and `f_rest`
    and verifies variable disjointness and essentiality of `comp_vars`. -/
def checkDisjointCompCNF (f : CNF) (comp_vars : List Nat) (f_rest : CNF) : Bool :=
  let f_comp := f.filter (fun c => c.any (fun v => comp_vars.contains v))
  let f_other := f.filter (fun c => !c.any (fun v => comp_vars.contains v))
  isNormCNF f &&
  isStrictlySorted comp_vars &&
  !comp_vars.isEmpty &&
  isNormCNF f_comp &&
  f_comp.all (fun c => c.all (fun v => comp_vars.contains v)) &&
  comp_vars.all (fun v => cnfDependsOn f_comp v) &&
  cnfNonConst f_rest &&
  f_other.all (fun c => f_rest.contains c) &&
  f_rest.all (fun c => f_other.contains c)

theorem evalCNF_disjoint_comp_props {f : CNF} {comp_vars : List Nat} {f_rest : CNF}
    (hchk : checkDisjointCompCNF f comp_vars f_rest = true) :
    let f_comp := f.filter (fun c => c.any (fun v => comp_vars.contains v))
    (evalCNF f = fun env => evalCNF f_comp env && evalCNF f_rest env) ∧
    comp_vars.Nodup ∧
    (∀ x ∈ comp_vars, DependsOn (evalCNF f_comp) x) ∧
    (∀ e1 e2, (∀ x ∈ comp_vars, e1 x = e2 x) → evalCNF f_comp e1 = evalCNF f_comp e2) ∧
    (∃ a, evalCNF f_comp a = true) ∧
    NonConst (evalCNF f_rest) ∧
    (∀ x ∈ comp_vars, ¬ DependsOn (evalCNF f_rest) x) := by
  intro f_comp
  unfold checkDisjointCompCNF at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, hsort⟩, _⟩, hnc_comp⟩, hsub_comp⟩, hdep_comp⟩, hnc_rest⟩, ho_to_r⟩, hr_to_o⟩
  have hnd : comp_vars.Nodup := isStrictlySorted_nodup hsort
  have hs_comp := fun c hc => (isNormCNF_clauses hnc_comp c hc).2
  have heq : evalCNF f = fun env => evalCNF f_comp env && evalCNF f_rest env := by
    funext env
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, Bool.and_eq_true, evalCNF_iff, evalCNF_iff]
    constructor
    · intro hf
      refine ⟨fun c hc => hf c (List.mem_filter.mp hc).1, fun c hc => ?_⟩
      have ho := hr_to_o c hc
      exact hf c (List.mem_filter.mp ho).1
    · rintro ⟨h1, h2⟩ c hcf
      cases hany : c.any (fun v => comp_vars.contains v)
      · apply h2 c
        exact ho_to_r c (List.mem_filter.mpr ⟨hcf, by rw [hany]; rfl⟩)
      · exact h1 c (List.mem_filter.mpr ⟨hcf, hany⟩)
  have hess : ∀ x ∈ comp_vars, DependsOn (evalCNF f_comp) x := fun x hx =>
    (isNormCNF_dependsOn_iff hnc_comp x).mpr ((cnfDependsOn_iff_mem_essVars hs_comp x).mp (hdep_comp x hx))
  have hsupp : ∀ e1 e2, (∀ x ∈ comp_vars, e1 x = e2 x) → evalCNF f_comp e1 = evalCNF f_comp e2 := by
    intro e1 e2 hag
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    constructor
    · intro h c hc
      rcases (evalClause_iff c e1).mp (h c hc) with ⟨v, hvc, hv1⟩
      exact (evalClause_iff c e2).mpr ⟨v, hvc, by rw [← hag v (hsub_comp c hc v hvc)]; exact hv1⟩
    · intro h c hc
      rcases (evalClause_iff c e2).mp (h c hc) with ⟨v, hvc, hv2⟩
      exact (evalClause_iff c e1).mpr ⟨v, hvc, by rw [hag v (hsub_comp c hc v hvc)]; exact hv2⟩
  have hsat : ∃ a, evalCNF f_comp a = true := by
    refine ⟨fun _ => true, (evalCNF_iff f_comp _).mpr (fun c hc => ?_)⟩
    have hne := (isNormCNF_clauses hnc_comp c hc).1
    cases hc' : c with
    | nil => exact (hne hc').elim
    | cons v _ => exact (evalClause_iff (v :: _) _).mpr ⟨v, List.mem_cons_self .., rfl⟩
  have hdisj : ∀ x ∈ comp_vars, ¬ DependsOn (evalCNF f_rest) x := by
    intro x hx ⟨env, hne⟩
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    have hnx : ∀ c ∈ f_rest, x ∉ c := by
      intro c hc hxc
      have ho := hr_to_o c hc
      have hnot := (List.mem_filter.mp ho).2
      simp only [Bool.not_eq_true', List.any_eq_false] at hnot
      have h1 := hnot x hxc
      rw [List.contains_iff_mem.mpr hx] at h1; exact h1 rfl
    constructor
    · intro h c hc
      rcases (evalClause_iff c _).mp (h c hc) with ⟨v, hvc, hv⟩
      have hvx : v ≠ x := fun e => hnx c hc (e ▸ hvc)
      rw [update_other env hvx] at hv
      exact (evalClause_iff c _).mpr ⟨v, hvc, by rw [update_other env hvx]; exact hv⟩
    · intro h c hc
      rcases (evalClause_iff c _).mp (h c hc) with ⟨v, hvc, hv⟩
      have hvx : v ≠ x := fun e => hnx c hc (e ▸ hvc)
      rw [update_other env hvx] at hv
      exact (evalClause_iff c _).mpr ⟨v, hvc, by rw [update_other env hvx]; exact hv⟩
  exact ⟨heq, hnd, hess, hsupp, hsat, cnfNonConst_sound hnc_rest, hdisj⟩

theorem p6c_fc_ro_comp {f f_rest : CNF} {comp_vars : List Nat} {need n_rest : Nat}
    (hchk : checkDisjointCompCNF f comp_vars f_rest = true)
    (hle : need ≤ n_rest + comp_vars.length)
    (hsub : FcLB (evalCNF f_rest) n_rest) :
    FcLB (evalCNF f) need := by
  rcases evalCNF_disjoint_comp_props hchk with ⟨heq, hnd, hess, hsupp, hsat, hnc_r, hdisj⟩
  rw [heq]
  exact fcLB_mono (disjoint_ess_conj_lb hnd hess hsupp hsat hnc_r hdisj hsub) hle

theorem p6c_mon_ro_comp {f f_rest : CNF} {comp_vars : List Nat} {need n_rest : Nat}
    (hchk : checkDisjointCompCNF f comp_vars f_rest = true)
    (hle : need ≤ n_rest + comp_vars.length)
    (hsub : MonLB (evalCNF f_rest) n_rest) :
    MonLB (evalCNF f) need := by
  rcases evalCNF_disjoint_comp_props hchk with ⟨heq, hnd, hess, hsupp, hsat, hnc_r, hdisj⟩
  rw [heq]
  exact monLB_mono (mon_disjoint_ess_conj_lb hnd hess hsupp hsat hnc_r hdisj hsub) hle

/-- Monotone CNF wrapper for `F1_XESS_PAIR`. -/
theorem p6c_mon_f1_xess_pair {f fn1 fn2 fc1 fc2 faa : CNF}
    {v1 v2 : Nat} {a1 a2 : Bool} {need n_n1 n_n2 n_aa : Nat}
    (hvne : (v1 != v2) = true)
    (hn : isNormCNF f = true) (hnc1_n : isNormCNF fc1 = true) (hnc2_n : isNormCNF fc2 = true)
    (hd1 : cnfDependsOn f v1 = true) (hd2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrc2 : restrictCNF f v2 a2 = fc2)
    (hraa : restrictCNF fc1 v2 a2 = faa)
    (hx12 : cnfDependsOn fc1 v2 = true) (hx21 : cnfDependsOn fc2 v1 = true)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true)
    (hnc_aa : cnfNonConst faa = true)
    (hlen1 : Nat.ble (need - 2) n_n1 = true) (hlen2 : Nat.ble (need - 2) n_n2 = true)
    (hleaa : Nat.ble need (n_aa + 4) = true)
    (hpr1 : MonLB (evalCNF fn1) n_n1) (hpr2 : MonLB (evalCNF fn2) n_n2)
    (haa : MonLB (evalCNF faa) n_aa) :
    MonLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hs1 := fun c hc => (isNormCNF_clauses hnc1_n c hc).2
  have hs2 := fun c hc => (isNormCNF_clauses hnc2_n c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_c1 := restrictFn_eq_evalCNF hn hrc1
  have heq_c2 := restrictFn_eq_evalCNF hn hrc2
  have heq_aa : restrictFn (restrictFn (evalCNF f) v1 a1) v2 a2 = evalCNF faa := by
    rw [heq_c1]; exact restrictFn_eq_evalCNF hnc1_n hraa
  apply mon_f1_xess_pair_rule (bne_iff_ne.mp hvne)
    ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hd1))
    ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hd2))
    (by rw [heq_n1]; exact cnfNonConst_sound hnc_n1)
    (by rw [heq_n2]; exact cnfNonConst_sound hnc_n2)
    (by rw [heq_n1]; exact monLB_mono hpr1 (Nat.le_of_ble_eq_true hlen1))
    (by rw [heq_n2]; exact monLB_mono hpr2 (Nat.le_of_ble_eq_true hlen2))
    (by rw [heq_c1]; exact (isNormCNF_dependsOn_iff hnc1_n v2).mpr ((cnfDependsOn_iff_mem_essVars hs1 v2).mp hx12))
    (by rw [heq_c2]; exact (isNormCNF_dependsOn_iff hnc2_n v1).mpr ((cnfDependsOn_iff_mem_essVars hs2 v1).mp hx21))
    (by rw [heq_aa]; exact cnfNonConst_sound hnc_aa)
    (by rw [heq_aa]; exact haa)
    (Nat.le_of_ble_eq_true hleaa)

/-- Structural induction helper for monotone `FIRST_GATE` over a sorted variable list `vs`. -/
def AllMonPairsKilled (f : BoolFn Nat) (need : Nat) : List Nat → Prop
  | [] => True
  | x :: rest =>
    (∀ y ∈ rest, ∀ a : Bool, MonFirstGateKill f need x y a) ∧ AllMonPairsKilled f need rest

theorem allMonPairsKilled_to_forall {f : BoolFn Nat} {need : Nat} :
    ∀ vs : List Nat, isStrictlySorted vs = true → AllMonPairsKilled f need vs →
      ∀ x ∈ vs, ∀ y ∈ vs, x < y → ∀ a : Bool, MonFirstGateKill f need x y a := by
  intro vs
  induction vs with
  | nil => intro _ _ x hx; simp at hx
  | cons v rest ih =>
    intro hs ⟨hhead, htail⟩ x hx y hy hxy a
    rw [List.mem_cons] at hx hy
    rcases hx with hx1 | hxr <;> rcases hy with hy1 | hyr
    · rw [hx1, hy1] at hxy; exact (Nat.lt_irrefl v hxy).elim
    · rw [hx1]; exact hhead y hyr a
    · rw [hy1] at hxy; have := isStrictlySorted_lt_mem hs x hxr; omega
    · exact ih (isStrictlySorted_tail hs) htail x hxr y hyr hxy a

theorem forall_bool1 {P : Bool → Prop} (h0 : P false) (h1 : P true) : ∀ a : Bool, P a :=
  fun a => match a with | false => h0 | true => h1

theorem p6c_mon_first_gate {f : CNF} {need : Nat} {vs : List Nat}
    (hn : isNormCNF f = true)
    (hvs : essVars f = vs)
    (hge2 : 2 ≤ vs.length)
    (hall : AllMonPairsKilled (evalCNF f) need vs) :
    MonLB (evalCNF f) need := by
  have hs : isStrictlySorted vs = true := hvs ▸ essVars_sorted f
  apply mon_first_gate_rule (isStrictlySorted_nodup hs)
    (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr (hvs.symm ▸ hx))
    (fun x hx => hvs ▸ (isNormCNF_dependsOn_iff hn x).mp hx)
    hge2
  exact allMonPairsKilled_to_forall vs hs hall

/-! ### Compact Term-Mode Constructors for `MonFirstGateKill` -/

theorem mfg_ctrl_x_d1 {f fxc : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hrx : restrictCNF f x a = fxc)
    (hnc : cnfNonConst fxc = true) (hle : need - 2 ≤ nc) (hlb : MonLB (evalCNF fxc) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  apply MonFirstGateKill.ctrl_x 1 (Or.inl rfl)
  · rw [restrictFn_eq_evalCNF hn hrx]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hrx]; exact monLB_mono hlb hle

theorem mfg_ctrl_x_d2 {f fxc fyc : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y a = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc : cnfNonConst fxc = true) (hle : need - 3 ≤ nc) (hlb : MonLB (evalCNF fxc) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply MonFirstGateKill.ctrl_x 2 (Or.inr ⟨rfl, by
    rw [restrictFn_eq_evalCNF hn hry]
    exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx)⟩)
  · rw [restrictFn_eq_evalCNF hn hrx]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hrx]; exact monLB_mono hlb hle

theorem mfg_ctrl_y_d1 {f fyc : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hry : restrictCNF f y a = fyc)
    (hnc : cnfNonConst fyc = true) (hle : need - 2 ≤ nc) (hlb : MonLB (evalCNF fyc) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  apply MonFirstGateKill.ctrl_y 1 (Or.inl rfl)
  · rw [restrictFn_eq_evalCNF hn hry]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hry]; exact monLB_mono hlb hle

theorem mfg_ctrl_y_d2 {f fxc fyc : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y a = fyc)
    (hdy : cnfDependsOn fxc y = true)
    (hnc : cnfNonConst fyc = true) (hle : need - 3 ≤ nc) (hlb : MonLB (evalCNF fyc) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply MonFirstGateKill.ctrl_y 2 (Or.inr ⟨rfl, by
    rw [restrictFn_eq_evalCNF hn hrx]
    exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy)⟩)
  · rw [restrictFn_eq_evalCNF hn hry]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hry]; exact monLB_mono hlb hle

theorem mfg_nctrl_x {f fxnc fyc : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrx : restrictCNF f x (!a) = fxnc) (hry : restrictCNF f y a = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc : cnfNonConst fxnc = true) (hle : need - 2 ≤ nc) (hlb : MonLB (evalCNF fxnc) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply MonFirstGateKill.nctrl_x
    (by rw [restrictFn_eq_evalCNF hn hry]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
  · rw [restrictFn_eq_evalCNF hn hrx]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hrx]; exact monLB_mono hlb hle

theorem mfg_nctrl_y {f fxc fync : CNF} {need nc x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y (!a) = fync)
    (hdy : cnfDependsOn fxc y = true)
    (hnc : cnfNonConst fync = true) (hle : need - 2 ≤ nc) (hlb : MonLB (evalCNF fync) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply MonFirstGateKill.nctrl_y
    (by rw [restrictFn_eq_evalCNF hn hrx]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hry]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hry]; exact monLB_mono hlb hle

theorem mfg_split_pol_x {f fxc fxnc fyc : CNF} {need n1 n2 x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc) (hryc : restrictCNF f y a = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc1 : cnfNonConst fxc = true) (hle1 : need - 4 ≤ n1) (hlb1 : MonLB (evalCNF fxc) n1)
    (hnc2 : cnfNonConst fxnc = true) (hle2 : need - 3 ≤ n2) (hlb2 : MonLB (evalCNF fxnc) n2) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply MonFirstGateKill.split_pol_x
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
  · rw [restrictFn_eq_evalCNF hn hrxc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hrxc]; exact monLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact monLB_mono hlb2 hle2

theorem mfg_split_pol_y {f fxc fyc fync : CNF} {need n1 n2 x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrxc : restrictCNF f x a = fxc) (hryc : restrictCNF f y a = fyc) (hrync : restrictCNF f y (!a) = fync)
    (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fyc = true) (hle1 : need - 4 ≤ n1) (hlb1 : MonLB (evalCNF fyc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : MonLB (evalCNF fync) n2) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply MonFirstGateKill.split_pol_y
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hryc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hryc]; exact monLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrync]; exact monLB_mono hlb2 hle2

theorem mfg_pair_xy {f fxc fyc fc fcd : CNF} {need nc x y dx dy : Nat} {a cx cy : Bool}
    (hn : isNormCNF f = true) (hnc_n : isNormCNF fc = true)
    (hrxc : restrictCNF f x a = fxc) (hryc : restrictCNF f y a = fyc)
    (hrc : restrictCNF f x cx = fc) (hrcd : restrictCNF fc y cy = fcd)
    (hdx : dx = 1 ∨ (dx = 2 ∧ isNormCNF fyc = true ∧ cnfDependsOn fyc x = true))
    (hdy : dy = 1 ∨ (dy = 2 ∧ isNormCNF fxc = true ∧ cnfDependsOn fxc y = true))
    (hnc : cnfNonConst fcd = true) (hle : need - (dx + dy) ≤ nc) (hlb : MonLB (evalCNF fcd) nc) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have heq_cd : restrictFn (restrictFn (evalCNF f) x cx) y cy = evalCNF fcd := by
    rw [restrictFn_eq_evalCNF hn hrc]; exact restrictFn_eq_evalCNF hnc_n hrcd
  apply MonFirstGateKill.pair_xy dx dy
    (by
      rcases hdx with rfl | ⟨rfl, hnyc, hd⟩
      · exact Or.inl rfl
      · right; refine ⟨rfl, ?_⟩
        have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
        rw [restrictFn_eq_evalCNF hn hryc]
        exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hd))
    (by
      rcases hdy with rfl | ⟨rfl, hnxc, hd⟩
      · exact Or.inl rfl
      · right; refine ⟨rfl, ?_⟩
        have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
        rw [restrictFn_eq_evalCNF hn hrxc]
        exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hd))
    cx cy
  · rw [heq_cd]; exact cnfNonConst_sound hnc
  · rw [heq_cd]; exact monLB_mono hlb hle

theorem mfg_dichot5_x {f fxc fxnc fyc fync fnc2 : CNF} {need n1 n2 n3 n4 x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true) (hnyc : isNormCNF fyc = true)
    (hnxnc : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y a = fyc) (hrync : restrictCNF f y (!a) = fync)
    (hrnc2 : restrictCNF fxnc y (!a) = fnc2)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : MonLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : MonLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fxc = true) (hle3 : need - 5 ≤ n3) (hlb3 : MonLB (evalCNF fxc) n3)
    (hnc4 : cnfNonConst fnc2 = true) (hle4 : need - 5 ≤ n4) (hlb4 : MonLB (evalCNF fnc2) n4) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  have heq_nc2 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!a) = evalCNF fnc2 := by
    rw [restrictFn_eq_evalCNF hn hrxnc]; exact restrictFn_eq_evalCNF hnxnc hrnc2
  apply MonFirstGateKill.dichot5_x
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
    (by rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc1)
    (by rw [restrictFn_eq_evalCNF hn hrxnc]; exact monLB_mono hlb1 hle1)
    (by rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2)
    (by rw [restrictFn_eq_evalCNF hn hrync]; exact monLB_mono hlb2 hle2)
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact cnfNonConst_sound hnc3)
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact monLB_mono hlb3 hle3)
    (by rw [heq_nc2]; exact cnfNonConst_sound hnc4)
    (by rw [heq_nc2]; exact monLB_mono hlb4 hle4)

theorem mfg_dichot5_y {f fxc fxnc fyc fync fnc2 : CNF} {need n1 n2 n3 n4 x y : Nat} {a : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true) (hnyc : isNormCNF fyc = true)
    (hnxnc : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y a = fyc) (hrync : restrictCNF f y (!a) = fync)
    (hrnc2 : restrictCNF fxnc y (!a) = fnc2)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : MonLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : MonLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fyc = true) (hle3 : need - 5 ≤ n3) (hlb3 : MonLB (evalCNF fyc) n3)
    (hnc4 : cnfNonConst fnc2 = true) (hle4 : need - 5 ≤ n4) (hlb4 : MonLB (evalCNF fnc2) n4) :
    MonFirstGateKill (evalCNF f) need x y a := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  have heq_nc2 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!a) = evalCNF fnc2 := by
    rw [restrictFn_eq_evalCNF hn hrxnc]; exact restrictFn_eq_evalCNF hnxnc hrnc2
  apply MonFirstGateKill.dichot5_y
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
    (by rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc1)
    (by rw [restrictFn_eq_evalCNF hn hrxnc]; exact monLB_mono hlb1 hle1)
    (by rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2)
    (by rw [restrictFn_eq_evalCNF hn hrync]; exact monLB_mono hlb2 hle2)
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact cnfNonConst_sound hnc3)
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact monLB_mono hlb3 hle3)
    (by rw [heq_nc2]; exact cnfNonConst_sound hnc4)
    (by rw [heq_nc2]; exact monLB_mono hlb4 hle4)

/-- Helper: checking `cnf.contains (sortClause [a, b, c]) = true` yields the 3-clause witness
    needed by `cnf_mon_or_unit_pivot_sound`. -/
theorem clause3_of_contains {cnf : CNF} {a b c : Nat}
    (h : cnf.contains (sortClause [a, b, c]) = true) :
    ∃ cl ∈ cnf, ∀ w, w ∈ cl ↔ w = a ∨ w = b ∨ w = c := by
  refine ⟨sortClause [a, b, c], List.contains_iff_mem.mp h, fun w => ?_⟩
  rw [mem_sortClause_iff]
  simp

/-- Compact term-mode constructor for `MON_OR_UNIT_PIVOT` (`a = true`, wrapping
    `FcKernel.cnf_mon_or_unit_pivot_sound` with `rfl`-discharged side conditions!). -/
theorem mfg_mon_or_unit_pivot
    {f fx0 fy0 fz0 fu0 fv0 fx1 fy1 fu1 fv1 f00 f10 f01 fuv0 f00z1 : CNF}
    {need x y z u v nx0 ny0 nz0 nu0 nv0 nx1 ny1 n10 n01 nuv0 n00z1 : Nat}
    (hn : isNormCNF f = true)
    (hdist : ((x != y) && (x != z) && (x != u) && (x != v) &&
              (y != z) && (y != u) && (y != v) &&
              (z != u) && (z != v) && (u != v)) = true)
    (hc_xyz : f.contains (sortClause [x, y, z]) = true)
    (hc_zuv : f.contains (sortClause [z, u, v]) = true)
    (hrx0 : restrictCNF f x false = fx0) (hry0 : restrictCNF f y false = fy0)
    (hrz0 : restrictCNF f z false = fz0) (hru0 : restrictCNF f u false = fu0)
    (hrv0 : restrictCNF f v false = fv0)
    (hrx1 : restrictCNF f x true = fx1) (hry1 : restrictCNF f y true = fy1)
    (hru1 : restrictCNF f u true = fu1) (hrv1 : restrictCNF f v true = fv1)
    (hr00 : restrictCNF fx0 y false = f00) (hr10 : restrictCNF fx1 y false = f10)
    (hr01 : restrictCNF fx0 y true = f01) (hruv0 : restrictCNF fu0 v false = fuv0)
    (hr00z1 : restrictCNF f00 z true = f00z1)
    (hn_all : (isNormCNF fx0 && isNormCNF fu0 && isNormCNF fx1 && isNormCNF fy1 &&
               isNormCNF fu1 && isNormCNF fv1 && isNormCNF f00) = true)
    (hess_all : (cnfDependsOn fy1 x && cnfDependsOn fx1 y && cnfDependsOn fx1 z && cnfDependsOn fy1 z &&
                 cnfDependsOn fv1 u && cnfDependsOn fu1 v && cnfDependsOn f00 u && cnfDependsOn f00 v) = true)
    (hnc_all : (cnfNonConst fx0 && cnfNonConst fy0 && cnfNonConst fz0 && cnfNonConst fu0 && cnfNonConst fv0 &&
                cnfNonConst fx1 && cnfNonConst fy1 && cnfNonConst f00 && cnfNonConst f10 && cnfNonConst f01 &&
                cnfNonConst fuv0 && cnfNonConst f00z1) = true)
    (hle_all : (Nat.ble (need - 3) nx0 && Nat.ble (need - 3) ny0 && Nat.ble (need - 3) nz0 &&
                Nat.ble (need - 3) nu0 && Nat.ble (need - 3) nv0 &&
                Nat.ble (need - 5) nx1 && Nat.ble (need - 5) ny1 &&
                Nat.ble (need - 6) n10 && Nat.ble (need - 6) n01 && Nat.ble (need - 6) nuv0 &&
                Nat.ble (need - 7) n00z1) = true)
    (hlb_x0 : MonLB (evalCNF fx0) nx0) (hlb_y0 : MonLB (evalCNF fy0) ny0)
    (hlb_z0 : MonLB (evalCNF fz0) nz0) (hlb_u0 : MonLB (evalCNF fu0) nu0)
    (hlb_v0 : MonLB (evalCNF fv0) nv0)
    (hlb_x1 : MonLB (evalCNF fx1) nx1) (hlb_y1 : MonLB (evalCNF fy1) ny1)
    (hlb_10 : MonLB (evalCNF f10) n10) (hlb_01 : MonLB (evalCNF f01) n01)
    (hlb_uv0 : MonLB (evalCNF fuv0) nuv0) (hlb_00z1 : MonLB (evalCNF f00z1) n00z1) :
    MonFirstGateKill (evalCNF f) need x y true := by
  simp only [Bool.and_eq_true, bne_iff_ne] at hdist hn_all hess_all hnc_all hle_all
  rcases hdist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hxy, hxz⟩, hxu⟩, hxv⟩, hyz⟩, hyu⟩, hyv⟩, hzu⟩, hzv⟩, huv⟩
  rcases hn_all with ⟨⟨⟨⟨⟨⟨hnx0, hnu0⟩, hnx1⟩, hny1⟩, hnu1⟩, hnv1⟩, hn00⟩
  rcases hess_all with ⟨⟨⟨⟨⟨⟨⟨hd_xy1, hd_yx1⟩, hd_zx1⟩, hd_zy1⟩, hd_uv1⟩, hd_vu1⟩, hd_u00⟩, hd_v00⟩
  rcases hnc_all with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnc_x0, hnc_y0⟩, hnc_z0⟩, hnc_u0⟩, hnc_v0⟩, hnc_x1⟩, hnc_y1⟩, hnc_00⟩, hnc_10⟩, hnc_01⟩, hnc_uv0⟩, hnc_00z1⟩
  rcases hle_all with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle_x0, hle_y0⟩, hle_z0⟩, hle_u0⟩, hle_v0⟩, hle_x1⟩, hle_y1⟩, hle_10⟩, hle_01⟩, hle_uv0⟩, hle_00z1⟩
  have heq_x0 := restrictFn_eq_evalCNF hn hrx0
  have heq_y0 := restrictFn_eq_evalCNF hn hry0
  have heq_z0 := restrictFn_eq_evalCNF hn hrz0
  have heq_u0 := restrictFn_eq_evalCNF hn hru0
  have heq_v0 := restrictFn_eq_evalCNF hn hrv0
  have heq_x1 := restrictFn_eq_evalCNF hn hrx1
  have heq_y1 := restrictFn_eq_evalCNF hn hry1
  have heq_u1 := restrictFn_eq_evalCNF hn hru1
  have heq_v1 := restrictFn_eq_evalCNF hn hrv1
  have heq_00 : restrictFn (restrictFn (evalCNF f) x false) y false = evalCNF f00 := by
    rw [heq_x0]; exact restrictFn_eq_evalCNF hnx0 hr00
  have heq_10 : restrictFn (restrictFn (evalCNF f) x true) y false = evalCNF f10 := by
    rw [heq_x1]; exact restrictFn_eq_evalCNF hnx1 hr10
  have heq_01 : restrictFn (restrictFn (evalCNF f) x false) y true = evalCNF f01 := by
    rw [heq_x0]; exact restrictFn_eq_evalCNF hnx0 hr01
  have heq_uv0 : restrictFn (restrictFn (evalCNF f) u false) v false = evalCNF fuv0 := by
    rw [heq_u0]; exact restrictFn_eq_evalCNF hnu0 hruv0
  have heq_00z1 : restrictFn (restrictFn (restrictFn (evalCNF f) x false) y false) z true = evalCNF f00z1 := by
    rw [heq_00]; exact restrictFn_eq_evalCNF hn00 hr00z1
  have mkDep : ∀ {g : CNF} {w : Nat}, isNormCNF g = true → cnfDependsOn g w = true → DependsOn (evalCNF g) w := by
    intro g w hng hdg
    exact (isNormCNF_dependsOn_iff hng w).mpr ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hng c hc).2) w).mp hdg)
  apply MonFirstGateKill.custom
  intro C hmin hsz hpos hop0 huse_x huse_y
  have hop_or : (C.gate 0).op = .or := by cases h : (C.gate 0).op <;> simp_all [GateOp.ctrlVal]
  exact cnf_mon_or_unit_pivot_sound f hn hxy hxz hxu hxv hyz hyu hyv hzu hzv huv
    (clause3_of_contains hc_xyz) (clause3_of_contains hc_zuv)
    (heq_y1 ▸ mkDep hny1 hd_xy1) (heq_x1 ▸ mkDep hnx1 hd_yx1)
    (heq_x1 ▸ mkDep hnx1 hd_zx1) (heq_y1 ▸ mkDep hny1 hd_zy1)
    (heq_v1 ▸ mkDep hnv1 hd_uv1) (heq_u1 ▸ mkDep hnu1 hd_vu1)
    (heq_00 ▸ mkDep hn00 hd_u00) (heq_00 ▸ mkDep hn00 hd_v00)
    (heq_x0 ▸ cnfNonConst_sound hnc_x0) (heq_y0 ▸ cnfNonConst_sound hnc_y0)
    (heq_z0 ▸ cnfNonConst_sound hnc_z0) (heq_u0 ▸ cnfNonConst_sound hnc_u0)
    (heq_v0 ▸ cnfNonConst_sound hnc_v0) (heq_x1 ▸ cnfNonConst_sound hnc_x1)
    (heq_y1 ▸ cnfNonConst_sound hnc_y1) (heq_00 ▸ cnfNonConst_sound hnc_00)
    (heq_10 ▸ cnfNonConst_sound hnc_10) (heq_01 ▸ cnfNonConst_sound hnc_01)
    (heq_uv0 ▸ cnfNonConst_sound hnc_uv0) (heq_00z1 ▸ cnfNonConst_sound hnc_00z1)
    (heq_x0 ▸ monLB_mono hlb_x0 (Nat.le_of_ble_eq_true hle_x0))
    (heq_y0 ▸ monLB_mono hlb_y0 (Nat.le_of_ble_eq_true hle_y0))
    (heq_z0 ▸ monLB_mono hlb_z0 (Nat.le_of_ble_eq_true hle_z0))
    (heq_u0 ▸ monLB_mono hlb_u0 (Nat.le_of_ble_eq_true hle_u0))
    (heq_v0 ▸ monLB_mono hlb_v0 (Nat.le_of_ble_eq_true hle_v0))
    (heq_x1 ▸ monLB_mono hlb_x1 (Nat.le_of_ble_eq_true hle_x1))
    (heq_y1 ▸ monLB_mono hlb_y1 (Nat.le_of_ble_eq_true hle_y1))
    (heq_10 ▸ monLB_mono hlb_10 (Nat.le_of_ble_eq_true hle_10))
    (heq_01 ▸ monLB_mono hlb_01 (Nat.le_of_ble_eq_true hle_01))
    (heq_uv0 ▸ monLB_mono hlb_uv0 (Nat.le_of_ble_eq_true hle_uv0))
    (heq_00z1 ▸ monLB_mono hlb_00z1 (Nat.le_of_ble_eq_true hle_00z1))
    hmin hsz hpos hop_or huse_x huse_y

/-- Bridge a CNF lower bound directly to `coverFn G` up to variable relabeling `m`. -/
theorem fcLB_cover_of_cnf_relabel {G : FinGraph} {f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m (coverCNF G)).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m (coverCNF G)).contains c) = true)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (coverFn G) k :=
  p6c_fc_relabel m h12 h21 hlb

theorem monLB_cover_of_cnf_relabel {G : FinGraph} {f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m (coverCNF G)).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m (coverCNF G)).contains c) = true)
    (hlb : MonLB (evalCNF f_tgt) k) :
    MonLB (coverFn G) k :=
  p6c_mon_relabel m h12 h21 hlb

end FcKernel.P6C
