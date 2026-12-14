import FcKernel.Q3Cover19Rules

namespace FcKernel
open Classical

/-!
# Soundness of `DAG_DESCENT_FG` (Zero-Slack Topological Infinite Descent)
# and Bonus Universal Disjoint-`ESS` / Disjoint-`NON_RO` Conjunction Theorems

Pure Lean 4.36.0 trusted kernel (zero `sorry`, zero `native_decide`, zero extra axioms):
- `min_out_eq_last`: in any minimum circuit of size `> 0`, `C.out.wire = .gate (C.size - 1)`.
- `min_two_gate_collapse`: 2-to-1 gate collapse when `g1 < g2` share a variable and `fo(g1) = 1` into `g2`.
- `constUnder_of_inConst_one_ctrl`, `deadUnder_mono`, `not_dependsOn_of_cut_gate`, `countTrue_ge_list`.
- `dag_descent_gate0_step`: Steps 1–6 proving every topologically first gate `0` has `fo(0) = 1`
  into `s = (0, K)` where `K` is a gate with `fo(K) ≥ 2`.
- `dag_descent_fg_rule`: Step 7 finite-DAG infinite descent contradiction (`FcLB f need`).
- `cnf_dag_descent_fg`, `fg_desc_kill`, `fg_desc_km99`: computable CNF term-mode wrappers.
-/

/-! ### Section 1: Core Circuit Helpers -/

theorem min_out_eq_last {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) :
    C.out.wire = .gate (C.size - 1) := by
  rcases min_gate_live hmin (show C.size - 1 < C.size by omega) with ho | ⟨k, hgt, hlt, _⟩
  · exact ho
  · omega

theorem min_essential_used {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {v : α} (hd : DependsOn f v) :
    C.out.wire = .var v ∨ ∃ g < C.size, (C.gate g).usesWire (.var v) := by
  apply Classical.byContradiction
  intro hno
  exact not_dependsOn_of_not_used hmin.1 (fun i hi hu => hno (Or.inr ⟨i, hi, hu⟩))
    (fun ho => hno (Or.inl ho)) (hmin.2.1.symm ▸ hd)

theorem gate_third_wire_eq {α : Type} {g : Gate α} {w1 w2 w3 : Wire α}
    (h1 : g.usesWire w1) (h2 : g.usesWire w2) (h3 : g.usesWire w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) : w2 = w3 := by
  rcases h1 with h1 | h1
  · have h2r : g.rhs.wire = w2 := by rcases h2 with h2 | h2; exact (h12 (h1.symm.trans h2)).elim; exact h2
    have h3r : g.rhs.wire = w3 := by rcases h3 with h3 | h3; exact (h13 (h1.symm.trans h3)).elim; exact h3
    exact h2r.symm.trans h3r
  · have h2l : g.lhs.wire = w2 := by rcases h2 with h2 | h2; exact h2; exact (h12 (h1.symm.trans h2)).elim
    have h3l : g.lhs.wire = w3 := by rcases h3 with h3 | h3; exact h3; exact (h13 (h1.symm.trans h3)).elim
    exact h2l.symm.trans h3l

theorem gate0_not_deadUnder_other_var {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) {x y w : α} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hwl : (C.gate 0).lhs.wire = .var x) (hwr : (C.gate 0).rhs.wire = .var y) (c : Bool) :
    deadUnder C (assign1 w c) 0 = false := by
  have h0c : constUnder C (assign1 w c) 0 = false := by
    cases hc : constUnder C (assign1 w c) 0
    · rfl
    · exfalso
      rw [constUnder_iff] at hc; rcases hc with ⟨b0, hb0⟩
      have h0 := hb0 (fun _ => false)
      have h1 := hb0 (fun v => if v = x then true else false)
      have h2 := hb0 (fun v => if v = y then true else false)
      have h3 := hb0 (fun _ => true)
      rw [Circuit.evalGate_eq hmin.1 _ hpos] at h0 h1 h2 h3
      simp only [Circuit.evalLit, Circuit.evalWire, hwl, hwr, applyPartial, assign1,
                 hwx.symm, hwy.symm, hxy, Ne.symm hxy, ite_true, ite_false] at h0 h1 h2 h3
      cases hop : (C.gate 0).op <;> cases hln : (C.gate 0).lhs.neg <;>
        cases hrn : (C.gate 0).rhs.neg <;> cases b0 <;>
        simp [hop, hln, hrn, GateOp.eval] at h0 h1 h2 h3
  simp [deadUnder, frontierUnder, h0c, hwl, hwr, wireConstUnder, assign1, hwx.symm, hwy.symm]

theorem countTrue_ge_list {P : Nat → Bool} {n : Nat} {L : List Nat}
    (hnd : L.Nodup) (hmem : ∀ g ∈ L, g < n ∧ P g = true) :
    L.length ≤ countTrue P n := by
  have h1 := countTrue_mem_list hnd (fun g hg => (hmem g hg).1)
  rw [← h1]
  have hle : ∀ t, countTrue (fun u => L.any (fun g => u == g)) t ≤ countTrue P t := by
    intro t; induction t with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      simp only [countTrue]
      by_cases ha : (L.any (fun g => m == g)) = true
      · rcases List.any_eq_true.mp ha with ⟨g, hg, hmg⟩
        rw [beq_iff_eq] at hmg; subst hmg
        simp only [ha, (hmem m hg).2, ite_true]; omega
      · simp [ha]; split <;> omega
  exact hle n

theorem exists_second_consumer {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {w : Wire α} (hfo : 2 ≤ fanout C w)
    {s : Nat} (hs : s < C.size) :
    ∃ k < C.size, k ≠ s ∧ (C.gate k).usesWire w := by
  apply Classical.byContradiction
  intro hno
  have hle1 : fanout C w ≤ 1 := by
    unfold fanout
    have hslot_le : ∀ i < C.size, slotUses (C.gate i) w ≤ if i == s then 1 else 0 := by
      intro i hi
      by_cases his : i = s
      · subst his
        simp only [beq_self_eq_true, ite_true, slotUses]
        have hdis := min_distinct_inputs hmin hi
        split <;> split
        · rename_i hl hr; exact (hdis (hl.trans hr.symm)).elim
        · omega
        · omega
        · omega
      · simp only [beq_false_of_ne his, Bool.false_eq_true, ite_false]
        have hnu : ¬ (C.gate i).usesWire w := fun hu => hno ⟨i, hi, his, hu⟩
        unfold Gate.usesWire at hnu
        unfold slotUses
        split
        · rename_i hl; exact (hnu (Or.inl hl)).elim
        · split
          · rename_i hr; exact (hnu (Or.inr hr)).elim
          · omega
    have hsum_le := sumNat_le hslot_le
    have hsum1 : sumNat (fun i => if i == s then 1 else 0) C.size = 1 := by
      rw [sumNat_eq_countTrue]
      have haux : ∀ t, countTrue (fun i => i == s) t = if s < t then 1 else 0 := by
        intro t; induction t with
        | zero => simp [countTrue]
        | succ m ih =>
          simp only [countTrue, ih]
          by_cases hms : m = s
          · subst hms; simp
          · simp [beq_false_of_ne hms]; split <;> split <;> omega
      rw [haux C.size]; simp [hs]
    omega
  omega

/-- 2-to-1 gate collapse: if `g1 < g2 < C.size`, `C.out ≠ .gate g1`, `g1` only feeds `g2`,
    and BOTH `g1` and `g2` use `var x` while `g2` also uses `gate g1`, then `C` is NOT minimum! -/
theorem min_two_gate_collapse {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {g1 g2 : Nat} (h12 : g1 < g2) (hg2 : g2 < C.size)
    (hno_out1 : C.out.wire ≠ .gate g1)
    (honly1 : ∀ k < C.size, k ≠ g2 → ¬ (C.gate k).usesWire (.gate g1))
    {x : α} (h1x : (C.gate g1).usesWire (.var x))
    (h2x : (C.gate g2).usesWire (.var x)) (h21 : (C.gate g2).usesWire (.gate g1)) :
    False := by
  have hg1 : g1 < C.size := Nat.lt_trans h12 hg2
  have hxg1 : (Wire.var x : Wire α) ≠ .gate g1 := by simp
  rcases gate_other_wire_uses hmin hg1 h1x with ⟨w, nx1, nw1, hw_lt, _, _, hev1, _⟩
  rcases gate_two_wires hmin.1 hg2 hxg1 h2x h21 with ⟨nx2, n12, hev2, _, _⟩
  let h2 : Bool → Bool → Bool := fun ax aw =>
    (C.gate g2).op.eval (xor ax nx2) (xor ((C.gate g1).op.eval (xor ax nx1) (xor aw nw1)) n12)
  let a : Bool := xor (C.gate g2).op.ctrlVal nx2
  have h2c : h2 a false = h2 a true := by
    simp only [h2, a]
    cases op2 : (C.gate g2).op <;> cases nx2 <;> simp [GateOp.ctrlVal, GateOp.eval]
  have hev2' : ∀ env, C.evalGate env g2 = h2 (env x) (C.evalWire env w) := by
    intro env; rw [hev2 env]; simp only [Circuit.evalWire, hev1 env, h2]
  rcases two_var_dm_synth h2 a h2c with ⟨b, hb⟩ | ⟨neg, hneg⟩ | ⟨op, na, nw, hop⟩
  · exact min_no_reducible_gate hmin hg2 (r := Lit.const b) trivial
      (fun env => by rw [hev2' env, hb, Circuit.evalLit_const])
  · exact min_no_reducible_gate hmin hg2 (r := ⟨.var x, neg⟩) trivial
      (fun env => by rw [hev2' env, hneg]; rfl)
  · let gNew : Gate α := ⟨op, ⟨.var x, na⟩, ⟨w, nw⟩⟩
    have hgNew_lt : gNew.lt g2 := ⟨trivial, Wire.lt_mono hw_lt (Nat.le_of_lt h12)⟩
    let C1 := replaceGate C g2 gNew
    have hC1wf := replaceGate_wf hmin.1 hgNew_lt
    have hC1ev : C1.eval = f := by
      rw [replaceGate_eval hmin.1 hgNew_lt (fun env => by rw [hev2' env, hop]; rfl), hmin.2.1]
    have hno1 : ∀ k < C1.size, ¬ (C1.gate k).usesWire (.gate g1) := by
      intro k hk huse
      simp only [C1, replaceGate] at hk huse
      by_cases hkg : k = g2
      · subst hkg; simp only [ite_true, gNew, Gate.usesWire] at huse
        rcases huse with h1 | h2
        · cases h1
        · rw [h2] at hw_lt; exact Nat.lt_irrefl g1 hw_lt
      · simp only [hkg, ite_false] at huse; exact honly1 k hk hkg huse
    let C2 := inlineGate C1 g1 (Lit.const false)
    have hC2wf := inlineGate_wf hC1wf hg1 (r := Lit.const false) trivial
    have hC2ev : C2.eval = f := by
      rw [inlineGate_eval_unused hC1wf hg1 hno1 hno_out1, hC1ev]
    have hle := hmin.2.2 C2 hC2wf hC2ev
    simp only [C2, C1, inlineGate, replaceGate] at hle; omega

theorem constUnder_mono {α : Type} {C : Circuit α} {σ σ' : α → Option Bool}
    (hext : ∀ z b, σ z = some b → σ' z = some b) {i : Nat}
    (hc : constUnder C σ i = true) :
    constUnder C σ' i = true := by
  rw [constUnder_iff] at hc ⊢
  rcases hc with ⟨b, hb⟩
  refine ⟨b, fun env => ?_⟩
  have hcomp : applyPartial σ' env = applyPartial σ (applyPartial σ' env) := by
    funext z; simp only [applyPartial]
    cases h : σ z with
    | none => rfl
    | some v => rw [hext z v h]
  rw [hcomp, hb (applyPartial σ' env)]

theorem wireConstUnder_mono {α : Type} {C : Circuit α} {σ σ' : α → Option Bool}
    (hext : ∀ z b, σ z = some b → σ' z = some b) {w : Wire α}
    (hw : wireConstUnder C σ w = true) :
    wireConstUnder C σ' w = true := by
  cases w with
  | const _ => rfl
  | var z =>
    simp only [wireConstUnder] at hw ⊢
    cases h : σ z with
    | none => simp [h] at hw
    | some b => rw [hext z b h]; rfl
  | gate j =>
    simp only [wireConstUnder, Bool.and_eq_true] at hw ⊢
    exact ⟨hw.1, constUnder_mono hext hw.2⟩

theorem deadUnder_mono {α : Type} {C : Circuit α} {σ σ' : α → Option Bool}
    (hext : ∀ z b, σ z = some b → σ' z = some b) {i : Nat}
    (hd : deadUnder C σ i = true) :
    deadUnder C σ' i = true := by
  cases hc' : constUnder C σ' i
  · simp only [deadUnder, frontierUnder, hc', Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
    have hc : constUnder C σ i = false := by
      cases h : constUnder C σ i
      · rfl
      · rw [constUnder_mono hext h] at hc'; cases hc'
    simp only [deadUnder, frontierUnder, hc, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true] at hd
    rcases hd with hl | hr
    · exact Or.inl (wireConstUnder_mono hext hl)
    · exact Or.inr (wireConstUnder_mono hext hr)
  · simp [deadUnder, hc']

theorem constUnder_of_both_wc {α : Type} {C : Circuit α} (hwf : C.WellFormed)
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

theorem deadUnder_of_uses_wireConst {α : Type} {C : Circuit α} (σ : α → Option Bool)
    {i : Nat} {w : Wire α} (huse : (C.gate i).usesWire w) (hw : wireConstUnder C σ w = true) :
    deadUnder C σ i = true := by
  cases hc : constUnder C σ i
  · simp only [deadUnder, frontierUnder, hc, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rcases huse with hl | hr
    · exact Or.inl (hl ▸ hw)
    · exact Or.inr (hr ▸ hw)
  · simp [deadUnder, hc]

theorem deadUnder_of_uses_const {α : Type} {C : Circuit α} (σ : α → Option Bool)
    {i j : Nat} (hj : j < C.size) (huse : (C.gate i).usesWire (.gate j))
    (hcj : constUnder C σ j = true) :
    deadUnder C σ i = true :=
  deadUnder_of_uses_wireConst σ huse (by simp [wireConstUnder, hj, hcj])

theorem deadUnder_of_uses_var {α : Type} {C : Circuit α} (σ : α → Option Bool)
    {i : Nat} {v : α} (huse : (C.gate i).usesWire (.var v)) (hσ : (σ v).isSome = true) :
    deadUnder C σ i = true :=
  deadUnder_of_uses_wireConst σ huse (by simp [wireConstUnder, hσ])

theorem wire_nonconst_witness {α : Type} [DecidableEq α] {C : Circuit α} (σ : α → Option Bool)
    {w : Wire α} (hlt : w.lt C.size) (hnc : wireConstUnder C σ w = false) :
    ∃ e1 e2 : α → Bool, C.evalWire (applyPartial σ e1) w ≠ C.evalWire (applyPartial σ e2) w := by
  cases w with
  | const _ => simp [wireConstUnder] at hnc
  | var z =>
    simp only [wireConstUnder] at hnc
    have hnone : σ z = none := by cases h : σ z <;> simp [h] at hnc ⊢
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp [Circuit.evalWire, applyPartial, hnone]
  | gate j =>
    have hj : j < C.size := hlt
    simp only [wireConstUnder, hj, decide_true, Bool.true_and] at hnc
    apply Classical.byContradiction
    intro hall
    have hconst : constUnder C σ j = true := by
      rw [constUnder_iff]
      refine ⟨C.evalGate (applyPartial σ (fun _ => false)) j, fun env => ?_⟩
      apply Classical.byContradiction
      intro hne
      exact hall ⟨env, fun _ => false, hne⟩
    rw [hconst] at hnc; cases hnc

theorem constUnder_of_inConst_one_ctrl {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) {i : Nat} (hi : i < C.size)
    (hci : constUnder C σ i = true) :
    (wireConstUnder C σ (C.gate i).lhs.wire = true →
     wireConstUnder C σ (C.gate i).rhs.wire = false →
     ∀ bl, (∀ env, C.evalWire (applyPartial σ env) (C.gate i).lhs.wire = bl) →
       xor bl (C.gate i).lhs.neg = (C.gate i).op.ctrlVal) ∧
    (wireConstUnder C σ (C.gate i).rhs.wire = true →
     wireConstUnder C σ (C.gate i).lhs.wire = false →
     ∀ br, (∀ env, C.evalWire (applyPartial σ env) (C.gate i).rhs.wire = br) →
       xor br (C.gate i).rhs.neg = (C.gate i).op.ctrlVal) := by
  have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
  rw [constUnder_iff] at hci
  rcases hci with ⟨c, hc⟩
  constructor
  · intro _ hr_nc bl hbl
    rcases wire_nonconst_witness σ (Wire.lt_mono hr_lt (Nat.le_of_lt hi)) hr_nc with ⟨e1, e2, hne⟩
    have heq : C.evalGate (applyPartial σ e1) i = C.evalGate (applyPartial σ e2) i := by
      rw [hc e1, hc e2]
    rw [Circuit.evalGate_eq hwf _ hi, Circuit.evalGate_eq hwf _ hi] at heq
    simp only [Circuit.evalLit, hbl e1, hbl e2] at heq
    cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;>
      cases hrn : (C.gate i).rhs.neg <;>
      cases hv1 : C.evalWire (applyPartial σ e1) (C.gate i).rhs.wire <;>
      cases hv2 : C.evalWire (applyPartial σ e2) (C.gate i).rhs.wire <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]
  · intro _ hl_nc br hbr
    rcases wire_nonconst_witness σ (Wire.lt_mono hl_lt (Nat.le_of_lt hi)) hl_nc with ⟨e1, e2, hne⟩
    have heq : C.evalGate (applyPartial σ e1) i = C.evalGate (applyPartial σ e2) i := by
      rw [hc e1, hc e2]
    rw [Circuit.evalGate_eq hwf _ hi, Circuit.evalGate_eq hwf _ hi] at heq
    simp only [Circuit.evalLit, hbr e1, hbr e2] at heq
    cases hop : (C.gate i).op <;> cases br <;> cases hln : (C.gate i).lhs.neg <;>
      cases hrn : (C.gate i).rhs.neg <;>
      cases hv1 : C.evalWire (applyPartial σ e1) (C.gate i).lhs.wire <;>
      cases hv2 : C.evalWire (applyPartial σ e2) (C.gate i).lhs.wire <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]

theorem not_dependsOn_of_cut_gate {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) {v : α} {g : Nat}
    (honly_v : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g)
    (hno_ov : C.out.wire ≠ .var v)
    (hcut : constUnder C σ g = true ∨
      (C.out.wire ≠ .gate g ∧
       ∃ u, (∀ j < C.size, (C.gate j).usesWire (.gate g) → j = u) ∧ constUnder C σ u = true)) :
    ¬ DependsOn (restrictPartial C.eval σ) v := by
  rintro ⟨env, hne⟩
  let e0 := applyPartial σ (update env v false)
  let e1 := applyPartial σ (update env v true)
  have hvar_eq : ∀ z, z ≠ v → e0 z = e1 z := by
    intro z hzv; simp [e0, e1, applyPartial, update_other env hzv]
  have hconst_eq : ∀ u, constUnder C σ u = true → C.evalGate e0 u = C.evalGate e1 u := by
    intro u hcu
    rw [constUnder_iff] at hcu
    rcases hcu with ⟨b, hb⟩
    rw [hb (update env v false), hb (update env v true)]
  rcases hcut with hcg | ⟨hno_og, u, honly_g, hcu⟩
  · have hall : ∀ i < C.size, C.evalGate e0 i = C.evalGate e1 i := by
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        by_cases hig : i = g
        · rw [hig]; exact hconst_eq g hcg
        · rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi]
          have hno_vi : ¬ (C.gate i).usesWire (.var v) := fun hu => hig (honly_v i hi hu)
          have hL : ∀ l : Lit α, l.wire.lt i → l.wire ≠ .var v → C.evalLit e0 l = C.evalLit e1 l := by
            intro l hlt hnv
            cases hw : l.wire with
            | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
            | var z =>
              have hzv : z ≠ v := fun h => hnv (by rw [hw, h])
              simp [Circuit.evalLit, Circuit.evalWire, hw, hvar_eq z hzv]
            | gate j =>
              rw [hw] at hlt
              simp [Circuit.evalLit, Circuit.evalWire, hw, ih j hlt (Nat.lt_trans hlt hi)]
          have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
          rw [hL _ hl_lt (fun h => hno_vi (Or.inl h)), hL _ hr_lt (fun h => hno_vi (Or.inr h))]
    apply hne
    simp only [restrictPartial, Circuit.eval, Circuit.evalLit]
    have hwf2 := hwf.2
    cases ho : C.out.wire with
    | const _ => simp [Circuit.evalWire]
    | var z =>
      have hzv : z ≠ v := fun h => hno_ov (by rw [ho, h])
      simp [Circuit.evalWire]; exact hvar_eq z hzv
    | gate m =>
      rw [ho] at hwf2
      simp [Circuit.evalWire]; exact hall m hwf2
  · have hall : ∀ i < C.size, i ≠ g → C.evalGate e0 i = C.evalGate e1 i := by
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi hig
        by_cases hiu : i = u
        · rw [hiu]; exact hconst_eq u hcu
        · rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi]
          have hno_vi : ¬ (C.gate i).usesWire (.var v) := fun hu => hig (honly_v i hi hu)
          have hno_gi : ¬ (C.gate i).usesWire (.gate g) := fun hu => hiu (honly_g i hi hu)
          have hL : ∀ l : Lit α, l.wire.lt i → l.wire ≠ .var v → l.wire ≠ .gate g →
              C.evalLit e0 l = C.evalLit e1 l := by
            intro l hlt hnv hng
            cases hw : l.wire with
            | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
            | var z =>
              have hzv : z ≠ v := fun h => hnv (by rw [hw, h])
              simp [Circuit.evalLit, Circuit.evalWire, hw, hvar_eq z hzv]
            | gate j =>
              rw [hw] at hlt hng
              have hjg : j ≠ g := fun h => hng (by rw [h])
              simp [Circuit.evalLit, Circuit.evalWire, hw, ih j hlt (Nat.lt_trans hlt hi) hjg]
          have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
          rw [hL _ hl_lt (fun h => hno_vi (Or.inl h)) (fun h => hno_gi (Or.inl h)),
              hL _ hr_lt (fun h => hno_vi (Or.inr h)) (fun h => hno_gi (Or.inr h))]
    apply hne
    simp only [restrictPartial, Circuit.eval, Circuit.evalLit]
    have hwf2 := hwf.2
    cases ho : C.out.wire with
    | const _ => simp [Circuit.evalWire]
    | var z =>
      have hzv : z ≠ v := fun h => hno_ov (by rw [ho, h])
      simp [Circuit.evalWire]; exact hvar_eq z hzv
    | gate m =>
      rw [ho] at hwf2
      have hmg : m ≠ g := fun h => hno_og (by rw [ho, h])
      simp [Circuit.evalWire]; exact hall m hwf2 hmg

/-! ### Section 2: `assign3` Helper -/

def assign3 {α : Type} [DecidableEq α] (x : α) (vx : Bool) (y : α) (vy : Bool) (z : α) (vz : Bool) :
    α → Option Bool :=
  fun w => if w = x then some vx else if w = y then some vy else if w = z then some vz else none

theorem restrictPartial_assign3 {α : Type} [DecidableEq α] (f : BoolFn α)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (vx vy vz : Bool) :
    restrictPartial f (assign3 x vx y vy z vz) =
      restrictFn (restrictFn (restrictFn f x vx) y vy) z vz := by
  funext env
  simp only [restrictPartial, restrictFn]
  congr 1; funext w
  by_cases hwx : w = x
  · subst hwx; simp [applyPartial, assign3, update]
  · by_cases hwy : w = y
    · subst hwy; simp [applyPartial, assign3, update, hwx]
    · by_cases hwz : w = z
      · subst hwz; simp [applyPartial, assign3, update, hwx, hwy]
      · simp [applyPartial, assign3, update, hwx, hwy, hwz]

theorem assign2_ext_assign3 {α : Type} [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (vx vy vz : Bool) :
    ∀ w b, assign2 x vx y vy w = some b → assign3 x vx y vy z vz w = some b := by
  intro w b h
  by_cases hwx : w = x
  · subst hwx; simp [assign2, assign3] at h ⊢; exact h
  · by_cases hwy : w = y
    · subst hwy; simp [assign2, assign3, hwx] at h ⊢; exact h
    · simp [assign2, hwx, hwy] at h

/-! ### Section 3: `DescentQuad` and Steps 1–6 on Gate `0` (`dag_descent_gate0_step`) -/

/-- The local `km = 99` Descent witness for an adjacent `(1, 1)` pair `(x, y)` with witness `z`. -/
structure DescentQuadWith {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (x y z : α) (a b : Bool) : Prop where
  ha : a = true
  hb : b = true
  hdx : DependsOn (restrictFn f y true) x
  hdy : DependsOn (restrictFn f x true) y
  hzx : z ≠ x
  hzy : z ≠ y
  hdz : DependsOn f z
  hnc_00 : NonConst (restrictFn (restrictFn f x false) y false)
  hlb_00 : FcLB (restrictFn (restrictFn f x false) y false) (need - 6)
  hnc_00z1 : NonConst (restrictFn (restrictFn (restrictFn f x false) y false) z true)
  hlb_00z1 : FcLB (restrictFn (restrictFn (restrictFn f x false) y false) z true) (need - 7)
  hnc_10 : NonConst (restrictFn (restrictFn f x true) y false)
  hlb_10 : FcLB (restrictFn (restrictFn f x true) y false) (need - 6)
  hnc_10z0 : NonConst (restrictFn (restrictFn (restrictFn f x true) y false) z false)
  hlb_10z0 : FcLB (restrictFn (restrictFn (restrictFn f x true) y false) z false) (need - 7)
  hnc_01 : NonConst (restrictFn (restrictFn f x false) y true)
  hlb_01 : FcLB (restrictFn (restrictFn f x false) y true) (need - 6)
  hnc_01z0 : NonConst (restrictFn (restrictFn (restrictFn f x false) y true) z false)
  hlb_01z0 : FcLB (restrictFn (restrictFn (restrictFn f x false) y true) z false) (need - 7)
  hdep_00z : DependsOn (restrictFn (restrictFn f x false) y false) z
  hdep_10z : DependsOn (restrictFn (restrictFn f x true) y false) z
  hdep_01z : DependsOn (restrictFn (restrictFn f x false) y true) z
  hdep_x1z : DependsOn (restrictFn f x true) z
  hdep_y1z : DependsOn (restrictFn f y true) z
  hdep_z1w : ∀ w : α, DependsOn f w → w ≠ x → w ≠ y → w ≠ z → DependsOn (restrictFn f z true) w

def DescentQuad {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (x y : α) (a b : Bool) : Prop :=
  ∃ z : α, DescentQuadWith f need x y z a b

set_option maxHeartbeats 1200000 in
/-- **Steps 1–6 on Gate `0`:** Under global `v=0 ≥ need-3, v=1 ≥ need-5` bounds and per-quad
    `(FirstGateKillExt x y ∨ FirstGateKillExt y x) ∨ DescentQuad`, gate `0` MUST have `fo(0) = 1`
    into a gate `s` whose other input is a gate `k < s` with `2 ≤ fanout C (.gate k)`! -/
theorem dag_descent_gate0_step {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    (hglob : ∀ v : α, DependsOn f v →
      NonConst (restrictFn f v false) ∧ FcLB (restrictFn f v false) (need - 3) ∧
      NonConst (restrictFn f v true) ∧ FcLB (restrictFn f v true) (need - 5))
    (hquad : ∀ x y : α, x ≠ y → DependsOn f x → DependsOn f y → ∀ a b : Bool,
      (FirstGateKillExt f need x y a b ∨ FirstGateKillExt f need y x b a) ∨
      DescentQuad f need x y a b) :
    ∃ s k : Nat, 0 < s ∧ s < C.size ∧ k < s ∧
      (C.gate s).usesWire (.gate 0) ∧ (C.gate s).usesWire (.gate k) ∧
      fanout C (.gate 0) = 1 ∧ 2 ≤ fanout C (.gate k) := by
  -- Extract primary inputs `(x, y)` of gate `0`.
  have ⟨hl0, hr0⟩ := hmin.1.1 0 hpos
  have hnc_l := min_no_const_lhs hmin hpos
  have hnc_r := min_no_const_rhs hmin hpos
  have hdis0 := min_distinct_inputs hmin hpos
  cases hwl : (C.gate 0).lhs.wire with
  | const c => exact (hnc_l c hwl).elim
  | gate j => rw [hwl] at hl0; exact (Nat.not_lt_zero j hl0).elim
  | var x =>
  cases hwr : (C.gate 0).rhs.wire with
  | const c => exact (hnc_r c hwr).elim
  | gate j => rw [hwr] at hr0; exact (Nat.not_lt_zero j hr0).elim
  | var y =>
  have hxy : x ≠ y := fun heq => hdis0 (by rw [hwl, hwr, heq])
  have h0x : (C.gate 0).usesWire (.var x) := Or.inl hwl
  have h0y : (C.gate 0).usesWire (.var y) := Or.inr hwr
  have hdx0 : DependsOn f x := min_var_in_gate_essential hmin hpos h0x
  have hdy0 : DependsOn f y := min_var_in_gate_essential hmin hpos h0y
  let a := (C.gate 0).ctrlOfWire (.var x)
  let b := (C.gate 0).ctrlOfWire (.var y)
  rcases hquad x y hxy hdx0 hdy0 a b with (hkill | hkill) | ⟨z, hdq⟩
  · exact (firstGateKillExt_sound hmin hsz hpos hxy h0x h0y rfl rfl hkill).elim
  · exact (firstGateKillExt_sound hmin hsz hpos (Ne.symm hxy) h0y h0x rfl rfl hkill).elim
  · -- Now `hdq : DescentQuadWith f need x y z a b`, so `a = true`, `b = true`, with witness `z`!
    have ha : a = true := hdq.ha
    have hb : b = true := hdq.hb
    have hc0x : (C.gate 0).ctrlOfWire (.var x) = true := ha
    have hc0y : (C.gate 0).ctrlOfWire (.var y) = true := hb
    rcases hglob x hdx0 with ⟨hnc_x0, hlb_x0, hnc_x1, hlb_x1⟩
    rcases hglob y hdy0 with ⟨hnc_y0, hlb_y0, hnc_y1, hlb_y1⟩
    have hzx : z ≠ x := hdq.hzx
    have hzy : z ≠ y := hdq.hzy
    rcases hglob z hdq.hdz with ⟨hnc_z0, hlb_z0, hnc_z1, hlb_z1⟩
    -- **STEP 1:** `fo(x) = 2` into `{0, h1}`, `fo(y) = 2` into `{0, h2}`, `h1 ≠ h2`, `h1, h2 ∉ out(0)`.
    have hfox2_ge := gate0_fo_ge_two hmin hpos h0x h0y hc0y hdq.hdx
    have hfoy2_ge := gate0_fo_ge_two hmin hpos h0y h0x hc0x hdq.hdy
    rcases gate0_fo2_second_gate hmin hsz hpos h0x hc0x hfox2_ge hnc_x0 hlb_x0
      with ⟨h1, hh10, hh1_lt, hfox2, h1x, hc1x, honly_x⟩
    rcases gate0_fo2_second_gate hmin hsz hpos h0y hc0y hfoy2_ge hnc_y0 hlb_y0
      with ⟨h2, hh20, hh2_lt, hfoy2, h2y, hc2y, honly_y⟩
    have hhne : h1 ≠ h2 := by
      intro heq; subst heq
      have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
      rcases same_vars_same_ctrl_eq_or_neg hmin.1 hpos hh1_lt hxy_w h0x h0y h1x h2y
        (by rw [hc0x, hc1x]) (by rw [hc0y, hc2y]) with ⟨neg, hdup⟩
      exact min_no_dup_gate hmin hh10 hh1_lt neg hdup
    have h1_no0 := no_h1_uses_gate0_of_h2 hmin hsz hh10 hh1_lt hh20 hh2_lt hhne hxy h0x h0y hc0x hc0y h1x hc1x h2y hlb_y0
    have h2_no0 := no_h1_uses_gate0_of_h2 hmin hsz hh20 hh2_lt hh10 hh1_lt (Ne.symm hhne) (Ne.symm hxy) h0y h0x hc0y hc0x h2y hc2y h1x hlb_x0
    -- **STEP 2:** Zero slack under `x = 1` and `y = 1` → `fo(0) = fo(h1) = fo(h2) = 1`, unique `s, t1, t2`.
    have ⟨hfo0_1, hfo1_1, honly_x1⟩ := zero_slack_x_ctrl_structure hmin hsz hpos hxy h0x h0y hc0x
      hh10 hh1_lt hfox2 h1x hc1x honly_x h1_no0 hnc_x1 hlb_x1
    have ⟨_, hfo2_1, honly_y1⟩ := zero_slack_x_ctrl_structure hmin hsz hpos (Ne.symm hxy) h0y h0x hc0y
      hh20 hh2_lt hfoy2 h2y hc2y honly_y h2_no0 hnc_y1 hlb_y1
    have h0_x1 := evalGateConst_gate0_ctrl hmin hpos h0x hc0x
    have h0_y1 := evalGateConst_gate0_ctrl hmin hpos h0y hc0y
    have hcg0_x1 : constUnder C (assign1 x true) 0 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x true) hpos h0x (by simp [assign1, hc0x])
    have hcgh1_x1 : constUnder C (assign1 x true) h1 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x true) hh1_lt h1x (by simp [assign1, hc1x])
    have hcg0_y1 : constUnder C (assign1 y true) 0 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 y true) hpos h0y (by simp [assign1, hc0y])
    have hcgh2_y1 : constUnder C (assign1 y true) h2 = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 y true) hh2_lt h2y (by simp [assign1, hc2y])
    have hno_out0 : C.out.wire ≠ .gate 0 :=
      constUnder_not_out hmin.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hcg0_x1
    have hno_out1 : C.out.wire ≠ .gate h1 :=
      constUnder_not_out hmin.2.1 (assign1 x true) (by rw [restrictPartial_assign1]; exact hnc_x1) hcgh1_x1
    have hno_out2 : C.out.wire ≠ .gate h2 :=
      constUnder_not_out hmin.2.1 (assign1 y true) (by rw [restrictPartial_assign1]; exact hnc_y1) hcgh2_y1
    rcases min_gate_live hmin hpos with ho | ⟨s, hs0, hs_lt, hs_use0⟩
    · exact (hno_out0 ho).elim
    rcases min_gate_live hmin hh1_lt with ho | ⟨t1, ht1_gt, ht1_lt, ht1_use1⟩
    · exact (hno_out1 ho).elim
    rcases min_gate_live hmin hh2_lt with ho | ⟨t2, ht2_gt, ht2_lt, ht2_use2⟩
    · exact (hno_out2 ho).elim
    have honly_0 : ∀ j < C.size, (C.gate j).usesWire (.gate 0) → j = s :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hs_lt hu hs_use0
    have honly_1 : ∀ j < C.size, (C.gate j).usesWire (.gate h1) → j = t1 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj ht1_lt hu ht1_use1
    have honly_2 : ∀ j < C.size, (C.gate j).usesWire (.gate h2) → j = t2 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj ht2_lt hu ht2_use2
    have hs_ne_h1 : s ≠ h1 := fun h => h1_no0 (h ▸ hs_use0)
    have hs_ne_h2 : s ≠ h2 := fun h => h2_no0 (h ▸ hs_use0)
    have hs_ne_t1 : s ≠ t1 := by
      intro heq; subst heq
      have h1s : h1 < s := ht1_gt
      exact min_three_gate_collapse_p1 hmin hh10 h1s hs_lt hno_out0 hno_out1
        (fun k hk hks hu => hks (honly_0 k hk hu))
        (fun k hk hks hu => hks (honly_1 k hk hu))
        hxy h0x h0y hc0x h1x hc1x hs_use0 ht1_use1
    have hs_ne_t2 : s ≠ t2 := by
      intro heq; subst heq
      have h2s : h2 < s := ht2_gt
      exact min_three_gate_collapse_p1 hmin hh20 h2s hs_lt hno_out0 hno_out2
        (fun k hk hks hu => hks (honly_0 k hk hu))
        (fun k hk hks hu => hks (honly_2 k hk hu))
        (Ne.symm hxy) h0y h0x hc0y h2y hc2y hs_use0 ht2_use2
    -- `t1 ≠ h2` and `t2 ≠ h1`: if `t1 = h2`, under `y = 1` gate `h1` is extra dead code → 5 deaths!
    have ht1_ne_h2 : t1 ≠ h2 := by
      intro heq
      have hd_h1_y1 : deadUnder C (assign1 y true) h1 = false := by
        cases hc : constUnder C (assign1 y true) h1
        · simp only [deadUnder, frontierUnder, hc, Bool.false_or, Bool.not_false, Bool.true_and]
          have hno_w : ∀ w : Wire α, w.lt h1 → (C.gate h1).usesWire w →
              wireConstUnder C (assign1 y true) w = false := by
            intro w hw huse
            cases w with
            | const c =>
              rcases huse with hl | hr
              · exact (min_no_const_lhs hmin hh1_lt c hl).elim
              · exact (min_no_const_rhs hmin hh1_lt c hr).elim
            | var v =>
              by_cases hvy : v = y
              · subst hvy; rcases honly_y h1 hh1_lt huse with h0 | hh <;> omega
              · simp [wireConstUnder, assign1, hvy]
            | gate j =>
              cases hcj : constUnder C (assign1 y true) j
              · simp [wireConstUnder, hcj]
              · have hj_lt : j < C.size := Nat.lt_trans hw hh1_lt
                rcases honly_y1 j hj_lt hcj with rfl | rfl
                · exact (h1_no0 huse).elim
                · change j < h1 at hw; omega
          have ⟨hl1, hr1⟩ := hmin.1.1 h1 hh1_lt
          rw [hno_w _ hl1 (Or.inl rfl), hno_w _ hr1 (Or.inr rfl)]; rfl
        · rcases honly_y1 h1 hh1_lt hc with h0 | hh <;> omega
      have hdlb := deadUnder_plus_extra_lb hmin.1 hmin.2.1 (assign1 y true)
        (by rw [restrictPartial_assign1]; exact hlb_y1)
        (fun i => i == h1)
        (fun i _ hi => by rw [beq_iff_eq] at hi; subst hi; exact hd_h1_y1)
        (fun i _ hi => by
          rw [beq_iff_eq] at hi; subst hi
          refine ⟨hno_out1, fun j hj huse => Or.inl ?_⟩
          rw [honly_1 j hj huse, heq]; exact hcgh2_y1)
      have h4 : 4 ≤ countTrue (deadUnder C (assign1 y true)) C.size := by
        have hL := countTrue_ge_list (P := deadUnder C (assign1 y true)) (n := C.size)
          (L := [0, h2, s, t2])
          (by simp [Nat.ne_of_lt hh20, Nat.ne_of_lt hs0, show (0 : Nat) ≠ t2 by omega,
                    hs_ne_h2.symm, Nat.ne_of_lt ht2_gt, hs_ne_t2])
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact ⟨hpos, by simp [deadUnder, hcg0_y1]⟩
            · exact ⟨hh2_lt, by simp [deadUnder, hcgh2_y1]⟩
            · exact ⟨hs_lt, deadUnder_of_uses_const _ hpos hs_use0 hcg0_y1⟩
            · exact ⟨ht2_lt, deadUnder_of_uses_const _ hh2_lt ht2_use2 hcgh2_y1⟩)
        simpa using hL
      have h1_ex : 1 ≤ countTrue (fun i => i == h1) C.size :=
        countTrue_pos_of_true hh1_lt (by simp)
      omega
    have ht2_ne_h1 : t2 ≠ h1 := by
      intro heq
      have hd_h2_x1 : deadUnder C (assign1 x true) h2 = false := by
        cases hc : constUnder C (assign1 x true) h2
        · simp only [deadUnder, frontierUnder, hc, Bool.false_or, Bool.not_false, Bool.true_and]
          have hno_w : ∀ w : Wire α, w.lt h2 → (C.gate h2).usesWire w →
              wireConstUnder C (assign1 x true) w = false := by
            intro w hw huse
            cases w with
            | const c =>
              rcases huse with hl | hr
              · exact (min_no_const_lhs hmin hh2_lt c hl).elim
              · exact (min_no_const_rhs hmin hh2_lt c hr).elim
            | var v =>
              by_cases hvx : v = x
              · subst hvx; rcases honly_x h2 hh2_lt huse with h0 | hh <;> omega
              · simp [wireConstUnder, assign1, hvx]
            | gate j =>
              cases hcj : constUnder C (assign1 x true) j
              · simp [wireConstUnder, hcj]
              · have hj_lt : j < C.size := Nat.lt_trans hw hh2_lt
                rcases honly_x1 j hj_lt hcj with rfl | rfl
                · exact (h2_no0 huse).elim
                · change j < h2 at hw; omega
          have ⟨hl2, hr2⟩ := hmin.1.1 h2 hh2_lt
          rw [hno_w _ hl2 (Or.inl rfl), hno_w _ hr2 (Or.inr rfl)]; rfl
        · rcases honly_x1 h2 hh2_lt hc with h0 | hh <;> omega
      have hdlb := deadUnder_plus_extra_lb hmin.1 hmin.2.1 (assign1 x true)
        (by rw [restrictPartial_assign1]; exact hlb_x1)
        (fun i => i == h2)
        (fun i _ hi => by rw [beq_iff_eq] at hi; subst hi; exact hd_h2_x1)
        (fun i _ hi => by
          rw [beq_iff_eq] at hi; subst hi
          refine ⟨hno_out2, fun j hj huse => Or.inl ?_⟩
          rw [honly_2 j hj huse, heq]; exact hcgh1_x1)
      have h4 : 4 ≤ countTrue (deadUnder C (assign1 x true)) C.size := by
        have hL := countTrue_ge_list (P := deadUnder C (assign1 x true)) (n := C.size)
          (L := [0, h1, s, t1])
          (by simp [Nat.ne_of_lt hh10, Nat.ne_of_lt hs0, show (0 : Nat) ≠ t1 by omega,
                    hs_ne_h1.symm, Nat.ne_of_lt ht1_gt, hs_ne_t1])
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact ⟨hpos, by simp [deadUnder, hcg0_x1]⟩
            · exact ⟨hh1_lt, by simp [deadUnder, hcgh1_x1]⟩
            · exact ⟨hs_lt, deadUnder_of_uses_const _ hpos hs_use0 hcg0_x1⟩
            · exact ⟨ht1_lt, deadUnder_of_uses_const _ hh1_lt ht1_use1 hcgh1_x1⟩)
        simpa using hL
      have h1_ex : 1 ≤ countTrue (fun i => i == h2) C.size :=
        countTrue_pos_of_true hh2_lt (by simp)
      omega
    -- **STEP 3:** Zero slack under `σ00 = assign2 x false y false` (`hlb_00 : need - 6`).
    let σ00 := assign2 x false y false
    have hnc_00' : NonConst (restrictPartial f σ00) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hnc_00
    have hlb_00' : FcLB (restrictPartial f σ00) (need - 6) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hlb_00
    have h0_00 := evalGateConst_gate0_nonctrl hmin hpos hxy h0x h0y hc0x hc0y
    have hcg0_00 : constUnder C σ00 0 = true :=
      (constUnder_iff C σ00 0).mpr ⟨!(C.gate 0).op.ctrlVal, h0_00⟩
    have hnot_cs_x1 : constUnder C (assign1 x true) s = false := by
      cases h : constUnder C (assign1 x true) s
      · rfl
      · rcases honly_x1 s hs_lt h with h0 | hh <;> omega
    have hcs_00 : constUnder C σ00 s = true :=
      constUnder_flip_gate0 hmin.1 hs_lt hs_use0 h0_x1 hnot_cs_x1 h0_00
    have hno_outs : C.out.wire ≠ .gate s := constUnder_not_out hmin.2.1 σ00 hnc_00' hcs_00
    have hwc_00 := master_wire_count_lb hmin σ00 hnc_00' [x, y] (by simp [hxy])
      (fun w hw => by simp at hw; rcases hw with rfl | rfl <;> simp [σ00, assign2, Ne.symm hxy])
      hlb_00'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_00
    -- First show no gate `m < s` (other than `0`) is `constUnder C σ00`.
    have hno_lt_s : ∀ m < s, m ≠ 0 → constUnder C σ00 m = false := by
      apply Classical.byContradiction
      intro hex
      let P0 : Nat → Bool := fun i => constUnder C σ00 i && !(i == 0) && decide (i < s)
      have hpos0 : 0 < countTrue P0 C.size := by
        have ⟨m, hm_s, hm0, hcm⟩ : ∃ m < s, m ≠ 0 ∧ constUnder C σ00 m = true := by
          apply Classical.byContradiction
          intro hno; apply hex; intro m hm_s hm0
          cases h : constUnder C σ00 m
          · rfl
          · exact (hno ⟨m, hm_s, hm0, h⟩).elim
        exact countTrue_pos_of_true (Nat.lt_trans hm_s hs_lt)
          (by simp [P0, hcm, beq_false_of_ne hm0, hm_s])
      rcases exists_min_true hpos0 with ⟨m, hm_lt, hPm, hmin_m⟩
      simp only [P0, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hPm
      rcases hPm with ⟨⟨hcm, hm0⟩, hm_s⟩
      have hsl_m_le1 : slackUnder C σ00 m ≤ 1 := by
        have hsum := sumNat_ge_of_elem
          (f := fun u => if constUnder C σ00 u then slackUnder C σ00 u else 0) hm_lt
        simp only [hcm, ite_true] at hsum; omega
      have hwc_mem : ∀ w : Wire α, w.lt m → wireConstUnder C σ00 w = true → (∀ c, w ≠ .const c) →
          w = .var x ∨ w = .var y ∨ w = .gate 0 := by
        intro w hw hwc' hnc_w
        cases w with
        | const c => exact (hnc_w c rfl).elim
        | var v =>
          by_cases hvx : v = x
          · exact Or.inl (by rw [hvx])
          · by_cases hvy : v = y
            · exact Or.inr (Or.inl (by rw [hvy]))
            · simp [wireConstUnder, σ00, assign2, hvx, hvy] at hwc'
        | gate j =>
          simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
          by_cases hj0 : j = 0
          · exact Or.inr (Or.inr (by rw [hj0]))
          · have hlt_s : j < s := Nat.lt_trans hw hm_s
            have := hmin_m j hw
            simp [P0, hwc'.2, beq_false_of_ne hj0, hlt_s] at this
      have ⟨hml, hmr⟩ := hmin.1.1 m hm_lt
      have hdis_m := min_distinct_inputs hmin hm_lt
      have hctrl_impossible : ∀ (w : Wire α), w.lt m → (C.gate m).usesWire w →
          wireConstUnder C σ00 w = true → (∀ c, w ≠ .const c) →
          (∀ b, (∀ env, C.evalWire (applyPartial σ00 env) w = b) →
            ((C.gate m).lhs.wire = w → xor b (C.gate m).lhs.neg = (C.gate m).op.ctrlVal) ∧
            ((C.gate m).rhs.wire = w → xor b (C.gate m).rhs.neg = (C.gate m).op.ctrlVal)) → False := by
        intro w hw huse hwc' hnc_w hcb
        rcases hwc_mem w hw hwc' hnc_w with rfl | rfl | rfl
        · have hm_eq : m = h1 := by rcases honly_x m hm_lt huse with h0 | hh; exact (hm0 h0).elim; exact hh
          subst hm_eq
          have hval : ∀ env, C.evalWire (applyPartial σ00 env) (.var x) = false := by
            intro env; simp [Circuit.evalWire, applyPartial, σ00, assign2]
          rcases huse with hl | hr
          · have h1 := (hcb false hval).1 hl
            unfold Gate.ctrlOfWire at hc1x
            rw [hl] at hc1x; simp only [ite_true] at hc1x
            cases hneg : (C.gate m).lhs.neg <;> cases hcv : (C.gate m).op.ctrlVal <;> simp [ctrlOfLit, hneg, hcv] at h1 hc1x
          · have h2 := (hcb false hval).2 hr
            have hne_l : (C.gate m).lhs.wire ≠ .var x := fun h => hdis_m (h.trans hr.symm)
            unfold Gate.ctrlOfWire at hc1x
            simp only [hne_l, ite_false] at hc1x
            cases hneg : (C.gate m).rhs.neg <;> cases hcv : (C.gate m).op.ctrlVal <;> simp [ctrlOfLit, hneg, hcv] at h2 hc1x
        · have hm_eq : m = h2 := by rcases honly_y m hm_lt huse with h0 | hh; exact (hm0 h0).elim; exact hh
          subst hm_eq
          have hval : ∀ env, C.evalWire (applyPartial σ00 env) (.var y) = false := by
            intro env; simp [Circuit.evalWire, applyPartial, σ00, assign2, Ne.symm hxy]
          rcases huse with hl | hr
          · have h1 := (hcb false hval).1 hl
            unfold Gate.ctrlOfWire at hc2y
            rw [hl] at hc2y; simp only [ite_true] at hc2y
            cases hneg : (C.gate m).lhs.neg <;> cases hcv : (C.gate m).op.ctrlVal <;> simp [ctrlOfLit, hneg, hcv] at h1 hc2y
          · have h2 := (hcb false hval).2 hr
            have hne_l : (C.gate m).lhs.wire ≠ .var y := fun h => hdis_m (h.trans hr.symm)
            unfold Gate.ctrlOfWire at hc2y
            simp only [hne_l, ite_false] at hc2y
            cases hneg : (C.gate m).rhs.neg <;> cases hcv : (C.gate m).op.ctrlVal <;> simp [ctrlOfLit, hneg, hcv] at h2 hc2y
        · have := honly_0 m hm_lt huse; omega
      cases hl_c : wireConstUnder C σ00 (C.gate m).lhs.wire <;>
      cases hr_c : wireConstUnder C σ00 (C.gate m).rhs.wire
      · unfold slackUnder inConst at hsl_m_le1; simp [hl_c, hr_c] at hsl_m_le1
      · exact hctrl_impossible _ hmr (Or.inr rfl) hr_c (min_no_const_rhs hmin hm_lt)
          (fun b hb => ⟨fun hl => (hdis_m hl).elim,
                        fun _ => (constUnder_of_inConst_one_ctrl hmin.1 σ00 hm_lt hcm).2 hr_c hl_c b hb⟩)
      · exact hctrl_impossible _ hml (Or.inl rfl) hl_c (min_no_const_lhs hmin hm_lt)
          (fun b hb => ⟨fun _ => (constUnder_of_inConst_one_ctrl hmin.1 σ00 hm_lt hcm).1 hl_c hr_c b hb,
                        fun hr => (hdis_m hr.symm).elim⟩)
      · have hL := hwc_mem _ hml hl_c (min_no_const_lhs hmin hm_lt)
        have hR := hwc_mem _ hmr hr_c (min_no_const_rhs hmin hm_lt)
        rcases hL with h1' | h1' | h1' <;> rcases hR with h2' | h2' | h2'
        · exact hdis_m (by rw [h1', h2'])
        · rcases honly_x m hm_lt (Or.inl h1') with h | h
          · exact hm0 h
          · rcases honly_y m hm_lt (Or.inr h2') with h' | h'
            · exact hm0 h'
            · exact hhne (h.symm.trans h')
        · have := honly_0 m hm_lt (Or.inr h2'); omega
        · rcases honly_x m hm_lt (Or.inr h2') with h | h
          · exact hm0 h
          · rcases honly_y m hm_lt (Or.inl h1') with h' | h'
            · exact hm0 h'
            · exact hhne (h.symm.trans h')
        · exact hdis_m (by rw [h1', h2'])
        · have := honly_0 m hm_lt (Or.inr h2'); omega
        · have := honly_0 m hm_lt (Or.inl h1'); omega
        · have := honly_0 m hm_lt (Or.inl h1'); omega
        · exact hdis_m (by rw [h1', h2'])
    -- Extract the other input `K` of `s`: `K.lt s`, `K ≠ .gate 0`, and `wireConstUnder C σ00 K = false`!
    rcases gate_other_wire_uses hmin hs_lt hs_use0 with ⟨K, _, _, hK_lt, hK_ne0, hK_use, _, _⟩
    have hK_not_wc00 : wireConstUnder C σ00 K = false := by
      cases hK : K with
      | const c =>
        rcases hK_use with hl | hr
        · exact (min_no_const_lhs hmin hs_lt c (hK ▸ hl)).elim
        · exact (min_no_const_rhs hmin hs_lt c (hK ▸ hr)).elim
      | var v =>
        by_cases hvx : v = x
        · subst hvx; rcases honly_x s hs_lt (hK ▸ hK_use) with h0 | hh <;> omega
        · by_cases hvy : v = y
          · subst hvy; rcases honly_y s hs_lt (hK ▸ hK_use) with h0 | hh <;> omega
          · simp [wireConstUnder, σ00, assign2, hvx, hvy]
      | gate j =>
        rw [hK] at hK_lt hK_ne0
        have hj0 : j ≠ 0 := fun h => hK_ne0 (by rw [h])
        simp [wireConstUnder, hno_lt_s j hK_lt hj0]
    have hsl_s_eq1 : slackUnder C σ00 s = 1 := by
      have h0_wc : wireConstUnder C σ00 (.gate 0) = true := by simp [wireConstUnder, hpos, hcg0_00]
      unfold slackUnder inConst
      rcases hs_use0 with hl0' | hr0'
      · have hKr : (C.gate s).rhs.wire = K := by
          rcases hK_use with h | h
          · exact (hK_ne0 (h.symm.trans hl0')).elim
          · exact h
        rw [hl0', hKr, h0_wc, hK_not_wc00]; rfl
      · have hKl : (C.gate s).lhs.wire = K := by
          rcases hK_use with h | h
          · exact h
          · exact (hK_ne0 (h.symm.trans hr0')).elim
        rw [hKl, hr0', h0_wc, hK_not_wc00]; rfl
    -- From `slackUnder C σ00 s = 1`, `master_wire_count_lb` forces `fo(s) = 1`!
    have hfos_1 : fanout C (.gate s) = 1 := by
      have hge1 : 1 ≤ fanout C (.gate s) := by
        rcases min_gate_live hmin hs_lt with ho | ⟨u, _, hu_lt, hu_use⟩
        · exact (hno_outs ho).elim
        · exact fanout_pos_of_uses hu_lt hu_use
      have hsum_fo := sumNat_ge_of_elem
        (f := fun u => if constUnder C σ00 u then fanout C (.gate u) - 1 else 0) hs_lt
      have hsum_sl := sumNat_ge_of_elem
        (f := fun u => if constUnder C σ00 u then slackUnder C σ00 u else 0) hs_lt
      simp only [hcs_00, ite_true, hsl_s_eq1] at hsum_fo hsum_sl
      omega
    rcases min_gate_live hmin hs_lt with ho | ⟨u, hu_gt, hu_lt, hu_uses⟩
    · exact (hno_outs ho).elim
    have honly_s : ∀ j < C.size, (C.gate j).usesWire (.gate s) → j = u :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hu_lt hu hu_uses
    -- `u ∉ {h1, h2}` by 3-to-2 collapse Pattern 2!
    have hu_ne_h1 : u ≠ h1 := by
      intro heq; subst heq
      exact min_three_gate_collapse_p2 hmin hs0 hu_gt hh1_lt hno_out0 hno_outs
        (fun k hk hks h => hks (honly_0 k hk h))
        (fun k hk hku h => hku (honly_s k hk h))
        hxy h0x h0y hc0x hs_use0 h1x hu_uses hc1x
    have hu_ne_h2 : u ≠ h2 := by
      intro heq; subst heq
      exact min_three_gate_collapse_p2 hmin hs0 hu_gt hh2_lt hno_out0 hno_outs
        (fun k hk hks h => hks (honly_0 k hk h))
        (fun k hk hku h => hku (honly_s k hk h))
        (Ne.symm hxy) h0y h0x hc0y hs_use0 h2y hu_uses hc2y
    -- Exact 5-element death set under `σ00`: `{0, s, u, h1, h2}`!
    have hd_00_5 : 5 ≤ countTrue (deadUnder C σ00) C.size := by
      have hL := countTrue_ge_list (P := deadUnder C σ00) (n := C.size)
        (L := [0, s, u, h1, h2])
        (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ u by omega, Nat.ne_of_lt hh10, Nat.ne_of_lt hh20,
                  Nat.ne_of_lt hu_gt, hs_ne_h1, hs_ne_h2, hu_ne_h1, hu_ne_h2, hhne])
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl
          · exact ⟨hpos, by simp [deadUnder, hcg0_00]⟩
          · exact ⟨hs_lt, by simp [deadUnder, hcs_00]⟩
          · exact ⟨hu_lt, deadUnder_of_uses_const σ00 hs_lt hu_uses hcs_00⟩
          · exact ⟨hh1_lt, deadUnder_of_uses_var σ00 h1x (by simp [σ00, assign2])⟩
          · exact ⟨hh2_lt, deadUnder_of_uses_var σ00 h2y (by simp [σ00, assign2, Ne.symm hxy])⟩)
      simpa using hL
    have hdlb_00 := deadUnder_lb hmin.1 hmin.2.1 σ00 hlb_00'
    have hdead00_iff : ∀ g < C.size, deadUnder C σ00 g = true →
        g = 0 ∨ g = s ∨ g = u ∨ g = h1 ∨ g = h2 := by
      intro g hg hd
      apply Classical.byContradiction
      intro hnot
      have h0' : g ≠ 0 := fun h => hnot (Or.inl h)
      have hs' : g ≠ s := fun h => hnot (Or.inr (Or.inl h))
      have hu' : g ≠ u := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hh1' : g ≠ h1 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hh2' : g ≠ h2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have h6 : 6 ≤ countTrue (deadUnder C σ00) C.size := by
        have hL := countTrue_ge_list (P := deadUnder C σ00) (n := C.size)
          (L := [g, 0, s, u, h1, h2])
          (by simp [h0', hs', hu', hh1', hh2', Nat.ne_of_lt hs0, show (0 : Nat) ≠ u by omega,
                    Nat.ne_of_lt hh10, Nat.ne_of_lt hh20, Nat.ne_of_lt hu_gt,
                    hs_ne_h1, hs_ne_h2, hu_ne_h1, hu_ne_h2, hhne])
          (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hg, hd⟩
            · exact ⟨hpos, by simp [deadUnder, hcg0_00]⟩
            · exact ⟨hs_lt, by simp [deadUnder, hcs_00]⟩
            · exact ⟨hu_lt, deadUnder_of_uses_const σ00 hs_lt hu_uses hcs_00⟩
            · exact ⟨hh1_lt, deadUnder_of_uses_var σ00 h1x (by simp [σ00, assign2])⟩
            · exact ⟨hh2_lt, deadUnder_of_uses_var σ00 h2y (by simp [σ00, assign2, Ne.symm hxy])⟩)
        simpa using hL
      omega
    -- **Corollary 3a:** If `K = .gate k`, then `2 ≤ fanout C (.gate k)`!
    have hK_gate_fo2 : ∀ k, K = .gate k → 2 ≤ fanout C (.gate k) := by
      intro k hKk
      have hk_s : k < s := by rw [hKk] at hK_lt; exact hK_lt
      have hk_lt : k < C.size := Nat.lt_trans hk_s hs_lt
      have hk_use : (C.gate s).usesWire (.gate k) := hKk ▸ hK_use
      have hfo_pos : 1 ≤ fanout C (.gate k) := fanout_pos_of_uses hs_lt hk_use
      by_cases hfo1 : fanout C (.gate k) = 1
      · exfalso
        have hno_outk : C.out.wire ≠ .gate k := by
          rw [min_out_eq_last hmin hpos]; intro h; have := Wire.gate.inj h; omega
        have hk_not_d00 : deadUnder C σ00 k = false := by
          cases hd : deadUnder C σ00 k
          · rfl
          · rcases hdead00_iff k hk_lt hd with rfl | rfl | rfl | rfl | rfl
            · exact (hK_ne0 hKk).elim
            · omega
            · omega
            · exact (hs_ne_t1 (honly_1 s hs_lt hk_use)).elim
            · exact (hs_ne_t2 (honly_2 s hs_lt hk_use)).elim
        have hex := deadUnder_plus_extra_lb hmin.1 hmin.2.1 σ00 hlb_00'
          (fun i => i == k)
          (fun i _ hi => by rw [beq_iff_eq] at hi; subst hi; exact hk_not_d00)
          (fun i _ hi => by
            rw [beq_iff_eq] at hi; subst hi
            refine ⟨hno_outk, fun j hj huse => Or.inl ?_⟩
            rw [unique_consumer_of_fanout_le_one (by omega) hj hs_lt huse hk_use]
            exact hcs_00)
        have h1_ex : 1 ≤ countTrue (fun i => i == k) C.size := countTrue_pos_of_true hk_lt (by simp)
        omega
      · omega
    -- **STEP 4:** Exact 5-element death sets under `σ10` and `σ01`!
    let σ10 := assign2 x true y false
    let σ01 := assign2 x false y true
    have hnc_10' : NonConst (restrictPartial f σ10) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hnc_10
    have hlb_10' : FcLB (restrictPartial f σ10) (need - 6) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hlb_10
    have hnc_01' : NonConst (restrictPartial f σ01) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hnc_01
    have hlb_01' : FcLB (restrictPartial f σ01) (need - 6) := by
      rw [restrictPartial_assign2 f hxy]; exact hdq.hlb_01
    have hcg0_10 : constUnder C σ10 0 = true :=
      constUnder_of_ctrl_var hmin.1 σ10 hpos h0x (by simp [σ10, assign2, hc0x])
    have hcgh1_10 : constUnder C σ10 h1 = true :=
      constUnder_of_ctrl_var hmin.1 σ10 hh1_lt h1x (by simp [σ10, assign2, hc1x])
    have hcg0_01 : constUnder C σ01 0 = true :=
      constUnder_of_ctrl_var hmin.1 σ01 hpos h0y (by simp [σ01, assign2, Ne.symm hxy, hc0y])
    have hcgh2_01 : constUnder C σ01 h2 = true :=
      constUnder_of_ctrl_var hmin.1 σ01 hh2_lt h2y (by simp [σ01, assign2, Ne.symm hxy, hc2y])
    -- **STEP 5:** Force `fanout C (.var z) = 1` into `u` with `ctrl(z) = true`!
    -- Helper 5.0: No gate `g ∉ {0, s, u, h1, h2}` can use `var z` with `ctrl(z) = true`!
    let σ00_z1 := assign3 x false y false z true
    have hnc_00z1' : NonConst (restrictPartial f σ00_z1) := by
      rw [restrictPartial_assign3 f hxy (Ne.symm hzx) (Ne.symm hzy)]; exact hdq.hnc_00z1
    have hlb_00z1' : FcLB (restrictPartial f σ00_z1) (need - 7) := by
      rw [restrictPartial_assign3 f hxy (Ne.symm hzx) (Ne.symm hzy)]; exact hdq.hlb_00z1
    have hext_00 : ∀ w b, σ00 w = some b → σ00_z1 w = some b :=
      assign2_ext_assign3 hxy (Ne.symm hzx) (Ne.symm hzy) false false true
    have hno_z_ctrl1_outside : ∀ gz < C.size,
        (C.gate gz).usesWire (.var z) → (C.gate gz).ctrlOfWire (.var z) = true →
        gz = 0 ∨ gz = s ∨ gz = u ∨ gz = h1 ∨ gz = h2 := by
      intro gz hgz_lt hgz_z hgz_c
      apply Classical.byContradiction
      intro hnot
      have h0' : gz ≠ 0 := fun h => hnot (Or.inl h)
      have hs' : gz ≠ s := fun h => hnot (Or.inr (Or.inl h))
      have hu' : gz ≠ u := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hh1' : gz ≠ h1 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hh2' : gz ≠ h2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hcg_gz : constUnder C σ00_z1 gz = true :=
        constUnder_of_ctrl_var hmin.1 σ00_z1 hgz_lt hgz_z
          (by simp [σ00_z1, assign3, hzx, hzy, hgz_c])
      let A : List Nat := [0, s, u, h1, h2, gz]
      have hA_nd : A.Nodup := by
        simp [A, Nat.ne_of_lt hs0, show (0 : Nat) ≠ u by omega, Nat.ne_of_lt hh10, Nat.ne_of_lt hh20,
              Nat.ne_of_lt hu_gt, hs_ne_h1, hs_ne_h2, hu_ne_h1, hu_ne_h2, hhne,
              Ne.symm h0', Ne.symm hs', Ne.symm hu', Ne.symm hh1', Ne.symm hh2']
      have hA_dead : ∀ g ∈ A, g < C.size ∧ deadUnder C σ00_z1 g = true := by
        intro g hg
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpos, deadUnder_mono hext_00 (by simp [deadUnder, hcg0_00])⟩
        · exact ⟨hs_lt, deadUnder_mono hext_00 (by simp [deadUnder, hcs_00])⟩
        · exact ⟨hu_lt, deadUnder_mono hext_00 (deadUnder_of_uses_const σ00 hs_lt hu_uses hcs_00)⟩
        · exact ⟨hh1_lt, deadUnder_mono hext_00 (deadUnder_of_uses_var σ00 h1x (by simp [σ00, assign2]))⟩
        · exact ⟨hh2_lt, deadUnder_mono hext_00 (deadUnder_of_uses_var σ00 h2y (by simp [σ00, assign2, Ne.symm hxy]))⟩
        · exact ⟨hgz_lt, by simp [deadUnder, hcg_gz]⟩
      -- Max `m ∈ {u, h1, h2, gz}` with `constUnder C σ00_z1 m = true`:
      let B : Nat → Bool := fun i =>
        ((i == u) || (i == h1) || (i == h2) || (i == gz)) && constUnder C σ00_z1 i
      have hB_pos : 0 < countTrue B C.size :=
        countTrue_pos_of_true hgz_lt (by simp [B, hcg_gz])
      have hex_max : ∀ n, 0 < countTrue B n → ∃ m < n, B m = true ∧ ∀ j, m < j → j < n → B j = false := by
        intro n; induction n with
        | zero => intro h; simp [countTrue] at h
        | succ r ih =>
          intro h; simp only [countTrue] at h
          cases hBr : B r
          · simp [hBr] at h
            rcases ih h with ⟨m, hmr, hBm, hmax⟩
            refine ⟨m, by omega, hBm, fun j hmj hjr => ?_⟩
            by_cases hj : j = r
            · subst hj; exact hBr
            · exact hmax j hmj (by omega)
          · exact ⟨r, by omega, hBr, fun j h1 h2 => by omega⟩
      rcases hex_max C.size hB_pos with ⟨m, hm_lt, hBm, hm_max⟩
      simp only [B, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hBm
      rcases hBm with ⟨hm_in, hcm⟩
      have hno_outm : C.out.wire ≠ .gate m := constUnder_not_out hmin.2.1 σ00_z1 hnc_00z1' hcm
      have hm_ne0 : m ≠ 0 := by rcases hm_in with ((rfl | rfl) | rfl) | rfl <;> omega
      have hm_nes : m ≠ s := by
        rcases hm_in with ((rfl | rfl) | rfl) | rfl
        · omega
        · exact hs_ne_h1.symm
        · exact hs_ne_h2.symm
        · exact hs'
      -- `m` has a live consumer `k > m` with `k ≠ s`!
      have ⟨k, hkm, hk_lt, hk_nes, hk_use⟩ : ∃ k, m < k ∧ k < C.size ∧ k ≠ s ∧ (C.gate k).usesWire (.gate m) := by
        by_cases hsm : (C.gate s).usesWire (.gate m)
        · have hKm : K = .gate m :=
            gate_third_wire_eq hs_use0 hK_use hsm hK_ne0.symm (fun h => hm_ne0 (Wire.gate.inj h.symm))
          rcases exists_second_consumer hmin (hK_gate_fo2 m hKm) hs_lt with ⟨k, hk_lt, hk_nes, hk_use⟩
          have hkm : m < k := by
            have ⟨hkl, hkr⟩ := hmin.1.1 k hk_lt
            rcases hk_use with hl | hr
            · rw [hl] at hkl; exact hkl
            · rw [hr] at hkr; exact hkr
          exact ⟨k, hkm, hk_lt, hk_nes, hk_use⟩
        · rcases min_gate_live hmin hm_lt with ho | ⟨k, hkm, hk_lt, hk_use⟩
          · exact (hno_outm ho).elim
          · exact ⟨k, hkm, hk_lt, fun h => hsm (h ▸ hk_use), hk_use⟩
      -- Show `k ∉ A`: if `k ∈ {u, h1, h2}`, then both inputs of `k` are `wireConstUnder`, so `k ∈ B` contradicting `hm_max`!
      have hk_not_A : k ∉ A := by
        intro hmem
        simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hk0 | hks | hku | hkh1 | hkh2 | hkgz
        · omega
        · exact hk_nes hks
        · -- `k = u`: uses `.gate s` and `.gate m` (`m ≠ s`), both `constUnder C σ00_z1`!
          rw [hku] at hk_use hkm
          have hcu : constUnder C σ00_z1 u = true := by
            have hsw : wireConstUnder C σ00_z1 (.gate s) = true := by
              simp [wireConstUnder, hs_lt, constUnder_mono hext_00 hcs_00]
            have hmw : wireConstUnder C σ00_z1 (.gate m) = true := by
              simp [wireConstUnder, hm_lt, hcm]
            rcases hu_uses with hsl | hsr <;> rcases hk_use with hml | hmr
            · exact (hm_nes (Wire.gate.inj (hml.symm.trans hsl))).elim
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hu_lt (hsl ▸ hsw) (hmr ▸ hmw)
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hu_lt (hml ▸ hmw) (hsr ▸ hsw)
            · exact (hm_nes (Wire.gate.inj (hmr.symm.trans hsr))).elim
          have := hm_max u hkm hu_lt; simp [B, hcu] at this
        · -- `k = h1`: uses `.var x` and `.gate m`, both `wireConstUnder C σ00_z1`!
          rw [hkh1] at hk_use hkm
          have hch1 : constUnder C σ00_z1 h1 = true := by
            have hxw : wireConstUnder C σ00_z1 (.var x) = true := by simp [wireConstUnder, σ00_z1, assign3]
            have hmw : wireConstUnder C σ00_z1 (.gate m) = true := by simp [wireConstUnder, hm_lt, hcm]
            rcases h1x with hxl | hxr <;> rcases hk_use with hml | hmr
            · exact absurd (hxl.symm.trans hml) (by simp)
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hh1_lt (hxl ▸ hxw) (hmr ▸ hmw)
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hh1_lt (hml ▸ hmw) (hxr ▸ hxw)
            · exact absurd (hxr.symm.trans hmr) (by simp)
          have := hm_max h1 hkm hh1_lt; simp [B, hch1] at this
        · -- `k = h2`: uses `.var y` and `.gate m`, both `wireConstUnder C σ00_z1`!
          rw [hkh2] at hk_use hkm
          have hch2 : constUnder C σ00_z1 h2 = true := by
            have hyw : wireConstUnder C σ00_z1 (.var y) = true := by
              simp [wireConstUnder, σ00_z1, assign3, Ne.symm hxy]
            have hmw : wireConstUnder C σ00_z1 (.gate m) = true := by simp [wireConstUnder, hm_lt, hcm]
            rcases h2y with hyl | hyr <;> rcases hk_use with hml | hmr
            · exact absurd (hyl.symm.trans hml) (by simp)
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hh2_lt (hyl ▸ hyw) (hmr ▸ hmw)
            · exact constUnder_of_both_wc hmin.1 σ00_z1 hh2_lt (hml ▸ hmw) (hyr ▸ hyw)
            · exact absurd (hyr.symm.trans hmr) (by simp)
          have := hm_max h2 hkm hh2_lt; simp [B, hch2] at this
        · -- `k = gz`: impossible since `gz ∈ B` implies `gz ≤ m < k`!
          rw [hkgz] at hkm
          have := hm_max gz hkm hgz_lt; simp [B, hcg_gz] at this
      have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
        have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size) (L := k :: A)
          (List.nodup_cons.mpr ⟨hk_not_A, hA_nd⟩)
          (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hgA
            · exact ⟨hk_lt, deadUnder_of_uses_const σ00_z1 hm_lt hk_use hcm⟩
            · exact hA_dead g hgA)
        simpa [A] using hL
      have hdlb := deadUnder_lb hmin.1 hmin.2.1 σ00_z1 hlb_00z1'
      omega
    -- Now check `fo(z)` from `hglob z` (`B(f|_{z=0}) ≥ need - 3`):
    have hno_oz : C.out.wire ≠ .var z := by
      rw [min_out_eq_last hmin hpos]; simp
    have hfoz_pos : 1 ≤ fanout C (.var z) := by
      rcases min_essential_used hmin hdq.hdz with ho | ⟨g, hg, hgz⟩
      · exact (hno_oz ho).elim
      · exact fanout_pos_of_uses hg hgz
    have hwc_z0 := master_wire_count_lb hmin (assign1 z false)
      (by rw [restrictPartial_assign1]; exact hnc_z0) [z] (by simp)
      (fun w hw => by simp at hw; subst hw; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb_z0)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_z0
    have hfoz_le2 : fanout C (.var z) ≤ 2 := by omega
    -- Prove `fo(z) = 1` AND `u` uses `var z` with `ctrl(z) = true`!
    have hu_z : fanout C (.var z) = 1 ∧ (C.gate u).usesWire (.var z) ∧ (C.gate u).ctrlOfWire (.var z) = true := by
      by_cases hfoz1 : fanout C (.var z) = 1
      · -- **CASE 5A (`fo(z) = 1`, unique gate `gz`):**
        rcases min_essential_used hmin hdq.hdz with ho | ⟨gz, hgz_lt, hgz_z⟩
        · exact (hno_oz ho).elim
        have honly_z : ∀ j < C.size, (C.gate j).usesWire (.var z) → j = gz :=
          fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgz_lt hu hgz_z
        have hgz_ne0 : gz ≠ 0 := by
          intro h; subst h; rcases hgz_z with hl | hr
          · exact hzx (Wire.var.inj (hl.symm.trans hwl))
          · exact hzy (Wire.var.inj (hr.symm.trans hwr))
        have hgz_nes : gz ≠ s := by
          intro h; subst h
          have hnd := not_dependsOn_of_cut_gate hmin.1 σ00 honly_z hno_oz (Or.inl hcs_00)
          rw [hmin.2.1, restrictPartial_assign2 f hxy] at hnd
          exact hnd hdq.hdep_00z
        have hgz_neh1 : gz ≠ h1 := by
          intro h; subst h
          have hnd := not_dependsOn_of_cut_gate hmin.1 (assign1 x true) honly_z hno_oz (Or.inl hcgh1_x1)
          rw [hmin.2.1, restrictPartial_assign1] at hnd
          exact hnd hdq.hdep_x1z
        have hgz_neh2 : gz ≠ h2 := by
          intro h; subst h
          have hnd := not_dependsOn_of_cut_gate hmin.1 (assign1 y true) honly_z hno_oz (Or.inl hcgh2_y1)
          rw [hmin.2.1, restrictPartial_assign1] at hnd
          exact hnd hdq.hdep_y1z
        cases hcz : (C.gate gz).ctrlOfWire (.var z)
        · -- Subcase `ctrl(z) = false` at `gz`: killed by `σ10_z0` (if `gz ≠ t1`) or `σ01_z0` (if `gz ≠ t2`)!
          exfalso
          -- First: `gz ≠ t1 ∨ gz ≠ t2` (since if `t1 = t2`, its two inputs are `h1, h2`, not `var z`)!
          have hne_t1_or_t2 : gz ≠ t1 ∨ gz ≠ t2 := by
            by_cases h1t : gz = t1
            · right; intro h2t
              have ht12 : t1 = t2 := h1t.symm.trans h2t
              rw [ht12] at ht1_use1
              rw [h2t] at hgz_z
              have heq := gate_third_wire_eq ht1_use1 ht2_use2 hgz_z
                (fun h => hhne (Wire.gate.inj h)) (by simp)
              cases heq
            · exact Or.inl h1t
          -- Symmetric helper killing `ctrl(z) = false` when `gz ∉ {0, h1, s, t1, h2}` using `σ10_z0`!
          have hkill_c0 : ∀ (vx vy : α) (hvne : vx ≠ vy) (hzx' : z ≠ vx) (hzy' : z ≠ vy)
              (h_1 h_2 t_1 t_2 : Nat),
              0 < h_1 → h_1 < C.size → 0 < h_2 → h_2 < C.size → h_1 ≠ h_2 →
              h_1 < t_1 → t_1 < C.size → h_2 < t_2 → t_2 < C.size →
              s ≠ h_1 → s ≠ h_2 → s ≠ t_1 → u ≠ h_1 → t_1 ≠ h_2 → t_2 ≠ h_1 →
              gz ≠ h_1 → gz ≠ h_2 → gz ≠ t_1 →
              (C.gate 0).usesWire (.var vx) → (C.gate 0).ctrlOfWire (.var vx) = true →
              (C.gate h_1).usesWire (.var vx) → (C.gate h_1).ctrlOfWire (.var vx) = true →
              (C.gate h_2).usesWire (.var vy) →
              (C.gate t_1).usesWire (.gate h_1) → (C.gate t_2).usesWire (.gate h_2) →
              DependsOn (restrictFn f vx true) z →
              NonConst (restrictFn (restrictFn (restrictFn f vx true) vy false) z false) →
              FcLB (restrictFn (restrictFn (restrictFn f vx true) vy false) z false) (need - 7) →
              False := by
            intro vx vy hvne hzx' hzy' h_1 h_2 t_1 t_2 hh_10 hh_1lt hh_20 hh_2lt hh_12
              ht_1gt ht_1lt ht_2gt ht_2lt hs_h1 hs_h2 hs_t1 hu_h1 ht1_h2 ht2_h1 hgz_h1 hgz_h2 hgz_t1
              h0vx hc0vx hh1vx hch1vx hh2vy ht1u1 ht2u2 hdep_vxz hnc_3 hlb_3
            let σ3 := assign3 vx true vy false z false
            have hnc_3' : NonConst (restrictPartial f σ3) := by
              rw [restrictPartial_assign3 f hvne (Ne.symm hzx') (Ne.symm hzy')]; exact hnc_3
            have hlb_3' : FcLB (restrictPartial f σ3) (need - 7) := by
              rw [restrictPartial_assign3 f hvne (Ne.symm hzx') (Ne.symm hzy')]; exact hlb_3
            have hc0_3 : constUnder C σ3 0 = true :=
              constUnder_of_ctrl_var hmin.1 σ3 hpos h0vx (by simp [σ3, assign3, hc0vx])
            have hch1_3 : constUnder C σ3 h_1 = true :=
              constUnder_of_ctrl_var hmin.1 σ3 hh_1lt hh1vx (by simp [σ3, assign3, hch1vx])
            have hcgz_3 : constUnder C σ3 gz = true :=
              constUnder_of_ctrl_var hmin.1 σ3 hgz_lt hgz_z (by simp [σ3, assign3, hzx', hzy', hcz])
            let A3 : List Nat := [0, h_1, s, t_1, h_2, gz]
            have hA3_nd : A3.Nodup := by
              simp [A3, Nat.ne_of_lt hh_10, Nat.ne_of_lt hs0, show (0 : Nat) ≠ t_1 by omega,
                    Nat.ne_of_lt hh_20, hgz_ne0.symm, hs_h1.symm, Nat.ne_of_lt ht_1gt, hh_12,
                    hgz_h1.symm, hs_t1, hs_h2, hgz_nes.symm, ht1_h2, hgz_t1.symm, hgz_h2.symm]
            have hA3_dead : ∀ g ∈ A3, g < C.size ∧ deadUnder C σ3 g = true := by
              intro g hg
              simp only [A3, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨hpos, by simp [deadUnder, hc0_3]⟩
              · exact ⟨hh_1lt, by simp [deadUnder, hch1_3]⟩
              · exact ⟨hs_lt, deadUnder_of_uses_const σ3 hpos hs_use0 hc0_3⟩
              · exact ⟨ht_1lt, deadUnder_of_uses_const σ3 hh_1lt ht1u1 hch1_3⟩
              · exact ⟨hh_2lt, deadUnder_of_uses_var σ3 hh2vy (by simp [σ3, assign3, Ne.symm hvne])⟩
              · exact ⟨hgz_lt, by simp [deadUnder, hcgz_3]⟩
            let B3 : Nat → Bool := fun i =>
              ((i == s) || (i == t_1) || (i == h_2) || (i == gz)) && constUnder C σ3 i
            have hB3_pos : 0 < countTrue B3 C.size :=
              countTrue_pos_of_true hgz_lt (by simp [B3, hcgz_3])
            have hex_max3 : ∀ n, 0 < countTrue B3 n → ∃ m < n, B3 m = true ∧ ∀ j, m < j → j < n → B3 j = false := by
              intro n; induction n with
              | zero => intro h; simp [countTrue] at h
              | succ r ih =>
                intro h; simp only [countTrue] at h
                cases hBr : B3 r
                · simp [hBr] at h
                  rcases ih h with ⟨m, hmr, hBm, hmax⟩
                  refine ⟨m, by omega, hBm, fun j hmj hjr => ?_⟩
                  by_cases hj : j = r
                  · subst hj; exact hBr
                  · exact hmax j hmj (by omega)
                · exact ⟨r, by omega, hBr, fun j h1 h2 => by omega⟩
            rcases hex_max3 C.size hB3_pos with ⟨m, hm_lt, hBm, hm_max⟩
            simp only [B3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hBm
            rcases hBm with ⟨hm_in, hcm⟩
            have hno_outm : C.out.wire ≠ .gate m := constUnder_not_out hmin.2.1 σ3 hnc_3' hcm
            have hm_ne0 : m ≠ 0 := by rcases hm_in with ((rfl | rfl) | rfl) | rfl <;> omega
            have hm_neh1 : m ≠ h_1 := by
              rcases hm_in with ((rfl | rfl) | rfl) | rfl
              · exact hs_h1
              · omega
              · exact hh_12.symm
              · exact hgz_h1
            -- Show `m` has a live consumer `k > m` with `k ≠ h_1`!
            have ⟨k, hkm, hk_lt, hk_neh1, hk_use⟩ :
                ∃ k, m < k ∧ k < C.size ∧ k ≠ h_1 ∧ (C.gate k).usesWire (.gate m) := by
              rcases hm_in with ((hms | hmt) | hmh) | hmg
              · rw [hms]; exact ⟨u, hu_gt, hu_lt, hu_h1, hu_uses⟩
              · rw [hmt] at hno_outm ⊢
                rcases min_gate_live hmin ht_1lt with ho | ⟨k, hkm, hk_lt, hk_use⟩
                · exact (hno_outm ho).elim
                · exact ⟨k, hkm, hk_lt, by omega, hk_use⟩
              · rw [hmh]; exact ⟨t_2, ht_2gt, ht_2lt, ht2_h1, ht2u2⟩
              · -- `m = gz`: if `gz` only fed `h_1`, then `x = true` cuts off `z`, contradicting `hdep_vxz`!
                rw [hmg] at hno_outm ⊢
                apply Classical.byContradiction
                intro hno
                have honly_gz : ∀ j < C.size, (C.gate j).usesWire (.gate gz) → j = h_1 := by
                  intro j hj hu
                  apply Classical.byContradiction
                  intro hjne
                  have hlt_j : gz < j := by
                    have ⟨hjl, hjr⟩ := hmin.1.1 j hj
                    rcases hu with hl | hr
                    · rw [hl] at hjl; exact hjl
                    · rw [hr] at hjr; exact hjr
                  exact hno ⟨j, hlt_j, hj, hjne, hu⟩
                have hch1_vx : constUnder C (assign1 vx true) h_1 = true :=
                  constUnder_of_ctrl_var hmin.1 (assign1 vx true) hh_1lt hh1vx (by simp [assign1, hch1vx])
                have hnd := not_dependsOn_of_cut_gate hmin.1 (assign1 vx true) honly_z hno_oz
                  (Or.inr ⟨hno_outm, h_1, honly_gz, hch1_vx⟩)
                rw [hmin.2.1, restrictPartial_assign1] at hnd
                exact hnd hdep_vxz
            have hk_not_A3 : k ∉ A3 := by
              intro hmem
              simp only [A3, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hk0 | hkh1 | hks | hkt1 | hkh2 | hkgz
              · omega
              · exact hk_neh1 hkh1
              · rw [hks] at hk_use hkm
                have hcs3 : constUnder C σ3 s = true := by
                  have h0w : wireConstUnder C σ3 (.gate 0) = true := by simp [wireConstUnder, hpos, hc0_3]
                  have hmw : wireConstUnder C σ3 (.gate m) = true := by simp [wireConstUnder, hm_lt, hcm]
                  rcases hs_use0 with h0l | h0r <;> rcases hk_use with hml | hmr
                  · exact (hm_ne0 (Wire.gate.inj (hml.symm.trans h0l))).elim
                  · exact constUnder_of_both_wc hmin.1 σ3 hs_lt (h0l ▸ h0w) (hmr ▸ hmw)
                  · exact constUnder_of_both_wc hmin.1 σ3 hs_lt (hml ▸ hmw) (h0r ▸ h0w)
                  · exact (hm_ne0 (Wire.gate.inj (hmr.symm.trans h0r))).elim
                have := hm_max s hkm hs_lt; simp [B3, hcs3] at this
              · rw [hkt1] at hk_use hkm
                have hct1 : constUnder C σ3 t_1 = true := by
                  have h1w : wireConstUnder C σ3 (.gate h_1) = true := by simp [wireConstUnder, hh_1lt, hch1_3]
                  have hmw : wireConstUnder C σ3 (.gate m) = true := by simp [wireConstUnder, hm_lt, hcm]
                  rcases ht1u1 with h1l | h1r <;> rcases hk_use with hml | hmr
                  · exact (hm_neh1 (Wire.gate.inj (hml.symm.trans h1l))).elim
                  · exact constUnder_of_both_wc hmin.1 σ3 ht_1lt (h1l ▸ h1w) (hmr ▸ hmw)
                  · exact constUnder_of_both_wc hmin.1 σ3 ht_1lt (hml ▸ hmw) (h1r ▸ h1w)
                  · exact (hm_neh1 (Wire.gate.inj (hmr.symm.trans h1r))).elim
                have := hm_max t_1 hkm ht_1lt; simp [B3, hct1] at this
              · rw [hkh2] at hk_use hkm
                have hch2 : constUnder C σ3 h_2 = true := by
                  have hvw : wireConstUnder C σ3 (.var vy) = true := by
                    simp [wireConstUnder, σ3, assign3, Ne.symm hvne]
                  have hmw : wireConstUnder C σ3 (.gate m) = true := by simp [wireConstUnder, hm_lt, hcm]
                  rcases hh2vy with hvl | hvr <;> rcases hk_use with hml | hmr
                  · exact absurd (hvl.symm.trans hml) (by simp)
                  · exact constUnder_of_both_wc hmin.1 σ3 hh_2lt (hvl ▸ hvw) (hmr ▸ hmw)
                  · exact constUnder_of_both_wc hmin.1 σ3 hh_2lt (hml ▸ hmw) (hvr ▸ hvw)
                  · exact absurd (hvr.symm.trans hmr) (by simp)
                have := hm_max h_2 hkm hh_2lt; simp [B3, hch2] at this
              · rw [hkgz] at hkm
                have := hm_max gz hkm hgz_lt; simp [B3, hcgz_3] at this
            have h7 : 7 ≤ countTrue (deadUnder C σ3) C.size := by
              have hL := countTrue_ge_list (P := deadUnder C σ3) (n := C.size) (L := k :: A3)
                (List.nodup_cons.mpr ⟨hk_not_A3, hA3_nd⟩)
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | hgA
                  · exact ⟨hk_lt, deadUnder_of_uses_const σ3 hm_lt hk_use hcm⟩
                  · exact hA3_dead g hgA)
              simpa [A3] using hL
            have hdlb := deadUnder_lb hmin.1 hmin.2.1 σ3 hlb_3'
            omega
          rcases hne_t1_or_t2 with hgz_t1 | hgz_t2
          · exact hkill_c0 x y hxy hzx hzy h1 h2 t1 t2 hh10 hh1_lt hh20 hh2_lt hhne
              ht1_gt ht1_lt ht2_gt ht2_lt hs_ne_h1 hs_ne_h2 hs_ne_t1 hu_ne_h1 ht1_ne_h2 ht2_ne_h1
              hgz_neh1 hgz_neh2 hgz_t1 h0x hc0x h1x hc1x h2y ht1_use1 ht2_use2
              hdq.hdep_x1z hdq.hnc_10z0 hdq.hlb_10z0
          · have hswap : restrictFn (restrictFn (restrictFn f y true) x false) z false =
                         restrictFn (restrictFn (restrictFn f x false) y true) z false := by
              rw [restrictFn_comm f (Ne.symm hxy)]
            exact hkill_c0 y x (Ne.symm hxy) hzy hzx h2 h1 t2 t1 hh20 hh2_lt hh10 hh1_lt hhne.symm
              ht2_gt ht2_lt ht1_gt ht1_lt hs_ne_h2 hs_ne_h1 hs_ne_t2 hu_ne_h2 ht2_ne_h1 ht1_ne_h2
              hgz_neh2 hgz_neh1 hgz_t2 h0y hc0y h2y hc2y h1x ht2_use2 ht1_use1
              hdq.hdep_y1z (hswap ▸ hdq.hnc_01z0) (hswap ▸ hdq.hlb_01z0)
        · -- Subcase `ctrl(z) = true` at `gz`: by `hno_z_ctrl1_outside`, `gz ∈ {0, s, u, h1, h2}`, so `gz = u`!
          rcases hno_z_ctrl1_outside gz hgz_lt hgz_z hcz with rfl | rfl | rfl | rfl | rfl
          · exact (hgz_ne0 rfl).elim
          · exact (hgz_nes rfl).elim
          · exact ⟨hfoz1, hgz_z, hcz⟩
          · exact (hgz_neh1 rfl).elim
          · exact (hgz_neh2 rfl).elim
      · -- **CASE 5B (`fo(z) = 2`, two distinct gates `G1, G2`, both `ctrl(z) = true`):**
        exfalso
        have hfoz2 : fanout C (.var z) = 2 := by omega
        rcases min_essential_used hmin hdq.hdz with ho | ⟨G1, hG1_lt, hG1_z⟩
        · exact (hno_oz ho).elim
        rcases exists_second_consumer hmin (by omega : 2 ≤ fanout C (.var z)) hG1_lt with ⟨G2, hG2_lt, hG21, hG2_z⟩
        -- Both `G1, G2` must have `ctrl(z) = true` (else `constUnder` under `z = false` with `slack ≥ 1` violates `hwc_z0`)!
        have hctrl_z1 : ∀ g < C.size, (C.gate g).usesWire (.var z) → (C.gate g).ctrlOfWire (.var z) = true := by
          intro g hg hgz
          cases hc : (C.gate g).ctrlOfWire (.var z)
          · exfalso
            have hcg : constUnder C (assign1 z false) g = true :=
              constUnder_of_ctrl_var hmin.1 (assign1 z false) hg hgz (by simp [assign1, hc])
            -- `slackUnder C (assign1 z false) g ≥ 1` since a minimal `constUnder` gate under single var `z` has `inConst = 1`!
            rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨m, hm_lt, hcm, hmin_m⟩
            have hsum_sl := sumNat_ge_of_elem
              (f := fun u => if constUnder C (assign1 z false) u then slackUnder C (assign1 z false) u else 0) hm_lt
            simp only [hcm, ite_true] at hsum_sl
            have hsl0 : slackUnder C (assign1 z false) m = 0 := by omega
            have ⟨hl_c, hr_c⟩ : wireConstUnder C (assign1 z false) (C.gate m).lhs.wire = true ∧
                                wireConstUnder C (assign1 z false) (C.gate m).rhs.wire = true := by
              unfold slackUnder inConst at hsl0
              cases hl : wireConstUnder C (assign1 z false) (C.gate m).lhs.wire <;>
              cases hr : wireConstUnder C (assign1 z false) (C.gate m).rhs.wire <;>
                simp [hl, hr] at hsl0 ⊢
            have honly_vz : ∀ w : Wire α, w.lt m → wireConstUnder C (assign1 z false) w = true →
                (∀ c, w ≠ .const c) → w = .var z := by
              intro w hw hwc' hnc_w
              cases w with
              | const c => exact (hnc_w c rfl).elim
              | var v =>
                by_cases hvz : v = z
                · rw [hvz]
                · simp [wireConstUnder, assign1, hvz] at hwc'
              | gate j =>
                simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
                have := hmin_m j hw; rw [hwc'.2] at this; cases this
            have ⟨hml, hmr⟩ := hmin.1.1 m hm_lt
            have hL := honly_vz _ hml hl_c (min_no_const_lhs hmin hm_lt)
            have hR := honly_vz _ hmr hr_c (min_no_const_rhs hmin hm_lt)
            exact min_distinct_inputs hmin hm_lt (hL.trans hR.symm)
          · rfl
        have hG1_c := hctrl_z1 G1 hG1_lt hG1_z
        have hG2_c := hctrl_z1 G2 hG2_lt hG2_z
        have hG1_ne0 : G1 ≠ 0 := by
          intro h; subst h; rcases hG1_z with hl | hr
          · exact hzx (Wire.var.inj (hl.symm.trans hwl))
          · exact hzy (Wire.var.inj (hr.symm.trans hwr))
        have hG2_ne0 : G2 ≠ 0 := by
          intro h; subst h; rcases hG2_z with hl | hr
          · exact hzx (Wire.var.inj (hl.symm.trans hwl))
          · exact hzy (Wire.var.inj (hr.symm.trans hwr))
        -- By `hno_z_ctrl1_outside`, BOTH `G1, G2 ∈ {s, u, h1, h2}`!
        have hG1_in : G1 = s ∨ G1 = u ∨ G1 = h1 ∨ G1 = h2 := by
          rcases hno_z_ctrl1_outside G1 hG1_lt hG1_z hG1_c with rfl | h | h | h | h
          · exact (hG1_ne0 rfl).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have hG2_in : G2 = s ∨ G2 = u ∨ G2 = h1 ∨ G2 = h2 := by
          rcases hno_z_ctrl1_outside G2 hG2_lt hG2_z hG2_c with rfl | h | h | h | h
          · exact (hG2_ne0 rfl).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        -- 4 symmetric subcases for unordered `{G1, G2} ⊆ {s, u, h1, h2}`:
        -- 5B.1: `{s, u}` → 2-to-1 gate collapse on `(s, u)` sharing `z`!
        have hkill_su : (C.gate s).usesWire (.var z) → (C.gate u).usesWire (.var z) → False :=
          fun hsz' huz' => min_two_gate_collapse hmin hu_gt hu_lt hno_outs
            (fun k hk hku h => hku (honly_s k hk h)) hsz' huz' hu_uses
        -- 5B.2: `{s, h_i}` → `z = 1` kills `{s, h_i, u, t_i}` (or `k > u` if `u = t_i`) + `extra = {0}` → 5 deaths!
        have hkill_sh : ∀ (hi ti : Nat), 0 < hi → hi < C.size → hi < ti → ti < C.size →
            s ≠ hi → s ≠ ti → u ≠ hi →
            (C.gate ti).usesWire (.gate hi) →
            (C.gate s).usesWire (.var z) → (C.gate s).ctrlOfWire (.var z) = true →
            (C.gate hi).usesWire (.var z) → (C.gate hi).ctrlOfWire (.var z) = true → False := by
          intro hi ti hhi0 hhi_lt hti_gt hti_lt hs_hi hs_ti hu_hi hti_use hsz' hsc hhz' hhc
          let σz1 := assign1 z true
          have hnc_z1' : NonConst (restrictPartial f σz1) := by rw [restrictPartial_assign1]; exact hnc_z1
          have hlb_z1' : FcLB (restrictPartial f σz1) (need - 5) := by rw [restrictPartial_assign1]; exact hlb_z1
          have hcs_z1 : constUnder C σz1 s = true :=
            constUnder_of_ctrl_var hmin.1 σz1 hs_lt hsz' (by simp [σz1, assign1, hsc])
          have hch_z1 : constUnder C σz1 hi = true :=
            constUnder_of_ctrl_var hmin.1 σz1 hhi_lt hhz' (by simp [σz1, assign1, hhc])
          have hd0_z1 : deadUnder C σz1 0 = false :=
            gate0_not_deadUnder_other_var hmin hpos hxy hzx hzy hwl hwr true
          have hex := deadUnder_plus_extra_lb hmin.1 hmin.2.1 σz1 hlb_z1' (fun i => i == 0)
            (fun i _ hi' => by rw [beq_iff_eq] at hi'; subst hi'; exact hd0_z1)
            (fun i _ hi' => by
              rw [beq_iff_eq] at hi'; subst hi'
              refine ⟨hno_out0, fun j hj huse => Or.inl ?_⟩
              rw [honly_0 j hj huse]; exact hcs_z1)
          have h1_ex : 1 ≤ countTrue (fun i => i == 0) C.size := countTrue_pos_of_true hpos (by simp)
          by_cases hut : u = ti
          · subst hut
            have hcu_z1 : constUnder C σz1 u = true := by
              have hsw : wireConstUnder C σz1 (.gate s) = true := by simp [wireConstUnder, hs_lt, hcs_z1]
              have hhw : wireConstUnder C σz1 (.gate hi) = true := by simp [wireConstUnder, hhi_lt, hch_z1]
              rcases hu_uses with hsl | hsr <;> rcases hti_use with hhl | hhr
              · exact (hs_hi (Wire.gate.inj (hsl.symm.trans hhl))).elim
              · exact constUnder_of_both_wc hmin.1 σz1 hu_lt (hsl ▸ hsw) (hhr ▸ hhw)
              · exact constUnder_of_both_wc hmin.1 σz1 hu_lt (hhl ▸ hhw) (hsr ▸ hsw)
              · exact (hs_hi (Wire.gate.inj (hsr.symm.trans hhr))).elim
            have hno_outu : C.out.wire ≠ .gate u := constUnder_not_out hmin.2.1 σz1 hnc_z1' hcu_z1
            rcases min_gate_live hmin hu_lt with ho | ⟨k, hku, hk_lt, hk_use⟩
            · exact (hno_outu ho).elim
            have h4 : 4 ≤ countTrue (deadUnder C σz1) C.size := by
              have hL := countTrue_ge_list (P := deadUnder C σz1) (n := C.size) (L := [s, hi, u, k])
                (by simp [hs_hi, Nat.ne_of_lt hu_gt, show s ≠ k by omega, hu_hi.symm,
                          show hi ≠ k by omega, Nat.ne_of_lt hku])
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact ⟨hs_lt, by simp [deadUnder, hcs_z1]⟩
                  · exact ⟨hhi_lt, by simp [deadUnder, hch_z1]⟩
                  · exact ⟨hu_lt, by simp [deadUnder, hcu_z1]⟩
                  · exact ⟨hk_lt, deadUnder_of_uses_const σz1 hu_lt hk_use hcu_z1⟩)
              simpa using hL
            omega
          · have h4 : 4 ≤ countTrue (deadUnder C σz1) C.size := by
              have hL := countTrue_ge_list (P := deadUnder C σz1) (n := C.size) (L := [s, hi, u, ti])
                (by simp [hs_hi, Nat.ne_of_lt hu_gt, hs_ti, hu_hi.symm, Nat.ne_of_lt hti_gt, hut])
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact ⟨hs_lt, by simp [deadUnder, hcs_z1]⟩
                  · exact ⟨hhi_lt, by simp [deadUnder, hch_z1]⟩
                  · exact ⟨hu_lt, deadUnder_of_uses_const σz1 hs_lt hu_uses hcs_z1⟩
                  · exact ⟨hti_lt, deadUnder_of_uses_const σz1 hhi_lt hti_use hch_z1⟩)
              simpa using hL
            omega
        -- 5B.3: `{u, h_i}` → `z = 1` kills 5 gates (either `{u, h_i, t_i}` + `extra = {0, s}`, or `s ∈ dead` + `k_u` / `k'`)!
        have hkill_uh : ∀ (hi ti : Nat) (vi : α), vi ≠ z → 0 < hi → hi < C.size → hi < ti → ti < C.size →
            s ≠ hi → s ≠ ti → u ≠ hi →
            (C.gate hi).usesWire (.var vi) → (C.gate ti).usesWire (.gate hi) →
            (C.gate u).usesWire (.var z) → (C.gate u).ctrlOfWire (.var z) = true →
            (C.gate hi).usesWire (.var z) → (C.gate hi).ctrlOfWire (.var z) = true → False := by
          intro hi ti vi hviz hhi0 hhi_lt hti_gt hti_lt hs_hi hs_ti hu_hi hhi_v hti_use huz' huc hhz' hhc
          let σz1 := assign1 z true
          have hnc_z1' : NonConst (restrictPartial f σz1) := by rw [restrictPartial_assign1]; exact hnc_z1
          have hlb_z1' : FcLB (restrictPartial f σz1) (need - 5) := by rw [restrictPartial_assign1]; exact hlb_z1
          have hcu_z1 : constUnder C σz1 u = true :=
            constUnder_of_ctrl_var hmin.1 σz1 hu_lt huz' (by simp [σz1, assign1, huc])
          have hch_z1 : constUnder C σz1 hi = true :=
            constUnder_of_ctrl_var hmin.1 σz1 hhi_lt hhz' (by simp [σz1, assign1, hhc])
          have hu_neti : u ≠ ti := by
            intro heq; subst heq
            rcases hu_uses with hsl | hsr <;> rcases huz' with hzl | hzr <;> rcases hti_use with hhl | hhr
            · exact absurd (hsl.symm.trans hzl) (by simp)
            · exact absurd (hsl.symm.trans hzl) (by simp)
            · exact hs_hi (Wire.gate.inj (hsl.symm.trans hhl))
            · exact absurd (hzr.symm.trans hhr) (by simp)
            · exact absurd (hzl.symm.trans hhl) (by simp)
            · exact hs_hi (Wire.gate.inj (hsr.symm.trans hhr))
            · exact absurd (hsr.symm.trans hzr) (by simp)
            · exact absurd (hsr.symm.trans hzr) (by simp)
          cases hds : deadUnder C σz1 s
          · -- `s ∉ deadUnder`: `extra = {0, s}` (+2) and `{u, hi, ti}` (+3) → 5 deaths!
            have hd0_z1 : deadUnder C σz1 0 = false :=
              gate0_not_deadUnder_other_var hmin hpos hxy hzx hzy hwl hwr true
            have hex := deadUnder_plus_extra_lb hmin.1 hmin.2.1 σz1 hlb_z1'
              (fun i => (i == 0) || (i == s))
              (fun i _ hi' => by
                simp only [Bool.or_eq_true, beq_iff_eq] at hi'
                rcases hi' with rfl | rfl; exact hd0_z1; exact hds)
              (fun i _ hi' => by
                simp only [Bool.or_eq_true, beq_iff_eq] at hi'
                rcases hi' with rfl | rfl
                · refine ⟨hno_out0, fun j hj huse => Or.inr ?_⟩
                  rw [honly_0 j hj huse]; simp
                · refine ⟨hno_outs, fun j hj huse => Or.inl ?_⟩
                  rw [honly_s j hj huse]; exact hcu_z1)
            have h3 : 3 ≤ countTrue (deadUnder C σz1) C.size := by
              have hL := countTrue_ge_list (P := deadUnder C σz1) (n := C.size) (L := [u, hi, ti])
                (by simp [hu_hi, hu_neti, Nat.ne_of_lt hti_gt])
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · exact ⟨hu_lt, by simp [deadUnder, hcu_z1]⟩
                  · exact ⟨hhi_lt, by simp [deadUnder, hch_z1]⟩
                  · exact ⟨hti_lt, deadUnder_of_uses_const σz1 hhi_lt hti_use hch_z1⟩)
              simpa using hL
            have h2_ex : 2 ≤ countTrue (fun i => (i == 0) || (i == s)) C.size := by
              have hL := countTrue_ge_list (P := fun i => (i == 0) || (i == s)) (n := C.size) (L := [0, s])
                (by simp [Nat.ne_of_lt hs0])
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · exact ⟨hpos, by simp⟩
                  · exact ⟨hs_lt, by simp⟩)
              simpa using hL
            omega
          · -- `s ∈ deadUnder`: `{s, u, hi, ti}` (4 gates) + consumer `ku > u` (or `k' > ti` if `ku = ti`) → 5 deaths!
            have hno_outu : C.out.wire ≠ .gate u := constUnder_not_out hmin.2.1 σz1 hnc_z1' hcu_z1
            rcases min_gate_live hmin hu_lt with ho | ⟨ku, hku_gt, hku_lt, hku_use⟩
            · exact (hno_outu ho).elim
            have hdlb := deadUnder_lb hmin.1 hmin.2.1 σz1 hlb_z1'
            by_cases hku_ti : ku = ti
            · subst hku_ti
              have hcti_z1 : constUnder C σz1 ku = true := by
                have huw : wireConstUnder C σz1 (.gate u) = true := by simp [wireConstUnder, hu_lt, hcu_z1]
                have hhw : wireConstUnder C σz1 (.gate hi) = true := by simp [wireConstUnder, hhi_lt, hch_z1]
                rcases hku_use with hul | hur <;> rcases hti_use with hhl | hhr
                · exact (hu_hi (Wire.gate.inj (hul.symm.trans hhl))).elim
                · exact constUnder_of_both_wc hmin.1 σz1 hku_lt (hul ▸ huw) (hhr ▸ hhw)
                · exact constUnder_of_both_wc hmin.1 σz1 hku_lt (hhl ▸ hhw) (hur ▸ huw)
                · exact (hu_hi (Wire.gate.inj (hur.symm.trans hhr))).elim
              have hno_outku : C.out.wire ≠ .gate ku := constUnder_not_out hmin.2.1 σz1 hnc_z1' hcti_z1
              rcases min_gate_live hmin hku_lt with ho | ⟨k', hk'_gt, hk'_lt, hk'_use⟩
              · exact (hno_outku ho).elim
              have h5 : 5 ≤ countTrue (deadUnder C σz1) C.size := by
                have hL := countTrue_ge_list (P := deadUnder C σz1) (n := C.size) (L := [s, u, hi, ku, k'])
                  (by simp [Nat.ne_of_lt hu_gt, hs_hi, hs_ti, show s ≠ k' by omega,
                            hu_hi, hu_neti, show u ≠ k' by omega, Nat.ne_of_lt hti_gt,
                            show hi ≠ k' by omega, Nat.ne_of_lt hk'_gt])
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨hs_lt, hds⟩
                    · exact ⟨hu_lt, by simp [deadUnder, hcu_z1]⟩
                    · exact ⟨hhi_lt, by simp [deadUnder, hch_z1]⟩
                    · exact ⟨hku_lt, by simp [deadUnder, hcti_z1]⟩
                    · exact ⟨hk'_lt, deadUnder_of_uses_const σz1 hku_lt hk'_use hcti_z1⟩)
                simpa using hL
              omega
            · have hku_nehi : ku ≠ hi := by
                intro heq; subst heq
                rcases hhi_v with hvl | hvr <;> rcases hhz' with hzl | hzr <;> rcases hku_use with hul | hur
                · exact hviz (Wire.var.inj (hvl.symm.trans hzl))
                · exact hviz (Wire.var.inj (hvl.symm.trans hzl))
                · exact absurd (hvl.symm.trans hul) (by simp)
                · exact absurd (hzr.symm.trans hur) (by simp)
                · exact absurd (hzl.symm.trans hul) (by simp)
                · exact absurd (hvr.symm.trans hur) (by simp)
                · exact hviz (Wire.var.inj (hvr.symm.trans hzr))
                · exact hviz (Wire.var.inj (hvr.symm.trans hzr))
              have h5 : 5 ≤ countTrue (deadUnder C σz1) C.size := by
                have hL := countTrue_ge_list (P := deadUnder C σz1) (n := C.size) (L := [s, u, hi, ti, ku])
                  (by simp [Nat.ne_of_lt hu_gt, hs_hi, hs_ti, show s ≠ ku by omega,
                            hu_hi, hu_neti, Nat.ne_of_lt hku_gt, Nat.ne_of_lt hti_gt, hku_nehi.symm, Ne.symm hku_ti])
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨hs_lt, hds⟩
                    · exact ⟨hu_lt, by simp [deadUnder, hcu_z1]⟩
                    · exact ⟨hhi_lt, by simp [deadUnder, hch_z1]⟩
                    · exact ⟨hti_lt, deadUnder_of_uses_const σz1 hhi_lt hti_use hch_z1⟩
                    · exact ⟨hku_lt, deadUnder_of_uses_const σz1 hu_lt hku_use hcu_z1⟩)
                simpa using hL
              omega
        -- 5B.4: `{h1, h2}` → under `σ00_z1`, `h1, h2` BOTH become `constUnder` → 7 deaths!
        have hkill_h1h2 : (C.gate h1).usesWire (.var z) → (C.gate h1).ctrlOfWire (.var z) = true →
            (C.gate h2).usesWire (.var z) → (C.gate h2).ctrlOfWire (.var z) = true → False := by
          intro hh1z hh1c hh2z hh2c
          have hch1_z : constUnder C σ00_z1 h1 = true :=
            constUnder_of_ctrl_var hmin.1 σ00_z1 hh1_lt hh1z (by simp [σ00_z1, assign3, hzx, hzy, hh1c])
          have hch2_z : constUnder C σ00_z1 h2 = true :=
            constUnder_of_ctrl_var hmin.1 σ00_z1 hh2_lt hh2z (by simp [σ00_z1, assign3, hzx, hzy, hh2c])
          have hdlb := deadUnder_lb hmin.1 hmin.2.1 σ00_z1 hlb_00z1'
          have hdt1 : deadUnder C σ00_z1 t1 = true := deadUnder_of_uses_const σ00_z1 hh1_lt ht1_use1 hch1_z
          have hdt2 : deadUnder C σ00_z1 t2 = true := deadUnder_of_uses_const σ00_z1 hh2_lt ht2_use2 hch2_z
          have h5base : ∀ g ∈ ([0, s, u, h1, h2] : List Nat), g < C.size ∧ deadUnder C σ00_z1 g = true := by
            intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hpos, deadUnder_mono hext_00 (by simp [deadUnder, hcg0_00])⟩
            · exact ⟨hs_lt, deadUnder_mono hext_00 (by simp [deadUnder, hcs_00])⟩
            · exact ⟨hu_lt, deadUnder_mono hext_00 (deadUnder_of_uses_const σ00 hs_lt hu_uses hcs_00)⟩
            · exact ⟨hh1_lt, by simp [deadUnder, hch1_z]⟩
            · exact ⟨hh2_lt, by simp [deadUnder, hch2_z]⟩
          -- Subcase `t1 = u`: `u` becomes `constUnder`, kills `ku > u`; combine with `t2 ≠ u`!
          have hkill_ti_eq_u : ∀ (ha hb ta tb : Nat),
              0 < ha → ha < C.size → 0 < hb → hb < C.size → ha ≠ hb →
              ha < ta → ta < C.size → hb < tb → tb < C.size →
              s ≠ ha → s ≠ hb → s ≠ tb → u ≠ ha → u ≠ hb → tb ≠ ha →
              ta = u → (C.gate ta).usesWire (.gate ha) → (C.gate tb).usesWire (.gate hb) →
              constUnder C σ00_z1 ha = true → constUnder C σ00_z1 hb = true →
              (∀ g ∈ ([0, s, u, ha, hb] : List Nat), g < C.size ∧ deadUnder C σ00_z1 g = true) →
              (∀ j < C.size, (C.gate j).usesWire (.gate u) → j ≠ hb) → False := by
            intro ha hb ta tb hha0 hha_lt hhb0 hhb_lt hhab hta_gt hta_lt htb_gt htb_lt
              hs_ha hs_hb hs_tb hu_ha hu_hb htb_ha htau hta_use htb_use hcha hchb h5b hno_uhb
            subst htau
            have hcu_z : constUnder C σ00_z1 ta = true := by
              have hsw : wireConstUnder C σ00_z1 (.gate s) = true := by
                simp [wireConstUnder, hs_lt, constUnder_mono hext_00 hcs_00]
              have haw : wireConstUnder C σ00_z1 (.gate ha) = true := by simp [wireConstUnder, hha_lt, hcha]
              rcases hu_uses with hsl | hsr <;> rcases hta_use with hal | har
              · exact (hs_ha (Wire.gate.inj (hsl.symm.trans hal))).elim
              · exact constUnder_of_both_wc hmin.1 σ00_z1 hta_lt (hsl ▸ hsw) (har ▸ haw)
              · exact constUnder_of_both_wc hmin.1 σ00_z1 hta_lt (hal ▸ haw) (hsr ▸ hsw)
              · exact (hs_ha (Wire.gate.inj (hsr.symm.trans har))).elim
            have htb_ne_ta : tb ≠ ta := by
              intro heq; subst heq
              rcases hu_uses with hsl | hsr <;> rcases hta_use with hal | har <;> rcases htb_use with hbl | hbr
              · exact hs_ha (Wire.gate.inj (hsl.symm.trans hal))
              · exact hs_ha (Wire.gate.inj (hsl.symm.trans hal))
              · exact hs_hb (Wire.gate.inj (hsl.symm.trans hbl))
              · exact hhab (Wire.gate.inj (har.symm.trans hbr))
              · exact hhab (Wire.gate.inj (hal.symm.trans hbl))
              · exact hs_hb (Wire.gate.inj (hsr.symm.trans hbr))
              · exact hs_ha (Wire.gate.inj (hsr.symm.trans har))
              · exact hs_ha (Wire.gate.inj (hsr.symm.trans har))
            have hno_outta : C.out.wire ≠ .gate ta := constUnder_not_out hmin.2.1 σ00_z1 hnc_00z1' hcu_z
            rcases min_gate_live hmin hta_lt with ho | ⟨ku, hku_gt, hku_lt, hku_use⟩
            · exact (hno_outta ho).elim
            have hku_nehb : ku ≠ hb := hno_uhb ku hku_lt hku_use
            by_cases hku_tb : ku = tb
            · subst hku_tb
              have hctb_z : constUnder C σ00_z1 ku = true := by
                have huw : wireConstUnder C σ00_z1 (.gate ta) = true := by simp [wireConstUnder, hta_lt, hcu_z]
                have hbw : wireConstUnder C σ00_z1 (.gate hb) = true := by simp [wireConstUnder, hhb_lt, hchb]
                rcases hku_use with hul | hur <;> rcases htb_use with hbl | hbr
                · exact (hu_hb (Wire.gate.inj (hul.symm.trans hbl))).elim
                · exact constUnder_of_both_wc hmin.1 σ00_z1 hku_lt (hul ▸ huw) (hbr ▸ hbw)
                · exact constUnder_of_both_wc hmin.1 σ00_z1 hku_lt (hbl ▸ hbw) (hur ▸ huw)
                · exact (hu_hb (Wire.gate.inj (hur.symm.trans hbr))).elim
              have hno_outku : C.out.wire ≠ .gate ku := constUnder_not_out hmin.2.1 σ00_z1 hnc_00z1' hctb_z
              rcases min_gate_live hmin hku_lt with ho | ⟨k', hk'_gt, hk'_lt, hk'_use⟩
              · exact (hno_outku ho).elim
              have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
                have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size)
                  (L := [0, s, ta, ha, hb, ku, k'])
                  (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ ta by omega, Nat.ne_of_lt hha0, Nat.ne_of_lt hhb0,
                            show (0 : Nat) ≠ ku by omega, show (0 : Nat) ≠ k' by omega,
                            Nat.ne_of_lt hu_gt, hs_ha, hs_hb, hs_tb, show s ≠ k' by omega,
                            hu_ha, hu_hb, Nat.ne_of_lt hku_gt, show ta ≠ k' by omega,
                            hhab, htb_ha.symm, show ha ≠ k' by omega,
                            Nat.ne_of_lt htb_gt, show hb ≠ k' by omega, Nat.ne_of_lt hk'_gt])
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact h5b 0 (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact ⟨hku_lt, by simp [deadUnder, hctb_z]⟩
                    · exact ⟨hk'_lt, deadUnder_of_uses_const σ00_z1 hku_lt hk'_use hctb_z⟩)
                simpa using hL
              omega
            · have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
                have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size)
                  (L := [0, s, ta, ha, hb, tb, ku])
                  (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ ta by omega, Nat.ne_of_lt hha0, Nat.ne_of_lt hhb0,
                            show (0 : Nat) ≠ tb by omega, show (0 : Nat) ≠ ku by omega,
                            Nat.ne_of_lt hu_gt, hs_ha, hs_hb, hs_tb, show s ≠ ku by omega,
                            hu_ha, hu_hb, htb_ne_ta.symm, Nat.ne_of_lt hku_gt,
                            hhab, htb_ha.symm, show ha ≠ ku by omega,
                            Nat.ne_of_lt htb_gt, hku_nehb.symm, Ne.symm hku_tb])
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact h5b 0 (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact h5b g (by simp)
                    · exact ⟨htb_lt, deadUnder_of_uses_const σ00_z1 hhb_lt htb_use hchb⟩
                    · exact ⟨hku_lt, deadUnder_of_uses_const σ00_z1 hta_lt hku_use hcu_z⟩)
                simpa using hL
              omega
          have hno_u_h2 : ∀ j < C.size, (C.gate j).usesWire (.gate u) → j ≠ h2 := by
            intro j _ hju heq; subst heq
            rcases h2y with hyl | hyr <;> rcases hh2z with hzl | hzr <;> rcases hju with hul | hur
            · exact hzy (Wire.var.inj (hzl.symm.trans hyl))
            · exact hzy (Wire.var.inj (hzl.symm.trans hyl))
            · exact absurd (hyl.symm.trans hul) (by simp)
            · exact absurd (hzr.symm.trans hur) (by simp)
            · exact absurd (hzl.symm.trans hul) (by simp)
            · exact absurd (hyr.symm.trans hur) (by simp)
            · exact hzy (Wire.var.inj (hzr.symm.trans hyr))
            · exact hzy (Wire.var.inj (hzr.symm.trans hyr))
          have hno_u_h1 : ∀ j < C.size, (C.gate j).usesWire (.gate u) → j ≠ h1 := by
            intro j _ hju heq; subst heq
            rcases h1x with hxl | hxr <;> rcases hh1z with hzl | hzr <;> rcases hju with hul | hur
            · exact hzx (Wire.var.inj (hzl.symm.trans hxl))
            · exact hzx (Wire.var.inj (hzl.symm.trans hxl))
            · exact absurd (hxl.symm.trans hul) (by simp)
            · exact absurd (hzr.symm.trans hur) (by simp)
            · exact absurd (hzl.symm.trans hul) (by simp)
            · exact absurd (hxr.symm.trans hur) (by simp)
            · exact hzx (Wire.var.inj (hzr.symm.trans hxr))
            · exact hzx (Wire.var.inj (hzr.symm.trans hxr))
          by_cases ht1u : t1 = u
          · exact hkill_ti_eq_u h1 h2 t1 t2 hh10 hh1_lt hh20 hh2_lt hhne ht1_gt ht1_lt ht2_gt ht2_lt
              hs_ne_h1 hs_ne_h2 hs_ne_t2 hu_ne_h1 hu_ne_h2 ht2_ne_h1 ht1u ht1_use1 ht2_use2
              hch1_z hch2_z h5base hno_u_h2
          · by_cases ht2u : t2 = u
            · exact hkill_ti_eq_u h2 h1 t2 t1 hh20 hh2_lt hh10 hh1_lt hhne.symm ht2_gt ht2_lt ht1_gt ht1_lt
                hs_ne_h2 hs_ne_h1 hs_ne_t1 hu_ne_h2 hu_ne_h1 ht1_ne_h2 ht2u ht2_use2 ht1_use1
                hch2_z hch1_z (fun g hg => h5base g (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
                  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp)) hno_u_h1
            · by_cases ht12 : t1 = t2
              · -- `t1 = t2 ≠ u`: `t1` uses `h1, h2` (both `constUnder`) → `constUnder C σ00_z1 t1 = true`!
                subst ht12
                have hct1_z : constUnder C σ00_z1 t1 = true := by
                  have h1w : wireConstUnder C σ00_z1 (.gate h1) = true := by simp [wireConstUnder, hh1_lt, hch1_z]
                  have h2w : wireConstUnder C σ00_z1 (.gate h2) = true := by simp [wireConstUnder, hh2_lt, hch2_z]
                  rcases ht1_use1 with h1l | h1r <;> rcases ht2_use2 with h2l | h2r
                  · exact (hhne (Wire.gate.inj (h1l.symm.trans h2l))).elim
                  · exact constUnder_of_both_wc hmin.1 σ00_z1 ht1_lt (h1l ▸ h1w) (h2r ▸ h2w)
                  · exact constUnder_of_both_wc hmin.1 σ00_z1 ht1_lt (h2l ▸ h2w) (h1r ▸ h1w)
                  · exact (hhne (Wire.gate.inj (h1r.symm.trans h2r))).elim
                -- Find live consumer `k > t1` with `k ≠ s` (using `hK_gate_fo2` if `t1 = K`)!
                have hno_outt1 : C.out.wire ≠ .gate t1 := constUnder_not_out hmin.2.1 σ00_z1 hnc_00z1' hct1_z
                have ⟨k, hkt1, hk_lt, hk_nes, hk_use⟩ :
                    ∃ k, t1 < k ∧ k < C.size ∧ k ≠ s ∧ (C.gate k).usesWire (.gate t1) := by
                  by_cases hst1 : (C.gate s).usesWire (.gate t1)
                  · have hKt1 : K = .gate t1 :=
                      gate_third_wire_eq hs_use0 hK_use hst1 hK_ne0.symm (fun h => by have := Wire.gate.inj h; omega)
                    rcases exists_second_consumer hmin (hK_gate_fo2 t1 hKt1) hs_lt with ⟨k, hk_lt, hk_nes, hk_use⟩
                    have hkt1 : t1 < k := by
                      have ⟨hkl, hkr⟩ := hmin.1.1 k hk_lt
                      rcases hk_use with hl | hr; rw [hl] at hkl; exact hkl; rw [hr] at hkr; exact hkr
                    exact ⟨k, hkt1, hk_lt, hk_nes, hk_use⟩
                  · rcases min_gate_live hmin ht1_lt with ho | ⟨k, hkt1, hk_lt, hk_use⟩
                    · exact (hno_outt1 ho).elim
                    · exact ⟨k, hkt1, hk_lt, fun h => hst1 (h ▸ hk_use), hk_use⟩
                by_cases hku : k = u
                · subst hku
                  have hcu_z : constUnder C σ00_z1 k = true := by
                    have hsw : wireConstUnder C σ00_z1 (.gate s) = true := by
                      simp [wireConstUnder, hs_lt, constUnder_mono hext_00 hcs_00]
                    have htw : wireConstUnder C σ00_z1 (.gate t1) = true := by simp [wireConstUnder, ht1_lt, hct1_z]
                    rcases hu_uses with hsl | hsr <;> rcases hk_use with htl | htr
                    · exact (hs_ne_t1 (Wire.gate.inj (hsl.symm.trans htl))).elim
                    · exact constUnder_of_both_wc hmin.1 σ00_z1 hu_lt (hsl ▸ hsw) (htr ▸ htw)
                    · exact constUnder_of_both_wc hmin.1 σ00_z1 hu_lt (htl ▸ htw) (hsr ▸ hsw)
                    · exact (hs_ne_t1 (Wire.gate.inj (hsr.symm.trans htr))).elim
                  have hno_outk : C.out.wire ≠ .gate k := constUnder_not_out hmin.2.1 σ00_z1 hnc_00z1' hcu_z
                  rcases min_gate_live hmin hu_lt with ho | ⟨k', hk'_gt, hk'_lt, hk'_use⟩
                  · exact (hno_outk ho).elim
                  have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
                    have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size)
                      (L := [0, s, k, h1, h2, t1, k'])
                      (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ k by omega, Nat.ne_of_lt hh10, Nat.ne_of_lt hh20,
                                show (0 : Nat) ≠ t1 by omega, show (0 : Nat) ≠ k' by omega,
                                Nat.ne_of_lt hu_gt, hs_ne_h1, hs_ne_h2, hs_ne_t1, show s ≠ k' by omega,
                                hu_ne_h1, hu_ne_h2, Ne.symm ht1u, Nat.ne_of_lt hk'_gt,
                                hhne, Nat.ne_of_lt ht1_gt, show h1 ≠ k' by omega,
                                Nat.ne_of_lt ht2_gt, show h2 ≠ k' by omega, show t1 ≠ k' by omega])
                      (fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact h5base 0 (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact ⟨ht1_lt, hdt1⟩
                        · exact ⟨hk'_lt, deadUnder_of_uses_const σ00_z1 hu_lt hk'_use hcu_z⟩)
                    simpa using hL
                  omega
                · have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
                    have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size)
                      (L := [0, s, u, h1, h2, t1, k])
                      (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ u by omega, Nat.ne_of_lt hh10, Nat.ne_of_lt hh20,
                                show (0 : Nat) ≠ t1 by omega, show (0 : Nat) ≠ k by omega,
                                Nat.ne_of_lt hu_gt, hs_ne_h1, hs_ne_h2, hs_ne_t1, hk_nes.symm,
                                hu_ne_h1, hu_ne_h2, Ne.symm ht1u, Ne.symm hku,
                                hhne, Nat.ne_of_lt ht1_gt, show h1 ≠ k by omega,
                                Nat.ne_of_lt ht2_gt, show h2 ≠ k by omega, Nat.ne_of_lt hkt1])
                      (fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact h5base 0 (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact h5base g (by simp)
                        · exact ⟨ht1_lt, hdt1⟩
                        · exact ⟨hk_lt, deadUnder_of_uses_const σ00_z1 ht1_lt hk_use hct1_z⟩)
                    simpa using hL
                  omega
              · -- `t1, t2` distinct and both `≠ u` → `{0, s, u, h1, h2, t1, t2}` are 7 distinct deaths!
                have h7 : 7 ≤ countTrue (deadUnder C σ00_z1) C.size := by
                  have hL := countTrue_ge_list (P := deadUnder C σ00_z1) (n := C.size)
                    (L := [0, s, u, h1, h2, t1, t2])
                    (by simp [Nat.ne_of_lt hs0, show (0 : Nat) ≠ u by omega, Nat.ne_of_lt hh10, Nat.ne_of_lt hh20,
                              show (0 : Nat) ≠ t1 by omega, show (0 : Nat) ≠ t2 by omega,
                              Nat.ne_of_lt hu_gt, hs_ne_h1, hs_ne_h2, hs_ne_t1, hs_ne_t2,
                              hu_ne_h1, hu_ne_h2, Ne.symm ht1u, Ne.symm ht2u,
                              hhne, Nat.ne_of_lt ht1_gt, ht2_ne_h1.symm,
                              ht1_ne_h2.symm, Nat.ne_of_lt ht2_gt, ht12])
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact h5base 0 (by simp)
                      · exact h5base g (by simp)
                      · exact h5base g (by simp)
                      · exact h5base g (by simp)
                      · exact h5base g (by simp)
                      · exact ⟨ht1_lt, hdt1⟩
                      · exact ⟨ht2_lt, hdt2⟩)
                  simpa using hL
                omega
        -- Dispatch all 12 distinct ordered pairs `(G1, G2)` in `{s, u, h1, h2}`:
        rcases hG1_in with h1' | h1' | h1' | h1' <;> rcases hG2_in with h2' | h2' | h2' | h2'
        · exact hG21 (h2'.trans h1'.symm)
        · exact hkill_su (h1' ▸ hG1_z) (h2' ▸ hG2_z)
        · exact hkill_sh h1 t1 hh10 hh1_lt ht1_gt ht1_lt hs_ne_h1 hs_ne_t1 hu_ne_h1 ht1_use1 (h1' ▸ hG1_z) (h1' ▸ hG1_c) (h2' ▸ hG2_z) (h2' ▸ hG2_c)
        · exact hkill_sh h2 t2 hh20 hh2_lt ht2_gt ht2_lt hs_ne_h2 hs_ne_t2 hu_ne_h2 ht2_use2 (h1' ▸ hG1_z) (h1' ▸ hG1_c) (h2' ▸ hG2_z) (h2' ▸ hG2_c)
        · exact hkill_su (h2' ▸ hG2_z) (h1' ▸ hG1_z)
        · exact hG21 (h2'.trans h1'.symm)
        · exact hkill_uh h1 t1 x (Ne.symm hzx) hh10 hh1_lt ht1_gt ht1_lt hs_ne_h1 hs_ne_t1 hu_ne_h1 h1x ht1_use1 (h1' ▸ hG1_z) (h1' ▸ hG1_c) (h2' ▸ hG2_z) (h2' ▸ hG2_c)
        · exact hkill_uh h2 t2 y (Ne.symm hzy) hh20 hh2_lt ht2_gt ht2_lt hs_ne_h2 hs_ne_t2 hu_ne_h2 h2y ht2_use2 (h1' ▸ hG1_z) (h1' ▸ hG1_c) (h2' ▸ hG2_z) (h2' ▸ hG2_c)
        · exact hkill_sh h1 t1 hh10 hh1_lt ht1_gt ht1_lt hs_ne_h1 hs_ne_t1 hu_ne_h1 ht1_use1 (h2' ▸ hG2_z) (h2' ▸ hG2_c) (h1' ▸ hG1_z) (h1' ▸ hG1_c)
        · exact hkill_uh h1 t1 x (Ne.symm hzx) hh10 hh1_lt ht1_gt ht1_lt hs_ne_h1 hs_ne_t1 hu_ne_h1 h1x ht1_use1 (h2' ▸ hG2_z) (h2' ▸ hG2_c) (h1' ▸ hG1_z) (h1' ▸ hG1_c)
        · exact hG21 (h2'.trans h1'.symm)
        · exact hkill_h1h2 (h1' ▸ hG1_z) (h1' ▸ hG1_c) (h2' ▸ hG2_z) (h2' ▸ hG2_c)
        · exact hkill_sh h2 t2 hh20 hh2_lt ht2_gt ht2_lt hs_ne_h2 hs_ne_t2 hu_ne_h2 ht2_use2 (h2' ▸ hG2_z) (h2' ▸ hG2_c) (h1' ▸ hG1_z) (h1' ▸ hG1_c)
        · exact hkill_uh h2 t2 y (Ne.symm hzy) hh20 hh2_lt ht2_gt ht2_lt hs_ne_h2 hs_ne_t2 hu_ne_h2 h2y ht2_use2 (h2' ▸ hG2_z) (h2' ▸ hG2_c) (h1' ▸ hG1_z) (h1' ▸ hG1_c)
        · exact hkill_h1h2 (h2' ▸ hG2_z) (h2' ▸ hG2_c) (h1' ▸ hG1_z) (h1' ▸ hG1_c)
        · exact hG21 (h2'.trans h1'.symm)
    -- **STEP 6:** `K` CANNOT be `.const _` or `.var w`; therefore `K = .gate k` with `2 ≤ fanout C (.gate k)`!
    rcases hu_z with ⟨hfoz1, huz, hucz⟩
    cases hKw : K with
    | const c =>
      rcases hK_use with hl | hr
      · exact (min_no_const_lhs hmin hs_lt c (hKw ▸ hl)).elim
      · exact (min_no_const_rhs hmin hs_lt c (hKw ▸ hr)).elim
    | gate k =>
      exact ⟨s, k, hs0, hs_lt, (by rw [hKw] at hK_lt; exact hK_lt), hs_use0, hKw ▸ hK_use, hfo0_1, hK_gate_fo2 k hKw⟩
    | var w =>
      exfalso
      have hsw : (C.gate s).usesWire (.var w) := hKw ▸ hK_use
      have hwx : w ≠ x := fun heq => min_two_gate_collapse hmin hs0 hs_lt hno_out0
        (fun k hk hks h => hks (honly_0 k hk h)) h0x (heq ▸ hsw) hs_use0
      have hwy : w ≠ y := fun heq => min_two_gate_collapse hmin hs0 hs_lt hno_out0
        (fun k hk hks h => hks (honly_0 k hk h)) h0y (heq ▸ hsw) hs_use0
      have hwz : w ≠ z := fun heq => min_two_gate_collapse hmin hu_gt hu_lt hno_outs
        (fun k hk hku h => hku (honly_s k hk h)) (heq ▸ hsw) huz hu_uses
      have hdw : DependsOn f w := min_var_in_gate_essential hmin hs_lt hsw
      have hdep_z1w := hdq.hdep_z1w w hdw hwx hwy hwz
      rcases hglob w hdw with ⟨hnc_w0, hlb_w0, hnc_w1, hlb_w1⟩
      -- Under `z = true`, `u` is constant and `s` only feeds `u`, so `w` MUST feed another gate `hw ≠ s`!
      have hno_ow : C.out.wire ≠ .var w := by rw [min_out_eq_last hmin hpos]; simp
      have hcu_z1 : constUnder C (assign1 z true) u = true :=
        constUnder_of_ctrl_var hmin.1 (assign1 z true) hu_lt huz (by simp [assign1, hucz])
      have ⟨hw, hhw_lt, hhw_nes, hhw_w⟩ : ∃ hw < C.size, hw ≠ s ∧ (C.gate hw).usesWire (.var w) := by
        apply Classical.byContradiction
        intro hno
        have honly_w : ∀ j < C.size, (C.gate j).usesWire (.var w) → j = s := by
          intro j hj hu; apply Classical.byContradiction; intro hne; exact hno ⟨j, hj, hne, hu⟩
        have hnd := not_dependsOn_of_cut_gate hmin.1 (assign1 z true) honly_w hno_ow
          (Or.inr ⟨hno_outs, u, honly_s, hcu_z1⟩)
        rw [hmin.2.1, restrictPartial_assign1] at hnd
        exact hnd hdep_z1w
      have hhw_ne0 : hw ≠ 0 := by
        intro h; subst h; rcases hhw_w with hl | hr
        · exact hwx (Wire.var.inj (hl.symm.trans hwl))
        · exact hwy (Wire.var.inj (hr.symm.trans hwr))
      have hhw_neu : hw ≠ u := by
        intro h; subst h
        rcases hu_uses with hsl | hsr <;> rcases huz with hzl | hzr <;> rcases hhw_w with hwl' | hwr'
        · exact absurd (hsl.symm.trans hzl) (by simp)
        · exact absurd (hsl.symm.trans hzl) (by simp)
        · exact absurd (hsl.symm.trans hwl') (by simp)
        · exact hwz (Wire.var.inj (hwr'.symm.trans hzr))
        · exact hwz (Wire.var.inj (hwl'.symm.trans hzl))
        · exact absurd (hsr.symm.trans hwr') (by simp)
        · exact absurd (hsr.symm.trans hzr) (by simp)
        · exact absurd (hsr.symm.trans hzr) (by simp)
      have hd0_w : ∀ c : Bool, deadUnder C (assign1 w c) 0 = false :=
        gate0_not_deadUnder_other_var hmin hpos hxy hwx hwy hwl hwr
      cases hcK : (C.gate s).ctrlOfWire (.var w)
      · -- `cK = false`: `w = false` kills `{s, u, hw}` + `extra = {0}` → 4 deaths, violating `need - 3`!
        let σw0 := assign1 w false
        have hcs_w0 : constUnder C σw0 s = true :=
          constUnder_of_ctrl_var hmin.1 σw0 hs_lt hsw (by simp [σw0, assign1, hcK])
        have hex := deadUnder_plus_extra_lb hmin.1 hmin.2.1 σw0
          (by rw [restrictPartial_assign1]; exact hlb_w0) (fun i => i == 0)
          (fun i _ hi => by rw [beq_iff_eq] at hi; subst hi; exact hd0_w false)
          (fun i _ hi => by
            rw [beq_iff_eq] at hi; subst hi
            refine ⟨hno_out0, fun j hj huse => Or.inl ?_⟩
            rw [honly_0 j hj huse]; exact hcs_w0)
        have h3 : 3 ≤ countTrue (deadUnder C σw0) C.size := by
          have hL := countTrue_ge_list (P := deadUnder C σw0) (n := C.size) (L := [s, u, hw])
            (by simp [Nat.ne_of_lt hu_gt, hhw_nes.symm, hhw_neu.symm])
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact ⟨hs_lt, by simp [deadUnder, hcs_w0]⟩
              · exact ⟨hu_lt, deadUnder_of_uses_const σw0 hs_lt hu_uses hcs_w0⟩
              · exact ⟨hhw_lt, deadUnder_of_uses_var σw0 hhw_w (by simp [σw0, assign1])⟩)
          simpa using hL
        have h1_ex : 1 ≤ countTrue (fun i => i == 0) C.size := countTrue_pos_of_true hpos (by simp)
        omega
      · -- `cK = true`: check `ctrl(w)` at `hw`!
        have hno_hw_s : ∀ k, (C.gate k).usesWire (.gate hw) → k ≠ s := by
          intro k hku heq; subst heq
          rcases hs_use0 with h0l | h0r <;> rcases hsw with hwl' | hwr' <;> rcases hku with hkl | hkr
          · exact absurd (h0l.symm.trans hwl') (by simp)
          · exact absurd (h0l.symm.trans hwl') (by simp)
          · exact hhw_ne0 (Wire.gate.inj (hkl.symm.trans h0l))
          · exact absurd (hwr'.symm.trans hkr) (by simp)
          · exact absurd (hwl'.symm.trans hkl) (by simp)
          · exact hhw_ne0 (Wire.gate.inj (hkr.symm.trans h0r))
          · exact absurd (h0r.symm.trans hwr') (by simp)
          · exact absurd (h0r.symm.trans hwr') (by simp)
        have hno_hw_u : ∀ k, (C.gate k).usesWire (.gate hw) → k ≠ u := by
          intro k hku heq; subst heq
          rcases hu_uses with hsl | hsr <;> rcases huz with hzl | hzr <;> rcases hku with hkl | hkr
          · exact absurd (hsl.symm.trans hzl) (by simp)
          · exact absurd (hsl.symm.trans hzl) (by simp)
          · exact hhw_nes (Wire.gate.inj (hkl.symm.trans hsl))
          · exact absurd (hzr.symm.trans hkr) (by simp)
          · exact absurd (hzl.symm.trans hkl) (by simp)
          · exact hhw_nes (Wire.gate.inj (hkr.symm.trans hsr))
          · exact absurd (hsr.symm.trans hzr) (by simp)
          · exact absurd (hsr.symm.trans hzr) (by simp)
        cases hchw : (C.gate hw).ctrlOfWire (.var w)
        · -- `ctrl(w) = false` at `hw`: `w = false` kills `{s, hw, k}` (3 deaths), violating `need - 3`!
          let σw0 := assign1 w false
          have hchw_w0 : constUnder C σw0 hw = true :=
            constUnder_of_ctrl_var hmin.1 σw0 hhw_lt hhw_w (by simp [σw0, assign1, hchw])
          have hno_outhw : C.out.wire ≠ .gate hw :=
            constUnder_not_out hmin.2.1 σw0 (by rw [restrictPartial_assign1]; exact hnc_w0) hchw_w0
          rcases min_gate_live hmin hhw_lt with ho | ⟨k, hkhw, hk_lt, hk_use⟩
          · exact (hno_outhw ho).elim
          have hk_nes : k ≠ s := hno_hw_s k hk_use
          have h3 : 3 ≤ countTrue (deadUnder C σw0) C.size := by
            have hL := countTrue_ge_list (P := deadUnder C σw0) (n := C.size) (L := [s, hw, k])
              (by simp [hhw_nes.symm, hk_nes.symm, Nat.ne_of_lt hkhw])
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact ⟨hs_lt, deadUnder_of_uses_var σw0 hsw (by simp [σw0, assign1])⟩
                · exact ⟨hhw_lt, by simp [deadUnder, hchw_w0]⟩
                · exact ⟨hk_lt, deadUnder_of_uses_const σw0 hhw_lt hk_use hchw_w0⟩)
            simpa using hL
          have hdlb := deadUnder_lb hmin.1 hmin.2.1 σw0 (by rw [restrictPartial_assign1]; exact hlb_w0)
          omega
        · -- `ctrl(w) = true` at `hw`: `w = true` kills `{s, u, hw, k}` + `extra = {0}` (5 deaths), violating `need - 5`!
          let σw1 := assign1 w true
          have hcs_w1 : constUnder C σw1 s = true :=
            constUnder_of_ctrl_var hmin.1 σw1 hs_lt hsw (by simp [σw1, assign1, hcK])
          have hchw_w1 : constUnder C σw1 hw = true :=
            constUnder_of_ctrl_var hmin.1 σw1 hhw_lt hhw_w (by simp [σw1, assign1, hchw])
          have hno_outhw : C.out.wire ≠ .gate hw :=
            constUnder_not_out hmin.2.1 σw1 (by rw [restrictPartial_assign1]; exact hnc_w1) hchw_w1
          rcases min_gate_live hmin hhw_lt with ho | ⟨k, hkhw, hk_lt, hk_use⟩
          · exact (hno_outhw ho).elim
          have hk_nes : k ≠ s := hno_hw_s k hk_use
          have hk_neu : k ≠ u := hno_hw_u k hk_use
          have hex := deadUnder_plus_extra_lb hmin.1 hmin.2.1 σw1
            (by rw [restrictPartial_assign1]; exact hlb_w1) (fun i => i == 0)
            (fun i _ hi => by rw [beq_iff_eq] at hi; subst hi; exact hd0_w true)
            (fun i _ hi => by
              rw [beq_iff_eq] at hi; subst hi
              refine ⟨hno_out0, fun j hj huse => Or.inl ?_⟩
              rw [honly_0 j hj huse]; exact hcs_w1)
          have h4 : 4 ≤ countTrue (deadUnder C σw1) C.size := by
            have hL := countTrue_ge_list (P := deadUnder C σw1) (n := C.size) (L := [s, u, hw, k])
              (by simp [Nat.ne_of_lt hu_gt, hhw_nes.symm, hk_nes.symm,
                        hhw_neu.symm, hk_neu.symm, Nat.ne_of_lt hkhw])
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl | rfl
                · exact ⟨hs_lt, by simp [deadUnder, hcs_w1]⟩
                · exact ⟨hu_lt, deadUnder_of_uses_const σw1 hs_lt hu_uses hcs_w1⟩
                · exact ⟨hhw_lt, by simp [deadUnder, hchw_w1]⟩
                · exact ⟨hk_lt, deadUnder_of_uses_const σw1 hhw_lt hk_use hchw_w1⟩)
            simpa using hL
          have h1_ex : 1 ≤ countTrue (fun i => i == 0) C.size := countTrue_pos_of_true hpos (by simp)
          omega

/-! ### Section 4: Step 7 — Finite-DAG Infinite Descent (`dag_descent_fg_rule`) -/

inductive IsAnc {α : Type} (C : Circuit α) (target : Nat) : Nat → Prop
  | refl : IsAnc C target target
  | step {u v : Nat} (huv : u < v) (hv : v < C.size)
      (huse : (C.gate v).usesWire (.gate u)) (hnext : IsAnc C target v) :
      IsAnc C target u

theorem isAnc_le {α : Type} {C : Circuit α} {target u : Nat} (h : IsAnc C target u) :
    u ≤ target := by
  induction h with
  | refl => exact Nat.le_refl _
  | step huv _ _ _ ih => omega

/-- **THEOREM (`DAG_DESCENT_FG` Soundness):** Complete Step-7 topological infinite descent! -/
theorem dag_descent_fg_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    (hnc : NonConst f)
    (hglob : ∀ v : α, DependsOn f v →
      NonConst (restrictFn f v false) ∧ FcLB (restrictFn f v false) (need - 3) ∧
      NonConst (restrictFn f v true) ∧ FcLB (restrictFn f v true) (need - 5))
    (hquad : ∀ x y : α, x ≠ y → DependsOn f x → DependsOn f y → ∀ a b : Bool,
      (FirstGateKillExt f need x y a b ∨ FirstGateKillExt f need y x b a) ∨
      DescentQuad f need x y a b) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    cases h : C.size with
    | zero =>
      rcases hnc with ⟨e1, e2, hne⟩
      have hwf2 := hmin.1.2
      rw [h] at hwf2
      cases ho : C.out.wire with
      | const _ =>
        exfalso; apply hne; rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire, ho]
      | gate j => rw [ho] at hwf2; exact (Nat.not_lt_zero j hwf2).elim
      | var v =>
        -- If `C.size = 0` and `C.out.wire = .var v`, `f = ±v`, so `f|_{v=false}` is constant!
        have hdv : DependsOn f v := by
          refine ⟨fun _ => false, ?_⟩
          rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire, ho, update]
        rcases (hglob v hdv).1 with ⟨a1, a2, hne'⟩
        exfalso; apply hne'; rw [← hmin.2.1]
        simp [restrictFn, Circuit.eval, Circuit.evalLit, Circuit.evalWire, ho, update]
    | succ _ => exact Nat.succ_pos _
  -- Every topologically first gate `g` has `s, k` with `g < s < C.size`, `k < s`, `fo(g) = 1`, `fo(k) ≥ 2`!
  let isFirst (g : Nat) : Prop := g < C.size ∧ (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0
  have hstep : ∀ g, isFirst g →
      ∃ s k : Nat, g < s ∧ s < C.size ∧ k < s ∧
        (C.gate s).usesWire (.gate g) ∧ (C.gate s).usesWire (.gate k) ∧
        fanout C (.gate g) = 1 ∧ 2 ≤ fanout C (.gate k) := by
    intro g ⟨hg, hl0, hr0⟩
    let C' := moveToFront C g
    have hmin' : IsMinCircuit C' f := moveToFront_isMin hmin hg ⟨hl0, hr0⟩
    rcases dag_descent_gate0_step hmin' (by exact hsz) (by exact hpos) hglob hquad
      with ⟨s', k', hs'0, hs'_lt, _, hs'_use0, hs'_usek, hfo0', hfok'⟩
    let s := mtfBwd g s'
    let k := mtfBwd g k'
    have hs_lt : s < C.size := mtfBwd_lt hg hs'_lt
    have hk_lt : k < C.size := mtfBwd_lt hg (Nat.lt_trans ‹k' < s'› hs'_lt)
    have hfg : mtfFwd g g = 0 := by simp [mtfFwd]
    have hs_useg : (C.gate s).usesWire (.gate g) := by
      have h1 := (moveToFront_gate_usesWire_iff C g s (.gate g)).mp
      simp only [s, mtfFwd_mtfBwd, mtfWire, hfg] at h1
      exact h1 hs'_use0
    have hs_usek : (C.gate s).usesWire (.gate k) := by
      have h1 := (moveToFront_gate_usesWire_iff C g s (.gate k)).mp
      simp only [s, k, mtfFwd_mtfBwd, mtfWire] at h1
      exact h1 hs'_usek
    have hgs : g < s := by
      have ⟨hsl, hsr⟩ := hmin.1.1 s hs_lt
      rcases hs_useg with hl | hr; rw [hl] at hsl; exact hsl; rw [hr] at hsr; exact hsr
    have hks : k < s := by
      have ⟨hsl, hsr⟩ := hmin.1.1 s hs_lt
      rcases hs_usek with hl | hr; rw [hl] at hsl; exact hsl; rw [hr] at hsr; exact hsr
    have hfog : fanout C (.gate g) = 1 := by
      have h1 := moveToFront_fanout C hg (.gate g)
      simp only [mtfWire, hfg] at h1; rw [← h1]; exact hfo0'
    have hfok : 2 ≤ fanout C (.gate k) := by
      have h1 := moveToFront_fanout C hg (.gate k)
      simp only [k, mtfWire, mtfFwd_mtfBwd] at h1; rw [← h1]; exact hfok'
    exact ⟨s, k, hgs, hs_lt, hks, hs_useg, hs_usek, hfog, hfok⟩
  -- Strong induction on `m` proving no `g` with `isFirst g` can have `k ≤ m`:
  have hdesc : ∀ m : Nat, ∀ g, isFirst g →
      ∀ s k, g < s → s < C.size → k < s →
        (C.gate s).usesWire (.gate g) → (C.gate s).usesWire (.gate k) →
        fanout C (.gate g) = 1 → 2 ≤ fanout C (.gate k) → k ≤ m → False := by
    intro m; induction m using Nat.strongRecOn with
    | _ m ih =>
      intro g1 _ s1 k1 _ hs1_lt hk1s _ _ _ hfok1 hk1m
      have hk1_lt : k1 < C.size := Nat.lt_trans hk1s hs1_lt
      let P : Nat → Bool := fun u => decide (IsAnc C k1 u)
      have hPk1 : P k1 = true := by simp [P, IsAnc.refl]
      rcases exists_min_true (countTrue_pos_of_true hk1_lt hPk1) with ⟨g2, hg2_lt, hPg2, hmin_g2⟩
      have hanc2 : IsAnc C k1 g2 := of_decide_eq_true hPg2
      have hfirst2 : isFirst g2 := by
        refine ⟨hg2_lt, ?_, ?_⟩
        · have ⟨hl, _⟩ := hmin.1.1 g2 hg2_lt
          cases hwl : (C.gate g2).lhs.wire with
          | const _ => trivial
          | var _ => trivial
          | gate j =>
            rw [hwl] at hl
            have hancj : IsAnc C k1 j := IsAnc.step hl hg2_lt (Or.inl hwl) hanc2
            have := hmin_g2 j hl; simp [P, hancj] at this
        · have ⟨_, hr⟩ := hmin.1.1 g2 hg2_lt
          cases hwr : (C.gate g2).rhs.wire with
          | const _ => trivial
          | var _ => trivial
          | gate j =>
            rw [hwr] at hr
            have hancj : IsAnc C k1 j := IsAnc.step hr hg2_lt (Or.inr hwr) hanc2
            have := hmin_g2 j hr; simp [P, hancj] at this
      rcases hstep g2 hfirst2 with ⟨s2, k2, hg2s, hs2_lt, hk2s, hs2_g2, hs2_k2, hfog2, hfok2⟩
      have hg2_nek1 : g2 ≠ k1 := by intro h; subst h; omega
      cases hanc2 with
      | refl => exact hg2_nek1 rfl
      | @step _ v hg2v hv_lt hv_use hanc_v =>
        have hveq : v = s2 := unique_consumer_of_fanout_le_one (by omega) hv_lt hs2_lt hv_use hs2_g2
        rw [hveq] at hanc_v
        have hs2_le : s2 ≤ k1 := isAnc_le hanc_v
        exact ih k2 (by omega) g2 hfirst2 s2 k2 hg2s hs2_lt hk2s hs2_g2 hs2_k2 hfog2 hfok2 (Nat.le_refl k2)
  have h0first : isFirst 0 := ⟨hpos, (hmin.1.1 0 hpos).1, (hmin.1.1 0 hpos).2⟩
  rcases hstep 0 h0first with ⟨s0, k0, h0s, hs0_lt, hk0s, hs0_0, hs0_k, hfo0, hfok0⟩
  exact hdesc k0 0 h0first s0 k0 h0s hs0_lt hk0s hs0_0 hs0_k hfo0 hfok0 (Nat.le_refl k0)

/-! ### Section 5: Computable CNF Wrapper for `DAG_DESCENT_FG` -/

def AllPairsDescent (f : BoolFn Nat) (need : Nat) : List Nat → Prop
  | [] => True
  | x :: rest =>
    (∀ y ∈ rest, ∀ a b : Bool, FirstGateKillExt f need x y a b ∨ DescentQuad f need x y a b) ∧
    AllPairsDescent f need rest

theorem allPairsDescent_lookup {f : BoolFn Nat} {need : Nat} :
    ∀ {vs : List Nat}, AllPairsDescent f need vs →
      ∀ {x y : Nat}, x ∈ vs → y ∈ vs → x ≠ y → ∀ a b : Bool,
        (FirstGateKillExt f need x y a b ∨ FirstGateKillExt f need y x b a) ∨
        DescentQuad f need x y a b := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hx; simp at hx
  | cons u rest ih =>
    rintro ⟨hu, hrest⟩ x y hx hy hxy a b
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact (hxy rfl).elim
    · rcases hu y hy' a b with hk | hdq
      · exact Or.inl (Or.inl hk)
      · exact Or.inr hdq
    · rcases hu x hx' b a with hk | ⟨z, hdq⟩
      · exact Or.inl (Or.inr hk)
      · exact Or.inr ⟨z, {
          ha := hdq.hb, hb := hdq.ha,
          hdx := hdq.hdy, hdy := hdq.hdx,
          hzx := hdq.hzy, hzy := hdq.hzx, hdz := hdq.hdz,
          hnc_00 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_00,
          hlb_00 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_00,
          hnc_00z1 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_00z1,
          hlb_00z1 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_00z1,
          hnc_10 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_01,
          hlb_10 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_01,
          hnc_10z0 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_01z0,
          hlb_10z0 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_01z0,
          hnc_01 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_10,
          hlb_01 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_10,
          hnc_01z0 := by rw [restrictFn_comm f hxy]; exact hdq.hnc_10z0,
          hlb_01z0 := by rw [restrictFn_comm f hxy]; exact hdq.hlb_10z0,
          hdep_00z := by rw [restrictFn_comm f hxy]; exact hdq.hdep_00z,
          hdep_10z := by rw [restrictFn_comm f hxy]; exact hdq.hdep_01z,
          hdep_01z := by rw [restrictFn_comm f hxy]; exact hdq.hdep_10z,
          hdep_x1z := hdq.hdep_y1z,
          hdep_y1z := hdq.hdep_x1z,
          hdep_z1w := fun w hdw hwx hwy hwz => hdq.hdep_z1w w hdw hwy hwx hwz }⟩
    · exact ih hrest hx' hy' hxy a b

theorem cnf_dag_descent_fg {f : CNF} {need : Nat} {vs : List Nat}
    (hn : isNormCNF f = true) (hnc : cnfNonConst f = true) (hvs : essVars f = vs)
    (hglob : ∀ v ∈ vs,
      NonConst (restrictFn (evalCNF f) v false) ∧ FcLB (restrictFn (evalCNF f) v false) (need - 3) ∧
      NonConst (restrictFn (evalCNF f) v true) ∧ FcLB (restrictFn (evalCNF f) v true) (need - 5))
    (hpairs : AllPairsDescent (evalCNF f) need vs) :
    FcLB (evalCNF f) need := by
  apply dag_descent_fg_rule (cnfNonConst_sound hnc)
  · intro v hdv
    have hv : v ∈ vs := hvs ▸ (isNormCNF_dependsOn_iff hn v).mp hdv
    exact hglob v hv
  · intro x y hxy hdx hdy a b
    have hx : x ∈ vs := hvs ▸ (isNormCNF_dependsOn_iff hn x).mp hdx
    have hy : y ∈ vs := hvs ▸ (isNormCNF_dependsOn_iff hn y).mp hdy
    exact allPairsDescent_lookup hpairs hx hy hxy a b

theorem globMem_of_cnf {f f0 f1 : CNF} {need n0 n1 v : Nat}
    (hn : isNormCNF f = true)
    (hr0 : restrictCNF f v false = f0) (hr1 : restrictCNF f v true = f1)
    (hnc0 : cnfNonConst f0 = true) (hle0 : need - 3 ≤ n0) (hlb0 : FcLB (evalCNF f0) n0)
    (hnc1 : cnfNonConst f1 = true) (hle1 : need - 5 ≤ n1) (hlb1 : FcLB (evalCNF f1) n1) :
    NonConst (restrictFn (evalCNF f) v false) ∧ FcLB (restrictFn (evalCNF f) v false) (need - 3) ∧
    NonConst (restrictFn (evalCNF f) v true) ∧ FcLB (restrictFn (evalCNF f) v true) (need - 5) := by
  have h0 := restrictFn_eq_evalCNF hn hr0
  have h1 := restrictFn_eq_evalCNF hn hr1
  exact ⟨h0 ▸ cnfNonConst_sound hnc0, h0 ▸ fcLB_mono hlb0 hle0,
         h1 ▸ cnfNonConst_sound hnc1, h1 ▸ fcLB_mono hlb1 hle1⟩

def checkDescentPure (f : CNF) (x y z : Nat) : Bool :=
  let fx1 := restrictCNF f x true
  let fx0 := restrictCNF f x false
  let fy1 := restrictCNF f y true
  let fz1 := restrictCNF f z true
  let f00 := restrictCNF fx0 y false
  let f10 := restrictCNF fx1 y false
  let f01 := restrictCNF fx0 y true
  (z != x) && (z != y) && cnfDependsOn f z &&
  isNormCNF fx1 && isNormCNF fy1 && isNormCNF fz1 &&
  isNormCNF f00 && isNormCNF f10 && isNormCNF f01 &&
  cnfDependsOn fy1 x && cnfDependsOn fx1 y &&
  cnfDependsOn fx1 z && cnfDependsOn fy1 z &&
  cnfDependsOn f00 z && cnfDependsOn f10 z && cnfDependsOn f01 z &&
  (essVars f).all (fun w => (w == x) || (w == y) || (w == z) || cnfDependsOn fz1 w)

theorem fg_desc_kill {f : BoolFn Nat} {need x y : Nat} {a b : Bool}
    (hk : FirstGateKillExt f need x y a b) :
    FirstGateKillExt f need x y a b ∨ DescentQuad f need x y a b :=
  Or.inl hk

theorem fg_desc_km99 {f f00 f00z1 f10 f10z0 f01 f01z0 : CNF}
    {need n00 n00z n10 n10z n01 n01z x y z : Nat}
    (hn : isNormCNF f = true)
    (hpure : checkDescentPure f x y z = true)
    (hr00 : restrictCNF (restrictCNF f x false) y false = f00)
    (hr00z : restrictCNF f00 z true = f00z1)
    (hr10 : restrictCNF (restrictCNF f x true) y false = f10)
    (hr10z : restrictCNF f10 z false = f10z0)
    (hr01 : restrictCNF (restrictCNF f x false) y true = f01)
    (hr01z : restrictCNF f01 z false = f01z0)
    (hnc00 : cnfNonConst f00 = true)     (hle00 : need - 6 ≤ n00)   (hlb00 : FcLB (evalCNF f00) n00)
    (hnc00z : cnfNonConst f00z1 = true)  (hle00z : need - 7 ≤ n00z) (hlb00z : FcLB (evalCNF f00z1) n00z)
    (hnc10 : cnfNonConst f10 = true)     (hle10 : need - 6 ≤ n10)   (hlb10 : FcLB (evalCNF f10) n10)
    (hnc10z : cnfNonConst f10z0 = true)  (hle10z : need - 7 ≤ n10z) (hlb10z : FcLB (evalCNF f10z0) n10z)
    (hnc01 : cnfNonConst f01 = true)     (hle01 : need - 6 ≤ n01)   (hlb01 : FcLB (evalCNF f01) n01)
    (hnc01z : cnfNonConst f01z0 = true)  (hle01z : need - 7 ≤ n01z) (hlb01z : FcLB (evalCNF f01z0) n01z) :
    FirstGateKillExt (evalCNF f) need x y true true ∨ DescentQuad (evalCNF f) need x y true true := by
  simp only [checkDescentPure, Bool.and_eq_true] at hpure
  rcases hpure with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzx_b, hzy_b⟩, hdz_b⟩, hn_x1⟩, hn_y1⟩, hn_z1⟩,
      hn_00⟩, hn_10⟩, hn_01⟩, hdx_b⟩, hdy_b⟩, hdxz_b⟩, hdyz_b⟩, hd00z_b⟩, hd10z_b⟩, hd01z_b⟩, hall_w⟩
  have hfsort : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  have hdep_of : ∀ {g : CNF} {v : Nat}, isNormCNF g = true → cnfDependsOn g v = true → DependsOn (evalCNF g) v :=
    fun hng hdg => (isNormCNF_dependsOn_iff hng _).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hng c hc).2) _).mp hdg)
  have hx1_eq : restrictFn (evalCNF f) x true = evalCNF (restrictCNF f x true) :=
    restrictFn_eq_evalCNF hn rfl
  have hx0_eq : restrictFn (evalCNF f) x false = evalCNF (restrictCNF f x false) :=
    restrictFn_eq_evalCNF hn rfl
  have hy1_eq : restrictFn (evalCNF f) y true = evalCNF (restrictCNF f y true) :=
    restrictFn_eq_evalCNF hn rfl
  have hz1_eq : restrictFn (evalCNF f) z true = evalCNF (restrictCNF f z true) :=
    restrictFn_eq_evalCNF hn rfl
  have h00_eq : restrictFn (restrictFn (evalCNF f) x false) y false = evalCNF f00 := by
    rw [hx0_eq, ← hr00]; funext env; exact (evalCNF_restrictCNF (restrictCNF_sorted hfsort x false) y false env).symm
  have h00z_eq : restrictFn (restrictFn (restrictFn (evalCNF f) x false) y false) z true = evalCNF f00z1 := by
    rw [h00_eq, ← hr00z]; funext env
    exact (evalCNF_restrictCNF (hr00 ▸ restrictCNF_sorted (restrictCNF_sorted hfsort x false) y false) z true env).symm
  have h10_eq : restrictFn (restrictFn (evalCNF f) x true) y false = evalCNF f10 := by
    rw [hx1_eq, ← hr10]; funext env; exact (evalCNF_restrictCNF (restrictCNF_sorted hfsort x true) y false env).symm
  have h10z_eq : restrictFn (restrictFn (restrictFn (evalCNF f) x true) y false) z false = evalCNF f10z0 := by
    rw [h10_eq, ← hr10z]; funext env
    exact (evalCNF_restrictCNF (hr10 ▸ restrictCNF_sorted (restrictCNF_sorted hfsort x true) y false) z false env).symm
  have h01_eq : restrictFn (restrictFn (evalCNF f) x false) y true = evalCNF f01 := by
    rw [hx0_eq, ← hr01]; funext env; exact (evalCNF_restrictCNF (restrictCNF_sorted hfsort x false) y true env).symm
  have h01z_eq : restrictFn (restrictFn (restrictFn (evalCNF f) x false) y true) z false = evalCNF f01z0 := by
    rw [h01_eq, ← hr01z]; funext env
    exact (evalCNF_restrictCNF (hr01 ▸ restrictCNF_sorted (restrictCNF_sorted hfsort x false) y true) z false env).symm
  exact Or.inr ⟨z, {
    ha := rfl, hb := rfl,
    hdx := hy1_eq ▸ hdep_of hn_y1 hdx_b,
    hdy := hx1_eq ▸ hdep_of hn_x1 hdy_b,
    hzx := bne_iff_ne.mp hzx_b,
    hzy := bne_iff_ne.mp hzy_b,
    hdz := hdep_of hn hdz_b,
    hnc_00 := h00_eq ▸ cnfNonConst_sound hnc00,
    hlb_00 := h00_eq ▸ fcLB_mono hlb00 hle00,
    hnc_00z1 := h00z_eq ▸ cnfNonConst_sound hnc00z,
    hlb_00z1 := h00z_eq ▸ fcLB_mono hlb00z hle00z,
    hnc_10 := h10_eq ▸ cnfNonConst_sound hnc10,
    hlb_10 := h10_eq ▸ fcLB_mono hlb10 hle10,
    hnc_10z0 := h10z_eq ▸ cnfNonConst_sound hnc10z,
    hlb_10z0 := h10z_eq ▸ fcLB_mono hlb10z hle10z,
    hnc_01 := h01_eq ▸ cnfNonConst_sound hnc01,
    hlb_01 := h01_eq ▸ fcLB_mono hlb01 hle01,
    hnc_01z0 := h01z_eq ▸ cnfNonConst_sound hnc01z,
    hlb_01z0 := h01z_eq ▸ fcLB_mono hlb01z hle01z,
    hdep_00z := h00_eq ▸ hdep_of (hr00 ▸ hn_00) (hr00 ▸ hd00z_b),
    hdep_10z := h10_eq ▸ hdep_of (hr10 ▸ hn_10) (hr10 ▸ hd10z_b),
    hdep_01z := h01_eq ▸ hdep_of (hr01 ▸ hn_01) (hr01 ▸ hd01z_b),
    hdep_x1z := hx1_eq ▸ hdep_of hn_x1 hdxz_b,
    hdep_y1z := hy1_eq ▸ hdep_of hn_y1 hdyz_b,
    hdep_z1w := fun w hdw hwx hwy hwz => by
      have hw_mem : w ∈ essVars f := (isNormCNF_dependsOn_iff hn w).mp hdw
      have h1 := List.all_eq_true.mp hall_w w hw_mem
      simp only [beq_false_of_ne hwx, beq_false_of_ne hwy, beq_false_of_ne hwz, Bool.false_or] at h1
      exact hz1_eq ▸ hdep_of hn_z1 h1 }⟩

end FcKernel
