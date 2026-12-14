/-
  FcKernel/R34_SemanticCascade.lean
  Formalization of Round-4 Theorem 1 (The `2r` Semantic Fanout-1 Cascade Theorem),
  Proposition 1a (Exact Monotone-CNF Characterization of JNC), and
  Proposition 1b (Special Case `r = 2`, `F1_XESS_PAIR`) for arbitrary well-formed
  Free-Complement De Morgan (FC) circuits.

  Zero sorry, zero admit, zero axiom, zero native_decide.
-/

import FcKernel.R34_CascadeThreshold
import FcKernel.CNF

namespace FcKernel

open Classical

/-! ### Section 1: Semantic Joint Non-Control Witness (JNC) & Circuit Independence Helpers -/

/-- Pairwise Joint Non-Control Witness (JNC) for `(vi, ai, vj)` on `f`:
    there exists an assignment `env` to the remaining variables such that
    `f(env, vi, vj)` depends on `vi` (for some value `bj` of `vj`) AND
    `f(env, !ai, vj)` depends on `vj`. -/
def HasJNC {α : Type} [DecidableEq α] (f : BoolFn α) (vi : α) (ai : Bool) (vj : α) : Prop :=
  ∃ env : α → Bool,
    (∃ bj : Bool,
      f (update (update env vj bj) vi false) ≠ f (update (update env vj bj) vi true)) ∧
    f (update (update env vi (!ai)) vj false) ≠ f (update (update env vi (!ai)) vj true)

/-- Auxiliary: if `e0` and `e1` agree on every variable except `x`, and `x` is only used at gate `g`
    and `C.out.wire ≠ .var x`, and `g` evaluates identically under `e0` and `e1`, then `C.eval e0 = C.eval e1`. -/
private theorem eval_eq_of_unique_var_gate_eq {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {x : α} {g : Nat}
    (honly : ∀ u < C.size, (C.gate u).usesWire (.var x) → u = g)
    (hno_out : C.out.wire ≠ .var x)
    {e0 e1 : α → Bool}
    (hagree : ∀ y, y ≠ x → e0 y = e1 y)
    (hgeq : C.evalGate e0 g = C.evalGate e1 g) :
    C.eval e0 = C.eval e1 := by
  have hgate_eq : ∀ u < C.size, C.evalGate e0 u = C.evalGate e1 u := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu
      by_cases hug : u = g
      · subst hug; exact hgeq
      · rw [Circuit.evalGate_eq hwf e0 hu, Circuit.evalGate_eq hwf e1 hu]
        have ⟨hl, hr⟩ := hwf.1 u hu
        have hnx : ¬ (C.gate u).usesWire (.var x) := fun h => hug (honly u hu h)
        have hW : ∀ w : Wire α, w.lt u → w ≠ .var x → C.evalWire e0 w = C.evalWire e1 w := by
          intro w hw hnw
          cases w with
          | const _ => rfl
          | var y =>
            have hyx : y ≠ x := fun e => hnw (by rw [e])
            exact hagree y hyx
          | gate j => exact ih j hw (Nat.lt_trans hw hu)
        simp only [Circuit.evalLit,
          hW _ hl (fun h => hnx (Or.inl h)),
          hW _ hr (fun h => hnx (Or.inr h))]
  simp only [Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const _ => rfl
  | var y =>
    have hyx : y ≠ x := fun e => hno_out (by rw [ho, e])
    simp only [Circuit.evalWire, hagree y hyx]
  | gate j =>
    rw [ho] at hwf2
    simp only [Circuit.evalWire, hgate_eq j hwf2]

/-- Auxiliary: 2-step version (`x → g → h`): if `x` is only used at `g`, `g` is only used at `h`,
    `C.out.wire ∉ {.var x, .gate g}`, `e0`/`e1` agree off `x`, and `h` evaluates identically under
    `e0` and `e1`, then `C.eval e0 = C.eval e1`. -/
private theorem eval_eq_of_two_step_eq {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {x : α} {g h : Nat}
    (honly_x : ∀ u < C.size, (C.gate u).usesWire (.var x) → u = g)
    (honly_g : ∀ u < C.size, (C.gate u).usesWire (.gate g) → u = h)
    (hno_out_x : C.out.wire ≠ .var x)
    (hno_out_g : C.out.wire ≠ .gate g)
    {e0 e1 : α → Bool}
    (hagree : ∀ y, y ≠ x → e0 y = e1 y)
    (hheq : C.evalGate e0 h = C.evalGate e1 h) :
    C.eval e0 = C.eval e1 := by
  have hgate_eq : ∀ u < C.size, u ≠ g → C.evalGate e0 u = C.evalGate e1 u := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu hug
      by_cases huh : u = h
      · subst huh; exact hheq
      · rw [Circuit.evalGate_eq hwf e0 hu, Circuit.evalGate_eq hwf e1 hu]
        have ⟨hl, hr⟩ := hwf.1 u hu
        have hnx : ¬ (C.gate u).usesWire (.var x) := fun hm => hug (honly_x u hu hm)
        have hng : ¬ (C.gate u).usesWire (.gate g) := fun hm => huh (honly_g u hu hm)
        have hW : ∀ w : Wire α, w.lt u → w ≠ .var x → w ≠ .gate g →
            C.evalWire e0 w = C.evalWire e1 w := by
          intro w hw hnw1 hnw2
          cases w with
          | const _ => rfl
          | var y =>
            have hyx : y ≠ x := fun e => hnw1 (by rw [e])
            exact hagree y hyx
          | gate j =>
            have hjg : j ≠ g := fun e => hnw2 (by rw [e])
            exact ih j hw (Nat.lt_trans hw hu) hjg
        simp only [Circuit.evalLit,
          hW _ hl (fun hm => hnx (Or.inl hm)) (fun hm => hng (Or.inl hm)),
          hW _ hr (fun hm => hnx (Or.inr hm)) (fun hm => hng (Or.inr hm))]
  simp only [Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const _ => rfl
  | var y =>
    have hyx : y ≠ x := fun e => hno_out_x (by rw [ho, e])
    simp only [Circuit.evalWire, hagree y hyx]
  | gate j =>
    rw [ho] at hwf2
    have hjg : j ≠ g := fun e => hno_out_g (by rw [ho, e])
    simp only [Circuit.evalWire, hgate_eq j hwf2 hjg]

/-- If `x` is only used at gate `g` and `g` is only used at gates `≥ bound` (or nowhere `< bound`),
    then every gate `u < bound` with `u ≠ g` is completely independent of `x`. -/
private theorem evalGate_indep_below {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {x : α} {g bound : Nat}
    (honly_x : ∀ u < C.size, (C.gate u).usesWire (.var x) → u = g)
    (hno_g_lt : ∀ u < C.size, u < bound → ¬ (C.gate u).usesWire (.gate g))
    (e : α → Bool) (b : Bool) :
    ∀ u < C.size, u < bound → u ≠ g → C.evalGate (update e x b) u = C.evalGate e u := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro hu hub hug
    rw [Circuit.evalGate_eq hwf (update e x b) hu, Circuit.evalGate_eq hwf e hu]
    have ⟨hl, hr⟩ := hwf.1 u hu
    have hnx : ¬ (C.gate u).usesWire (.var x) := fun hm => hug (honly_x u hu hm)
    have hng : ¬ (C.gate u).usesWire (.gate g) := hno_g_lt u hu hub
    have hW : ∀ w : Wire α, w.lt u → w ≠ .var x → w ≠ .gate g →
        C.evalWire (update e x b) w = C.evalWire e w := by
      intro w hw hnw1 hnw2
      cases w with
      | const _ => rfl
      | var y =>
        have hyx : y ≠ x := fun heq => hnw1 (by rw [heq])
        exact update_other e hyx b
      | gate j =>
        have hjg : j ≠ g := fun heq => hnw2 (by rw [heq])
        exact ih j hw (Nat.lt_trans hw hu) (Nat.lt_trans hw hub) hjg
    simp only [Circuit.evalLit,
      hW _ hl (fun hm => hnx (Or.inl hm)) (fun hm => hng (Or.inl hm)),
      hW _ hr (fun hm => hnx (Or.inr hm)) (fun hm => hng (Or.inr hm))]

/-- If a gate `g < C.size` has `usesWire (.var v)` and `ctrlOfWire (.var v) = a`, then
    evaluating `g` under ANY environment with `env v = a` yields `(C.gate g).op.ctrlVal`. -/
private theorem evalGate_eq_ctrlVal_of_var {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {g : Nat} (hg : g < C.size)
    {v : α} {a : Bool}
    (huse : (C.gate g).usesWire (.var v))
    (hctrl : (C.gate g).ctrlOfWire (.var v) = a)
    (env : α → Bool) (hv : env v = a) :
    C.evalGate env g = (C.gate g).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hg]
  unfold Gate.ctrlOfWire ctrlOfLit at hctrl
  by_cases hl : (C.gate g).lhs.wire = .var v
  · simp only [hl, ite_true] at hctrl
    have hlev : C.evalLit env (C.gate g).lhs = (C.gate g).op.ctrlVal := by
      simp only [Circuit.evalLit, hl, Circuit.evalWire, hv, ← hctrl]
      cases (C.gate g).op.ctrlVal <;> cases (C.gate g).lhs.neg <;> rfl
    rw [hlev]
    cases (C.gate g).op <;> simp [GateOp.ctrlVal, GateOp.eval]
  · simp only [hl, ite_false] at hctrl
    have hr : (C.gate g).rhs.wire = .var v := huse.resolve_left hl
    have hrev : C.evalLit env (C.gate g).rhs = (C.gate g).op.ctrlVal := by
      simp only [Circuit.evalLit, hr, Circuit.evalWire, hv, ← hctrl]
      cases (C.gate g).op.ctrlVal <;> cases (C.gate g).rhs.neg <;> rfl
    rw [hrev]
    cases (C.gate g).op <;> simp [GateOp.ctrlVal, GateOp.eval]

/-- If gate `k < C.size` uses `.gate gi`, and `gi` has value `b` at `env`, then if `xor b neg = ctrlVal`
    (where `neg` is the literal polarity of `.gate gi` at `k`), `C.evalGate env k = (C.gate k).op.ctrlVal`. -/
private theorem evalGate_eq_ctrlVal_of_gate {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {k gi : Nat} (hk : k < C.size)
    (huse : (C.gate k).usesWire (.gate gi))
    {env : α → Bool} {b : Bool} (hgi : C.evalGate env gi = b)
    (hctrl : (C.gate k).ctrlOfWire (.gate gi) = b) :
    C.evalGate env k = (C.gate k).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hk]
  unfold Gate.ctrlOfWire ctrlOfLit at hctrl
  by_cases hl : (C.gate k).lhs.wire = .gate gi
  · simp only [hl, ite_true] at hctrl
    have hlev : C.evalLit env (C.gate k).lhs = (C.gate k).op.ctrlVal := by
      simp only [Circuit.evalLit, hl, Circuit.evalWire, hgi, ← hctrl]
      cases (C.gate k).op.ctrlVal <;> cases (C.gate k).lhs.neg <;> rfl
    rw [hlev]
    cases (C.gate k).op <;> simp [GateOp.ctrlVal, GateOp.eval]
  · simp only [hl, ite_false] at hctrl
    have hr : (C.gate k).rhs.wire = .gate gi := huse.resolve_left hl
    have hrev : C.evalLit env (C.gate k).rhs = (C.gate k).op.ctrlVal := by
      simp only [Circuit.evalLit, hr, Circuit.evalWire, hgi, ← hctrl]
      cases (C.gate k).op.ctrlVal <;> cases (C.gate k).rhs.neg <;> rfl
    rw [hrev]
    cases (C.gate k).op <;> simp [GateOp.ctrlVal, GateOp.eval]

/-- `C.out.wire` cannot be `.var v` when `σ v = some a` and `restrictPartial C.eval σ` is non-constant. -/
private theorem out_ne_var_of_nonConst {α : Type} [DecidableEq α]
    {C : Circuit α} {σ : α → Option Bool} {v : α} {a : Bool}
    (hσ : σ v = some a) (hnc : NonConst (restrictPartial C.eval σ)) :
    C.out.wire ≠ .var v := by
  intro ho
  rcases hnc with ⟨e1, e2, hne⟩
  apply hne
  simp [restrictPartial, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, applyPartial, hσ]

/-- `C.out.wire` cannot be `.gate g` when `constUnder C σ g = true` and `restrictPartial C.eval σ` is non-constant. -/
private theorem out_ne_gate_of_nonConst {α : Type} [DecidableEq α]
    {C : Circuit α} {σ : α → Option Bool} {g : Nat}
    (hc : constUnder C σ g = true) (hnc : NonConst (restrictPartial C.eval σ)) :
    C.out.wire ≠ .gate g := by
  intro ho
  rcases (constUnder_iff C σ g).mp hc with ⟨b, hb⟩
  rcases hnc with ⟨e1, e2, hne⟩
  apply hne
  simp only [restrictPartial, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, hb e1, hb e2]

/-- If `fanout C w = 1` and gate `g < C.size` uses `w`, then `g` is the UNIQUE gate `< C.size` using `w`. -/
private theorem unique_gate_of_fanout_eq_one {α : Type} [DecidableEq α]
    {C : Circuit α} {w : Wire α} {g : Nat} (hg : g < C.size)
    (hfo : fanout C w = 1) (huse : (C.gate g).usesWire w) :
    ∀ u < C.size, (C.gate u).usesWire w → u = g := by
  intro u hu hu_use
  apply Classical.byContradiction
  intro hne
  have h1 : 1 ≤ slotUses (C.gate g) w := by
    unfold slotUses; rcases huse with hl | hr
    · simp [hl]
    · simp [hr]
  have h2 : 1 ≤ slotUses (C.gate u) w := by
    unfold slotUses; rcases hu_use with hl | hr
    · simp [hl]
    · simp [hr]
  have hsum : slotUses (C.gate g) w + slotUses (C.gate u) w ≤ fanout C w := by
    unfold fanout
    have haux : ∀ n, g < n → u < n →
        slotUses (C.gate g) w + slotUses (C.gate u) w ≤ sumNat (fun i => slotUses (C.gate i) w) n := by
      intro n; induction n with
      | zero => omega
      | succ m ih =>
        intro hgm hum; simp only [sumNat]
        by_cases h1m : g = m
        · subst h1m
          have hlt : u < g := by omega
          have := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) w) hlt
          omega
        · by_cases h2m : u = m
          · subst h2m
            have hlt : g < u := by omega
            have := sumNat_ge_of_elem (f := fun i => slotUses (C.gate i) w) hlt
            omega
          · have := ih (by omega) (by omega); omega
    exact haux C.size hg hu
  omega

/-- If `fanout C (.var v) = 1` at `g`, `C.out.wire ∉ {.var v, .gate g}`, and `DependsOn C.eval v`,
    then `1 ≤ fanout C (.gate g)` (there is at least one gate using `.gate g`). -/
private theorem fanout_gate_pos_of_dependsOn {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed) {v : α} {g : Nat} (hg : g < C.size)
    (hfo : fanout C (.var v) = 1) (huse : (C.gate g).usesWire (.var v))
    (hno_out_v : C.out.wire ≠ .var v) (hno_out_g : C.out.wire ≠ .gate g)
    (hdep : DependsOn C.eval v) :
    1 ≤ fanout C (.gate g) := by
  apply Classical.byContradiction
  intro hlt
  have hfo0 : fanout C (.gate g) = 0 := by omega
  have hno_use : ∀ u < C.size, ¬ (C.gate u).usesWire (.gate g) := by
    intro u hu hu_use
    have := fanout_pos_of_uses hu hu_use
    omega
  have honly_v := unique_gate_of_fanout_eq_one hg hfo huse
  rcases hdep with ⟨env, hne⟩
  apply hne
  have hgate_eq : ∀ u < C.size, u ≠ g →
      C.evalGate (update env v false) u = C.evalGate (update env v true) u := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu hug
      rw [Circuit.evalGate_eq hwf _ hu, Circuit.evalGate_eq hwf _ hu]
      have ⟨hl, hr⟩ := hwf.1 u hu
      have hnv : ¬ (C.gate u).usesWire (.var v) := fun hm => hug (honly_v u hu hm)
      have hng := hno_use u hu
      have hW : ∀ w : Wire α, w.lt u → w ≠ .var v → w ≠ .gate g →
          C.evalWire (update env v false) w = C.evalWire (update env v true) w := by
        intro w hw hnw1 hnw2
        cases w with
        | const _ => rfl
        | var y =>
          have hyv : y ≠ v := fun e => hnw1 (by rw [e])
          simp [Circuit.evalWire, update_other env hyv]
        | gate j =>
          have hjg : j ≠ g := fun e => hnw2 (by rw [e])
          exact ih j hw (Nat.lt_trans hw hu) hjg
      simp only [Circuit.evalLit,
        hW _ hl (fun hm => hnv (Or.inl hm)) (fun hm => hng (Or.inl hm)),
        hW _ hr (fun hm => hnv (Or.inr hm)) (fun hm => hng (Or.inr hm))]
  simp only [Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const _ => rfl
  | var y =>
    have hyv : y ≠ v := fun e => hno_out_v (by rw [ho, e])
    simp [Circuit.evalWire, update_other env hyv]
  | gate j =>
    rw [ho] at hwf2
    have hjg : j ≠ g := fun e => hno_out_g (by rw [ho, e])
    simp only [Circuit.evalWire, hgate_eq j hwf2 hjg]

/-- If `fanout C w ≥ 1`, there exists `u < C.size` using `w`. -/
private theorem exists_user_of_fanout_pos {α : Type} [DecidableEq α]
    {C : Circuit α} {w : Wire α} (hfo : 1 ≤ fanout C w) :
    ∃ u, u < C.size ∧ (C.gate u).usesWire w := by
  unfold fanout at hfo
  suffices ∀ n, 1 ≤ sumNat (fun i => slotUses (C.gate i) w) n →
      ∃ u, u < n ∧ (C.gate u).usesWire w from this C.size hfo
  intro n; induction n with
  | zero => intro h; simp [sumNat] at h
  | succ m ih =>
    intro h; simp only [sumNat] at h
    by_cases hcur : 1 ≤ slotUses (C.gate m) w
    · refine ⟨m, Nat.lt_succ_self m, ?_⟩
      unfold slotUses at hcur
      by_cases hl : (C.gate m).lhs.wire = w
      · exact Or.inl hl
      · by_cases hr : (C.gate m).rhs.wire = w
        · exact Or.inr hr
        · simp [hl, hr] at hcur
    · rcases ih (by omega) with ⟨u, hu, huse⟩
      exact ⟨u, Nat.lt_succ_of_lt hu, huse⟩

private theorem nodup_getElem_ne {α : Type} : ∀ {L : List α}, L.Nodup →
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i]'hi ≠ L[j]'hj := by
  intro L; induction L with
  | nil => intro _ i _ hi; simp at hi
  | cons a rest ih =>
    intro hnd i j hi hj hij
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq; exact hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq; exact hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem nodup_of_getElem_ne {α : Type} : ∀ {L : List α},
    (∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i]'hi ≠ L[j]'hj) →
    L.Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hne
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun {i j} hi hj hij => by
      have h := hne (i := i + 1) (j := j + 1) (by simp; omega) (by simp; omega) (by omega)
      exact h)⟩
    rcases List.getElem_of_mem hm with ⟨j, hj, rfl⟩
    have h := hne (i := 0) (j := j + 1) (by simp) (by simp; omega) (by omega)
    exact h rfl

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_not_of_beq_false {a b : Bool} (h : (a == b) = false) : a = !b := by
  cases a <;> cases b <;> simp_all

/-! ### Section 2: Round-4 Theorem 1 — The `2r` Semantic Fanout-1 Cascade Theorem -/

/-- **Round-4 Theorem 1 (The `2r` Semantic Fanout-1 Cascade Theorem, ALL `r ≥ 1`, arbitrary FC circuits).**
    Let `C` be ANY well-formed FC circuit computing `f`, and let `vs = [(v_1, a_1), ..., (v_r, a_r)]`
    (`r ≥ 1`) be distinct essential variables of `f`, each with `fanout C (.var v_i) = 1` feeding gate
    `g_i` with controlling value `a_i`. Assume:
    1. Pairwise Cross-Essentiality: `∀ i ≠ j, DependsOn (restrictFn f v_i a_i) v_j`.
    2. Pairwise JNC: `∀ i ≠ j, HasJNC f v_i a_i v_j`.
    3. `NonConst (restrictPartial f (assignPairs vs))`.
    Then restricting `C` by `ρ_all := assignPairs vs` kills at least `2 * r` gates
    (`deadUnder` and hence full orphan-GC `deletedUnder`)! -/
theorem semantic_2r_cascade_lb {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f)
    (vs : List (α × Bool)) (gs : List Nat)
    (hnd_v : (vs.map Prod.fst).Nodup)
    (hlen : gs.length = vs.length)
    (hspec : ∀ (i : Nat) (h1 : i < vs.length) (h2 : i < gs.length),
      let v := vs[i].1
      let a := vs[i].2
      let g := gs[i]
      g < C.size ∧
      DependsOn f v ∧
      fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧
      (C.gate g).ctrlOfWire (.var v) = a)
    (hxess : ∀ (i j : Nat) (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
      DependsOn (restrictFn f vs[i].1 vs[i].2) vs[j].1)
    (hjnc : ∀ (i j : Nat) (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
      HasJNC f vs[i].1 vs[i].2 vs[j].1)
    (hnc_all : NonConst (restrictPartial f (assignPairs vs))) :
    2 * vs.length ≤ countTrue (deadUnder C (assignPairs vs)) C.size := by
  let r := vs.length
  let σ_all := assignPairs vs
  have hncC : NonConst (restrictPartial C.eval σ_all) := by rw [hev]; exact hnc_all
  have hσ_at : ∀ (i : Nat) (hi : i < r), σ_all vs[i].1 = some vs[i].2 := by
    intro i hi
    exact assignPairs_mem hnd_v (List.getElem_mem hi)
  have hv_ne : ∀ (i j : Nat) (hi : i < r) (hj : j < r), i ≠ j → vs[i].1 ≠ vs[j].1 := by
    intro i j hi hj hij
    have h := nodup_getElem_ne hnd_v (i := i) (j := j) (by simp [r] at hi ⊢; exact hi) (by simp [r] at hj ⊢; exact hj) hij
    simpa using h
  have hconst_g : ∀ (i : Nat) (hi : i < r), constUnder C σ_all (gs[i]'(by omega)) = true := by
    intro i hi
    have ⟨hg, _, _, huse, hctrl⟩ := hspec i hi (by omega)
    exact constUnder_of_ctrl_var hwf σ_all hg huse (by rw [hσ_at i hi, hctrl])
  have hno_out_v : ∀ (i : Nat) (hi : i < r), C.out.wire ≠ .var vs[i].1 := fun i hi =>
    out_ne_var_of_nonConst (hσ_at i hi) hncC
  have hno_out_g : ∀ (i : Nat) (hi : i < r), C.out.wire ≠ .gate (gs[i]'(by omega)) := fun i hi =>
    out_ne_gate_of_nonConst (hconst_g i hi) hncC
  -- Step 1: Distinctness (`gs[i] ≠ gs[j]` for `i ≠ j`)
  have hg_ne : ∀ (i j : Nat) (hi : i < r) (hj : j < r), i ≠ j →
      gs[i]'(by omega) ≠ gs[j]'(by omega) := by
    intro i j hi hj hij hgeq
    have ⟨hgi, _, _, huse_i, hctrl_i⟩ := hspec i hi (by omega)
    have ⟨hgj, _, hfo_j, huse_j, _⟩ := hspec j hj (by omega)
    have honly_j := unique_gate_of_fanout_eq_one hgj hfo_j huse_j
    rcases hxess i j hi hj hij with ⟨env, hne⟩
    apply hne
    rw [← hev]
    simp only [restrictFn]
    have hvne := hv_ne i j hi hj hij
    apply eval_eq_of_unique_var_gate_eq hwf honly_j (hno_out_v j hj)
    · intro y hy
      by_cases hyi : y = vs[i].1
      · subst hyi; simp [update_same]
      · simp [update_other _ hyi, update_other _ hy]
    · rw [← hgeq]
      rw [evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i _ (update_same _ _ _),
          evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i _ (update_same _ _ _)]
  have hnd_g : gs.Nodup :=
    nodup_of_getElem_ne (fun hi hj hij => hg_ne _ _ (by omega) (by omega) hij)
  -- Step 2: Semantic No-Feeding Lemma (`¬ (C.gate gs[j]).usesWire (.gate gs[i])` for `i ≠ j`)
  have hno_feed : ∀ (i j : Nat) (hi : i < r) (hj : j < r), i ≠ j →
      ¬ (C.gate (gs[j]'(by omega))).usesWire (.gate (gs[i]'(by omega))) := by
    intro i j hi hj hij hfeed
    have ⟨hgi, _, hfo_i, huse_i, hctrl_i⟩ := hspec i hi (by omega)
    have ⟨hgj, _, hfo_j, huse_j, _⟩ := hspec j hj (by omega)
    have honly_i := unique_gate_of_fanout_eq_one hgi hfo_i huse_i
    have honly_j := unique_gate_of_fanout_eq_one hgj hfo_j huse_j
    have hgi_lt_gj : gs[i]'(by omega) < gs[j]'(by omega) := by
      have ⟨hl, hr⟩ := hwf.1 _ hgj
      rcases hfeed with hl' | hr'
      · rw [hl'] at hl; exact hl
      · rw [hr'] at hr; exact hr
    let ci := (C.gate (gs[i]'(by omega))).op.ctrlVal
    have hgi_indep_vj : ∀ (e : α → Bool) (b : Bool),
        C.evalGate (update e vs[j].1 b) (gs[i]'(by omega)) = C.evalGate e (gs[i]'(by omega)) := by
      intro e b
      exact evalGate_indep_below hwf honly_j
        (fun u hu hub hu_use => by
          have ⟨hl, hr⟩ := hwf.1 u hu
          rcases hu_use with hl' | hr'
          · rw [hl'] at hl; change gs[j]'(by omega) < u at hl; omega
          · rw [hr'] at hr; change gs[j]'(by omega) < u at hr; omega)
        e b (gs[i]'(by omega)) hgi hgi_lt_gj (by omega)
    by_cases hctrl_feed : (C.gate (gs[j]'(by omega))).ctrlOfWire (.gate (gs[i]'(by omega))) = ci
    · -- Controlling case: setting `v_i = a_i` fixes `g_j` constant, contradicting Cross-Essentiality!
      rcases hxess i j hi hj hij with ⟨env, hne⟩
      apply hne; rw [← hev]; simp only [restrictFn]
      apply eval_eq_of_unique_var_gate_eq hwf honly_j (hno_out_v j hj)
      · intro y hy
        by_cases hyi : y = vs[i].1
        · subst hyi; simp [update_same]
        · simp [update_other _ hyi, update_other _ hy]
      · have hev0 := evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i
          (update (update env vs[j].1 false) vs[i].1 vs[i].2) (update_same _ _ _)
        have hev1 := evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i
          (update (update env vs[j].1 true) vs[i].1 vs[i].2) (update_same _ _ _)
        rw [evalGate_eq_ctrlVal_of_gate hwf hgj hfeed hev0 hctrl_feed,
            evalGate_eq_ctrlVal_of_gate hwf hgj hfeed hev1 hctrl_feed]
    · -- Non-controlling case: use JNC witness for `(v_i, a_i, v_j)`!
      rcases hjnc i j hi hj hij with ⟨env, ⟨bj, hdep_i⟩, hdep_j⟩
      have hctrl_other : (C.gate (gs[j]'(by omega))).ctrlOfWire (.gate (gs[i]'(by omega))) = !ci :=
        bool_eq_not_of_ne hctrl_feed
      cases hval : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) == ci
      · -- `g_i(env, !a_i) = !ci`, which CONTROLS `g_j`, killing `v_j`!
        have hval_eq : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = !ci :=
          bool_eq_not_of_beq_false hval
        apply hdep_j; rw [← hev]
        apply eval_eq_of_unique_var_gate_eq hwf honly_j (hno_out_v j hj)
        · intro y hy; simp [update_other _ hy]
        · have hev0 : C.evalGate (update (update env vs[i].1 (!vs[i].2)) vs[j].1 false) (gs[i]'(by omega)) = !ci := by
            rw [hgi_indep_vj]; exact hval_eq
          have hev1 : C.evalGate (update (update env vs[i].1 (!vs[i].2)) vs[j].1 true) (gs[i]'(by omega)) = !ci := by
            rw [hgi_indep_vj]; exact hval_eq
          rw [evalGate_eq_ctrlVal_of_gate hwf hgj hfeed hev0 hctrl_other,
              evalGate_eq_ctrlVal_of_gate hwf hgj hfeed hev1 hctrl_other]
      · -- `g_i(env, !a_i) = ci = g_i(env, a_i)`, so `g_i` is constant across `v_i`, killing `v_i`!
        have hval_eq : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = ci :=
          beq_iff_eq.mp hval
        apply hdep_i; rw [← hev]
        have hvne := hv_ne i j hi hj hij
        apply eval_eq_of_unique_var_gate_eq hwf honly_i (hno_out_v i hi)
        · intro y hy; simp [update_other _ hy]
        · have hcomm : ∀ b : Bool,
              update (update env vs[j].1 bj) vs[i].1 b = update (update env vs[i].1 b) vs[j].1 bj := by
            intro b; funext y
            by_cases hyi : y = vs[i].1
            · subst hyi; simp [update_same, update_other _ hvne]
            · by_cases hyj : y = vs[j].1
              · subst hyj; simp [update_same, update_other _ (Ne.symm hvne)]
              · simp [update_other _ hyi, update_other _ hyj]
          have h_at_a : C.evalGate (update (update env vs[j].1 bj) vs[i].1 vs[i].2) (gs[i]'(by omega)) = ci :=
            evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i _ (update_same _ _ _)
          have h_at_na : C.evalGate (update (update env vs[j].1 bj) vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = ci := by
            rw [hcomm, hgi_indep_vj]; exact hval_eq
          cases ha : vs[i].2
          · rw [ha] at h_at_a h_at_na; simp only [Bool.not_false] at h_at_na
            exact h_at_a.trans h_at_na.symm
          · rw [ha] at h_at_a h_at_na; simp only [Bool.not_true] at h_at_na
            exact h_at_na.trans h_at_a.symm
  -- Step 3: Shared-Child Fanout-2 Lemma
  -- No gate `gs[j]` with `fanout = 1` into `h` can share `h` with any `gs[i]` (`i ≠ j`)!
  have hno_share_f1 : ∀ (i j : Nat) (hi : i < r) (hj : j < r), i ≠ j →
      fanout C (.gate (gs[j]'(by omega))) = 1 →
      ∀ h < C.size, (C.gate h).usesWire (.gate (gs[j]'(by omega))) →
      ¬ (C.gate h).usesWire (.gate (gs[i]'(by omega))) := by
    intro i j hi hj hij hfo_gj h hh hh_use_j hh_use_i
    have ⟨hgi, _, hfo_i, huse_i, hctrl_i⟩ := hspec i hi (by omega)
    have ⟨hgj, _, hfo_j, huse_j, _⟩ := hspec j hj (by omega)
    have honly_i := unique_gate_of_fanout_eq_one hgi hfo_i huse_i
    have honly_j := unique_gate_of_fanout_eq_one hgj hfo_j huse_j
    have honly_gj := unique_gate_of_fanout_eq_one hh hfo_gj hh_use_j
    have hgi_lt_h : gs[i]'(by omega) < h := by
      have ⟨hl, hr⟩ := hwf.1 h hh
      rcases hh_use_i with hl' | hr'
      · rw [hl'] at hl; exact hl
      · rw [hr'] at hr; exact hr
    let ci := (C.gate (gs[i]'(by omega))).op.ctrlVal
    have hgi_indep_vj : ∀ (e : α → Bool) (b : Bool),
        C.evalGate (update e vs[j].1 b) (gs[i]'(by omega)) = C.evalGate e (gs[i]'(by omega)) := by
      intro e b
      exact evalGate_indep_below hwf honly_j
        (fun u hu hub hu_use => by
          have := honly_gj u hu hu_use; omega)
        e b (gs[i]'(by omega)) hgi hgi_lt_h (hg_ne i j hi hj hij)
    by_cases hctrl_h : (C.gate h).ctrlOfWire (.gate (gs[i]'(by omega))) = ci
    · -- Controlling case: setting `v_i = a_i` fixes `h` constant, severing `v_j → g_j → h`!
      rcases hxess i j hi hj hij with ⟨env, hne⟩
      apply hne; rw [← hev]; simp only [restrictFn]
      apply eval_eq_of_two_step_eq hwf honly_j honly_gj (hno_out_v j hj) (hno_out_g j hj)
      · intro y hy
        by_cases hyi : y = vs[i].1
        · subst hyi; simp [update_same]
        · simp [update_other _ hyi, update_other _ hy]
      · have hev0 := evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i
          (update (update env vs[j].1 false) vs[i].1 vs[i].2) (update_same _ _ _)
        have hev1 := evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i
          (update (update env vs[j].1 true) vs[i].1 vs[i].2) (update_same _ _ _)
        rw [evalGate_eq_ctrlVal_of_gate hwf hh hh_use_i hev0 hctrl_h,
            evalGate_eq_ctrlVal_of_gate hwf hh hh_use_i hev1 hctrl_h]
    · -- Non-controlling case: JNC witness for `(v_i, a_i, v_j)`!
      rcases hjnc i j hi hj hij with ⟨env, ⟨bj, hdep_i⟩, hdep_j⟩
      have hctrl_other : (C.gate h).ctrlOfWire (.gate (gs[i]'(by omega))) = !ci :=
        bool_eq_not_of_ne hctrl_h
      cases hval : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) == ci
      · have hval_eq : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = !ci :=
          bool_eq_not_of_beq_false hval
        apply hdep_j; rw [← hev]
        apply eval_eq_of_two_step_eq hwf honly_j honly_gj (hno_out_v j hj) (hno_out_g j hj)
        · intro y hy; simp [update_other _ hy]
        · have hev0 : C.evalGate (update (update env vs[i].1 (!vs[i].2)) vs[j].1 false) (gs[i]'(by omega)) = !ci := by
            rw [hgi_indep_vj]; exact hval_eq
          have hev1 : C.evalGate (update (update env vs[i].1 (!vs[i].2)) vs[j].1 true) (gs[i]'(by omega)) = !ci := by
            rw [hgi_indep_vj]; exact hval_eq
          rw [evalGate_eq_ctrlVal_of_gate hwf hh hh_use_i hev0 hctrl_other,
              evalGate_eq_ctrlVal_of_gate hwf hh hh_use_i hev1 hctrl_other]
      · have hval_eq : C.evalGate (update env vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = ci :=
          beq_iff_eq.mp hval
        apply hdep_i; rw [← hev]
        have hvne := hv_ne i j hi hj hij
        apply eval_eq_of_unique_var_gate_eq hwf honly_i (hno_out_v i hi)
        · intro y hy; simp [update_other _ hy]
        · have hcomm : ∀ b : Bool,
              update (update env vs[j].1 bj) vs[i].1 b = update (update env vs[i].1 b) vs[j].1 bj := by
            intro b; funext y
            by_cases hyi : y = vs[i].1
            · subst hyi; simp [update_same, update_other _ hvne]
            · by_cases hyj : y = vs[j].1
              · subst hyj; simp [update_same, update_other _ (Ne.symm hvne)]
              · simp [update_other _ hyi, update_other _ hyj]
          have h_at_a : C.evalGate (update (update env vs[j].1 bj) vs[i].1 vs[i].2) (gs[i]'(by omega)) = ci :=
            evalGate_eq_ctrlVal_of_var hwf hgi huse_i hctrl_i _ (update_same _ _ _)
          have h_at_na : C.evalGate (update (update env vs[j].1 bj) vs[i].1 (!vs[i].2)) (gs[i]'(by omega)) = ci := by
            rw [hcomm, hgi_indep_vj]; exact hval_eq
          cases ha : vs[i].2
          · rw [ha] at h_at_a h_at_na; simp only [Bool.not_false] at h_at_na
            exact h_at_a.trans h_at_na.symm
          · rw [ha] at h_at_a h_at_na; simp only [Bool.not_true] at h_at_na
            exact h_at_na.trans h_at_a.symm
  -- Step 4: Bipartite Edge Accounting (`|G| + |H_1| + |H_2| ≥ 2 * r`)
  -- Every `g ∈ gs` has `fanout C (.gate g) ≥ 1`.
  have hg_fo_pos : ∀ g ∈ gs, g < C.size ∧ 1 ≤ fanout C (.gate g) := by
    intro g hg_mem
    rcases List.getElem_of_mem hg_mem with ⟨i, hi, rfl⟩
    have ⟨hgi, hdep, hfo_v, huse_v, _⟩ := hspec i (by omega) hi
    exact ⟨hgi, fanout_gate_pos_of_dependsOn hwf hgi hfo_v huse_v
      (hno_out_v i (by omega)) (hno_out_g i (by omega)) (by rw [hev]; exact hdep)⟩
  have hno_feed_mem : ∀ g1 ∈ gs, ∀ g2 ∈ gs, g1 ≠ g2 → ¬ (C.gate g2).usesWire (.gate g1) := by
    intro g1 h1 g2 h2 hne
    rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem h2 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun e => hne (by subst e; rfl)
    exact hno_feed i j (by omega) (by omega) hij
  have hno_share_mem : ∀ g1 ∈ gs, ∀ g2 ∈ gs, g1 ≠ g2 →
      fanout C (.gate g2) = 1 →
      ∀ h < C.size, (C.gate h).usesWire (.gate g2) → ¬ (C.gate h).usesWire (.gate g1) := by
    intro g1 h1 g2 h2 hne hfo2 h hh hu2
    rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem h2 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun e => hne (by subst e; rfl)
    exact hno_share_f1 i j (by omega) (by omega) hij hfo2 h hh hu2
  let G1 : List Nat := gs.filter (fun g => decide (fanout C (.gate g) = 1))
  let G2 : List Nat := gs.filter (fun g => decide (2 ≤ fanout C (.gate g)))
  have hnd_G1 : G1.Nodup := nodup_filter _ hnd_g
  have hnd_G2 : G2.Nodup := nodup_filter _ hnd_g
  have hlen_part : G1.length + G2.length = r := by
    have haux : ∀ L : List Nat, (∀ g ∈ L, 1 ≤ fanout C (.gate g)) →
        (L.filter (fun g => decide (fanout C (.gate g) = 1))).length +
        (L.filter (fun g => decide (2 ≤ fanout C (.gate g)))).length = L.length := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro hpos
        have ha := hpos a (List.mem_cons_self ..)
        have hih := ih (fun g hg => hpos g (List.mem_cons_of_mem _ hg))
        simp only [List.filter_cons, List.length_cons]
        by_cases h1 : fanout C (.gate a) = 1
        · simp [h1]; omega
        · have h2 : 2 ≤ fanout C (.gate a) := by omega
          simp [h1, h2]; omega
    exact (haux gs (fun g hg => (hg_fo_pos g hg).2)).trans hlen
  -- Predicates partitioning the deleted gates: `isG`, `isH1`, `isH2`
  let isG : Nat → Bool := fun u => decide (u ∈ gs)
  let isH1 : Nat → Bool := fun u => decide (∃ g ∈ G1, (C.gate u).usesWire (.gate g))
  let isH2 : Nat → Bool := fun u => decide (∃ g ∈ G2, (C.gate u).usesWire (.gate g))
  -- Disjointness of `isG`, `isH1`, `isH2` on `u < C.size`
  have hG_H1_disj : ∀ u < C.size, isG u = true → isH1 u = false := by
    intro u hu hgu
    simp only [isG, decide_eq_true_eq] at hgu
    simp only [isH1, decide_eq_false_iff_not, not_exists, not_and]
    intro g hg1 hu_use
    have hg_mem : g ∈ gs := (List.mem_filter.mp hg1).1
    by_cases hgu_eq : g = u
    · subst hgu_eq
      have ⟨hl, hr⟩ := hwf.1 g hu
      rcases hu_use with hl' | hr'
      · rw [hl'] at hl; exact Nat.lt_irrefl g hl
      · rw [hr'] at hr; exact Nat.lt_irrefl g hr
    · exact hno_feed_mem g hg_mem u hgu hgu_eq hu_use
  have hG_H2_disj : ∀ u < C.size, isG u = true → isH2 u = false := by
    intro u hu hgu
    simp only [isG, decide_eq_true_eq] at hgu
    simp only [isH2, decide_eq_false_iff_not, not_exists, not_and]
    intro g hg2 hu_use
    have hg_mem : g ∈ gs := (List.mem_filter.mp hg2).1
    by_cases hgu_eq : g = u
    · subst hgu_eq
      have ⟨hl, hr⟩ := hwf.1 g hu
      rcases hu_use with hl' | hr'
      · rw [hl'] at hl; exact Nat.lt_irrefl g hl
      · rw [hr'] at hr; exact Nat.lt_irrefl g hr
    · exact hno_feed_mem g hg_mem u hgu hgu_eq hu_use
  have hH1_H2_disj : ∀ u < C.size, isH1 u = true → isH2 u = false := by
    intro u hu hh1
    simp only [isH1, decide_eq_true_eq] at hh1
    rcases hh1 with ⟨g1, hg1, hu1⟩
    have hg1_mem : g1 ∈ gs := (List.mem_filter.mp hg1).1
    have hg1_fo : fanout C (.gate g1) = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hg1).2
    simp only [isH2, decide_eq_false_iff_not, not_exists, not_and]
    intro g2 hg2 hu2
    have hg2_mem : g2 ∈ gs := (List.mem_filter.mp hg2).1
    have hg2_fo : 2 ≤ fanout C (.gate g2) := decide_eq_true_eq.mp (List.mem_filter.mp hg2).2
    have hne : g2 ≠ g1 := fun e => by subst e; omega
    exact hno_share_mem g2 hg2_mem g1 hg1_mem hne hg1_fo u hu hu1 hu2
  -- Every gate in `isG ∪ isH1 ∪ isH2` is in `deadUnder C σ_all`!
  have hdead_G : ∀ u < C.size, isG u = true → deadUnder C σ_all u = true := by
    intro u _ hgu
    simp only [isG, decide_eq_true_eq] at hgu
    rcases List.getElem_of_mem hgu with ⟨i, hi, rfl⟩
    simp [deadUnder, hconst_g i (by omega)]
  have hdead_of_child : ∀ u < C.size, ∀ g ∈ gs, (C.gate u).usesWire (.gate g) →
      deadUnder C σ_all u = true := by
    intro u _ g hg hu_use
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hcg := hconst_g i (by omega)
    have hgi := (hg_fo_pos _ hg).1
    cases hcu : constUnder C σ_all u
    · simp only [deadUnder, frontierUnder, hcu, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
      rcases hu_use with hl | hr
      · left; simp [hl, wireConstUnder, hgi, hcg]
      · right; simp [hr, wireConstUnder, hgi, hcg]
    · simp [deadUnder, hcu]
  -- Bound 1: `countTrue isG C.size = r`
  have hcnt_G : countTrue isG C.size = r :=
    (r34_countTrue_mem_nodup gs C.size hnd_g (fun g hg => (hg_fo_pos g hg).1)).trans hlen
  -- Bound 2: `G1.length ≤ countTrue isH1 C.size` (via unique child map on `G1`)
  have hcnt_H1 : G1.length ≤ countTrue isH1 C.size := by
    have hex_child : ∀ g ∈ G1, ∃ h, h < C.size ∧ (C.gate h).usesWire (.gate g) := by
      intro g hg1
      have hfo : fanout C (.gate g) = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hg1).2
      exact exists_user_of_fanout_pos (by omega)
    let childOf : Nat → Nat := fun g =>
      if h : ∃ u, u < C.size ∧ (C.gate u).usesWire (.gate g) then Classical.choose h else 0
    have hchild_spec : ∀ g ∈ G1, childOf g < C.size ∧ (C.gate (childOf g)).usesWire (.gate g) := by
      intro g hg1
      have hex := hex_child g hg1
      simp only [childOf, hex, dite_true]
      exact Classical.choose_spec hex
    let H1List : List Nat := G1.map childOf
    have hnd_H1 : H1List.Nodup := by
      have hinj : ∀ g1 ∈ G1, ∀ g2 ∈ G1, childOf g1 = childOf g2 → g1 = g2 := by
        intro g1 hg1 g2 hg2 heq
        apply Classical.byContradiction
        intro hne
        have ⟨hh1, hu1⟩ := hchild_spec g1 hg1
        have ⟨_, hu2⟩ := hchild_spec g2 hg2
        rw [← heq] at hu2
        have hg1_mem : g1 ∈ gs := (List.mem_filter.mp hg1).1
        have hg2_mem : g2 ∈ gs := (List.mem_filter.mp hg2).1
        have hg2_fo : fanout C (.gate g2) = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hg2).2
        exact hno_share_mem g1 hg1_mem g2 hg2_mem hne hg2_fo (childOf g1) hh1 hu2 hu1
      have haux : ∀ L : List Nat, L.Nodup → (∀ g ∈ L, g ∈ G1) → (L.map childOf).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd hsub; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have heq := hinj b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba
          exact hnd.1 (heq ▸ hb)
      exact haux G1 hnd_G1 (fun _ h => h)
    have hH1_lt : ∀ u ∈ H1List, u < C.size := by
      intro u hu; rcases List.mem_map.mp hu with ⟨g, hg, rfl⟩; exact (hchild_spec g hg).1
    have hH1_sub : ∀ u < C.size, decide (u ∈ H1List) = true → isH1 u = true := by
      intro u _ hu
      rw [decide_eq_true_eq] at hu
      rcases List.mem_map.mp hu with ⟨g, hg, rfl⟩
      exact decide_eq_true_eq.mpr ⟨g, hg, (hchild_spec g hg).2⟩
    have hle := countTrue_mono (P := fun u => decide (u ∈ H1List)) (Q := isH1) (n := C.size) hH1_sub
    rw [r34_countTrue_mem_nodup H1List C.size hnd_H1 hH1_lt, List.length_map] at hle
    exact hle
  -- Bound 3: `G2.length ≤ countTrue isH2 C.size` (bipartite double counting `2*|G2| ≤ e ≤ 2*|H2|`)
  have hcnt_H2 : G2.length ≤ countTrue isH2 C.size := by
    -- Lower bound on edges: `2 * G2.length ≤ ∑_{g ∈ G2} fanout C (.gate g)`
    have hlow : 2 * G2.length ≤ (G2.map (fun g => fanout C (.gate g))).sum := by
      have haux : ∀ L : List Nat, (∀ g ∈ L, 2 ≤ fanout C (.gate g)) →
          2 * L.length ≤ (L.map (fun g => fanout C (.gate g))).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a rest ih =>
          intro h2
          have ha := h2 a (List.mem_cons_self ..)
          have hih := ih (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact haux G2 (fun g hg => decide_eq_true_eq.mp (List.mem_filter.mp hg).2)
    -- Swap sums: `∑_{g ∈ G2} fanout C (.gate g) = ∑_{u < C.size} ∑_{g ∈ G2} slotUses (C.gate u) (.gate g)`
    have hswap : (G2.map (fun g => fanout C (.gate g))).sum =
        sumNat (fun u => (G2.map (fun g => slotUses (C.gate u) (.gate g))).sum) C.size := by
      exact list_sum_map_sumNat G2 (fun g u => slotUses (C.gate u) (.gate g)) C.size
    -- Upper bound per gate `u < C.size`: `∑_{g ∈ G2} slotUses (C.gate u) (.gate g) ≤ if isH2 u then 2 else 0`
    have hper_u : ∀ u < C.size,
        (G2.map (fun g => slotUses (C.gate u) (.gate g))).sum ≤ if isH2 u = true then 2 else 0 := by
      intro u _
      by_cases hu2 : isH2 u = true
      · simp only [hu2, ite_true]
        have hsplit : (G2.map (fun g => slotUses (C.gate u) (.gate g))).sum =
            (G2.map (fun g => if (C.gate u).lhs.wire = .gate g then 1 else 0)).sum +
            (G2.map (fun g => if (C.gate u).rhs.wire = .gate g then 1 else 0)).sum := by
          exact list_sum_map_add G2
            (fun g => if (C.gate u).lhs.wire = .gate g then 1 else 0)
            (fun g => if (C.gate u).rhs.wire = .gate g then 1 else 0)
        rw [hsplit]
        have hwire_le1 : ∀ w : Wire α,
            (G2.map (fun g => if w = .gate g then 1 else 0)).sum ≤ 1 := by
          intro w
          cases w with
          | const _ => simp [list_sum_map_zero]
          | var _ => simp [list_sum_map_zero]
          | gate j =>
            have heq : (G2.map (fun g => if Wire.gate (α := α) j = .gate g then 1 else 0)).sum =
                (G2.map (fun g => if j = g then 1 else 0)).sum := by
              congr 1; apply List.map_congr_left; intro g _; simp
            rw [heq, list_sum_eq_one_of_mem_nodup hnd_G2]
            split <;> omega
        have := hwire_le1 (C.gate u).lhs.wire
        have := hwire_le1 (C.gate u).rhs.wire
        omega
      · simp only [hu2]
        have hzero : ∀ g ∈ G2, slotUses (C.gate u) (.gate g) = 0 := by
          intro g hg
          have hnu : ¬ (C.gate u).usesWire (.gate g) := fun huse =>
            hu2 (decide_eq_true_eq.mpr ⟨g, hg, huse⟩)
          have hnl : (C.gate u).lhs.wire ≠ .gate g := fun h => hnu (Or.inl h)
          have hnr : (C.gate u).rhs.wire ≠ .gate g := fun h => hnu (Or.inr h)
          simp [slotUses, hnl, hnr]
        have haux : ∀ L : List Nat, (∀ g ∈ L, slotUses (C.gate u) (.gate g) = 0) →
            (L.map (fun g => slotUses (C.gate u) (.gate g))).sum = 0 := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons a rest ih =>
            intro hz
            simp [hz a (List.mem_cons_self ..), ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))]
        rw [haux G2 hzero]; exact Nat.le_refl 0
    have hup := sumNat_le hper_u
    have h2cnt : sumNat (fun u => if isH2 u = true then 2 else 0) C.size = 2 * countTrue isH2 C.size := by
      have haux : ∀ n, sumNat (fun u => if isH2 u = true then 2 else 0) n = 2 * countTrue isH2 n := by
        intro n; induction n with
        | zero => rfl
        | succ m ih =>
          simp only [sumNat, countTrue, ih]
          cases isH2 m <;> simp <;> omega
      exact haux C.size
    omega
  -- Combine disjoint counts: `countTrue isG + countTrue isH1 + countTrue isH2 ≤ countTrue (deadUnder C σ_all)`
  have hcombine : ∀ n ≤ C.size,
      countTrue isG n + countTrue isH1 n + countTrue isH2 n ≤
      countTrue (deadUnder C σ_all) n := by
    intro n; induction n with
    | zero => intro _; simp [countTrue]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hm_lt : m < C.size := by omega
      simp only [countTrue]
      cases hg_m : isG m
      · cases hh1_m : isH1 m
        · cases hh2_m : isH2 m
          · simp; omega
          · have hd : deadUnder C σ_all m = true := by
              rcases decide_eq_true_eq.mp hh2_m with ⟨g, hg2, hu⟩
              exact hdead_of_child m hm_lt g (List.mem_filter.mp hg2).1 hu
            simp [hd]; omega
        · have hh2_m : isH2 m = false := hH1_H2_disj m hm_lt hh1_m
          have hd : deadUnder C σ_all m = true := by
            rcases decide_eq_true_eq.mp hh1_m with ⟨g, hg1, hu⟩
            exact hdead_of_child m hm_lt g (List.mem_filter.mp hg1).1 hu
          simp [hh2_m, hd]; omega
      · have hh1_m : isH1 m = false := hG_H1_disj m hm_lt hg_m
        have hh2_m : isH2 m = false := hG_H2_disj m hm_lt hg_m
        have hd : deadUnder C σ_all m = true := hdead_G m hm_lt hg_m
        simp [hh1_m, hh2_m, hd]; omega
  have htot := hcombine C.size (Nat.le_refl _)
  show 2 * r ≤ countTrue (deadUnder C σ_all) C.size
  omega

/-- Compression corollary of Round-4 Theorem 1 (`FcLB` lower bound):
    under the hypotheses of `semantic_2r_cascade_lb`, if `FcLB (restrictPartial f (assignPairs vs)) m`,
    then `m + 2 * vs.length ≤ C.size`. -/
theorem semantic_2r_cascade_fcLB {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f)
    (vs : List (α × Bool)) (gs : List Nat)
    (hnd_v : (vs.map Prod.fst).Nodup)
    (hlen : gs.length = vs.length)
    (hspec : ∀ (i : Nat) (h1 : i < vs.length) (h2 : i < gs.length),
      let v := vs[i].1
      let a := vs[i].2
      let g := gs[i]
      g < C.size ∧ DependsOn f v ∧ fanout C (.var v) = 1 ∧
      (C.gate g).usesWire (.var v) ∧ (C.gate g).ctrlOfWire (.var v) = a)
    (hxess : ∀ (i j : Nat) (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
      DependsOn (restrictFn f vs[i].1 vs[i].2) vs[j].1)
    (hjnc : ∀ (i j : Nat) (hi : i < vs.length) (hj : j < vs.length), i ≠ j →
      HasJNC f vs[i].1 vs[i].2 vs[j].1)
    (hnc_all : NonConst (restrictPartial f (assignPairs vs)))
    {m : Nat} (hlb : FcLB (restrictPartial f (assignPairs vs)) m) :
    m + 2 * vs.length ≤ C.size := by
  have h1 := semantic_2r_cascade_lb hwf hev vs gs hnd_v hlen hspec hxess hjnc hnc_all
  have h2 := deadUnder_le_deletedUnder C (assignPairs vs)
  have h3 := deletedUnder_lb hwf hev (assignPairs vs) hlb
  omega

/-! ### Section 3: Round-4 Proposition 1a — Exact Monotone-CNF Characterization of JNC -/

/-- **Round-4 Proposition 1a (Exact Monotone-CNF Characterization of JNC).**
    For any normalized positive monotone CNF `f` (`isNormCNF f = true`) and distinct variables `vi ≠ vj`:
    - When `ai = true`:  `HasJNC (evalCNF f) vi true vj ↔ ∃ c ∈ f, vi ∈ c ∧ vj ∈ c`.
    - When `ai = false`: `HasJNC (evalCNF f) vi false vj ↔ ∃ ci ∈ f, ∃ cj ∈ f, vi ∈ ci ∧ vj ∉ ci ∧ vj ∈ cj ∧ vi ∉ cj ∧ ∀ c ∈ f, ¬ (∀ u ∈ c, (u ∈ ci ∧ u ≠ vi) ∨ (u ∈ cj ∧ u ≠ vj))`. -/
theorem monotone_cnf_jnc_iff {f : CNF} (hnorm : isNormCNF f = true)
    {vi vj : Nat} (hne : vi ≠ vj) (ai : Bool) :
    HasJNC (evalCNF f) vi ai vj ↔
      match ai with
      | true => ∃ c ∈ f, vi ∈ c ∧ vj ∈ c
      | false =>
        ∃ ci ∈ f, ∃ cj ∈ f,
          vi ∈ ci ∧ vj ∉ ci ∧ vj ∈ cj ∧ vi ∉ cj ∧
          ∀ c ∈ f, ¬ (∀ u ∈ c, (u ∈ ci ∧ u ≠ vi) ∨ (u ∈ cj ∧ u ≠ vj)) := by
  have hcomm_upd : ∀ (env : Nat → Bool) (bi bj : Bool),
      update (update env vj bj) vi bi = update (update env vi bi) vj bj := by
    intro env bi bj; funext u
    by_cases hui : u = vi
    · subst hui; simp [update_same, update_other _ hne]
    · by_cases huj : u = vj
      · subst huj; simp [update_same, update_other _ (Ne.symm hne)]
      · simp [update_other _ hui, update_other _ huj]
  have hmon_flip : ∀ (env : Nat → Bool) (x : Nat),
      evalCNF f (update env x false) ≠ evalCNF f (update env x true) →
      evalCNF f (update env x false) = false ∧ evalCNF f (update env x true) = true := by
    intro env x hdiff
    cases h0 : evalCNF f (update env x false)
    · cases h1 : evalCNF f (update env x true)
      · exact (hdiff (h0.trans h1.symm)).elim
      · exact ⟨rfl, rfl⟩
    · have h1 : evalCNF f (update env x true) = true :=
        evalCNF_monotone f (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; exact update_same env y true
          · rw [update_other env hyx] at hy ⊢; exact hy) h0
      exact (hdiff (h0.trans h1.symm)).elim
  cases ai
  · -- Case `ai = false` (`!ai = true`)
    simp only
    constructor
    · rintro ⟨env, ⟨bj, hdep_i⟩, hdep_j⟩
      simp only [Bool.not_false] at hdep_j
      have ⟨hj0, hj1⟩ := hmon_flip (update env vi true) vj hdep_j
      have ⟨hi0, hi1⟩ := hmon_flip (update env vj bj) vi hdep_i
      have hbj : bj = true := by
        cases bj with
        | true => rfl
        | false =>
          rw [hcomm_upd] at hi1
          rw [hj0] at hi1; cases hi1
      subst hbj
      rw [hcomm_upd] at hi0 hi1
      -- `evalCNF f (update (update env vi false) vj true) = false` yields `ci`
      have hex_ci : ∃ ci ∈ f, evalClause ci (update (update env vi false) vj true) = false := by
        apply Classical.byContradiction
        intro hall
        have ht : evalCNF f (update (update env vi false) vj true) = true := by
          rw [evalCNF_iff]; intro c hc
          cases h : evalClause c (update (update env vi false) vj true)
          · exact (hall ⟨c, hc, h⟩).elim
          · rfl
        rw [ht] at hi0; cases hi0
      -- `evalCNF f (update (update env vi true) vj false) = false` yields `cj`
      have hex_cj : ∃ cj ∈ f, evalClause cj (update (update env vi true) vj false) = false := by
        apply Classical.byContradiction
        intro hall
        have ht : evalCNF f (update (update env vi true) vj false) = true := by
          rw [evalCNF_iff]; intro c hc
          cases h : evalClause c (update (update env vi true) vj false)
          · exact (hall ⟨c, hc, h⟩).elim
          · rfl
        rw [ht] at hj0; cases hj0
      rcases hex_ci with ⟨ci, hci_mem, hci_f⟩
      rcases hex_cj with ⟨cj, hcj_mem, hcj_f⟩
      have hci_t : evalClause ci (update (update env vi true) vj true) = true :=
        (evalCNF_iff f _).mp hi1 ci hci_mem
      have hcj_t : evalClause cj (update (update env vi true) vj true) = true :=
        (evalCNF_iff f _).mp hj1 cj hcj_mem
      have hvi_ci : vi ∈ ci := by
        rcases (evalClause_iff ci _).mp hci_t with ⟨u, hu, huv⟩
        by_cases hui : u = vi
        · exact hui ▸ hu
        · exfalso
          have hu_eq : (update (update env vi false) vj true) u = true := by
            by_cases huj : u = vj
            · subst huj; simp [update_same]
            · simp [update_other _ huj, update_other _ hui] at huv ⊢; exact huv
          have := (evalClause_iff ci _).mpr ⟨u, hu, hu_eq⟩
          rw [this] at hci_f; cases hci_f
      have hvj_nci : vj ∉ ci := by
        intro hvj
        have ht : evalClause ci (update (update env vi false) vj true) = true :=
          (evalClause_iff ci _).mpr ⟨vj, hvj, update_same _ _ _⟩
        rw [ht] at hci_f; cases hci_f
      have hvj_cj : vj ∈ cj := by
        rcases (evalClause_iff cj _).mp hcj_t with ⟨u, hu, huv⟩
        by_cases huj : u = vj
        · exact huj ▸ hu
        · exfalso
          have hu_eq : (update (update env vi true) vj false) u = true := by
            simp [update_other _ huj] at huv ⊢; exact huv
          have := (evalClause_iff cj _).mpr ⟨u, hu, hu_eq⟩
          rw [this] at hcj_f; cases hcj_f
      have hvi_ncj : vi ∉ cj := by
        intro hvi
        have ht : evalClause cj (update (update env vi true) vj false) = true :=
          (evalClause_iff cj _).mpr ⟨vi, hvi, by rw [update_other _ hne, update_same]⟩
        rw [ht] at hcj_f; cases hcj_f
      refine ⟨ci, hci_mem, cj, hcj_mem, hvi_ci, hvj_nci, hvj_cj, hvi_ncj, ?_⟩
      intro c hc hsub
      have hct : evalClause c (update (update env vi true) vj true) = true :=
        (evalCNF_iff f _).mp hi1 c hc
      rcases (evalClause_iff c _).mp hct with ⟨u, huc, huv⟩
      rcases hsub u huc with ⟨huci, huni⟩ | ⟨hucj, hunj⟩
      · have hunj : u ≠ vj := fun e => hvj_nci (e ▸ huci)
        have hfalse : (update (update env vi false) vj true) u = true := by
          simp [update_other _ hunj, update_other _ huni] at huv ⊢; exact huv
        have := (evalClause_iff ci _).mpr ⟨u, huci, hfalse⟩
        rw [this] at hci_f; cases hci_f
      · have huni : u ≠ vi := fun e => hvi_ncj (e ▸ hucj)
        have hfalse : (update (update env vi true) vj false) u = true := by
          simp [update_other _ hunj, update_other _ huni] at huv ⊢; exact huv
        have := (evalClause_iff cj _).mpr ⟨u, hucj, hfalse⟩
        rw [this] at hcj_f; cases hcj_f
    · rintro ⟨ci, hci_mem, cj, hcj_mem, hvi_ci, hvj_nci, hvj_cj, hvi_ncj, hnosub⟩
      let env : Nat → Bool := fun u =>
        if (u ∈ ci ∧ u ≠ vi) ∨ (u ∈ cj ∧ u ≠ vj) then false else true
      have he11 : evalCNF f (update (update env vi true) vj true) = true := by
        rw [evalCNF_iff]
        intro c hc
        have hex : ∃ u ∈ c, ¬ ((u ∈ ci ∧ u ≠ vi) ∨ (u ∈ cj ∧ u ≠ vj)) := by
          apply Classical.byContradiction
          intro hall
          apply hnosub c hc
          intro u hu
          exact Classical.byContradiction (fun hn => hall ⟨u, hu, hn⟩)
        rcases hex with ⟨u, huc, hunot⟩
        rw [evalClause_iff]
        refine ⟨u, huc, ?_⟩
        by_cases huj : u = vj
        · subst huj; simp [update_same]
        · by_cases hui : u = vi
          · subst hui; simp [update_other _ hne, update_same]
          · rw [update_other _ huj, update_other _ hui]
            simp only [env, hunot, ite_false]
      have he01 : evalCNF f (update (update env vi false) vj true) = false := by
        cases h : evalCNF f (update (update env vi false) vj true)
        · rfl
        · exfalso
          rcases (evalClause_iff ci _).mp ((evalCNF_iff f _).mp h ci hci_mem) with ⟨u, huci, huv⟩
          have hunj : u ≠ vj := fun e => hvj_nci (e ▸ huci)
          by_cases hui : u = vi
          · subst hui; simp [update_other _ hne, update_same] at huv
          · rw [update_other _ hunj, update_other _ hui] at huv
            simp [env] at huv
            exact huv.1.elim (fun hn => hn huci) hui
      have he10 : evalCNF f (update (update env vi true) vj false) = false := by
        cases h : evalCNF f (update (update env vi true) vj false)
        · rfl
        · exfalso
          rcases (evalClause_iff cj _).mp ((evalCNF_iff f _).mp h cj hcj_mem) with ⟨u, hucj, huv⟩
          have huni : u ≠ vi := fun e => hvi_ncj (e ▸ hucj)
          by_cases huj : u = vj
          · subst huj; simp [update_same] at huv
          · rw [update_other _ huj, update_other _ huni] at huv
            simp [env] at huv
            exact huv.2.elim (fun hn => hn hucj) huj
      refine ⟨env, ⟨true, ?_⟩, ?_⟩
      · rw [hcomm_upd, hcomm_upd, he01, he11]; decide
      · simp only [Bool.not_false]; rw [he10, he11]; decide
  · -- Case `ai = true` (`!ai = false`)
    simp only
    constructor
    · rintro ⟨env, ⟨bj, hdep_i⟩, hdep_j⟩
      simp only [Bool.not_true] at hdep_j
      have ⟨hj0, hj1⟩ := hmon_flip (update env vi false) vj hdep_j
      have ⟨hi0, hi1⟩ := hmon_flip (update env vj bj) vi hdep_i
      have hbj : bj = false := by
        cases bj with
        | false => rfl
        | true =>
          rw [hcomm_upd] at hi0
          rw [hj1] at hi0; cases hi0
      subst hbj
      rw [hcomm_upd] at hi0 hi1
      have hex_c : ∃ c ∈ f, evalClause c (update (update env vi false) vj false) = false := by
        apply Classical.byContradiction
        intro hall
        have ht : evalCNF f (update (update env vi false) vj false) = true := by
          rw [evalCNF_iff]; intro c hc
          cases h : evalClause c (update (update env vi false) vj false)
          · exact (hall ⟨c, hc, h⟩).elim
          · rfl
        rw [ht] at hj0; cases hj0
      rcases hex_c with ⟨c, hc_mem, hc_f⟩
      have hct_j : evalClause c (update (update env vi false) vj true) = true :=
        (evalCNF_iff f _).mp hj1 c hc_mem
      have hct_i : evalClause c (update (update env vi true) vj false) = true :=
        (evalCNF_iff f _).mp hi1 c hc_mem
      have hvj_c : vj ∈ c := by
        rcases (evalClause_iff c _).mp hct_j with ⟨u, hu, huv⟩
        by_cases huj : u = vj
        · exact huj ▸ hu
        · exfalso
          have hu_eq : (update (update env vi false) vj false) u = true := by
            simp [update_other _ huj] at huv ⊢; exact huv
          have := (evalClause_iff c _).mpr ⟨u, hu, hu_eq⟩
          rw [this] at hc_f; cases hc_f
      have hvi_c : vi ∈ c := by
        rcases (evalClause_iff c _).mp hct_i with ⟨u, hu, huv⟩
        by_cases hui : u = vi
        · exact hui ▸ hu
        · exfalso
          have hu_eq : (update (update env vi false) vj false) u = true := by
            by_cases huj : u = vj
            · subst huj; simp [update_same] at huv
            · simp [update_other _ huj, update_other _ hui] at huv ⊢; exact huv
          have := (evalClause_iff c _).mpr ⟨u, hu, hu_eq⟩
          rw [this] at hc_f; cases hc_f
      exact ⟨c, hc_mem, hvi_c, hvj_c⟩
    · rintro ⟨c, hc_mem, hvi_c, hvj_c⟩
      let env : Nat → Bool := fun u => if u ∈ c then false else true
      have he00 : evalCNF f (update (update env vi false) vj false) = false := by
        cases h : evalCNF f (update (update env vi false) vj false)
        · rfl
        · exfalso
          rcases (evalClause_iff c _).mp ((evalCNF_iff f _).mp h c hc_mem) with ⟨u, huc, huv⟩
          by_cases huj : u = vj
          · subst huj; simp [update_same] at huv
          · by_cases hui : u = vi
            · subst hui; simp [update_other _ hne, update_same] at huv
            · simp [update_other _ huj, update_other _ hui, env, huc] at huv
      have he01 : evalCNF f (update (update env vi false) vj true) = true := by
        rw [evalCNF_iff]; intro k hk
        by_cases hkc : k = c
        · subst hkc; exact (evalClause_iff k _).mpr ⟨vj, hvj_c, update_same _ _ _⟩
        · have hnsub := isNormCNF_irredundant hnorm c hc_mem k hk hkc
          have hex : ∃ u ∈ k, u ∉ c := by
            apply Classical.byContradiction
            intro hall
            exact hnsub (fun u hu => Classical.byContradiction (fun hnc => hall ⟨u, hu, hnc⟩))
          rcases hex with ⟨u, huk, hunc⟩
          have huni : u ≠ vi := fun e => hunc (e ▸ hvi_c)
          have hunj : u ≠ vj := fun e => hunc (e ▸ hvj_c)
          exact (evalClause_iff k _).mpr ⟨u, huk, by simp [update_other _ hunj, update_other _ huni, env, hunc]⟩
      have he10 : evalCNF f (update (update env vi true) vj false) = true := by
        rw [evalCNF_iff]; intro k hk
        by_cases hkc : k = c
        · subst hkc
          exact (evalClause_iff k _).mpr ⟨vi, hvi_c, by rw [update_other _ hne, update_same]⟩
        · have hnsub := isNormCNF_irredundant hnorm c hc_mem k hk hkc
          have hex : ∃ u ∈ k, u ∉ c := by
            apply Classical.byContradiction
            intro hall
            exact hnsub (fun u hu => Classical.byContradiction (fun hnc => hall ⟨u, hu, hnc⟩))
          rcases hex with ⟨u, huk, hunc⟩
          have huni : u ≠ vi := fun e => hunc (e ▸ hvi_c)
          have hunj : u ≠ vj := fun e => hunc (e ▸ hvj_c)
          exact (evalClause_iff k _).mpr ⟨u, huk, by simp [update_other _ hunj, update_other _ huni, env, hunc]⟩
      refine ⟨env, ⟨false, ?_⟩, ?_⟩
      · rw [hcomm_upd, hcomm_upd, he00, he10]; decide
      · simp only [Bool.not_true]; rw [he00, he01]; decide

/-! ### Section 4: Round-4 Proposition 1b — Special Case `r = 2` (`F1_XESS_PAIR`) -/

/-- **Round-4 Proposition 1b (Special Case `r = 2`, `F1_XESS_PAIR`).**
    For two distinct fanout-1 variables `(v1, a1)` and `(v2, a2)` in ANY well-formed FC circuit `C`,
    pairwise Cross-Essentiality ALONE (no JNC needed!) guarantees at least `4` deleted gates
    under `(v1 = a1, v2 = a2)` whenever `f|_{v1 = a1, v2 = a2}` is non-constant! -/
theorem f1_xess_pair_lb {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f)
    {v1 v2 : α} {a1 a2 : Bool} {g1 g2 : Nat}
    (hne_v : v1 ≠ v2)
    (hg1 : g1 < C.size) (hfo1 : fanout C (.var v1) = 1)
    (huse1 : (C.gate g1).usesWire (.var v1)) (hctrl1 : (C.gate g1).ctrlOfWire (.var v1) = a1)
    (hg2 : g2 < C.size) (hfo2 : fanout C (.var v2) = 1)
    (huse2 : (C.gate g2).usesWire (.var v2)) (hctrl2 : (C.gate g2).ctrlOfWire (.var v2) = a2)
    (hx12 : DependsOn (restrictFn f v1 a1) v2)
    (hx21 : DependsOn (restrictFn f v2 a2) v1)
    (hnc : NonConst (restrictPartial f (assignPairs [(v1, a1), (v2, a2)]))) :
    4 ≤ countTrue (deadUnder C (assignPairs [(v1, a1), (v2, a2)])) C.size := by
  let σ := assignPairs [(v1, a1), (v2, a2)]
  have hncC : NonConst (restrictPartial C.eval σ) := by rw [hev]; exact hnc
  have hnd : (([(v1, a1), (v2, a2)] : List (α × Bool)).map Prod.fst).Nodup := by simp [hne_v]
  have hσ1 : σ v1 = some a1 := assignPairs_mem hnd (by simp)
  have hσ2 : σ v2 = some a2 := assignPairs_mem hnd (by simp)
  have hcg1 : constUnder C σ g1 = true := constUnder_of_ctrl_var hwf σ hg1 huse1 (by rw [hσ1, hctrl1])
  have hcg2 : constUnder C σ g2 = true := constUnder_of_ctrl_var hwf σ hg2 huse2 (by rw [hσ2, hctrl2])
  have hno_out_v1 : C.out.wire ≠ .var v1 := out_ne_var_of_nonConst hσ1 hncC
  have hno_out_v2 : C.out.wire ≠ .var v2 := out_ne_var_of_nonConst hσ2 hncC
  have hno_out_g1 : C.out.wire ≠ .gate g1 := out_ne_gate_of_nonConst hcg1 hncC
  have hno_out_g2 : C.out.wire ≠ .gate g2 := out_ne_gate_of_nonConst hcg2 hncC
  have honly1 := unique_gate_of_fanout_eq_one hg1 hfo1 huse1
  have honly2 := unique_gate_of_fanout_eq_one hg2 hfo2 huse2
  -- Step 1: `g1 ≠ g2`
  have hne_g : g1 ≠ g2 := by
    intro heq
    rcases hx12 with ⟨env, hne⟩
    apply hne; rw [← hev]; simp only [restrictFn]
    apply eval_eq_of_unique_var_gate_eq hwf honly2 hno_out_v2
    · intro y hy
      by_cases hy1 : y = v1
      · subst hy1; simp [update_same]
      · simp [update_other _ hy1, update_other _ hy]
    · rw [← heq]
      rw [evalGate_eq_ctrlVal_of_var hwf hg1 huse1 hctrl1 _ (update_same _ _ _),
          evalGate_eq_ctrlVal_of_var hwf hg1 huse1 hctrl1 _ (update_same _ _ _)]
  -- Step 2: Each of `g1, g2` has an out-neighbor outside `{g1, g2}`!
  have hex_out1 : ∃ h1, h1 < C.size ∧ h1 ≠ g2 ∧ (C.gate h1).usesWire (.gate g1) := by
    apply Classical.byContradiction
    intro hno
    have honly_g1 : ∀ u < C.size, (C.gate u).usesWire (.gate g1) → u = g2 := by
      intro u hu hu_use
      exact Classical.byContradiction fun hne => hno ⟨u, hu, hne, hu_use⟩
    rcases hx21 with ⟨env, hne⟩
    apply hne; rw [← hev]; simp only [restrictFn]
    apply eval_eq_of_two_step_eq hwf honly1 honly_g1 hno_out_v1 hno_out_g1
    · intro y hy
      by_cases hy2 : y = v2
      · subst hy2; simp [update_same]
      · simp [update_other _ hy2, update_other _ hy]
    · rw [evalGate_eq_ctrlVal_of_var hwf hg2 huse2 hctrl2 _ (update_same _ _ _),
          evalGate_eq_ctrlVal_of_var hwf hg2 huse2 hctrl2 _ (update_same _ _ _)]
  have hex_out2 : ∃ h2, h2 < C.size ∧ h2 ≠ g1 ∧ (C.gate h2).usesWire (.gate g2) := by
    apply Classical.byContradiction
    intro hno
    have honly_g2 : ∀ u < C.size, (C.gate u).usesWire (.gate g2) → u = g1 := by
      intro u hu hu_use
      exact Classical.byContradiction fun hne => hno ⟨u, hu, hne, hu_use⟩
    rcases hx12 with ⟨env, hne⟩
    apply hne; rw [← hev]; simp only [restrictFn]
    apply eval_eq_of_two_step_eq hwf honly2 honly_g2 hno_out_v2 hno_out_g2
    · intro y hy
      by_cases hy1 : y = v1
      · subst hy1; simp [update_same]
      · simp [update_other _ hy1, update_other _ hy]
    · rw [evalGate_eq_ctrlVal_of_var hwf hg1 huse1 hctrl1 _ (update_same _ _ _),
          evalGate_eq_ctrlVal_of_var hwf hg1 huse1 hctrl1 _ (update_same _ _ _)]
  have hdead_of_use : ∀ u < C.size, ((C.gate u).usesWire (.gate g1) ∨ (C.gate u).usesWire (.gate g2)) →
      deadUnder C σ u = true := by
    intro u _ hu
    cases hcu : constUnder C σ u
    · simp only [deadUnder, frontierUnder, hcu, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
      rcases hu with (hl | hr) | (hl | hr)
      · left; simp [hl, wireConstUnder, hg1, hcg1]
      · right; simp [hr, wireConstUnder, hg1, hcg1]
      · left; simp [hl, wireConstUnder, hg2, hcg2]
      · right; simp [hr, wireConstUnder, hg2, hcg2]
    · simp [deadUnder, hcu]
  have hfour : ∀ (u1 u2 u3 u4 : Nat),
      u1 < C.size → u2 < C.size → u3 < C.size → u4 < C.size →
      u1 ≠ u2 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 → u3 ≠ u4 →
      deadUnder C σ u1 = true → deadUnder C σ u2 = true →
      deadUnder C σ u3 = true → deadUnder C σ u4 = true →
      4 ≤ countTrue (deadUnder C σ) C.size := by
    intro u1 u2 u3 u4 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 d1 d2 d3 d4
    let L := [u1, u2, u3, u4]
    have hndL : L.Nodup := by simp [L, h12, h13, h14, h23, h24, h34]
    have hltL : ∀ x ∈ L, x < C.size := by
      intro x hx; simp [L] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hsub : ∀ u < C.size, decide (u ∈ L) = true → deadUnder C σ u = true := by
      intro u _ hu; rw [decide_eq_true_eq] at hu
      simp [L] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hle := countTrue_mono (P := fun u => decide (u ∈ L)) (Q := deadUnder C σ) (n := C.size) hsub
    rw [r34_countTrue_mem_nodup L C.size hndL hltL] at hle
    exact hle
  rcases hex_out1 with ⟨h1, hh1, hh1_ne2, hh1_use⟩
  rcases hex_out2 with ⟨h2, hh2, hh2_ne1, hh2_use⟩
  have h1_gt : g1 < h1 := by
    have ⟨hl, hr⟩ := hwf.1 h1 hh1
    rcases hh1_use with hl' | hr'
    · rw [hl'] at hl; exact hl
    · rw [hr'] at hr; exact hr
  have h2_gt : g2 < h2 := by
    have ⟨hl, hr⟩ := hwf.1 h2 hh2
    rcases hh2_use with hl' | hr'
    · rw [hl'] at hl; exact hl
    · rw [hr'] at hr; exact hr
  by_cases h12 : h1 = h2
  · subst h12
    -- Shared outside child `h := h1`: check if there is ANY other outside child `h'` of `g1` or `g2`
    by_cases hex_other : ∃ h', h' < C.size ∧ h' ≠ g1 ∧ h' ≠ g2 ∧ h' ≠ h1 ∧
        ((C.gate h').usesWire (.gate g1) ∨ (C.gate h').usesWire (.gate g2))
    · rcases hex_other with ⟨h', hh', h'1, h'2, h'h, h'use⟩
      exact hfour g1 g2 h1 h' hg1 hg2 hh1 hh' hne_g (by omega) (Ne.symm h'1)
        (by omega) (Ne.symm h'2) (Ne.symm h'h)
        (by simp [deadUnder, hcg1]) (by simp [deadUnder, hcg2])
        (hdead_of_use h1 hh1 (Or.inl hh1_use)) (hdead_of_use h' hh' h'use)
    · -- Both inputs of `h1` are `{g1, g2}`, so `constUnder C σ h1 = true`!
      have hch1 : constUnder C σ h1 = true := by
        rw [constUnder_iff]
        rcases (constUnder_iff C σ g1).mp hcg1 with ⟨b1, hb1⟩
        rcases (constUnder_iff C σ g2).mp hcg2 with ⟨b2, hb2⟩
        have hlr : ((C.gate h1).lhs.wire = .gate g1 ∧ (C.gate h1).rhs.wire = .gate g2) ∨
                   ((C.gate h1).lhs.wire = .gate g2 ∧ (C.gate h1).rhs.wire = .gate g1) := by
          rcases hh1_use with hl1 | hr1 <;> rcases hh2_use with hl2 | hr2
          · rw [hl1] at hl2; exact (hne_g (Wire.gate.inj hl2)).elim
          · exact Or.inl ⟨hl1, hr2⟩
          · exact Or.inr ⟨hl2, hr1⟩
          · rw [hr1] at hr2; exact (hne_g (Wire.gate.inj hr2)).elim
        rcases hlr with ⟨hl1, hr2⟩ | ⟨hl2, hr1⟩
        · refine ⟨(C.gate h1).op.eval (xor b1 (C.gate h1).lhs.neg) (xor b2 (C.gate h1).rhs.neg), fun env => ?_⟩
          rw [Circuit.evalGate_eq hwf _ hh1]
          simp only [Circuit.evalLit, hl1, hr2, Circuit.evalWire, hb1 env, hb2 env]
        · refine ⟨(C.gate h1).op.eval (xor b2 (C.gate h1).lhs.neg) (xor b1 (C.gate h1).rhs.neg), fun env => ?_⟩
          rw [Circuit.evalGate_eq hwf _ hh1]
          simp only [Circuit.evalLit, hl2, hr1, Circuit.evalWire, hb1 env, hb2 env]
      have hno_out_h1 : C.out.wire ≠ .gate h1 := out_ne_gate_of_nonConst hch1 hncC
      -- Must have a 4th gate `q` using `.gate h1` (else the larger of `g1, g2` can never reach `C.out`!)
      have hex_q : ∃ q, q < C.size ∧ (C.gate q).usesWire (.gate h1) := by
        apply Classical.byContradiction
        intro hnoq
        -- Pick the larger of `g1, g2`: it CANNOT feed the smaller, so its ONLY user in `C` is `h1`!
        have hkill : ∀ {va : α} {ga gb : Nat},
            ga < C.size → gb < ga →
            (∀ u < C.size, (C.gate u).usesWire (.var va) → u = ga) →
            (∀ u < C.size, u ≠ ga → u ≠ gb → u ≠ h1 → ¬ (C.gate u).usesWire (.gate ga)) →
            C.out.wire ≠ .var va → C.out.wire ≠ .gate ga →
            ¬ DependsOn C.eval va := by
          intro va ga gb _ hlt honly_va hno_other hno_ov hno_og ⟨env, hne⟩
          have honly_ga : ∀ u < C.size, (C.gate u).usesWire (.gate ga) → u = h1 := by
            intro u hu hu_use
            apply Classical.byContradiction
            intro huh
            have huga : u ≠ ga := by
              have ⟨hl, hr⟩ := hwf.1 u hu
              rcases hu_use with hl' | hr'
              · rw [hl'] at hl; change ga < u at hl; omega
              · rw [hr'] at hr; change ga < u at hr; omega
            have hugb : u ≠ gb := by
              have ⟨hl, hr⟩ := hwf.1 u hu
              rcases hu_use with hl' | hr'
              · rw [hl'] at hl; change ga < u at hl; omega
              · rw [hr'] at hr; change ga < u at hr; omega
            exact hno_other u hu huga hugb huh hu_use
          have hgate_eq : ∀ u < C.size, u ≠ ga → u ≠ h1 →
              C.evalGate (update env va false) u = C.evalGate (update env va true) u := by
            intro u
            induction u using Nat.strongRecOn with
            | _ u ih =>
              intro hu huga huh1
              rw [Circuit.evalGate_eq hwf _ hu, Circuit.evalGate_eq hwf _ hu]
              have ⟨hl, hr⟩ := hwf.1 u hu
              have hnv : ¬ (C.gate u).usesWire (.var va) := fun hm => huga (honly_va u hu hm)
              have hng : ¬ (C.gate u).usesWire (.gate ga) := fun hm => huh1 (honly_ga u hu hm)
              have hnh : ¬ (C.gate u).usesWire (.gate h1) := fun hm => hnoq ⟨u, hu, hm⟩
              have hW : ∀ w : Wire α, w.lt u → w ≠ .var va → w ≠ .gate ga → w ≠ .gate h1 →
                  C.evalWire (update env va false) w = C.evalWire (update env va true) w := by
                intro w hw h1' h2' h3'
                cases w with
                | const _ => rfl
                | var y =>
                  have hyv : y ≠ va := fun e => h1' (by rw [e])
                  simp [Circuit.evalWire, update_other env hyv]
                | gate j =>
                  have hj1 : j ≠ ga := fun e => h2' (by rw [e])
                  have hj2 : j ≠ h1 := fun e => h3' (by rw [e])
                  exact ih j hw (Nat.lt_trans hw hu) hj1 hj2
              simp only [Circuit.evalLit,
                hW _ hl (fun hm => hnv (Or.inl hm)) (fun hm => hng (Or.inl hm)) (fun hm => hnh (Or.inl hm)),
                hW _ hr (fun hm => hnv (Or.inr hm)) (fun hm => hng (Or.inr hm)) (fun hm => hnh (Or.inr hm))]
          apply hne
          simp only [Circuit.eval, Circuit.evalLit]
          have hwf2 := hwf.2
          cases ho : C.out.wire with
          | const _ => rfl
          | var y =>
            have hyv : y ≠ va := fun e => hno_ov (by rw [ho, e])
            simp [Circuit.evalWire, update_other env hyv]
          | gate j =>
            rw [ho] at hwf2
            have hj1 : j ≠ ga := fun e => hno_og (by rw [ho, e])
            have hj2 : j ≠ h1 := fun e => hno_out_h1 (by rw [ho, e])
            simp only [Circuit.evalWire, hgate_eq j hwf2 hj1 hj2]
        by_cases hlt : g1 < g2
        · have hdep2 : DependsOn C.eval v2 := by
            rcases hx12 with ⟨env, hne⟩
            refine ⟨update env v1 a1, ?_⟩
            rw [hev]
            have hsw : ∀ b, update (update env v1 a1) v2 b = update (update env v2 b) v1 a1 := by
              intro b; funext y
              by_cases hy2 : y = v2
              · subst hy2; simp [update_same, update_other _ (Ne.symm hne_v)]
              · by_cases hy1 : y = v1
                · subst hy1; simp [update_same, update_other _ hne_v]
                · simp [update_other _ hy2, update_other _ hy1]
            rw [hsw false, hsw true]; exact hne
          exact hkill hg2 hlt honly2
            (fun u hu hu2 hu1 huh hu_use => hex_other ⟨u, hu, hu1, hu2, huh, Or.inr hu_use⟩)
            hno_out_v2 hno_out_g2 hdep2
        · have hlt' : g2 < g1 := by omega
          have hdep1 : DependsOn C.eval v1 := by
            rcases hx21 with ⟨env, hne⟩
            refine ⟨update env v2 a2, ?_⟩
            rw [hev]
            have hsw : ∀ b, update (update env v2 a2) v1 b = update (update env v1 b) v2 a2 := by
              intro b; funext y
              by_cases hy1 : y = v1
              · subst hy1; simp [update_same, update_other _ hne_v]
              · by_cases hy2 : y = v2
                · subst hy2; simp [update_same, update_other _ (Ne.symm hne_v)]
                · simp [update_other _ hy1, update_other _ hy2]
            rw [hsw false, hsw true]; exact hne
          exact hkill hg1 hlt' honly1
            (fun u hu hu1 hu2 huh hu_use => hex_other ⟨u, hu, hu1, hu2, huh, Or.inl hu_use⟩)
            hno_out_v1 hno_out_g1 hdep1
      rcases hex_q with ⟨q, hq, hq_use⟩
      have hq_gt : h1 < q := by
        have ⟨hl, hr⟩ := hwf.1 q hq
        rcases hq_use with hl' | hr'
        · rw [hl'] at hl; exact hl
        · rw [hr'] at hr; exact hr
      have hdq : deadUnder C σ q = true := by
        cases hcq : constUnder C σ q
        · simp only [deadUnder, frontierUnder, hcq, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
          rcases hq_use with hl | hr
          · left; simp [hl, wireConstUnder, hh1, hch1]
          · right; simp [hr, wireConstUnder, hh1, hch1]
        · simp [deadUnder, hcq]
      exact hfour g1 g2 h1 q hg1 hg2 hh1 hq hne_g (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [deadUnder, hcg1]) (by simp [deadUnder, hcg2]) (by simp [deadUnder, hch1]) hdq
  · -- Distinct outside children `h1 ≠ h2`: `{g1, g2, h1, h2}` gives 4 dead gates!
    exact hfour g1 g2 h1 h2 hg1 hg2 hh1 hh2 hne_g (by omega) (Ne.symm hh2_ne1)
      (Ne.symm hh1_ne2) (by omega) h12
      (by simp [deadUnder, hcg1]) (by simp [deadUnder, hcg2])
      (hdead_of_use h1 hh1 (Or.inl hh1_use)) (hdead_of_use h2 hh2 (Or.inr hh2_use))

/-- Compression corollary of `f1_xess_pair_lb`:
    if `FcLB (restrictPartial f (assignPairs [(v1, a1), (v2, a2)])) m`, then `m + 4 ≤ C.size`. -/
theorem f1_xess_pair_fcLB {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f)
    {v1 v2 : α} {a1 a2 : Bool} {g1 g2 : Nat}
    (hne_v : v1 ≠ v2)
    (hg1 : g1 < C.size) (hfo1 : fanout C (.var v1) = 1)
    (huse1 : (C.gate g1).usesWire (.var v1)) (hctrl1 : (C.gate g1).ctrlOfWire (.var v1) = a1)
    (hg2 : g2 < C.size) (hfo2 : fanout C (.var v2) = 1)
    (huse2 : (C.gate g2).usesWire (.var v2)) (hctrl2 : (C.gate g2).ctrlOfWire (.var v2) = a2)
    (hx12 : DependsOn (restrictFn f v1 a1) v2)
    (hx21 : DependsOn (restrictFn f v2 a2) v1)
    (hnc : NonConst (restrictPartial f (assignPairs [(v1, a1), (v2, a2)])))
    {m : Nat} (hlb : FcLB (restrictPartial f (assignPairs [(v1, a1), (v2, a2)])) m) :
    m + 4 ≤ C.size := by
  have h1 := f1_xess_pair_lb hwf hev hne_v hg1 hfo1 huse1 hctrl1 hg2 hfo2 huse2 hctrl2 hx12 hx21 hnc
  have h2 := deadUnder_le_deletedUnder C (assignPairs [(v1, a1), (v2, a2)])
  have h3 := deletedUnder_lb hwf hev (assignPairs [(v1, a1), (v2, a2)]) hlb
  omega

end FcKernel
