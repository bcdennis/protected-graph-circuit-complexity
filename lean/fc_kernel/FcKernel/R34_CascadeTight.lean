/-
  FcKernel/R34_CascadeTight.lean
  Constructive Anti-Orphaning Layered DAG Family for Round-3 Result 1 (ALL r ≥ 1):
    - `cascadeTightCircuit r` achieves exact `max_i |D(ρ_i)| = 2` and `|D(ρ_all)| = F(r)`.
    - `fanout1_cascade_threshold_tight`: Full kernel proof for ALL `r ≥ 1`.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.R34_CascadeThreshold

namespace FcKernel

open Classical

/-- Layer gate for indices `i < 3 * m` (shared by both even `2*m` and odd `2*m + 1` constructions):
    - `3*t`     (`g_{2t}`):   `v_{2t}   ∧ (if t = 0 then w_a else gate (3*t - 1))`
    - `3*t + 1` (`g_{2t+1}`): `v_{2t+1} ∧ (if t = 0 then w_b else gate (3*t - 1))`
    - `3*t + 2` (`q_t`):      `gate (3*t) ∨ gate (3*t + 1)` -/
def cascadeLayerGate (r i : Nat) : Gate Nat :=
  let t := i / 3
  let rem := i % 3
  if rem = 0 then
    ⟨.and, Lit.var (2 * t), if i < 3 then Lit.var r else Lit.gate (3 * t - 1)⟩
  else if rem = 1 then
    ⟨.and, Lit.var (2 * t + 1), if i < 3 then Lit.var (r + 1) else Lit.gate (3 * t - 1)⟩
  else
    ⟨.or, Lit.gate (3 * t), Lit.gate (3 * t + 1)⟩

/-- Explicit topologically ordered monotone anti-orphaning DAG achieving
    `max_i |D(ρ_i)| = 2` and `|D(ρ_all)| = F(r)` for EVERY `r ≥ 1`. -/
def cascadeTightCircuit (r : Nat) : Circuit Nat :=
  if r ≤ 1 then
    { size := 2
      gate := fun i =>
        if i = 0 then ⟨.and, Lit.var 0, Lit.var r⟩
        else ⟨.or, Lit.gate 0, Lit.var (r + 2)⟩
      out := Lit.gate 1 }
  else if r % 2 = 0 then
    let m := r / 2
    { size := 3 * m + 1
      gate := fun i =>
        if i < 3 * m then cascadeLayerGate r i
        else ⟨.or, Lit.gate (3 * m - 1), Lit.var (r + 2)⟩
      out := Lit.gate (3 * m) }
  else
    let m := r / 2
    { size := 3 * m + 4
      gate := fun i =>
        if i < 3 * m then cascadeLayerGate r i
        else if i = 3 * m then ⟨.and, Lit.var (2 * m), Lit.var (r + 4)⟩
        else if i = 3 * m + 1 then ⟨.or, Lit.gate (3 * m - 1), Lit.var (r + 2)⟩
        else if i = 3 * m + 2 then ⟨.or, Lit.gate (3 * m), Lit.var (r + 3)⟩
        else ⟨.and, Lit.gate (3 * m + 1), Lit.gate (3 * m + 2)⟩
      out := Lit.gate (3 * m + 3) }

/-- Gate index `g_idx` receiving fanout-1 variable `idx < r` in `cascadeTightCircuit r`. -/
def cascadeTightGateIdx (r idx : Nat) : Nat :=
  if r ≤ 1 then 0
  else if r % 2 = 0 then 3 * (idx / 2) + (idx % 2)
  else if idx < 2 * (r / 2) then 3 * (idx / 2) + (idx % 2)
  else 3 * (r / 2)

/-- Unique child `h_idx` of `g_idx` in `cascadeTightCircuit r`. -/
def cascadeTightChildIdx (r idx : Nat) : Nat :=
  if r ≤ 1 then 1
  else if r % 2 = 0 then 3 * (idx / 2) + 2
  else if idx < 2 * (r / 2) then 3 * (idx / 2) + 2
  else 3 * (r / 2) + 2

private theorem cascadeLayerGate_lt (r i : Nat) : (cascadeLayerGate r i).lt i := by
  unfold cascadeLayerGate
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3
    · simp [h3, Gate.lt, Lit.var, Wire.lt]
    · simp [h3, Gate.lt, Lit.var, Lit.gate, Wire.lt]; omega
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3
      · simp [h3, Gate.lt, Lit.var, Wire.lt]
      · simp [h3, Gate.lt, Lit.var, Lit.gate, Wire.lt]; omega
    · simp only [hr1, ite_false]
      simp [Gate.lt, Lit.gate, Wire.lt]; omega

private theorem cascadeLayerGate_mon (r i : Nat) :
    (cascadeLayerGate r i).lhs.neg = false ∧ (cascadeLayerGate r i).rhs.neg = false := by
  unfold cascadeLayerGate
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]
    · simp [hr1, Lit.gate]

private theorem cascadeLayerGate_distinct (r i : Nat) (hi : i < 3 * (r / 2)) :
    (cascadeLayerGate r i).lhs.wire ≠ (cascadeLayerGate r i).rhs.wire := by
  unfold cascadeLayerGate
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]; omega
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]; omega
    · simp [hr1, Lit.gate]

private theorem cascadeLayerGate_no_const (r i : Nat) (b : Bool) :
    (cascadeLayerGate r i).lhs.wire ≠ .const b ∧ (cascadeLayerGate r i).rhs.wire ≠ .const b := by
  unfold cascadeLayerGate
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate]
    · simp [hr1, Lit.gate]

private theorem cascadeLayerGate_usesVar_iff {r i idx : Nat} (hi : i < 3 * (r / 2)) (hidx : idx < r) :
    (cascadeLayerGate r i).usesWire (.var idx) ↔
      idx < 2 * (r / 2) ∧ i = 3 * (idx / 2) + (idx % 2) := by
  unfold cascadeLayerGate Gate.usesWire
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate] <;> omega
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate] <;> omega
    · simp [hr1, Lit.gate]; omega

private theorem cascadeLayerGate_usesGate_g_iff {r i g : Nat}
    (hg : g % 3 ≠ 2) :
    (cascadeLayerGate r i).usesWire (.gate g) ↔
      i % 3 = 2 ∧ i / 3 = g / 3 := by
  unfold cascadeLayerGate Gate.usesWire
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate] <;> omega
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      by_cases h3 : i < 3 <;> simp [h3, Lit.var, Lit.gate] <;> omega
    · simp only [hr1, ite_false, Lit.gate, Wire.gate.injEq]
      constructor
      · rintro (h | h) <;> omega
      · rintro ⟨_, hd⟩
        by_cases hm0 : g % 3 = 0
        · left; omega
        · right; omega

theorem cascadeTightCircuit_wf {r : Nat} (_hr : 1 ≤ r) : (cascadeTightCircuit r).WellFormed := by
  unfold cascadeTightCircuit
  by_cases h1 : r ≤ 1
  · simp only [h1, ite_true]
    refine ⟨fun i hi => ?_, by simp [Lit.gate, Wire.lt]⟩
    by_cases h0 : i = 0
    · subst h0; simp [Gate.lt, Lit.var, Wire.lt]
    · simp [h0, Gate.lt, Lit.gate, Lit.var, Wire.lt]; omega
  · simp only [h1, ite_false]
    by_cases hev : r % 2 = 0
    · simp only [hev, ite_true]
      refine ⟨fun i hi => ?_, by simp [Lit.gate, Wire.lt]⟩
      dsimp only at hi
      by_cases hlt : i < 3 * (r / 2)
      · simp only [hlt, ite_true]; exact cascadeLayerGate_lt r i
      · simp [hlt, Gate.lt, Lit.gate, Lit.var, Wire.lt]; omega
    · simp only [hev, ite_false]
      refine ⟨fun i hi => ?_, by simp [Lit.gate, Wire.lt]⟩
      dsimp only at hi
      by_cases hlt : i < 3 * (r / 2)
      · simp only [hlt, ite_true]; exact cascadeLayerGate_lt r i
      · simp only [hlt, ite_false]
        by_cases h0 : i = 3 * (r / 2)
        · simp [h0, Gate.lt, Lit.var, Wire.lt]
        · simp only [h0, ite_false]
          by_cases h1' : i = 3 * (r / 2) + 1
          · simp [h1', Gate.lt, Lit.gate, Lit.var, Wire.lt]; omega
          · simp only [h1', ite_false]
            by_cases h2' : i = 3 * (r / 2) + 2
            · simp [h2', Gate.lt, Lit.gate, Lit.var, Wire.lt]
            · simp only [h2', ite_false]
              have h3' : i = 3 * (r / 2) + 3 := by omega
              subst h3'; simp [Gate.lt, Lit.gate, Wire.lt]

theorem cascadeTightCircuit_mon {r : Nat} (_hr : 1 ≤ r) : (cascadeTightCircuit r).IsMonotone := by
  unfold cascadeTightCircuit
  by_cases h1 : r ≤ 1
  · simp only [h1, ite_true]
    refine ⟨fun i _ => ?_, rfl⟩
    by_cases h0 : i = 0 <;> simp [h0, Lit.var, Lit.gate]
  · simp only [h1, ite_false]
    by_cases hev : r % 2 = 0
    · simp only [hev, ite_true]
      refine ⟨fun i _ => ?_, rfl⟩
      by_cases hlt : i < 3 * (r / 2)
      · simp only [hlt, ite_true]; exact cascadeLayerGate_mon r i
      · simp [hlt, Lit.gate, Lit.var]
    · simp only [hev, ite_false]
      refine ⟨fun i _ => ?_, rfl⟩
      by_cases hlt : i < 3 * (r / 2)
      · simp only [hlt, ite_true]; exact cascadeLayerGate_mon r i
      · simp only [hlt, ite_false]
        by_cases h0 : i = 3 * (r / 2)
        · simp [h0, Lit.var]
        · simp only [h0, ite_false]
          by_cases h1' : i = 3 * (r / 2) + 1
          · simp [h1', Lit.gate, Lit.var]
          · simp only [h1', ite_false]
            by_cases h2' : i = 3 * (r / 2) + 2 <;> simp [h2', Lit.gate, Lit.var]

theorem cascadeTightCircuit_clean {r : Nat} (hr : 1 ≤ r) : (cascadeTightCircuit r).IsClean := by
  refine ⟨cascadeTightCircuit_wf hr, ?_, ?_, ?_⟩
  · intro i hi
    unfold cascadeTightCircuit at hi ⊢
    by_cases h1 : r ≤ 1
    · simp only [h1, ite_true] at hi ⊢
      by_cases h0 : i = 0
      · simp [h0, Lit.var]; omega
      · simp [h0, Lit.gate, Lit.var]
    · simp only [h1, ite_false] at hi ⊢
      by_cases hev : r % 2 = 0
      · simp only [hev, ite_true] at hi ⊢
        by_cases hlt : i < 3 * (r / 2)
        · simp only [hlt, ite_true]; exact cascadeLayerGate_distinct r i hlt
        · simp [hlt, Lit.gate, Lit.var]
      · simp only [hev, ite_false] at hi ⊢
        by_cases hlt : i < 3 * (r / 2)
        · simp only [hlt, ite_true]; exact cascadeLayerGate_distinct r i hlt
        · simp only [hlt, ite_false]
          by_cases h0 : i = 3 * (r / 2)
          · simp [h0, Lit.var]; omega
          · simp only [h0, ite_false]
            by_cases h1' : i = 3 * (r / 2) + 1
            · simp [h1', Lit.gate, Lit.var]
            · simp only [h1', ite_false]
              by_cases h2' : i = 3 * (r / 2) + 2 <;> simp [h2', Lit.gate, Lit.var]
  · intro i hi b
    unfold cascadeTightCircuit at hi ⊢
    by_cases h1 : r ≤ 1
    · simp only [h1, ite_true]; by_cases h0 : i = 0 <;> simp [h0, Lit.var, Lit.gate]
    · simp only [h1, ite_false]
      by_cases hev : r % 2 = 0
      · simp only [hev, ite_true]
        by_cases hlt : i < 3 * (r / 2)
        · simp only [hlt, ite_true]; exact cascadeLayerGate_no_const r i b
        · simp [hlt, Lit.gate, Lit.var]
      · simp only [hev, ite_false]
        by_cases hlt : i < 3 * (r / 2)
        · simp only [hlt, ite_true]; exact cascadeLayerGate_no_const r i b
        · simp only [hlt, ite_false]
          by_cases h0 : i = 3 * (r / 2)
          · simp [h0, Lit.var]
          · simp only [h0, ite_false]
            by_cases h1' : i = 3 * (r / 2) + 1
            · simp [h1', Lit.gate, Lit.var]
            · simp only [h1', ite_false]
              by_cases h2' : i = 3 * (r / 2) + 2 <;> simp [h2', Lit.gate, Lit.var]
  · intro i hi
    unfold cascadeTightCircuit at hi ⊢
    by_cases h1 : r ≤ 1
    · simp only [h1, ite_true] at hi ⊢
      by_cases h0 : i = 0
      · subst h0; right; exact ⟨1, by omega, by omega, Or.inl rfl⟩
      · left
        have hi1 : i = 1 := by omega
        subst hi1; rfl
    · simp only [h1, ite_false] at hi ⊢
      by_cases hev : r % 2 = 0
      · simp only [hev, ite_true] at hi ⊢
        by_cases htop : i = 3 * (r / 2)
        · subst htop; left; rfl
        · right
          by_cases hr0 : i % 3 = 0
          · refine ⟨i + 2, by omega, by omega, Or.inl ?_⟩
            simp [show i + 2 < 3 * (r / 2) by omega, cascadeLayerGate,
                  show ¬ ((i + 2) % 3 = 0) by omega, show ¬ ((i + 2) % 3 = 1) by omega,
                  show (i + 2) / 3 = i / 3 by omega, show 3 * (i / 3) = i by omega, Lit.gate]
          · by_cases hr1 : i % 3 = 1
            · refine ⟨i + 1, by omega, by omega, Or.inr ?_⟩
              simp [show i + 1 < 3 * (r / 2) by omega, cascadeLayerGate,
                    show ¬ ((i + 1) % 3 = 0) by omega, show ¬ ((i + 1) % 3 = 1) by omega,
                    show (i + 1) / 3 = i / 3 by omega, show 3 * (i / 3) + 1 = i by omega, Lit.gate]
            · by_cases hlast : i = 3 * (r / 2) - 1
              · subst hlast
                refine ⟨3 * (r / 2), by omega, by omega, Or.inl ?_⟩
                simp [Lit.gate]
              · refine ⟨i + 1, by omega, by omega, Or.inr ?_⟩
                simp [show i + 1 < 3 * (r / 2) by omega, cascadeLayerGate,
                      show (i + 1) % 3 = 0 by omega, show ¬ (i + 1 < 3) by omega,
                      show 3 * ((i + 1) / 3) - 1 = i by omega, Lit.gate]
      · simp only [hev, ite_false] at hi ⊢
        by_cases htop : i = 3 * (r / 2) + 3
        · subst htop; left; rfl
        · right
          by_cases hlt : i < 3 * (r / 2)
          · by_cases hr0 : i % 3 = 0
            · refine ⟨i + 2, by omega, by omega, Or.inl ?_⟩
              simp [show i + 2 < 3 * (r / 2) by omega, cascadeLayerGate,
                    show ¬ ((i + 2) % 3 = 0) by omega, show ¬ ((i + 2) % 3 = 1) by omega,
                    show (i + 2) / 3 = i / 3 by omega, show 3 * (i / 3) = i by omega, Lit.gate]
            · by_cases hr1 : i % 3 = 1
              · refine ⟨i + 1, by omega, by omega, Or.inr ?_⟩
                simp [show i + 1 < 3 * (r / 2) by omega, cascadeLayerGate,
                      show ¬ ((i + 1) % 3 = 0) by omega, show ¬ ((i + 1) % 3 = 1) by omega,
                      show (i + 1) / 3 = i / 3 by omega, show 3 * (i / 3) + 1 = i by omega, Lit.gate]
              · by_cases hlast : i = 3 * (r / 2) - 1
                · subst hlast
                  refine ⟨3 * (r / 2) + 1, by omega, by omega, Or.inl ?_⟩
                  simp [show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega, Lit.gate]
                · refine ⟨i + 1, by omega, by omega, Or.inr ?_⟩
                  simp [show i + 1 < 3 * (r / 2) by omega, cascadeLayerGate,
                        show (i + 1) % 3 = 0 by omega, show ¬ (i + 1 < 3) by omega,
                        show 3 * ((i + 1) / 3) - 1 = i by omega, Lit.gate]
          · by_cases h0 : i = 3 * (r / 2)
            · subst h0
              refine ⟨3 * (r / 2) + 2, by omega, by omega, Or.inl ?_⟩
              simp [show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega, Lit.gate]
            · by_cases h1' : i = 3 * (r / 2) + 1
              · subst h1'
                refine ⟨3 * (r / 2) + 3, by omega, by omega, Or.inl ?_⟩
                simp [show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega, Lit.gate]
              · have h2' : i = 3 * (r / 2) + 2 := by omega
                subst h2'
                refine ⟨3 * (r / 2) + 3, by omega, by omega, Or.inr ?_⟩
                simp [show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega, Lit.gate]

theorem cascadeTightCircuit_evalGate_constEnv {r : Nat} (hr : 1 ≤ r) (b : Bool) (i : Nat)
    (hi : i < (cascadeTightCircuit r).size) :
    (cascadeTightCircuit r).evalGate (fun _ => b) i = b := by
  have hwf := cascadeTightCircuit_wf hr
  have hmon := cascadeTightCircuit_mon hr
  have hcl := cascadeTightCircuit_clean hr
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq hwf _ hi]
    have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
    have ⟨hln, hrn⟩ := hmon.1 i hi
    have hL : ∀ l : Lit Nat, l.wire.lt i → l.neg = false → (∀ c, l.wire ≠ .const c) →
        (cascadeTightCircuit r).evalLit (fun _ => b) l = b := by
      intro l hlt hneg hnc
      simp only [Circuit.evalLit, hneg, Bool.xor_false]
      cases hw : l.wire with
      | const c => exact (hnc c hw).elim
      | var _ => rfl
      | gate j =>
        rw [hw] at hlt
        exact ih j hlt (Nat.lt_trans hlt hi)
    rw [hL _ hl_lt hln (fun c => (hcl.2.2.1 i hi c).1),
        hL _ hr_lt hrn (fun c => (hcl.2.2.1 i hi c).2)]
    cases ((cascadeTightCircuit r).gate i).op <;> cases b <;> rfl

/-- Helper: evaluate a `cascadeLayerGate` in any circuit `C` whose gate `i` equals `cascadeLayerGate r i`. -/
private theorem evalGate_layer_oneFalse {C : Circuit Nat} {r idx : Nat}
    (hwf : C.WellFormed) (_hr : 1 ≤ r) (h1 : ¬ r ≤ 1) (hidx : idx < r)
    (i : Nat) (hi : i < C.size) (hlt : i < 3 * (r / 2))
    (hgate : C.gate i = cascadeLayerGate r i)
    (ih : ∀ m < i, m < C.size →
      C.evalGate (update (fun _ => true) idx false) m = if m = cascadeTightGateIdx r idx then false else true) :
    C.evalGate (update (fun _ => true) idx false) i =
      if i = cascadeTightGateIdx r idx then false else true := by
  let env := update (fun _ => true) idx false
  have hmod2 : cascadeTightGateIdx r idx % 3 ≠ 2 := by
    unfold cascadeTightGateIdx
    simp only [h1, ite_false]
    split
    · omega
    · split <;> omega
  have hgi_iff : ∀ k, k < 2 * (r / 2) →
      (k = idx ↔ 3 * (k / 2) + k % 2 = cascadeTightGateIdx r idx) := by
    intro k hk
    unfold cascadeTightGateIdx
    simp only [h1, ite_false]
    split
    · omega
    · split <;> omega
  rw [Circuit.evalGate_eq hwf env hi, hgate]
  unfold cascadeLayerGate
  by_cases hr0 : i % 3 = 0
  · simp only [hr0, ite_true]
    have hprev : C.evalLit env (if i < 3 then Lit.var r else Lit.gate (3 * (i / 3) - 1)) = true := by
      by_cases h3 : i < 3
      · simp [h3, Circuit.evalLit, Circuit.evalWire, Lit.var, env, update, show r ≠ idx by omega]
      · simp only [h3, ite_false, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
        rw [ih (3 * (i / 3) - 1) (by omega) (by omega)]
        have hne : 3 * (i / 3) - 1 ≠ cascadeTightGateIdx r idx := by omega
        simp [hne]
    rw [hprev]
    simp only [GateOp.eval, Bool.and_true, Circuit.evalLit, Circuit.evalWire, Lit.var,
               Bool.xor_false, env, update]
    have heq : (2 * (i / 3) = idx) ↔ (i = cascadeTightGateIdx r idx) := by
      have h := hgi_iff (2 * (i / 3)) (by omega)
      have hi_eq : 3 * (2 * (i / 3) / 2) + (2 * (i / 3)) % 2 = i := by omega
      rw [hi_eq] at h; exact h
    by_cases h : i = cascadeTightGateIdx r idx
    · have hx : 2 * (i / 3) = idx := heq.mpr h
      rw [hx]; simp [h]
    · have h' : 2 * (i / 3) ≠ idx := fun e => h (heq.mp e)
      simp [h', h]
  · simp only [hr0, ite_false]
    by_cases hr1 : i % 3 = 1
    · simp only [hr1, ite_true]
      have hprev : C.evalLit env (if i < 3 then Lit.var (r + 1) else Lit.gate (3 * (i / 3) - 1)) = true := by
        by_cases h3 : i < 3
        · simp [h3, Circuit.evalLit, Circuit.evalWire, Lit.var, env, update, show r + 1 ≠ idx by omega]
        · simp only [h3, ite_false, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
          rw [ih (3 * (i / 3) - 1) (by omega) (by omega)]
          have hne : 3 * (i / 3) - 1 ≠ cascadeTightGateIdx r idx := by omega
          simp [hne]
      rw [hprev]
      simp only [GateOp.eval, Bool.and_true, Circuit.evalLit, Circuit.evalWire, Lit.var,
                 Bool.xor_false, env, update]
      have heq : (2 * (i / 3) + 1 = idx) ↔ (i = cascadeTightGateIdx r idx) := by
        have h := hgi_iff (2 * (i / 3) + 1) (by omega)
        have hi_eq : 3 * ((2 * (i / 3) + 1) / 2) + (2 * (i / 3) + 1) % 2 = i := by omega
        rw [hi_eq] at h; exact h
      by_cases h : i = cascadeTightGateIdx r idx
      · have hx : 2 * (i / 3) + 1 = idx := heq.mpr h
        rw [hx]; simp [h]
      · have h' : 2 * (i / 3) + 1 ≠ idx := fun e => h (heq.mp e)
        simp [h', h]
    · simp only [hr1, ite_false, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
      have hne : i ≠ cascadeTightGateIdx r idx := by omega
      simp only [hne, ite_false]
      rw [ih (3 * (i / 3)) (by omega) (by omega), ih (3 * (i / 3) + 1) (by omega) (by omega)]
      by_cases hc0 : 3 * (i / 3) = cascadeTightGateIdx r idx
      · have hc1 : 3 * (i / 3) + 1 ≠ cascadeTightGateIdx r idx := by omega
        simp [hc1]
      · simp [hc0]

theorem cascadeTightCircuit_evalGate_oneFalse {r idx : Nat} (hr : 1 ≤ r) (hidx : idx < r)
    (i : Nat) (hi : i < (cascadeTightCircuit r).size) :
    (cascadeTightCircuit r).evalGate (update (fun _ => true) idx false) i =
      if i = cascadeTightGateIdx r idx then false else true := by
  let C := cascadeTightCircuit r
  have hwf : C.WellFormed := cascadeTightCircuit_wf hr
  let env := update (fun _ => true) idx false
  change i < C.size at hi
  show C.evalGate env i = if i = cascadeTightGateIdx r idx then false else true
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h1 : r ≤ 1
    · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
      have hidx0 : idx = 0 := by omega
      have hg0 : cascadeTightGateIdx r idx = 0 := by simp [cascadeTightGateIdx, h1]
      rw [Circuit.evalGate_eq hwf env hi, hg0]
      by_cases hi0 : i = 0
      · subst hi0
        have hg : C.gate 0 = ⟨.and, Lit.var 0, Lit.var r⟩ := by simp [C, cascadeTightCircuit, h1]
        rw [hg]; simp [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, env, update, hidx0]
      · have hi1 : i = 1 := by omega
        subst hi1
        have hg : C.gate 1 = ⟨.or, Lit.gate 0, Lit.var (r + 2)⟩ := by simp [C, cascadeTightCircuit, h1]
        rw [hg]; simp [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, env, update,
                       show r + 2 ≠ idx by omega]
    · by_cases hev : r % 2 = 0
      · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
        by_cases hlt : i < 3 * (r / 2)
        · have hg : C.gate i = cascadeLayerGate r i := by simp [C, cascadeTightCircuit, h1, hev, hlt]
          exact evalGate_layer_oneFalse hwf hr h1 hidx i hi hlt hg ih
        · have hitop : i = 3 * (r / 2) := by omega
          subst hitop
          have hg : C.gate (3 * (r / 2)) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
            simp [C, cascadeTightCircuit, h1, hev]
          have hne : 3 * (r / 2) ≠ cascadeTightGateIdx r idx := by
            simp [cascadeTightGateIdx, h1, hev]; omega
          rw [Circuit.evalGate_eq hwf env hi, hg]
          simp [hne, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, env, update,
                show r + 2 ≠ idx by omega]
      · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
        by_cases hlt : i < 3 * (r / 2)
        · have hg : C.gate i = cascadeLayerGate r i := by simp [C, cascadeTightCircuit, h1, hev, hlt]
          exact evalGate_layer_oneFalse hwf hr h1 hidx i hi hlt hg ih
        · by_cases h0 : i = 3 * (r / 2)
          · subst h0
            have hg : C.gate (3 * (r / 2)) = ⟨.and, Lit.var (2 * (r / 2)), Lit.var (r + 4)⟩ := by
              simp [C, cascadeTightCircuit, h1, hev]
            rw [Circuit.evalGate_eq hwf env hi, hg]
            simp only [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, Bool.xor_false, env, update,
                       show r + 4 ≠ idx by omega, ite_false, Bool.and_true]
            by_cases hix : idx = 2 * (r / 2)
            · have hg_eq : 3 * (r / 2) = cascadeTightGateIdx r idx := by
                simp [cascadeTightGateIdx, h1, hev, hix]
              simp [hix, hg_eq]
            · have hg_ne : 3 * (r / 2) ≠ cascadeTightGateIdx r idx := by
                simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
              simp [Ne.symm hix, hg_ne]
          · by_cases h1' : i = 3 * (r / 2) + 1
            · subst h1'
              have hg : C.gate (3 * (r / 2) + 1) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
                simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega]
              have hne : 3 * (r / 2) + 1 ≠ cascadeTightGateIdx r idx := by
                simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
              rw [Circuit.evalGate_eq hwf env hi, hg]
              simp [hne, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, env, update,
                    show r + 2 ≠ idx by omega]
            · by_cases h2' : i = 3 * (r / 2) + 2
              · subst h2'
                have hg : C.gate (3 * (r / 2) + 2) = ⟨.or, Lit.gate (3 * (r / 2)), Lit.var (r + 3)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega]
                have hne : 3 * (r / 2) + 2 ≠ cascadeTightGateIdx r idx := by
                  simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
                rw [Circuit.evalGate_eq hwf env hi, hg]
                simp [hne, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, env, update,
                      show r + 3 ≠ idx by omega]
              · have h3' : i = 3 * (r / 2) + 3 := by omega
                subst h3'
                have hg : C.gate (3 * (r / 2) + 3) = ⟨.and, Lit.gate (3 * (r / 2) + 1), Lit.gate (3 * (r / 2) + 2)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega]
                have hne : 3 * (r / 2) + 3 ≠ cascadeTightGateIdx r idx := by
                  simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
                have hne1 : 3 * (r / 2) + 1 ≠ cascadeTightGateIdx r idx := by
                  simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
                have hne2 : 3 * (r / 2) + 2 ≠ cascadeTightGateIdx r idx := by
                  simp only [cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
                rw [Circuit.evalGate_eq hwf env hi, hg]
                simp only [hne, ite_false, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
                rw [ih (3 * (r / 2) + 1) (by omega) (by omega), ih (3 * (r / 2) + 2) (by omega) (by omega)]
                simp [hne1, hne2]

/-- **Round-3 Result 1 (Tightness): Constructive Anti-Orphaning Layered DAG Family (ALL `r ≥ 1`).**
    For EVERY `r ≥ 1`, `cascadeTightCircuit r` is a clean monotone well-formed circuit with `r`
    distinct fanout-1 inputs `0 .. r - 1` feeding `r` pairwise-distinct gates `g_0 .. g_{r-1}`
    with controlling value `false`, such that:
    1. All gates are initially live (`|deletedUnder(∅)| = 0`),
    2. EVERY single controlling restriction `v_i = false` deletes **EXACTLY 2** gates,
    3. The simultaneous restriction `ρ_all` leaves `C.eval|_{ρ_all}` non-constant and deletes
       **EXACTLY `F(r)`** gates (both `deadUnder` and full orphan-GC `deletedUnder`)! -/
theorem fanout1_cascade_threshold_tight (r : Nat) (hr : 1 ≤ r) :
    let C := cascadeTightCircuit r
    let vs : List (Nat × Bool) := (List.range r).map (fun i => (i, false))
    let gs : List Nat := (List.range r).map (cascadeTightGateIdx r)
    C.IsClean ∧
    C.IsMonotone ∧
    (vs.map Prod.fst).Nodup ∧
    gs.Nodup ∧
    countTrue (deletedUnder C (fun _ => none)) C.size = 0 ∧
    (∀ idx < r,
      let g := cascadeTightGateIdx r idx
      g < C.size ∧
      fanout C (.var idx) = 1 ∧
      (C.gate g).usesWire (.var idx) ∧
      (C.gate g).ctrlOfWire (.var idx) = false ∧
      countTrue (deadUnder C (assign1 idx false)) C.size = 2 ∧
      countTrue (deletedUnder C (assign1 idx false)) C.size = 2) ∧
    NonConst (restrictPartial C.eval (assignPairs vs)) ∧
    countTrue (deadUnder C (assignPairs vs)) C.size = fanout1CascadeF r ∧
    countTrue (deletedUnder C (assignPairs vs)) C.size = fanout1CascadeF r := by
  intro C vs gs
  have hwf : C.WellFormed := cascadeTightCircuit_wf hr
  have hmon : C.IsMonotone := cascadeTightCircuit_mon hr
  have hcl : C.IsClean := cascadeTightCircuit_clean hr
  have hnd_v : (vs.map Prod.fst).Nodup := by
    have : vs.map Prod.fst = List.range r := by simp [vs, List.map_map, Function.comp_def]
    rw [this]; exact List.nodup_range
  have hnd_g : gs.Nodup := by
    have hinj : ∀ a b, a < r → b < r → cascadeTightGateIdx r a = cascadeTightGateIdx r b → a = b := by
      intro a b ha hb heq
      unfold cascadeTightGateIdx at heq
      by_cases h1 : r ≤ 1
      · omega
      · simp only [h1, ite_false] at heq
        by_cases hev : r % 2 = 0
        · simp only [hev, ite_true] at heq; omega
        · simp only [hev, ite_false] at heq
          split at heq <;> split at heq <;> omega
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < r) → (L.map (cascadeTightGateIdx r)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have := hinj b a (hlt b (List.mem_cons_of_mem _ hb)) (hlt a (List.mem_cons_self ..)) hba
        exact hnd.1 (this ▸ hb)
    exact haux (List.range r) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have huse_var_iff : ∀ idx < r, ∀ i < C.size,
      (C.gate i).usesWire (.var idx) ↔ i = cascadeTightGateIdx r idx := by
    intro idx hidx i hi
    by_cases h1 : r ≤ 1
    · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
      simp only [C, cascadeTightCircuit, cascadeTightGateIdx, h1, ite_true, Gate.usesWire]
      by_cases hi0 : i = 0
      · subst hi0; simp [Lit.var]; omega
      · simp [hi0, Lit.gate, Lit.var]; omega
    · by_cases hev : r % 2 = 0
      · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
        by_cases hlt : i < 3 * (r / 2)
        · have hg : C.gate i = cascadeLayerGate r i := by simp [C, cascadeTightCircuit, h1, hev, hlt]
          rw [hg, cascadeLayerGate_usesVar_iff hlt hidx]
          simp [cascadeTightGateIdx, h1, hev]; omega
        · have hitop : i = 3 * (r / 2) := by omega
          subst hitop
          have hg : C.gate (3 * (r / 2)) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
            simp [C, cascadeTightCircuit, h1, hev]
          rw [hg]; simp [Gate.usesWire, Lit.gate, Lit.var, cascadeTightGateIdx, h1, hev]; omega
      · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
        by_cases hlt : i < 3 * (r / 2)
        · have hg : C.gate i = cascadeLayerGate r i := by simp [C, cascadeTightCircuit, h1, hev, hlt]
          rw [hg, cascadeLayerGate_usesVar_iff hlt hidx]
          simp only [cascadeTightGateIdx, h1, hev, ite_false]
          split <;> omega
        · by_cases h0 : i = 3 * (r / 2)
          · subst h0
            have hg : C.gate (3 * (r / 2)) = ⟨.and, Lit.var (2 * (r / 2)), Lit.var (r + 4)⟩ := by
              simp [C, cascadeTightCircuit, h1, hev]
            rw [hg]; simp only [Gate.usesWire, Lit.var, cascadeTightGateIdx, h1, hev, ite_false]
            split <;> simp <;> omega
          · by_cases h1' : i = 3 * (r / 2) + 1
            · subst h1'
              have hg : C.gate (3 * (r / 2) + 1) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
                simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega]
              rw [hg]; simp only [Gate.usesWire, Lit.gate, Lit.var, cascadeTightGateIdx, h1, hev, ite_false]
              split <;> simp <;> omega
            · by_cases h2' : i = 3 * (r / 2) + 2
              · subst h2'
                have hg : C.gate (3 * (r / 2) + 2) = ⟨.or, Lit.gate (3 * (r / 2)), Lit.var (r + 3)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega]
                rw [hg]; simp only [Gate.usesWire, Lit.gate, Lit.var, cascadeTightGateIdx, h1, hev, ite_false]
                split <;> simp <;> omega
              · have h3' : i = 3 * (r / 2) + 3 := by omega
                subst h3'
                have hg : C.gate (3 * (r / 2) + 3) = ⟨.and, Lit.gate (3 * (r / 2) + 1), Lit.gate (3 * (r / 2) + 2)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega]
                rw [hg]; simp only [Gate.usesWire, Lit.gate, cascadeTightGateIdx, h1, hev, ite_false]
                split <;> simp <;> omega
  have hg_lt : ∀ idx < r, cascadeTightGateIdx r idx < C.size := by
    intro idx hidx
    simp only [C, cascadeTightCircuit, cascadeTightGateIdx]
    by_cases h1 : r ≤ 1
    · simp [h1]
    · simp only [h1, ite_false]
      by_cases hev : r % 2 = 0
      · simp [hev]; omega
      · simp only [hev, ite_false]; split <;> omega
  have hg_ctrl : ∀ idx < r, (C.gate (cascadeTightGateIdx r idx)).ctrlOfWire (.var idx) = false := by
    intro idx hidx
    have hlt := hg_lt idx hidx
    have ⟨hln, hrn⟩ := hmon.1 _ hlt
    have hop_and : (C.gate (cascadeTightGateIdx r idx)).op = .and := by
      by_cases h1 : r ≤ 1
      · simp [C, cascadeTightCircuit, cascadeTightGateIdx, h1]
      · by_cases hev : r % 2 = 0
        · have hg : C.gate (cascadeTightGateIdx r idx) = cascadeLayerGate r (cascadeTightGateIdx r idx) := by
            simp [C, cascadeTightCircuit, cascadeTightGateIdx, h1, hev, show 3 * (idx / 2) + idx % 2 < 3 * (r / 2) by omega]
          rw [hg]; unfold cascadeLayerGate cascadeTightGateIdx
          simp only [h1, hev, ite_false, ite_true]
          by_cases hm0 : idx % 2 = 0
          · simp [show (3 * (idx / 2) + idx % 2) % 3 = 0 by omega]
          · simp [show (3 * (idx / 2) + idx % 2) % 3 = 1 by omega]
        · by_cases hix : idx < 2 * (r / 2)
          · have hg : C.gate (cascadeTightGateIdx r idx) = cascadeLayerGate r (cascadeTightGateIdx r idx) := by
              simp [C, cascadeTightCircuit, cascadeTightGateIdx, h1, hev, hix,
                    show 3 * (idx / 2) + idx % 2 < 3 * (r / 2) by omega]
            rw [hg]; unfold cascadeLayerGate cascadeTightGateIdx
            simp only [h1, hev, hix, ite_false, ite_true]
            by_cases hm0 : idx % 2 = 0
            · simp [show (3 * (idx / 2) + idx % 2) % 3 = 0 by omega]
            · simp [show (3 * (idx / 2) + idx % 2) % 3 = 1 by omega]
          · simp [C, cascadeTightCircuit, cascadeTightGateIdx, h1, hev, hix]
    unfold Gate.ctrlOfWire ctrlOfLit
    split <;> simp [hop_and, GateOp.ctrlVal, hln, hrn]
  have hg_fo : ∀ idx < r, fanout C (.var idx) = 1 := by
    intro idx hidx
    unfold fanout
    have hlt := hg_lt idx hidx
    have haux : ∀ n ≤ C.size,
        sumNat (fun i => slotUses (C.gate i) (.var idx)) n =
        if cascadeTightGateIdx r idx < n then 1 else 0 := by
      intro n; induction n with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        have hclm := slotUses_clean hcl (by omega : m < C.size) (.var idx)
        simp only [sumNat, ih (by omega), hclm, huse_var_iff idx hidx m (by omega)]
        by_cases h : m = cascadeTightGateIdx r idx
        · subst h; simp [Nat.lt_irrefl]
        · have hiff : (cascadeTightGateIdx r idx < m + 1) ↔ (cascadeTightGateIdx r idx < m) := by omega
          simp [h, hiff]
    rw [haux C.size (Nat.le_refl _)]; simp [hlt]
  -- 1. Empty assignment: `countTrue (deletedUnder C (fun _ => none)) C.size = 0`
  have hconst_empty : ∀ i < C.size, constUnder C (fun _ => none) i = false := by
    intro i hi
    cases hci : constUnder C (fun _ => none) i
    · rfl
    · exfalso
      rcases (constUnder_iff C _ i).mp hci with ⟨b, hb⟩
      have hap : ∀ e : Nat → Bool, applyPartial (fun _ => none) e = e := fun e => by funext y; rfl
      have e0 := hb (fun _ => false); rw [hap, cascadeTightCircuit_evalGate_constEnv hr false i hi] at e0
      have e1 := hb (fun _ => true); rw [hap, cascadeTightCircuit_evalGate_constEnv hr true i hi] at e1
      rw [← e0] at e1; cases e1
  have hdel_empty : countTrue (deletedUnder C (fun _ => none)) C.size = 0 := by
    have hreach_all : ∀ k, ∀ u < C.size, C.size - u = k → ReachesOutAfter C (fun _ => none) u := by
      intro k; induction k using Nat.strongRecOn with
      | _ k ih =>
        intro u hu hk
        rcases hcl.2.2.2 u hu with ho | ⟨v, huv, hv, huse⟩
        · exact ReachesOutAfter.direct hu (hconst_empty u hu) ho
        · exact ReachesOutAfter.step hu hv huv (hconst_empty u hu) huse (ih (C.size - v) (by omega) v hv rfl)
    have h0 : ∀ n ≤ C.size, countTrue (deletedUnder C (fun _ => none)) n = 0 := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hncm := hconst_empty m (by omega)
        have hfm : frontierUnder C (fun _ => none) m = false := by
          have hwc_f : ∀ w : Wire Nat, (∀ b, w ≠ .const b) → wireConstUnder C (fun _ => none) w = false := by
            intro w hnb; cases w with
            | const b => exact (hnb b rfl).elim
            | var _ => rfl
            | gate j =>
              simp only [wireConstUnder]
              by_cases hj : j < C.size
              · simp [hj, hconst_empty j hj]
              · simp [hj]
          simp [frontierUnder, hncm, hwc_f _ (fun b => (hcl.2.2.1 m (by omega) b).1),
                hwc_f _ (fun b => (hcl.2.2.1 m (by omega) b).2)]
        have hrm := hreach_all (C.size - m) m (by omega) rfl
        simp [countTrue, deletedUnder, deadUnder, hncm, hfm, hrm, ih (by omega)]
    exact h0 C.size (Nat.le_refl _)
  -- 2. Single restriction `assign1 idx false`: exactly 2 deleted gates (`{g, hChild}`)!
  have hsingle : ∀ idx < r,
      let g := cascadeTightGateIdx r idx
      g < C.size ∧ fanout C (.var idx) = 1 ∧
      (C.gate g).usesWire (.var idx) ∧ (C.gate g).ctrlOfWire (.var idx) = false ∧
      countTrue (deadUnder C (assign1 idx false)) C.size = 2 ∧
      countTrue (deletedUnder C (assign1 idx false)) C.size = 2 := by
    intro idx hidx
    let g := cascadeTightGateIdx r idx
    let hChild := cascadeTightChildIdx r idx
    have hg : g < C.size := hg_lt idx hidx
    have hfo := hg_fo idx hidx
    have huse := (huse_var_iff idx hidx g hg).mpr rfl
    have hctrl : (C.gate g).ctrlOfWire (.var idx) = false := hg_ctrl idx hidx
    let σ1 := assign1 idx false
    have hcg : constUnder C σ1 g = true :=
      constUnder_of_ctrl_var hwf σ1 hg huse (by simp [σ1, assign1, hctrl])
    have hnc_ne : ∀ u < C.size, u ≠ g → constUnder C σ1 u = false := by
      intro u hu hne
      cases hc : constUnder C σ1 u
      · rfl
      · exfalso
        rcases (constUnder_iff C σ1 u).mp hc with ⟨b, hb⟩
        have h0 : applyPartial σ1 (fun _ => false) = fun _ => false := by
          funext y; by_cases hy : y = idx <;> simp [applyPartial, σ1, assign1, hy]
        have h1' : applyPartial σ1 (fun _ => true) = update (fun _ => true) idx false := by
          funext y; by_cases hy : y = idx <;> simp [applyPartial, σ1, assign1, update, hy]
        have e0 := hb (fun _ => false); rw [h0, cascadeTightCircuit_evalGate_constEnv hr false u hu] at e0
        have e1 := hb (fun _ => true); rw [h1', cascadeTightCircuit_evalGate_oneFalse hr hidx u hu] at e1
        simp only [show u ≠ cascadeTightGateIdx r idx from hne, ite_false] at e1
        rw [← e0] at e1; cases e1
    have hh_lt : hChild < C.size := by
      simp only [hChild, cascadeTightChildIdx, C, cascadeTightCircuit]
      by_cases h1 : r ≤ 1
      · simp [h1]
      · simp only [h1, ite_false]
        by_cases hev : r % 2 = 0
        · simp [hev]; omega
        · simp only [hev, ite_false]; split <;> omega
    have hgh : g < hChild := by
      simp only [g, hChild, cascadeTightGateIdx, cascadeTightChildIdx]
      by_cases h1 : r ≤ 1
      · simp [h1]
      · simp only [h1, ite_false]
        by_cases hev : r % 2 = 0
        · simp [hev]; omega
        · simp only [hev, ite_false]; split <;> omega
    have huse_g_iff : ∀ u < C.size, (C.gate u).usesWire (.gate g) ↔ u = hChild := by
      intro u hu
      by_cases h1 : r ≤ 1
      · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
        simp only [C, cascadeTightCircuit, g, hChild, cascadeTightGateIdx, cascadeTightChildIdx,
                   h1, ite_true, Gate.usesWire]
        by_cases hu0 : u = 0
        · subst hu0; simp [Lit.var]
        · have hu1 : u = 1 := by omega
          subst hu1; simp [Lit.gate]
      · have hg_mod : g % 3 ≠ 2 := by
          simp only [g, cascadeTightGateIdx, h1, ite_false]
          split
          · omega
          · split <;> omega
        by_cases hev : r % 2 = 0
        · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
          have hg_eq : g = 3 * (idx / 2) + idx % 2 := by simp [g, cascadeTightGateIdx, h1, hev]
          have hh_eq : hChild = 3 * (idx / 2) + 2 := by simp [hChild, cascadeTightChildIdx, h1, hev]
          by_cases hlt : u < 3 * (r / 2)
          · have hgu : C.gate u = cascadeLayerGate r u := by simp [C, cascadeTightCircuit, h1, hev, hlt]
            rw [hgu, cascadeLayerGate_usesGate_g_iff hg_mod, hg_eq, hh_eq]
            omega
          · have hutop : u = 3 * (r / 2) := by omega
            subst hutop
            have hgu : C.gate (3 * (r / 2)) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
              simp [C, cascadeTightCircuit, h1, hev]
            rw [hgu, hh_eq]; simp [Gate.usesWire, Lit.gate, Lit.var, hg_eq]; omega
        · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
          by_cases hlt : u < 3 * (r / 2)
          · have hgu : C.gate u = cascadeLayerGate r u := by simp [C, cascadeTightCircuit, h1, hev, hlt]
            rw [hgu, cascadeLayerGate_usesGate_g_iff hg_mod]
            simp only [g, hChild, cascadeTightGateIdx, cascadeTightChildIdx, h1, hev, ite_false]
            split <;> omega
          · by_cases h0 : u = 3 * (r / 2)
            · subst h0
              have hgu : C.gate (3 * (r / 2)) = ⟨.and, Lit.var (2 * (r / 2)), Lit.var (r + 4)⟩ := by
                simp [C, cascadeTightCircuit, h1, hev]
              rw [hgu]; simp only [Gate.usesWire, Lit.var, hChild, cascadeTightChildIdx, h1, hev, ite_false]
              split <;> simp <;> omega
            · by_cases h1' : u = 3 * (r / 2) + 1
              · subst h1'
                have hgu : C.gate (3 * (r / 2) + 1) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega]
                rw [hgu]; simp only [Gate.usesWire, Lit.gate, Lit.var, g, hChild,
                                     cascadeTightGateIdx, cascadeTightChildIdx, h1, hev, ite_false]
                split <;> simp <;> omega
              · by_cases h2' : u = 3 * (r / 2) + 2
                · subst h2'
                  have hgu : C.gate (3 * (r / 2) + 2) = ⟨.or, Lit.gate (3 * (r / 2)), Lit.var (r + 3)⟩ := by
                    simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega]
                  rw [hgu]; simp only [Gate.usesWire, Lit.gate, Lit.var, g, hChild,
                                       cascadeTightGateIdx, cascadeTightChildIdx, h1, hev, ite_false]
                  split <;> simp <;> omega
                · have h3' : u = 3 * (r / 2) + 3 := by omega
                  subst h3'
                  have hgu : C.gate (3 * (r / 2) + 3) = ⟨.and, Lit.gate (3 * (r / 2) + 1), Lit.gate (3 * (r / 2) + 2)⟩ := by
                    simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega]
                  rw [hgu]; simp only [Gate.usesWire, Lit.gate, g, hChild,
                                       cascadeTightGateIdx, cascadeTightChildIdx, h1, hev, ite_false]
                  split <;> simp <;> omega
    have hdead_iff : ∀ u < C.size, deadUnder C σ1 u = true ↔ u = g ∨ u = hChild := by
      intro u hu
      have hwc_iff : ∀ w : Wire Nat, (∀ b, w ≠ .const b) →
          (wireConstUnder C σ1 w = true ↔ w = .var idx ∨ w = .gate g) := by
        intro w hnb
        cases w with
        | const b => exact (hnb b rfl).elim
        | var y =>
          simp only [wireConstUnder, σ1, assign1]
          by_cases hy : y = idx <;> simp [hy]
        | gate j =>
          simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hj, hcj⟩
            right; congr 1
            exact Classical.byContradiction fun hne => by rw [hnc_ne j hj hne] at hcj; cases hcj
          · rintro (h | h)
            · cases h
            · have := Wire.gate.inj h; subst this; exact ⟨hg, hcg⟩
      constructor
      · intro hd
        simp only [deadUnder, frontierUnder, Bool.or_eq_true, Bool.and_eq_true] at hd
        rcases hd with hcu | ⟨_, hl | hr'⟩
        · left; exact Classical.byContradiction fun hne => by rw [hnc_ne u hu hne] at hcu; cases hcu
        · rcases (hwc_iff _ (fun b => (hcl.2.2.1 u hu b).1)).mp hl with hv | hgw
          · left; exact (huse_var_iff idx hidx u hu).mp (Or.inl hv)
          · right; exact (huse_g_iff u hu).mp (Or.inl hgw)
        · rcases (hwc_iff _ (fun b => (hcl.2.2.1 u hu b).2)).mp hr' with hv | hgw
          · left; exact (huse_var_iff idx hidx u hu).mp (Or.inr hv)
          · right; exact (huse_g_iff u hu).mp (Or.inr hgw)
      · intro hu_eq
        rcases hu_eq with hu_g | hu_h
        · rw [hu_g]; simp [deadUnder, hcg]
        · rw [hu_h]
          have huse_h := (huse_g_iff hChild hh_lt).mpr rfl
          have hnch := hnc_ne hChild hh_lt (by omega)
          simp only [deadUnder, frontierUnder, hnch, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
          rcases huse_h with hl | hr'
          · left; simp [hl, wireConstUnder, hg, hcg]
          · right; simp [hr', wireConstUnder, hg, hcg]
    have hreach_ne : ∀ k, ∀ u < C.size, C.size - u = k → u ≠ g → ReachesOutAfter C σ1 u := by
      intro k; induction k using Nat.strongRecOn with
      | _ k ih =>
        intro u hu hk hug
        have hncu := hnc_ne u hu hug
        by_cases h1 : r ≤ 1
        · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
          have hg0 : g = 0 := by simp [g, cascadeTightGateIdx, h1]
          have hu1 : u = 1 := by omega
          subst hu1
          exact ReachesOutAfter.direct hu hncu (by simp [C, cascadeTightCircuit, h1, Lit.gate])
        · have hg_mod : g % 3 ≠ 2 := by
            simp only [g, cascadeTightGateIdx, h1, ite_false]
            split
            · omega
            · split <;> omega
          by_cases hev : r % 2 = 0
          · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
            by_cases htop : u = 3 * (r / 2)
            · subst htop; exact ReachesOutAfter.direct hu hncu (by simp [C, cascadeTightCircuit, h1, hev, Lit.gate])
            · by_cases hr0 : u % 3 = 0
              · have hv : u + 2 < C.size := by omega
                have hne_v : u + 2 ≠ g := by omega
                have hgv : C.gate (u + 2) = cascadeLayerGate r (u + 2) := by
                  simp [C, cascadeTightCircuit, h1, hev, show u + 2 < 3 * (r / 2) by omega]
                exact ReachesOutAfter.step hu hv (by omega) hncu
                  (by rw [hgv]; left; simp [cascadeLayerGate, show ¬ ((u + 2) % 3 = 0) by omega,
                      show ¬ ((u + 2) % 3 = 1) by omega, show (u + 2) / 3 = u / 3 by omega,
                      show 3 * (u / 3) = u by omega, Lit.gate])
                  (ih (C.size - (u + 2)) (by omega) (u + 2) hv rfl hne_v)
              · by_cases hr1 : u % 3 = 1
                · have hv : u + 1 < C.size := by omega
                  have hne_v : u + 1 ≠ g := by omega
                  have hgv : C.gate (u + 1) = cascadeLayerGate r (u + 1) := by
                    simp [C, cascadeTightCircuit, h1, hev, show u + 1 < 3 * (r / 2) by omega]
                  exact ReachesOutAfter.step hu hv (by omega) hncu
                    (by rw [hgv]; right; simp [cascadeLayerGate, show ¬ ((u + 1) % 3 = 0) by omega,
                        show ¬ ((u + 1) % 3 = 1) by omega, show (u + 1) / 3 = u / 3 by omega,
                        show 3 * (u / 3) + 1 = u by omega, Lit.gate])
                    (ih (C.size - (u + 1)) (by omega) (u + 1) hv rfl hne_v)
                · by_cases hlast : u = 3 * (r / 2) - 1
                  · subst hlast
                    have hv : 3 * (r / 2) < C.size := by omega
                    have hne_v : 3 * (r / 2) ≠ g := by simp [g, cascadeTightGateIdx, h1, hev]; omega
                    exact ReachesOutAfter.step hu hv (by omega) hncu
                      (Or.inl (by simp [C, cascadeTightCircuit, h1, hev, Lit.gate]))
                      (ih (C.size - 3 * (r / 2)) (by omega) (3 * (r / 2)) hv rfl hne_v)
                  · by_cases h1ne : u + 1 ≠ g
                    · have hv : u + 1 < C.size := by omega
                      have hgv : C.gate (u + 1) = cascadeLayerGate r (u + 1) := by
                        simp [C, cascadeTightCircuit, h1, hev, show u + 1 < 3 * (r / 2) by omega]
                      exact ReachesOutAfter.step hu hv (by omega) hncu
                        (by rw [hgv]; right; simp [cascadeLayerGate, show (u + 1) % 3 = 0 by omega,
                            show ¬ (u + 1 < 3) by omega, show 3 * ((u + 1) / 3) - 1 = u by omega, Lit.gate])
                        (ih (C.size - (u + 1)) (by omega) (u + 1) hv rfl h1ne)
                    · have h2ne : u + 2 ≠ g := by omega
                      have hv : u + 2 < C.size := by omega
                      have hgv : C.gate (u + 2) = cascadeLayerGate r (u + 2) := by
                        simp [C, cascadeTightCircuit, h1, hev, show u + 2 < 3 * (r / 2) by omega]
                      exact ReachesOutAfter.step hu hv (by omega) hncu
                        (by rw [hgv]; right; simp [cascadeLayerGate,
                            show (u + 2) % 3 = 1 by omega, show ¬ (u + 2 < 3) by omega,
                            show 3 * ((u + 2) / 3) - 1 = u by omega, Lit.gate])
                        (ih (C.size - (u + 2)) (by omega) (u + 2) hv rfl h2ne)
          · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
            have hg_le : g ≤ 3 * (r / 2) := by
              simp only [g, cascadeTightGateIdx, h1, hev, ite_false]; split <;> omega
            by_cases htop : u = 3 * (r / 2) + 3
            · subst htop; exact ReachesOutAfter.direct hu hncu (by simp [C, cascadeTightCircuit, h1, hev, Lit.gate])
            · by_cases hlt : u < 3 * (r / 2)
              · by_cases hr0 : u % 3 = 0
                · have hv : u + 2 < C.size := by omega
                  have hne_v : u + 2 ≠ g := by omega
                  have hgv : C.gate (u + 2) = cascadeLayerGate r (u + 2) := by
                    simp [C, cascadeTightCircuit, h1, hev, show u + 2 < 3 * (r / 2) by omega]
                  exact ReachesOutAfter.step hu hv (by omega) hncu
                    (by rw [hgv]; left; simp [cascadeLayerGate, show ¬ ((u + 2) % 3 = 0) by omega,
                        show ¬ ((u + 2) % 3 = 1) by omega, show (u + 2) / 3 = u / 3 by omega,
                        show 3 * (u / 3) = u by omega, Lit.gate])
                    (ih (C.size - (u + 2)) (by omega) (u + 2) hv rfl hne_v)
                · by_cases hr1 : u % 3 = 1
                  · have hv : u + 1 < C.size := by omega
                    have hne_v : u + 1 ≠ g := by omega
                    have hgv : C.gate (u + 1) = cascadeLayerGate r (u + 1) := by
                      simp [C, cascadeTightCircuit, h1, hev, show u + 1 < 3 * (r / 2) by omega]
                    exact ReachesOutAfter.step hu hv (by omega) hncu
                      (by rw [hgv]; right; simp [cascadeLayerGate, show ¬ ((u + 1) % 3 = 0) by omega,
                          show ¬ ((u + 1) % 3 = 1) by omega, show (u + 1) / 3 = u / 3 by omega,
                          show 3 * (u / 3) + 1 = u by omega, Lit.gate])
                      (ih (C.size - (u + 1)) (by omega) (u + 1) hv rfl hne_v)
                  · by_cases hlast : u = 3 * (r / 2) - 1
                    · subst hlast
                      have hv : 3 * (r / 2) + 1 < C.size := by omega
                      have hne_v : 3 * (r / 2) + 1 ≠ g := by omega
                      exact ReachesOutAfter.step hu hv (by omega) hncu
                        (Or.inl (by simp [C, cascadeTightCircuit, h1, hev,
                          show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega, Lit.gate]))
                        (ih (C.size - (3 * (r / 2) + 1)) (by omega) (3 * (r / 2) + 1) hv rfl hne_v)
                    · by_cases h1ne : u + 1 ≠ g
                      · have hv : u + 1 < C.size := by omega
                        have hgv : C.gate (u + 1) = cascadeLayerGate r (u + 1) := by
                          simp [C, cascadeTightCircuit, h1, hev, show u + 1 < 3 * (r / 2) by omega]
                        exact ReachesOutAfter.step hu hv (by omega) hncu
                          (by rw [hgv]; right; simp [cascadeLayerGate, show (u + 1) % 3 = 0 by omega,
                              show ¬ (u + 1 < 3) by omega, show 3 * ((u + 1) / 3) - 1 = u by omega, Lit.gate])
                          (ih (C.size - (u + 1)) (by omega) (u + 1) hv rfl h1ne)
                      · have h2ne : u + 2 ≠ g := by omega
                        have hv : u + 2 < C.size := by omega
                        have hgv : C.gate (u + 2) = cascadeLayerGate r (u + 2) := by
                          simp [C, cascadeTightCircuit, h1, hev, show u + 2 < 3 * (r / 2) by omega]
                        exact ReachesOutAfter.step hu hv (by omega) hncu
                          (by rw [hgv]; right; simp [cascadeLayerGate,
                              show (u + 2) % 3 = 1 by omega, show ¬ (u + 2 < 3) by omega,
                              show 3 * ((u + 2) / 3) - 1 = u by omega, Lit.gate])
                          (ih (C.size - (u + 2)) (by omega) (u + 2) hv rfl h2ne)
              · by_cases h0 : u = 3 * (r / 2)
                · subst h0
                  have hv : 3 * (r / 2) + 2 < C.size := by omega
                  have hne_v : 3 * (r / 2) + 2 ≠ g := by omega
                  exact ReachesOutAfter.step hu hv (by omega) hncu
                    (Or.inl (by simp [C, cascadeTightCircuit, h1, hev,
                      show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega, Lit.gate]))
                    (ih (C.size - (3 * (r / 2) + 2)) (by omega) (3 * (r / 2) + 2) hv rfl hne_v)
                · by_cases h1' : u = 3 * (r / 2) + 1
                  · subst h1'
                    have hv : 3 * (r / 2) + 3 < C.size := by omega
                    have hne_v : 3 * (r / 2) + 3 ≠ g := by omega
                    exact ReachesOutAfter.step hu hv (by omega) hncu
                      (Or.inl (by simp [C, cascadeTightCircuit, h1, hev,
                        show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega, Lit.gate]))
                      (ih (C.size - (3 * (r / 2) + 3)) (by omega) (3 * (r / 2) + 3) hv rfl hne_v)
                  · have h2' : u = 3 * (r / 2) + 2 := by omega
                    subst h2'
                    have hv : 3 * (r / 2) + 3 < C.size := by omega
                    have hne_v : 3 * (r / 2) + 3 ≠ g := by omega
                    exact ReachesOutAfter.step hu hv (by omega) hncu
                      (Or.inr (by simp [C, cascadeTightCircuit, h1, hev,
                        show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega, Lit.gate]))
                      (ih (C.size - (3 * (r / 2) + 3)) (by omega) (3 * (r / 2) + 3) hv rfl hne_v)
    have hdel_iff : ∀ u < C.size, deletedUnder C σ1 u = true ↔ u = g ∨ u = hChild := by
      intro u hu
      simp only [deletedUnder, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hdead_iff u hu]
      constructor
      · rintro (h | hnr)
        · exact h
        · left; exact Classical.byContradiction fun hne => hnr (hreach_ne (C.size - u) u hu rfl hne)
      · exact Or.inl
    have hcnt2 : ∀ (P : Nat → Bool), (∀ u < C.size, P u = true ↔ u = g ∨ u = hChild) →
        countTrue P C.size = 2 := by
      intro P hP
      have haux : ∀ n ≤ C.size, countTrue P n = (if g < n then 1 else 0) + (if hChild < n then 1 else 0) := by
        intro n; induction n with
        | zero => intro _; simp [countTrue]
        | succ m ih =>
          intro hm; simp only [countTrue, ih (by omega)]
          cases hPm : P m
          · have hne : m ≠ g ∧ m ≠ hChild := by
              constructor <;> intro heq <;> have := (hP m (by omega)).mpr (by simp [heq]) <;> simp_all
            have h1' : (g < m + 1) ↔ (g < m) := by omega
            have h2' : (hChild < m + 1) ↔ (hChild < m) := by omega
            simp [h1', h2']
          · rcases (hP m (by omega)).mp hPm with hmg | hmh
            · have h1' : ¬ (g < m) := by omega
              have h2' : g < m + 1 := by omega
              have h3' : (hChild < m + 1) ↔ (hChild < m) := by omega
              simp [h1', h2', h3']; omega
            · have h1' : ¬ (hChild < m) := by omega
              have h2' : hChild < m + 1 := by omega
              have h3' : (g < m + 1) ↔ (g < m) := by omega
              simp [h1', h2', h3']
      rw [haux C.size (Nat.le_refl _)]; simp [hg, hh_lt]
    exact ⟨hg, hfo, huse, hctrl, hcnt2 _ hdead_iff, hcnt2 _ hdel_iff⟩
  -- 3. Simultaneous restriction `σ_all := assignPairs vs`: NonConst and exact count `F(r)`!
  let σ_all := assignPairs vs
  have hσ_lt : ∀ y, y < r → σ_all y = some false := fun y hy =>
    assignPairs_mem hnd_v (List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩)
  have hσ_ge : ∀ y, r ≤ y → σ_all y = none := by
    intro y hy; apply assignPairs_not_mem; intro hm
    simp only [vs, List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨z, hz, rfl⟩; omega
  have hev_all : ∀ env i, i < C.size →
      C.evalGate (applyPartial σ_all env) i =
        if r ≤ 1 then if i = 0 then false else env (r + 2)
        else if r % 2 = 0 then if i < 3 * (r / 2) then false else env (r + 2)
        else if i ≤ 3 * (r / 2) then false
        else if i = 3 * (r / 2) + 1 then env (r + 2)
        else if i = 3 * (r / 2) + 2 then env (r + 3)
        else env (r + 2) && env (r + 3) := by
    intro env i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      have hvar_lt : ∀ y < r, applyPartial σ_all env y = false := fun y hy => by
        simp [applyPartial, hσ_lt y hy]
      have hvar_ge : ∀ y, r ≤ y → applyPartial σ_all env y = env y := fun y hy => by
        simp [applyPartial, hσ_ge y hy]
      have hlayer : ∀ (h1 : ¬ r ≤ 1) (hlt : i < 3 * (r / 2)),
          C.gate i = cascadeLayerGate r i →
          (∀ j < i, j < 3 * (r / 2) → C.evalGate (applyPartial σ_all env) j = false) →
          C.evalGate (applyPartial σ_all env) i = false := by
        intro _ hlt hgi hprev
        rw [Circuit.evalGate_eq hwf _ hi, hgi]
        unfold cascadeLayerGate
        by_cases hr0 : i % 3 = 0
        · simp only [hr0, ite_true, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, Bool.xor_false]
          rw [hvar_lt (2 * (i / 3)) (by omega)]; rfl
        · simp only [hr0, ite_false]
          by_cases hr1 : i % 3 = 1
          · simp only [hr1, ite_true, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, Bool.xor_false]
            rw [hvar_lt (2 * (i / 3) + 1) (by omega)]; rfl
          · simp only [hr1, ite_false, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
            rw [hprev (3 * (i / 3)) (by omega) (by omega), hprev (3 * (i / 3) + 1) (by omega) (by omega)]; rfl
      by_cases h1 : r ≤ 1
      · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
        simp only [h1, ite_true]
        by_cases hi0 : i = 0
        · subst hi0
          have hg : C.gate 0 = ⟨.and, Lit.var 0, Lit.var r⟩ := by simp [C, cascadeTightCircuit, h1]
          rw [Circuit.evalGate_eq hwf _ hi, hg]
          simp [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, hvar_lt 0 (by omega)]
        · have hi1 : i = 1 := by omega
          subst hi1
          have hg : C.gate 1 = ⟨.or, Lit.gate 0, Lit.var (r + 2)⟩ := by simp [C, cascadeTightCircuit, h1]
          rw [Circuit.evalGate_eq hwf _ hi, hg]
          simp only [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, Bool.xor_false]
          rw [ih 0 (by omega) (by omega)]
          simp [h1, hvar_ge (r + 2) (by omega)]
      · simp only [h1, ite_false]
        by_cases hev : r % 2 = 0
        · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
          simp only [hev, ite_true]
          by_cases hlt : i < 3 * (r / 2)
          · simp only [hlt, ite_true]
            apply hlayer h1 hlt (by simp [C, cascadeTightCircuit, h1, hev, hlt])
            intro j hji hjlt
            rw [ih j hji (by omega)]; simp [h1, hev, hjlt]
          · have htop : i = 3 * (r / 2) := by omega
            subst htop
            have hg : C.gate (3 * (r / 2)) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
              simp [C, cascadeTightCircuit, h1, hev]
            rw [Circuit.evalGate_eq hwf _ hi, hg]
            simp only [Nat.lt_irrefl, ite_false, GateOp.eval, Circuit.evalLit, Circuit.evalWire,
                       Lit.gate, Lit.var, Bool.xor_false]
            rw [ih (3 * (r / 2) - 1) (by omega) (by omega)]
            simp [h1, hev, show 3 * (r / 2) - 1 < 3 * (r / 2) by omega, hvar_ge (r + 2) (by omega)]
        · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
          simp only [hev, ite_false]
          by_cases hlt : i < 3 * (r / 2)
          · simp only [show i ≤ 3 * (r / 2) by omega, ite_true]
            apply hlayer h1 hlt (by simp [C, cascadeTightCircuit, h1, hev, hlt])
            intro j hji hjlt
            rw [ih j hji (by omega)]; simp [h1, hev, show j ≤ 3 * (r / 2) by omega]
          · by_cases h0 : i = 3 * (r / 2)
            · subst h0
              have hg : C.gate (3 * (r / 2)) = ⟨.and, Lit.var (2 * (r / 2)), Lit.var (r + 4)⟩ := by
                simp [C, cascadeTightCircuit, h1, hev]
              rw [Circuit.evalGate_eq hwf _ hi, hg]
              simp [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var, hvar_lt (2 * (r / 2)) (by omega)]
            · have hnle : ¬ (i ≤ 3 * (r / 2)) := by omega
              simp only [hnle, ite_false]
              by_cases h1' : i = 3 * (r / 2) + 1
              · subst h1'
                have hg : C.gate (3 * (r / 2) + 1) = ⟨.or, Lit.gate (3 * (r / 2) - 1), Lit.var (r + 2)⟩ := by
                  simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 1 < 3 * (r / 2)) by omega]
                rw [Circuit.evalGate_eq hwf _ hi, hg]
                simp only [ite_true, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, Bool.xor_false]
                rw [ih (3 * (r / 2) - 1) (by omega) (by omega)]
                simp [h1, hev, show 3 * (r / 2) - 1 ≤ 3 * (r / 2) by omega, hvar_ge (r + 2) (by omega)]
              · simp only [h1', ite_false]
                by_cases h2' : i = 3 * (r / 2) + 2
                · subst h2'
                  have hg : C.gate (3 * (r / 2) + 2) = ⟨.or, Lit.gate (3 * (r / 2)), Lit.var (r + 3)⟩ := by
                    simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 2 < 3 * (r / 2)) by omega]
                  rw [Circuit.evalGate_eq hwf _ hi, hg]
                  simp only [ite_true, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Lit.var, Bool.xor_false]
                  rw [ih (3 * (r / 2)) (by omega) (by omega)]
                  simp [h1, hev, hvar_ge (r + 3) (by omega)]
                · have h3' : i = 3 * (r / 2) + 3 := by omega
                  subst h3'
                  have hg : C.gate (3 * (r / 2) + 3) = ⟨.and, Lit.gate (3 * (r / 2) + 1), Lit.gate (3 * (r / 2) + 2)⟩ := by
                    simp [C, cascadeTightCircuit, h1, hev, show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega]
                  rw [Circuit.evalGate_eq hwf _ hi, hg]
                  simp only [h2', ite_false, GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.gate, Bool.xor_false]
                  rw [ih (3 * (r / 2) + 1) (by omega) (by omega), ih (3 * (r / 2) + 2) (by omega) (by omega)]
                  simp [h1, hev, show ¬ (3 * (r / 2) + 1 ≤ 3 * (r / 2)) by omega,
                        show ¬ (3 * (r / 2) + 2 ≤ 3 * (r / 2)) by omega]
  have hnc_all : NonConst (restrictPartial C.eval σ_all) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictPartial, Circuit.eval, Circuit.evalLit, hmon.2, Bool.xor_false]
    by_cases h1 : r ≤ 1
    · have ho : C.out.wire = .gate 1 := by simp [C, cascadeTightCircuit, h1, Lit.gate]
      simp only [ho, Circuit.evalWire]
      rw [hev_all _ 1 (by simp [C, cascadeTightCircuit, h1]), hev_all _ 1 (by simp [C, cascadeTightCircuit, h1])]
      simp [h1]
    · by_cases hev : r % 2 = 0
      · have ho : C.out.wire = .gate (3 * (r / 2)) := by simp [C, cascadeTightCircuit, h1, hev, Lit.gate]
        simp only [ho, Circuit.evalWire]
        rw [hev_all _ (3 * (r / 2)) (by simp [C, cascadeTightCircuit, h1, hev]),
            hev_all _ (3 * (r / 2)) (by simp [C, cascadeTightCircuit, h1, hev])]
        simp [h1, hev]
      · have ho : C.out.wire = .gate (3 * (r / 2) + 3) := by simp [C, cascadeTightCircuit, h1, hev, Lit.gate]
        simp only [ho, Circuit.evalWire]
        rw [hev_all _ (3 * (r / 2) + 3) (by simp [C, cascadeTightCircuit, h1, hev]),
            hev_all _ (3 * (r / 2) + 3) (by simp [C, cascadeTightCircuit, h1, hev])]
        simp [h1, hev, show ¬ (3 * (r / 2) + 3 ≤ 3 * (r / 2)) by omega]
  have hdead_all_eq : countTrue (deadUnder C σ_all) C.size = fanout1CascadeF r ∧
      countTrue (deletedUnder C σ_all) C.size = fanout1CascadeF r := by
    have hlb_dir : fanout1CascadeF r ≤ countTrue (deadUnder C σ_all) C.size := by
      have hsp : ∀ (idx : Nat) (h1 : idx < vs.length) (h2 : idx < gs.length),
          let v := vs[idx].1
          let a := vs[idx].2
          let g := gs[idx]
          g < C.size ∧ fanout C (.var v) = 1 ∧ (C.gate g).usesWire (.var v) ∧
          (C.gate g).ctrlOfWire (.var v) = a ∧ countTrue (deletedUnder C (assign1 v a)) C.size ≤ 2 := by
        intro idx h1 h2
        have hidx : idx < r := by simp [vs] at h1; exact h1
        rcases hsingle idx hidx with ⟨hg, hfo, huse, hctrl, _, hdel⟩
        have hv_eq : vs[idx] = (idx, false) := by simp [vs]
        have hg_eq : gs[idx] = cascadeTightGateIdx r idx := by simp [gs]
        rw [hv_eq, hg_eq]
        dsimp only
        exact ⟨hg, hfo, huse, hctrl, by omega⟩
      have h := fanout1_cascade_threshold_lb hcl rfl vs gs (by simp [vs]; omega) hnd_v
        (by simp [vs, gs]) hnd_g hsp hnc_all
      simpa [vs] using h
    have hle_dead_del := deadUnder_le_deletedUnder C σ_all
    have hub_del : countTrue (deletedUnder C σ_all) C.size ≤ fanout1CascadeF r := by
      by_cases h1 : r ≤ 1
      · have hsz : C.size = 2 := by simp [C, cascadeTightCircuit, h1]
        have hF : fanout1CascadeF r = 2 := by unfold fanout1CascadeF; simp [h1]; omega
        have := countTrue_le (deletedUnder C σ_all) C.size; omega
      · by_cases hev : r % 2 = 0
        · have hsz : C.size = 3 * (r / 2) + 1 := by simp [C, cascadeTightCircuit, h1, hev]
          have hF : fanout1CascadeF r = 3 * (r / 2) + 1 := by unfold fanout1CascadeF; simp [h1, hev]
          have := countTrue_le (deletedUnder C σ_all) C.size; omega
        · have hsz : C.size = 3 * (r / 2) + 4 := by simp [C, cascadeTightCircuit, h1, hev]
          have hF : fanout1CascadeF r = 3 * (r / 2) + 3 := by unfold fanout1CascadeF; simp [h1, hev]
          let top := 3 * (r / 2) + 3
          have htop_lt : top < C.size := by omega
          have hnc_gate : ∀ j, (j = 3 * (r / 2) + 1 ∨ j = 3 * (r / 2) + 2 ∨ j = top) →
              constUnder C σ_all j = false := by
            intro j hj
            cases hc : constUnder C σ_all j
            · rfl
            · exfalso
              rcases (constUnder_iff C σ_all j).mp hc with ⟨b, hb⟩
              have e0 := hb (fun _ => false); have e1 := hb (fun _ => true)
              rw [hev_all _ j (by omega)] at e0 e1
              rcases hj with rfl | rfl | rfl <;>
                simp [h1, hev, top, show ¬ (3 * (r / 2) + 1 ≤ 3 * (r / 2)) by omega,
                      show ¬ (3 * (r / 2) + 2 ≤ 3 * (r / 2)) by omega,
                      show ¬ (3 * (r / 2) + 3 ≤ 3 * (r / 2)) by omega] at e0 e1 <;>
                rw [e0] at e1 <;> cases e1
          have hnc_top := hnc_gate top (Or.inr (Or.inr rfl))
          have hnc_b0 := hnc_gate (3 * (r / 2) + 1) (Or.inl rfl)
          have hnc_b1 := hnc_gate (3 * (r / 2) + 2) (Or.inr (Or.inl rfl))
          have htop_g : C.gate top = ⟨.and, Lit.gate (3 * (r / 2) + 1), Lit.gate (3 * (r / 2) + 2)⟩ := by
            simp [C, cascadeTightCircuit, h1, hev, top,
                  show ¬ (3 * (r / 2) + 3 < 3 * (r / 2)) by omega]
          have htop_dead_f : deadUnder C σ_all top = false := by
            simp [deadUnder, frontierUnder, hnc_top, htop_g, Lit.gate, wireConstUnder, hnc_b0, hnc_b1]
          have htop_reach : ReachesOutAfter C σ_all top :=
            ReachesOutAfter.direct htop_lt hnc_top (by simp [C, cascadeTightCircuit, h1, hev, top, Lit.gate])
          have htop_del_f : deletedUnder C σ_all top = false := by
            simp [deletedUnder, htop_dead_f, htop_reach]
          have hsz' : C.size = top + 1 := by omega
          rw [hsz', countTrue, htop_del_f]
          have := countTrue_le (deletedUnder C σ_all) top
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          omega
    omega
  exact ⟨hcl, hmon, hnd_v, hnd_g, hdel_empty, hsingle, hnc_all, hdead_all_eq.1, hdead_all_eq.2⟩

end FcKernel
