/-
  FcKernel/T78910_StarPin.lean
  Generalized conjoined + pinned star-attachment, U-avoiding wire-counting,
  and pinned Lemma 4C (Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem).
  Shared infrastructure for Theorems 7, 8, and 9.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_GraphCore

namespace FcKernel

open Classical

/-! ## Section 1: Patching Disjoint `h` Environments & Conjoined/Pinned `attachLeaves` -/

/-- Environment equal to `f` on `< M` and `env_h` on `≥ M`. -/
def patchEnv (env_h : Nat → Bool) (M : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun y => if y < M then f y else env_h y

theorem patchEnv_lt (env_h : Nat → Bool) (M : Nat) (f : Nat → Bool) {y : Nat} (hy : y < M) :
    patchEnv env_h M f y = f y := by
  simp [patchEnv, hy]

theorem patchEnv_ge (env_h : Nat → Bool) (M : Nat) (f : Nat → Bool) {y : Nat} (hy : M ≤ y) :
    patchEnv env_h M f y = env_h y := by
  simp [patchEnv, show ¬ (y < M) by omega]

theorem eval_h_patchEnv {h : BoolFn Nat} {M : Nat} (hdisj : ∀ x < M, ¬ DependsOn h x)
    (env_h : Nat → Bool) (f : Nat → Bool) :
    h (patchEnv env_h M f) = h env_h :=
  eq_of_agree_ge M hdisj _ _ (fun _ hy => patchEnv_ge env_h M f hy)

theorem eval_h_update_lt {h : BoolFn Nat} {M : Nat} (hdisj : ∀ x < M, ¬ DependsOn h x)
    (env : Nat → Bool) {x : Nat} (hx : x < M) (b : Bool) :
    h (update env x b) = h env :=
  eq_of_agree_ge M hdisj _ _ (fun y hy => update_other env (by omega) b)

theorem eval_h_applyPartial_lt {h : BoolFn Nat} {M : Nat} (hdisj : ∀ x < M, ¬ DependsOn h x)
    (σ : Nat → Option Bool) (hσ : ∀ y, M ≤ y → σ y = none) (env : Nat → Bool) :
    h (applyPartial σ env) = h env :=
  eq_of_agree_ge M hdisj _ _ (fun y hy => by simp [applyPartial, hσ y hy])

/-- Shorthand: `conj h (pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0)`. -/
def attachLeavesPinFn (h : BoolFn Nat) (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (r : Nat) : BoolFn Nat :=
  conj h (pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0)

/-- Shorthand: `restrictFn (attachLeavesPinFn h G0 u hu S0 r) u false`. -/
def attachLeavesPinFn0 (h : BoolFn Nat) (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (r : Nat) : BoolFn Nat :=
  restrictFn (attachLeavesPinFn h G0 u hu S0 r) u false

theorem pinSwitches_attachLeaves_iff (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u) (r : Nat) (env : Nat → Bool) :
    pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0 env = true ↔
      (∀ v < G0.n, v ≠ u →
        (if v ∈ S0 then false else env v) = true ∨
        ∃ (j : Nat) (hj : j < G0.edges.length),
          edgeIncident G0.edges[j] v = true ∧ env (G0.n + r + j) = true) ∧
      (env u = true ∨
        (∃ (j : Nat) (hj : j < G0.edges.length),
          edgeIncident G0.edges[j] u = true ∧ env (G0.n + r + j) = true) ∨
        (∃ i < r, env (G0.n + r + G0.edges.length + i) = true)) ∧
      (∀ i < r, env (G0.n + i) = true ∨ env (G0.n + r + G0.edges.length + i) = true) := by
  rw [pinSwitches_eval, protectedFn_attachLeaves_iff]
  have hu_notS : u ∉ S0 := fun hm => (hS0_lt u hm).2 rfl
  have hge_notS : ∀ y, G0.n ≤ y → y ∉ S0 := fun y hy hm => by have := (hS0_lt y hm).1; omega
  have hsimp_u : (if u ∈ S0 then false else env u) = env u := by simp [hu_notS]
  have hsimp_ge : ∀ y, G0.n ≤ y → (if y ∈ S0 then false else env y) = env y :=
    fun y hy => by simp [hge_notS y hy]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases h1 v hv hvu with ha | ⟨j, hj, hinc, hb⟩
      · exact Or.inl ha
      · rw [hsimp_ge _ (by omega)] at hb; exact Or.inr ⟨j, hj, hinc, hb⟩
    · rcases h2 with ha | ⟨j, hj, hinc, hb⟩ | ⟨i, hi, hb⟩
      · rw [hsimp_u] at ha; exact Or.inl ha
      · rw [hsimp_ge _ (by omega)] at hb; exact Or.inr (Or.inl ⟨j, hj, hinc, hb⟩)
      · rw [hsimp_ge _ (by omega)] at hb; exact Or.inr (Or.inr ⟨i, hi, hb⟩)
    · intro i hi
      rcases h3 i hi with ha | hb
      · rw [hsimp_ge _ (by omega)] at ha; exact Or.inl ha
      · rw [hsimp_ge _ (by omega)] at hb; exact Or.inr hb
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases h1 v hv hvu with ha | ⟨j, hj, hinc, hb⟩
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, hinc, by rw [hsimp_ge _ (by omega)]; exact hb⟩
    · rcases h2 with ha | ⟨j, hj, hinc, hb⟩ | ⟨i, hi, hb⟩
      · left; rw [hsimp_u]; exact ha
      · right; left; exact ⟨j, hj, hinc, by rw [hsimp_ge _ (by omega)]; exact hb⟩
      · right; right; exact ⟨i, hi, by rw [hsimp_ge _ (by omega)]; exact hb⟩
    · intro i hi
      rcases h3 i hi with ha | hb
      · left; rw [hsimp_ge _ (by omega)]; exact ha
      · right; rw [hsimp_ge _ (by omega)]; exact hb

theorem attachLeavesPinFn_restrict_leafSwitch_true {h : BoolFn Nat} {M : Nat}
    (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u)
    (r i : Nat) (hi : i < r + 1)
    (hM : G0.n + G0.edges.length + 2 * (r + 1) ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x) :
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (attachLeavesPinFn0 h G0 u hu S0 (r + 1)) (G0.n + i) true (fun y => env (φ y)) =
      attachLeavesPinFn h G0 u hu S0 r env := by
  let xi := G0.n + i
  let ei := G0.n + (r + 1) + G0.edges.length + i
  let bound := G0.n + (r + 1) + G0.edges.length + (r + 1)
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y
    else if y < G0.n + (r + 1) then G0.n + shiftDown i (y - G0.n)
    else if y < G0.n + (r + 1) + G0.edges.length then G0.n + r + (y - (G0.n + (r + 1)))
    else if y = ei then u
    else if y < bound then G0.n + r + G0.edges.length + shiftDown i (y - (G0.n + (r + 1) + G0.edges.length))
    else y
  refine ⟨φ, fun env => ?_⟩
  simp only [attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
  have hh_eq : h (update (update (fun y => env (φ y)) xi true) u false) = h env := by
    apply eq_of_agree_ge M hdisj
    intro y hy
    have h1 : y ≠ u := by omega
    have h2 : y ≠ xi := by dsimp only [xi]; omega
    have h3 : ¬ (y < G0.n) := by omega
    have h4 : ¬ (y < G0.n + (r + 1)) := by omega
    have h5 : ¬ (y < G0.n + (r + 1) + G0.edges.length) := by omega
    have h6 : y ≠ ei := by dsimp only [ei]; omega
    have h7 : ¬ (y < bound) := by dsimp only [bound]; omega
    simp [update, h1, h2, φ, h3, h4, h5, h6, h7]
  rw [hh_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1),
      pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r]
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (update (fun y => env (φ y)) xi true) u false v = env v := by
    intro v hv hvu; simp [update, hvu, show v ≠ xi by dsimp only [xi]; omega, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (update (fun y => env (φ y)) xi true) u false (G0.n + (r + 1) + j) =
      env (G0.n + r + j) := by
    intro j hj
    simp [update, show G0.n + (r + 1) + j ≠ u by omega,
          show G0.n + (r + 1) + j ≠ xi by dsimp only [xi]; omega, φ,
          show ¬ (G0.n + (r + 1) + j < G0.n) by omega,
          show ¬ (G0.n + (r + 1) + j < G0.n + (r + 1)) by omega,
          show G0.n + (r + 1) + j < G0.n + (r + 1) + G0.edges.length by omega]
  have hleaf_sw : ∀ k < r + 1, k ≠ i →
      update (update (fun y => env (φ y)) xi true) u false (G0.n + k) =
      env (G0.n + shiftDown i k) := by
    intro k hk hki
    simp [update, show G0.n + k ≠ u by omega, show G0.n + k ≠ xi by dsimp only [xi]; omega,
          φ, show ¬ (G0.n + k < G0.n) by omega, show G0.n + k < G0.n + (r + 1) by omega]
  have hleaf_ed_i :
      update (update (fun y => env (φ y)) xi true) u false ei = env u := by
    simp [update, show ei ≠ u by dsimp only [ei]; omega, show ei ≠ xi by dsimp only [ei, xi]; omega,
          φ, show ¬ (ei < G0.n) by dsimp only [ei]; omega,
          show ¬ (ei < G0.n + (r + 1)) by dsimp only [ei]; omega,
          show ¬ (ei < G0.n + (r + 1) + G0.edges.length) by dsimp only [ei]; omega]
  have hleaf_ed_ne : ∀ k < r + 1, k ≠ i →
      update (update (fun y => env (φ y)) xi true) u false (G0.n + (r + 1) + G0.edges.length + k) =
      env (G0.n + r + G0.edges.length + shiftDown i k) := by
    intro k hk hki
    simp [update, show G0.n + (r + 1) + G0.edges.length + k ≠ u by omega,
          show G0.n + (r + 1) + G0.edges.length + k ≠ xi by dsimp only [xi]; omega, φ,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n) by omega,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1)) by omega,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1) + G0.edges.length) by omega,
          show G0.n + (r + 1) + G0.edges.length + k ≠ ei by dsimp only [ei]; omega,
          show G0.n + (r + 1) + G0.edges.length + k < bound by dsimp only [bound]; omega]
  constructor
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu] at hsw; exact Or.inl hsw
      · rw [hedge_old j hj] at henv; exact Or.inr ⟨j, hj, hinc, henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · rw [hedge_old j hj] at henv; exact Or.inr (Or.inl ⟨j, hj, hinc, henv⟩)
      · by_cases hki : k = i
        · subst hki; rw [hleaf_ed_i] at henv; exact Or.inl henv
        · rw [hleaf_ed_ne k hk hki] at henv
          exact Or.inr (Or.inr ⟨shiftDown i k, shiftDown_lt_pred hi hki hk, henv⟩)
    · intro k hk
      let k' := shiftUp i k
      have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
      have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
      have hsd : shiftDown i k' = k := by
        simp only [k', shiftDown, shiftUp]
        by_cases h1 : k < i
        · simp [h1]
        · simp [h1, show ¬ (k + 1 < i) by omega]
      rcases hleaf k' hk'_lt with hsw | henv
      · rw [hleaf_sw k' hk'_lt hk'_ne, hsd] at hsw; exact Or.inl hsw
      · rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd] at henv; exact Or.inr henv
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu]; exact Or.inl hsw
      · exact Or.inr ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · right; right; exact ⟨i, hi, by rw [hleaf_ed_i]; exact hsw⟩
      · right; left; exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
      · right; right
        let k' := shiftUp i k
        have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
        have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
        have hsd : shiftDown i k' = k := by
          simp only [k', shiftDown, shiftUp]
          by_cases h1 : k < i
          · simp [h1]
          · simp [h1, show ¬ (k + 1 < i) by omega]
        exact ⟨k', hk'_lt, by rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd]; exact henv⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; left; simp [update, show G0.n + k ≠ u by omega]
      · rcases hleaf (shiftDown i k) (shiftDown_lt_pred hi hki hk) with hsw | henv
        · left; rw [hleaf_sw k hk hki]; exact hsw
        · right; rw [hleaf_ed_ne k hk hki]; exact henv

theorem attachLeavesPinFn_restrict_leafEdge_false {h : BoolFn Nat} {M : Nat}
    (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u)
    (r i : Nat) (hi : i < r + 1)
    (hM : G0.n + G0.edges.length + 2 * (r + 1) ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x) :
    let xi := G0.n + i
    let ei := G0.n + (r + 1) + G0.edges.length + i
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (restrictFn (attachLeavesPinFn0 h G0 u hu S0 (r + 1)) ei false) xi true (fun y => env (φ y)) =
      attachLeavesPinFn0 h G0 u hu S0 r env := by
  intro xi ei
  let bound := G0.n + (r + 1) + G0.edges.length + (r + 1)
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y
    else if y < G0.n + (r + 1) then G0.n + shiftDown i (y - G0.n)
    else if y < G0.n + (r + 1) + G0.edges.length then G0.n + r + (y - (G0.n + (r + 1)))
    else if y < bound then G0.n + r + G0.edges.length + shiftDown i (y - (G0.n + (r + 1) + G0.edges.length))
    else y
  refine ⟨φ, fun env => ?_⟩
  simp only [attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
  have hh_eq : h (update (update (update (fun y => env (φ y)) xi true) ei false) u false) = h (update env u false) := by
    apply eq_of_agree_ge M hdisj
    intro y hy
    simp [update, show y ≠ u by omega, show y ≠ ei by dsimp only [ei]; omega,
          show y ≠ xi by dsimp only [xi]; omega, φ, show ¬ (y < G0.n) by omega,
          show ¬ (y < G0.n + (r + 1)) by omega,
          show ¬ (y < G0.n + (r + 1) + G0.edges.length) by omega,
          show ¬ (y < bound) by dsimp only [bound]; omega]
  rw [hh_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1),
      pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r]
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false v = update env u false v := by
    intro v hv hvu
    simp [update, hvu, show v ≠ ei by dsimp only [ei]; omega, show v ≠ xi by dsimp only [xi]; omega, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (update (update (fun y => env (φ y)) xi true) ei false) u false (G0.n + (r + 1) + j) =
      update env u false (G0.n + r + j) := by
    intro j hj
    simp [update, show G0.n + (r + 1) + j ≠ u by omega,
          show G0.n + (r + 1) + j ≠ ei by dsimp only [ei]; omega,
          show G0.n + (r + 1) + j ≠ xi by dsimp only [xi]; omega, φ,
          show ¬ (G0.n + (r + 1) + j < G0.n) by omega,
          show ¬ (G0.n + (r + 1) + j < G0.n + (r + 1)) by omega,
          show G0.n + (r + 1) + j < G0.n + (r + 1) + G0.edges.length by omega,
          show G0.n + r + j ≠ u by omega]
  have hleaf_sw : ∀ k < r + 1, k ≠ i →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false (G0.n + k) =
      update env u false (G0.n + shiftDown i k) := by
    intro k hk hki
    simp [update, show G0.n + k ≠ u by omega, show G0.n + k ≠ ei by dsimp only [ei]; omega,
          show G0.n + k ≠ xi by dsimp only [xi]; omega, φ,
          show ¬ (G0.n + k < G0.n) by omega, show G0.n + k < G0.n + (r + 1) by omega,
          show G0.n + shiftDown i k ≠ u by omega]
  have hleaf_ed_ne : ∀ k < r + 1, k ≠ i →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false (G0.n + (r + 1) + G0.edges.length + k) =
      update env u false (G0.n + r + G0.edges.length + shiftDown i k) := by
    intro k hk hki
    simp [update, show G0.n + (r + 1) + G0.edges.length + k ≠ u by omega,
          show G0.n + (r + 1) + G0.edges.length + k ≠ ei by dsimp only [ei]; omega,
          show G0.n + (r + 1) + G0.edges.length + k ≠ xi by dsimp only [xi]; omega, φ,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n) by omega,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1)) by omega,
          show ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1) + G0.edges.length) by omega,
          show G0.n + (r + 1) + G0.edges.length + k < bound by dsimp only [bound]; omega,
          show G0.n + r + G0.edges.length + shiftDown i k ≠ u by omega]
  constructor
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu] at hsw; exact Or.inl hsw
      · rw [hedge_old j hj] at henv; exact Or.inr ⟨j, hj, hinc, henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · rw [hedge_old j hj] at henv; exact Or.inr (Or.inl ⟨j, hj, hinc, henv⟩)
      · by_cases hki : k = i
        · subst hki
          have : G0.n + (r + 1) + G0.edges.length + k = ei := rfl
          rw [this] at henv; simp [update, show ei ≠ u by dsimp only [ei]; omega] at henv
        · rw [hleaf_ed_ne k hk hki] at henv
          exact Or.inr (Or.inr ⟨shiftDown i k, shiftDown_lt_pred hi hki hk, henv⟩)
    · intro k hk
      let k' := shiftUp i k
      have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
      have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
      have hsd : shiftDown i k' = k := by
        simp only [k', shiftDown, shiftUp]
        by_cases h1 : k < i
        · simp [h1]
        · simp [h1, show ¬ (k + 1 < i) by omega]
      rcases hleaf k' hk'_lt with hsw | henv
      · rw [hleaf_sw k' hk'_lt hk'_ne, hsd] at hsw; exact Or.inl hsw
      · rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd] at henv; exact Or.inr henv
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu]; exact Or.inl hsw
      · exact Or.inr ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · right; left; exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
      · right; right
        let k' := shiftUp i k
        have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
        have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
        have hsd : shiftDown i k' = k := by
          simp only [k', shiftDown, shiftUp]
          by_cases h1 : k < i
          · simp [h1]
          · simp [h1, show ¬ (k + 1 < i) by omega]
        exact ⟨k', hk'_lt, by rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd]; exact henv⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; left; simp [update, xi, show G0.n + k ≠ u by omega, show G0.n + k ≠ ei by dsimp only [ei]; omega]
      · rcases hleaf (shiftDown i k) (shiftDown_lt_pred hi hki hk) with hsw | henv
        · left; rw [hleaf_sw k hk hki]; exact hsw
        · right; rw [hleaf_ed_ne k hk hki]; exact henv

theorem attachLeavesPinFn_restrict_sigma {h : BoolFn Nat} {M : Nat}
    (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u)
    {r : Nat} (hr : 1 ≤ r)
    (hM : G0.n + G0.edges.length + 2 * r ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x) :
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictPartial (attachLeavesPinFn0 h G0 u hu S0 r)
        (attachLeavesSigma G0 r) (fun y => env (φ y)) =
      restrictFn (conj h (pinSwitches (protectedFn G0) S0)) u true env := by
  let bound := G0.n + r + G0.edges.length
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y
    else if y < bound then G0.n + (y - (G0.n + r))
    else y
  refine ⟨φ, fun env => ?_⟩
  simp only [attachLeavesPinFn0, attachLeavesPinFn, restrictPartial, restrictFn, conj]
  have hh_eq : h (update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false) =
      h (update env u true) := by
    apply eq_of_agree_ge M hdisj
    intro y hy
    have h1 : y ≠ u := by omega
    have hnot1 : ¬ (G0.n ≤ y ∧ y < G0.n + r) := by omega
    have hnot2 : ¬ (G0.n + r + G0.edges.length ≤ y ∧ y < G0.n + r + G0.edges.length + r) := by omega
    have h3 : ¬ (y < G0.n) := by omega
    have h4 : ¬ (y < bound) := by dsimp only [bound]; omega
    simp [update, h1, applyPartial, attachLeavesSigma, hnot1, hnot2, φ, h3, h4]
  rw [hh_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r, pinSwitches_eval, protectedFn_iff]
  have hge_notS : ∀ y, G0.n ≤ y → y ∉ S0 := fun y hy hm => by have := (hS0_lt y hm).1; omega
  have hu_notS : u ∉ S0 := fun hm => (hS0_lt u hm).2 rfl
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false v = update env u true v := by
    intro v hv hvu
    have hnot1 : ¬ (G0.n ≤ v ∧ v < G0.n + r) := by omega
    have hnot2 : ¬ (G0.n + r + G0.edges.length ≤ v ∧ v < G0.n + r + G0.edges.length + r) := by omega
    simp [update, hvu, applyPartial, attachLeavesSigma, hnot1, hnot2, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false (G0.n + r + j) =
      update env u true (G0.n + j) := by
    intro j hj
    have h1 : G0.n + r + j ≠ u := by omega
    have hnot1 : ¬ (G0.n ≤ G0.n + r + j ∧ G0.n + r + j < G0.n + r) := by omega
    have hnot2 : ¬ (G0.edges.length ≤ j) := by omega
    have hnot3 : ¬ (G0.n + r + j < G0.n) := by omega
    have hlt_b : G0.n + r + j < bound := by dsimp only [bound]; omega
    simp [update, h1, applyPartial, attachLeavesSigma, hnot1, hnot2, φ, hnot3, hlt_b,
          show G0.n + j ≠ u by omega]
  have hleaf_ed : ∀ i < r,
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false
        (G0.n + r + G0.edges.length + i) = true := by
    intro i hi
    have h1 : G0.n + r + G0.edges.length + i ≠ u := by omega
    have hnot1 : ¬ (G0.n ≤ G0.n + r + G0.edges.length + i ∧
                    G0.n + r + G0.edges.length + i < G0.n + r) := by omega
    have h2 : G0.n + r + G0.edges.length ≤ G0.n + r + G0.edges.length + i ∧
              G0.n + r + G0.edges.length + i < G0.n + r + G0.edges.length + r := by omega
    simp [update, h1, applyPartial, attachLeavesSigma, hnot1, h2]
  constructor
  · rintro ⟨hother, _, _⟩ v hv
    by_cases hvu : v = u
    · subst hvu; left; simp [hu_notS, update]
    · rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_old v hv hvu] at hsw; exact hsw
      · right; rw [hedge_old j hj] at henv
        exact ⟨j, hj, hinc, by simp [hge_notS (G0.n + j) (by omega), henv]⟩
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases h0 v hv with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_old v hv hvu]; exact hsw
      · right; simp [hge_notS (G0.n + j) (by omega)] at henv
        exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · right; right; exact ⟨0, by omega, hleaf_ed 0 (by omega)⟩
    · intro i hi; right; exact hleaf_ed i hi

/-! ## Section 2: Generalized Conjoined + Pinned U-Avoiding Wire-Counting Core -/

/-- **Generalized U-Avoiding Wire-Counting Core Lemma** for `attachLeavesPinFn0 h G0 u hu S0 (r + 1)`.
    Works for ANY disjoint `h` (with `∃ env_h, h env_h = true`) and ANY pinned subset `S0` of
    non-`u` vertices in `G0` each having `1 ≤ G0.deg v`. -/
theorem attachLeaves_wire_count_conj_pin {h : BoolFn Nat} {M : Nat}
    (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (S0 : List Nat) (hS0 : ∀ v ∈ S0, v < G0.n ∧ v ≠ u ∧ 1 ≤ G0.deg v)
    {r : Nat} (hr : 1 ≤ r)
    (hM : G0.n + G0.edges.length + 2 * (r + 1) ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    {B0_pin : Nat}
    (hlb_full : FcLB (attachLeavesPinFn h G0 u hu S0 r) (B0_pin + 1))
    (hlb_pin : FcLB (attachLeavesPinFn0 h G0 u hu S0 r) B0_pin)
    (hnc_G0_true : NonConst (restrictFn (conj h (pinSwitches (protectedFn G0) S0)) u true))
    {C : Circuit Nat}
    (hmin : IsMinCircuit C (attachLeavesPinFn0 h G0 u hu S0 (r + 1)))
    (hsz : C.size < B0_pin + 3) :
    let G := attachLeaves G0 u hu (r + 1)
    let σ := attachLeavesSigma G0 (r + 1)
    ∃ g hf : Nat → Nat,
      (∀ i < r + 1,
        g i < C.size ∧
        fanout C (.var (G0.n + i)) = 1 ∧
        C.out.wire ≠ .var (G0.n + i) ∧
        (C.gate (g i)).usesWire (.var (G0.n + i)) ∧
        (C.gate (g i)).ctrlOfWire (.var (G0.n + i)) = false) ∧
      (∀ i < r + 1,
        hf i < C.size ∧
        fanout C (.var (G.n + G0.edges.length + i)) = 1 ∧
        C.out.wire ≠ .var (G.n + G0.edges.length + i) ∧
        (C.gate (hf i)).usesWire (.var (G.n + G0.edges.length + i)) ∧
        (C.gate (hf i)).ctrlOfWire (.var (G.n + G0.edges.length + i)) = true) ∧
      (∀ i < r + 1, ∀ j < r + 1, (i ≠ j → g i ≠ g j) ∧ (i ≠ j → hf i ≠ hf j) ∧ g i ≠ hf j) ∧
      (let U := attachLeavesU (r + 1) g hf
       let H := attachLeavesH (r + 1) hf
       let S' : Nat → Bool := fun k => constUnder C σ k && !U k
       let Sstar : Nat → Bool := fun k => S' k && decide (ReachesOutAvoiding C U k)
       let Sdead : Nat → Bool := fun k => S' k && !decide (ReachesOutAvoiding C U k)
       let T : Nat → Bool := fun k => Sstar k || frontierUnder C σ k
       (∀ k < C.size, U k = true → constUnder C σ k = true) ∧
       3 * (r + 1) + countTrue Sdead C.size +
         sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size
         ≤ countTrue (deadUnder C σ) C.size) := by
  intro G σ
  rcases hh_sat with ⟨env_h, henv_h⟩
  have hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u := fun v hv => ⟨(hS0 v hv).1, (hS0 v hv).2.1⟩
  let F := attachLeavesPinFn0 h G0 u hu S0 (r + 1)
  let xi (i : Nat) := G0.n + i
  let ei (i : Nat) := G.n + G0.edges.length + i
  have hGn : G.n = G0.n + (r + 1) := rfl
  have hxi_ltM : ∀ k < r + 1, xi k < M := fun k hk => by dsimp only [xi]; omega
  have hei_ltM : ∀ k < r + 1, ei k < M := fun k hk => by dsimp only [ei]; rw [hGn]; omega
  have hxi_ne_u : ∀ k, xi k ≠ u := fun k => by dsimp only [xi]; omega
  have hei_ne_u : ∀ k, ei k ≠ u := fun k => by dsimp only [ei]; rw [hGn]; omega
  have hxi_ne_ei : ∀ a b, a < r + 1 → xi a ≠ ei b := fun a b ha => by dsimp only [xi, ei]; rw [hGn]; omega
  have hei_ne_xi : ∀ a b, b < r + 1 → ei a ≠ xi b := fun a b hb => by dsimp only [xi, ei]; rw [hGn]; omega
  have hxi_inj : ∀ a b, a ≠ b → xi a ≠ xi b := fun a b hab => by dsimp only [xi]; omega
  have hei_inj : ∀ a b, a ≠ b → ei a ≠ ei b := fun a b hab => by dsimp only [ei]; omega
  have hσ_xi : ∀ i < r + 1, σ (xi i) = some false := by
    intro i hi; dsimp only [σ, attachLeavesSigma, xi]; simp [hi]
  have hσ_ei : ∀ i < r + 1, σ (ei i) = some true := by
    intro i hi; dsimp only [σ, attachLeavesSigma, ei, G, attachLeaves]
    simp [show ¬ (G0.n ≤ G0.n + (r + 1) + G0.edges.length + i ∧
                   G0.n + (r + 1) + G0.edges.length + i < G0.n + (r + 1)) by omega,
          show G0.n + (r + 1) + G0.edges.length ≤ G0.n + (r + 1) + G0.edges.length + i ∧
               G0.n + (r + 1) + G0.edges.length + i < G0.n + (r + 1) + G0.edges.length + (r + 1) by omega]
  have hσ_old_ed : ∀ j < G0.edges.length, σ (G0.n + (r + 1) + j) = none := by
    intro j hj; dsimp only [σ, attachLeavesSigma]
    simp [show ¬ (G0.n ≤ G0.n + (r + 1) + j ∧ G0.n + (r + 1) + j < G0.n + (r + 1)) by omega,
          show ¬ (G0.edges.length ≤ j) by omega]
  have hσ_geM : ∀ y, M ≤ y → σ y = none := by
    intro y hy; dsimp only [σ, attachLeavesSigma]
    simp [show ¬ (G0.n ≤ y ∧ y < G0.n + (r + 1)) by omega,
          show ¬ (G0.n + (r + 1) + G0.edges.length ≤ y ∧
                  y < G0.n + (r + 1) + G0.edges.length + (r + 1)) by omega]
  -- Helper: any env setting all `G0`-edges `G0.n + m + j` to `true` satisfies all `v < G0.n, v ≠ u` (even in `S0`!)
  -- provided non-`S0` switches are `true`!
  have hsat_G0_of_edges_true : ∀ (m : Nat) (e : Nat → Bool),
      (∀ v < G0.n, v ≠ u → v ∉ S0 → e v = true) →
      (∀ j < G0.edges.length, e (G0.n + m + j) = true) →
      ∀ v < G0.n, v ≠ u →
        (if v ∈ S0 then false else e v) = true ∨
        ∃ (j : Nat) (hj : j < G0.edges.length),
          edgeIncident G0.edges[j] v = true ∧ e (G0.n + m + j) = true := by
    intro m e hsw hed v hv hvu
    by_cases hvS : v ∈ S0
    · rcases exists_edge_incident_of_deg_pos G0 v (by have := (hS0 v hvS).2.2; omega) with ⟨j, hj, hinc⟩
      exact Or.inr ⟨j, hj, hinc, hed j hj⟩
    · left; simp [hvS, hsw v hv hvu hvS]
  -- Helper: `F` depends on `xi i` and `ei i`!
  have hF_dep_x : ∀ i < r + 1, DependsOn F (xi i) := by
    intro i hi
    let j0 := if i = 0 then 1 else 0
    have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
    have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
    let env := patchEnv env_h M (fun y => y != ei i)
    refine ⟨env, ?_⟩
    simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
    have hf : pinSwitches (protectedFn G) S0 (update (update env (xi i) false) u false) = false := by
      cases hc : pinSwitches (protectedFn G) S0 (update (update env (xi i) false) u false)
      · rfl
      · exfalso
        rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 i hi with h1 | h2
        · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
          simp [update, hxi_ne_u i] at h1
        · have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv] at h2
          rw [update_other _ (hei_ne_u i), update_other _ (hei_ne_xi i i hi)] at h2
          simp [env, patchEnv_lt env_h M _ (hei_ltM i hi)] at h2
    have hht : h (update (update env (xi i) true) u false) = true := by
      rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hxi_ltM i hi),
          eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G) S0 (update (update env (xi i) true) u false) = true := by
      apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
      refine ⟨hsat_G0_of_edges_true (r + 1) _
                (fun v hv hvu _ => by
                  rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega)]
                  simp [env, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega])
                (fun j hj => by
                  rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega)]
                  simp [env, patchEnv_lt env_h M _ (show G0.n + (r + 1) + j < M by omega),
                        show G0.n + (r + 1) + j ≠ ei i by dsimp only [ei]; rw [hGn]; omega]),
              Or.inr (Or.inr ⟨j0, hj0_lt, by
                have hv : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl; rw [hv]
                rw [update_other _ (hei_ne_u j0), update_other _ (hei_ne_xi j0 i hi)]
                simp [env, patchEnv_lt env_h M _ (hei_ltM j0 hj0_lt), hei_inj j0 i hj0_ne]⟩),
              fun k hk => ?_⟩
      left; have hx : G0.n + k = xi k := rfl; rw [hx]
      rw [update_other _ (hxi_ne_u k)]
      by_cases hki : k = i
      · subst hki; rw [update_same]
      · rw [update_other _ (hxi_inj k i hki)]
        simp [env, patchEnv_lt env_h M _ (hxi_ltM k hk), hxi_ne_ei k i hk]
    rw [hf, hht, hpt]; simp
  have hF_dep_e : ∀ i < r + 1, DependsOn F (ei i) := by
    intro i hi
    let env := patchEnv env_h M (fun y => y != xi i)
    refine ⟨env, ?_⟩
    simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
    have hf : pinSwitches (protectedFn G) S0 (update (update env (ei i) false) u false) = false := by
      cases hc : pinSwitches (protectedFn G) S0 (update (update env (ei i) false) u false)
      · rfl
      · exfalso
        rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 i hi with h1 | h2
        · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
          rw [update_other _ (hxi_ne_u i), update_other _ (hxi_ne_ei i i hi)] at h1
          simp [env, patchEnv_lt env_h M _ (hxi_ltM i hi)] at h1
        · have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv] at h2
          simp [update, hei_ne_u i] at h2
    have hht : h (update (update env (ei i) true) u false) = true := by
      rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hei_ltM i hi),
          eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G) S0 (update (update env (ei i) true) u false) = true := by
      apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
      refine ⟨hsat_G0_of_edges_true (r + 1) _
                (fun v hv hvu _ => by
                  rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                  simp [env, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ xi i by dsimp only [xi]; omega])
                (fun j hj => by
                  rw [update_other _ (by omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                  simp [env, patchEnv_lt env_h M _ (show G0.n + (r + 1) + j < M by omega),
                        show G0.n + (r + 1) + j ≠ xi i by dsimp only [xi]; omega]),
              Or.inr (Or.inr ⟨i, hi, by
                have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv]
                rw [update_other _ (hei_ne_u i), update_same]⟩),
              fun k hk => ?_⟩
      by_cases hki : k = i
      · subst hki; right
        have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
        rw [update_other _ (hei_ne_u k), update_same]
      · left; have hx : G0.n + k = xi k := rfl; rw [hx]
        rw [update_other _ (hxi_ne_u k), update_other _ (hxi_ne_ei k i hk)]
        simp [env, patchEnv_lt env_h M _ (hxi_ltM k hk), hxi_inj k i hki]
    rw [hf, hht, hpt]; simp
  -- `NonConst` of `attachLeavesPinFn ... r` and `attachLeavesPinFn0 ... r`:
  have hnc_r : NonConst (attachLeavesPinFn h G0 u hu S0 r) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [attachLeavesPinFn, conj]
    have hf : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0 (patchEnv env_h M (fun _ => false)) = false := by
      cases hc : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0 (patchEnv env_h M (fun _ => false))
      · rfl
      · exfalso
        rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r _).mp hc).2.2 0 (by omega) with h1 | h2
        · rw [patchEnv_lt env_h M _ (by omega)] at h1; cases h1
        · rw [patchEnv_lt env_h M _ (by omega)] at h2; cases h2
    have hht : h (patchEnv env_h M (fun _ => true)) = true := by rw [eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0 (patchEnv env_h M (fun _ => true)) = true := by
      apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r _).mpr
      exact ⟨hsat_G0_of_edges_true r _
               (fun v hv _ _ => patchEnv_lt env_h M _ (by omega))
               (fun j hj => patchEnv_lt env_h M _ (by omega)),
             Or.inl (patchEnv_lt env_h M _ (by omega)),
             fun k hk => Or.inl (patchEnv_lt env_h M _ (by omega))⟩
    rw [hf, hht, hpt]; simp
  have hnc_r_pin : NonConst (attachLeavesPinFn0 h G0 u hu S0 r) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
    have hf : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0
        (update (patchEnv env_h M (fun _ => false)) u false) = false := by
      cases hc : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0
          (update (patchEnv env_h M (fun _ => false)) u false)
      · rfl
      · exfalso
        rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r _).mp hc).2.2 0 (by omega) with h1 | h2
        · rw [update_other _ (by omega), patchEnv_lt env_h M _ (by omega)] at h1; cases h1
        · rw [update_other _ (by omega), patchEnv_lt env_h M _ (by omega)] at h2; cases h2
    have hht : h (update (patchEnv env_h M (fun _ => true)) u false) = true := by
      rw [eval_h_update_lt hdisj _ (by omega), eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0
        (update (patchEnv env_h M (fun _ => true)) u false) = true := by
      apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt r _).mpr
      exact ⟨hsat_G0_of_edges_true r _
               (fun v hv hvu _ => by rw [update_other _ hvu]; exact patchEnv_lt env_h M _ (by omega))
               (fun j hj => by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega)),
             Or.inr (Or.inr ⟨0, by omega, by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega)⟩),
             fun k hk => Or.inl (by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega))⟩
    rw [hf, hht, hpt]; simp
  -- Step 1a: Extract `g_i`.
  have hg_ex : ∀ i, i < r + 1 →
      ∃ gi < C.size,
        fanout C (.var (xi i)) = 1 ∧
        C.out.wire ≠ .var (xi i) ∧
        (C.gate gi).usesWire (.var (xi i)) ∧
        (C.gate gi).ctrlOfWire (.var (xi i)) = false := by
    intro i hi
    rcases attachLeavesPinFn_restrict_leafSwitch_true G0 u hu S0 hS0_lt r i hi hM hdisj with ⟨φ, hφ⟩
    have hnc_x1 : NonConst (restrictFn F (xi i) true) := nonConst_of_var_equiv φ hnc_r hφ
    have hlb_x1 : FcLB (restrictFn F (xi i) true) (B0_pin + 1) := fcLB_of_var_equiv φ hlb_full hφ
    exact fanout1_of_restrict_lb (need := B0_pin + 3) (a := false)
      hmin hsz (hF_dep_x i hi) hnc_x1 (by simpa using hlb_x1)
  -- Step 1b: Extract `hf_i`.
  have hh_ex : ∀ i, i < r + 1 →
      ∃ hi_g < C.size,
        fanout C (.var (ei i)) = 1 ∧
        C.out.wire ≠ .var (ei i) ∧
        (C.gate hi_g).usesWire (.var (ei i)) ∧
        (C.gate hi_g).ctrlOfWire (.var (ei i)) = true := by
    intro i hi
    rcases attachLeavesPinFn_restrict_leafEdge_false G0 u hu S0 hS0_lt r i hi hM hdisj with ⟨φ, hφ⟩
    have hdep_x_e0 : DependsOn (restrictFn F (ei i) false) (xi i) := by
      let j0 := if i = 0 then 1 else 0
      have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
      have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
      let env := patchEnv env_h M (fun _ => true)
      refine ⟨env, ?_⟩
      simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
      have hf : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) false) (ei i) false) u false) = false := by
        cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) false) (ei i) false) u false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 i hi with h1 | h2
          · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
            simp [update, hxi_ne_u i, hxi_ne_ei i i hi] at h1
          · have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv] at h2
            simp [update, hei_ne_u i] at h2
      have hht : h (update (update (update env (xi i) true) (ei i) false) u false) = true := by
        rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hei_ltM i hi),
            eval_h_update_lt hdisj _ (hxi_ltM i hi), eval_h_patchEnv hdisj, henv_h]
      have hpt : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) true) (ei i) false) u false) = true := by
        apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
        refine ⟨hsat_G0_of_edges_true (r + 1) _
                  (fun v hv hvu _ => by
                    rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                        update_other _ (by dsimp only [xi]; omega)]
                    exact patchEnv_lt env_h M _ (by omega))
                  (fun j hj => by
                    rw [update_other _ (by omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                        update_other _ (by dsimp only [xi]; omega)]
                    exact patchEnv_lt env_h M _ (by omega)),
                Or.inr (Or.inr ⟨j0, hj0_lt, by
                  have hv : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl; rw [hv]
                  rw [update_other _ (hei_ne_u j0), update_other _ (hei_inj j0 i hj0_ne),
                      update_other _ (hei_ne_xi j0 i hi)]
                  exact patchEnv_lt env_h M _ (hei_ltM j0 hj0_lt)⟩),
                fun k hk => Or.inl (by
                  have hx : G0.n + k = xi k := rfl; rw [hx]
                  rw [update_other _ (hxi_ne_u k), update_other _ (hxi_ne_ei k i hk)]
                  by_cases hki : k = i
                  · subst hki; rw [update_same]
                  · rw [update_other _ (hxi_inj k i hki)]
                    exact patchEnv_lt env_h M _ (hxi_ltM k hk))⟩
      rw [hf, hht, hpt]; simp
    have hnc_e0x1 : NonConst (restrictFn (restrictFn F (ei i) false) (xi i) true) :=
      nonConst_of_var_equiv φ hnc_r_pin hφ
    have hlb_e0x1 : FcLB (restrictFn (restrictFn F (ei i) false) (xi i) true) B0_pin :=
      fcLB_of_var_equiv φ hlb_pin hφ
    have hlb_e0 : FcLB (restrictFn F (ei i) false) (B0_pin + 1) :=
      pin1_add hdep_x_e0 hnc_e0x1 hlb_e0x1
    have hnc_e0 : NonConst (restrictFn F (ei i) false) := dependsOn_nonConst hdep_x_e0
    exact fanout1_of_restrict_lb (need := B0_pin + 3) (a := true)
      hmin hsz (hF_dep_e i hi) hnc_e0 (by simpa using hlb_e0)
  let g : Nat → Nat := fun i => if hk : i < r + 1 then Classical.choose (hg_ex i hk) else 0
  let hf : Nat → Nat := fun i => if hk : i < r + 1 then Classical.choose (hh_ex i hk) else 0
  have hg_spec : ∀ i < r + 1,
      g i < C.size ∧ fanout C (.var (xi i)) = 1 ∧ C.out.wire ≠ .var (xi i) ∧
      (C.gate (g i)).usesWire (.var (xi i)) ∧ (C.gate (g i)).ctrlOfWire (.var (xi i)) = false := by
    intro i hi; simp only [g, hi, dite_true]; exact Classical.choose_spec (hg_ex i hi)
  have hh_spec : ∀ i < r + 1,
      hf i < C.size ∧ fanout C (.var (ei i)) = 1 ∧ C.out.wire ≠ .var (ei i) ∧
      (C.gate (hf i)).usesWire (.var (ei i)) ∧ (C.gate (hf i)).ctrlOfWire (.var (ei i)) = true := by
    intro i hi; simp only [hf, hi, dite_true]; exact Classical.choose_spec (hh_ex i hi)
  -- Step 1c: Pairwise distinctness via `f1_pair_gates_ne`!
  have hpair_disj : ∀ i < r + 1, ∀ j < r + 1,
      (i ≠ j → g i ≠ g j) ∧ (i ≠ j → hf i ≠ hf j) ∧ g i ≠ hf j := by
    intro i hi j hj
    have hgi := hg_spec i hi; have hgj := hg_spec j hj
    have hhi := hh_spec i hi; have hhj := hh_spec j hj
    refine ⟨?_, ?_, ?_⟩
    · intro hij
      have hdep : DependsOn (restrictFn F (xi i) false) (xi j) := by
        let env := patchEnv env_h M (fun y => y != ei j)
        refine ⟨env, ?_⟩
        simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf0 : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) false) (xi i) false) u false) = false := by
          cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) false) (xi i) false) u false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 j hj with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              simp [update, hxi_ne_u j, hxi_inj j i (Ne.symm hij)] at h1
            · have hv : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hv] at h2
              rw [update_other _ (hei_ne_u j), update_other _ (hei_ne_xi j i hi), update_other _ (hei_ne_xi j j hj)] at h2
              simp [env, patchEnv_lt env_h M _ (hei_ltM j hj)] at h2
        have hht : h (update (update (update env (xi j) true) (xi i) false) u false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hxi_ltM i hi),
              eval_h_update_lt hdisj _ (hxi_ltM j hj), eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) true) (xi i) false) u false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
          refine ⟨hsat_G0_of_edges_true (r + 1) _
                    (fun v hv hvu _ => by
                      rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega),
                          update_other _ (by dsimp only [xi]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ ei j by dsimp only [ei]; rw [hGn]; omega])
                    (fun e he => by
                      rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega),
                          update_other _ (by dsimp only [xi]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show G0.n + (r + 1) + e < M by omega),
                            show G0.n + (r + 1) + e ≠ ei j by dsimp only [ei]; rw [hGn]; omega]),
                  Or.inr (Or.inr ⟨i, hi, by
                    have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv]
                    rw [update_other _ (hei_ne_u i), update_other _ (hei_ne_xi i i hi), update_other _ (hei_ne_xi i j hj)]
                    simp [env, patchEnv_lt env_h M _ (hei_ltM i hi), hei_inj i j hij]⟩),
                  fun k hk => ?_⟩
          by_cases hki : k = i
          · subst hki; right
            have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
            rw [update_other _ (hei_ne_u k), update_other _ (hei_ne_xi k k hk), update_other _ (hei_ne_xi k j hj)]
            simp [env, patchEnv_lt env_h M _ (hei_ltM k hk), hei_inj k j hij]
          · left; have hx : G0.n + k = xi k := rfl; rw [hx]
            rw [update_other _ (hxi_ne_u k), update_other _ (hxi_inj k i hki)]
            by_cases hkj : k = j
            · subst hkj; rw [update_same]
            · rw [update_other _ (hxi_inj k j hkj)]
              simp [env, patchEnv_lt env_h M _ (hxi_ltM k hk), hxi_ne_ei k j hk]
        rw [hf0, hht, hpt]; simp
      exact f1_pair_gates_ne hmin hsz (hxi_inj i j hij)
        hgi.1 hgj.1 hgi.2.1 hgi.2.2.1 hgi.2.2.2.1 hgi.2.2.2.2
        hgj.2.1 hgj.2.2.1 hgj.2.2.2.1 hgj.2.2.2.2 (Or.inl (Or.inl hdep))
    · intro hij
      have hdep : DependsOn (restrictFn F (ei i) true) (ei j) := by
        let env := patchEnv env_h M (fun y => y != xi j)
        refine ⟨env, ?_⟩
        simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf0 : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) false) (ei i) true) u false) = false := by
          cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) false) (ei i) true) u false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 j hj with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              rw [update_other _ (hxi_ne_u j), update_other _ (hxi_ne_ei j i hj), update_other _ (hxi_ne_ei j j hj)] at h1
              simp [env, patchEnv_lt env_h M _ (hxi_ltM j hj)] at h1
            · have hv : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hv] at h2
              simp [update, hei_ne_u j, hei_inj j i (Ne.symm hij)] at h2
        have hht : h (update (update (update env (ei j) true) (ei i) true) u false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hei_ltM i hi),
              eval_h_update_lt hdisj _ (hei_ltM j hj), eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) true) (ei i) true) u false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
          refine ⟨hsat_G0_of_edges_true (r + 1) _
                    (fun v hv hvu _ => by
                      rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                          update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ xi j by dsimp only [xi]; omega])
                    (fun e he => by
                      rw [update_other _ (by omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                          update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show G0.n + (r + 1) + e < M by omega),
                            show G0.n + (r + 1) + e ≠ xi j by dsimp only [xi]; omega]),
                  Or.inr (Or.inr ⟨i, hi, by
                    have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv]
                    rw [update_other _ (hei_ne_u i), update_same]⟩),
                  fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; right
            have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
            rw [update_other _ (hei_ne_u k), update_other _ (hei_inj k i (Ne.symm hij)), update_same]
          · left; have hx : G0.n + k = xi k := rfl; rw [hx]
            rw [update_other _ (hxi_ne_u k), update_other _ (hxi_ne_ei k i hk), update_other _ (hxi_ne_ei k j hk)]
            simp [env, patchEnv_lt env_h M _ (hxi_ltM k hk), hxi_inj k j hkj]
        rw [hf0, hht, hpt]; simp
      exact f1_pair_gates_ne hmin hsz (hei_inj i j hij)
        hhi.1 hhj.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2.1 hhi.2.2.2.2
        hhj.2.1 hhj.2.2.1 hhj.2.2.2.1 hhj.2.2.2.2 (Or.inl (Or.inl hdep))
    · have hdep : DependsOn (restrictFn F (xi i) false) (ei j) := by
        let env := patchEnv env_h M (fun y => y != xi j)
        refine ⟨env, ?_⟩
        simp only [F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf0 : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) false) (xi i) false) u false) = false := by
          cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) false) (xi i) false) u false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 j hj with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              by_cases hij : i = j
              · subst hij; simp [update, hxi_ne_u i] at h1
              · rw [update_other _ (hxi_ne_u j), update_other _ (hxi_inj j i (Ne.symm hij)),
                    update_other _ (hxi_ne_ei j j hj)] at h1
                simp [env, patchEnv_lt env_h M _ (hxi_ltM j hj)] at h1
            · have hv : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hv] at h2
              simp [update, hei_ne_u j, hei_ne_xi j i hi] at h2
        have hht : h (update (update (update env (ei j) true) (xi i) false) u false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (hxi_ltM i hi),
              eval_h_update_lt hdisj _ (hei_ltM j hj), eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn G) S0 (update (update (update env (ei j) true) (xi i) false) u false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
          refine ⟨hsat_G0_of_edges_true (r + 1) _
                    (fun v hv hvu _ => by
                      rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega),
                          update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ xi j by dsimp only [xi]; omega])
                    (fun e he => by
                      rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega),
                          update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                      simp [env, patchEnv_lt env_h M _ (show G0.n + (r + 1) + e < M by omega),
                            show G0.n + (r + 1) + e ≠ xi j by dsimp only [xi]; omega]),
                  Or.inr (Or.inr ⟨j, hj, by
                    have hv : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hv]
                    rw [update_other _ (hei_ne_u j), update_other _ (hei_ne_xi j i hi), update_same]⟩),
                  fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; right
            have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
            rw [update_other _ (hei_ne_u k), update_other _ (hei_ne_xi k i hi), update_same]
          · by_cases hki : k = i
            · subst hki; right
              have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
              rw [update_other _ (hei_ne_u k), update_other _ (hei_ne_xi k k hk), update_other _ (hei_inj k j hkj)]
              simp [env, patchEnv_lt env_h M _ (hei_ltM k hk), hei_ne_xi k j hj]
            · left; have hx : G0.n + k = xi k := rfl; rw [hx]
              rw [update_other _ (hxi_ne_u k), update_other _ (hxi_inj k i hki), update_other _ (hxi_ne_ei k j hk)]
              simp [env, patchEnv_lt env_h M _ (hxi_ltM k hk), hxi_inj k j hkj]
        rw [hf0, hht, hpt]; simp
      exact f1_pair_gates_ne hmin hsz (hxi_ne_ei i j hi)
        hgi.1 hhj.1 hgi.2.1 hgi.2.2.1 hgi.2.2.2.1 hgi.2.2.2.2
        hhj.2.1 hhj.2.2.1 hhj.2.2.2.1 hhj.2.2.2.2 (Or.inl (Or.inl hdep))
  -- Step 2: `U`, `H`, and `u_avoiding_wire_count`!
  let U := attachLeavesU (r + 1) g hf
  let H := attachLeavesH (r + 1) hf
  have hL_g_nd : ((List.range (r + 1)).map g).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < r + 1) → (L.map g).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
        exact (hpair_disj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..))).1 hba hab
    exact haux _ List.nodup_range (fun i hi => List.mem_range.mp hi)
  have hL_h_nd : ((List.range (r + 1)).map hf).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < r + 1) → (L.map hf).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
        exact (hpair_disj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..))).2.1 hba hab
    exact haux _ List.nodup_range (fun i hi => List.mem_range.mp hi)
  have hL_U_nd : ((List.range (r + 1)).map g ++ (List.range (r + 1)).map hf).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL_g_nd, hL_h_nd, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, hj, hgh⟩
    exact (hpair_disj i (List.mem_range.mp hi) j (List.mem_range.mp hj)).2.2 hgh.symm
  have hcount_U : countTrue U C.size = 2 * (r + 1) := by
    have hlt : ∀ x ∈ (List.range (r + 1)).map g ++ (List.range (r + 1)).map hf, x < C.size := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hg_spec i (List.mem_range.mp hi)).1
      · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1
    have hc := countTrue_mem_nodup _ C.size hL_U_nd hlt
    simp only [List.length_append, List.length_map, List.length_range] at hc
    change countTrue (fun k => ((List.range (r + 1)).map g ++ (List.range (r + 1)).map hf).contains k) C.size = _
    omega
  have hcount_H : countTrue H C.size = r + 1 := by
    have hlt : ∀ x ∈ (List.range (r + 1)).map hf, x < C.size := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1
    have hc := countTrue_mem_nodup _ C.size hL_h_nd hlt
    simp only [List.length_map, List.length_range] at hc
    exact hc
  have hU_sub : ∀ k < C.size, U k = true → constUnder C σ k = true := by
    intro k _ hUk
    have hmem := List.contains_iff_mem.mp hUk
    rw [List.mem_append] at hmem
    rcases hmem with hmg | hmh
    · rcases List.mem_map.mp hmg with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi; have hgi := hg_spec i hi'
      exact constUnder_of_ctrl_var hmin.1 σ hgi.1 hgi.2.2.2.1 (by rw [hσ_xi i hi', hgi.2.2.2.2])
    · rcases List.mem_map.mp hmh with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi; have hhi := hh_spec i hi'
      exact constUnder_of_ctrl_var hmin.1 σ hhi.1 hhi.2.2.2.1 (by rw [hσ_ei i hi', hhi.2.2.2.2])
  have hH_sub : ∀ k < C.size, H k = true → U k = true := fun k _ hHk =>
    List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp hHk))
  have hH_path : ∀ k < C.size, H k = true → ReachesOutAvoiding C U k := by
    intro k _ hHk
    rcases List.mem_map.mp (List.contains_iff_mem.mp hHk) with ⟨i, hi, rfl⟩
    have hi' := List.mem_range.mp hi; have hhi := hh_spec i hi'
    let τ : Nat → Option Bool := fun y => if y = ei i then none else σ y
    have hτ_free : τ (ei i) = none := by simp [τ]
    have hτ_geM : ∀ y, M ≤ y → τ y = none := fun y hy => by
      simp [τ, show y ≠ ei i by have := hei_ltM i hi'; omega, hσ_geM y hy]
    have honly : ∀ j < C.size, (C.gate j).usesWire (.var (ei i)) → j = hf i :=
      fun j hj huse => unique_consumer_of_fanout_le_one (by omega) hj hhi.1 huse hhi.2.2.2.1
    have hU_const : ∀ m < C.size, U m = true → m ≠ hf i → constUnder C τ m = true := by
      intro m _ hUm hne
      have hmem := List.contains_iff_mem.mp hUm
      rw [List.mem_append] at hmem
      rcases hmem with hmg | hmh
      · rcases List.mem_map.mp hmg with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj; have hgj := hg_spec j hj'
        exact constUnder_of_ctrl_var hmin.1 τ hgj.1 hgj.2.2.2.1 (by
          simp only [τ, hxi_ne_ei j i hj', ite_false, hσ_xi j hj', hgj.2.2.2.2])
      · rcases List.mem_map.mp hmh with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj; have hji : j ≠ i := fun e => hne (by rw [e])
        have hhj := hh_spec j hj'
        exact constUnder_of_ctrl_var hmin.1 τ hhj.1 hhj.2.2.2.1 (by
          simp only [τ, hei_inj j i hji, ite_false, hσ_ei j hj', hhj.2.2.2.2])
    have hdep_τ : DependsOn (restrictPartial F τ) (ei i) := by
      let j0 := if i = 0 then 1 else 0
      have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
      have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
      let env := patchEnv env_h M (fun _ => true)
      refine ⟨env, ?_⟩
      simp only [restrictPartial, F, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
      have hf0 : pinSwitches (protectedFn G) S0 (update (applyPartial τ (update env (ei i) false)) u false) = false := by
        cases hc : pinSwitches (protectedFn G) S0 (update (applyPartial τ (update env (ei i) false)) u false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mp hc).2.2 i hi' with h1 | h2
          · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
            simp [update, hxi_ne_u i, applyPartial, τ, hxi_ne_ei i i hi', hσ_xi i hi'] at h1
          · have hv : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hv] at h2
            simp [update, hei_ne_u i, applyPartial, τ] at h2
      have hht : h (update (applyPartial τ (update env (ei i) true)) u false) = true := by
        rw [eval_h_update_lt hdisj _ (by omega), eval_h_applyPartial_lt hdisj τ hτ_geM,
            eval_h_update_lt hdisj _ (hei_ltM i hi'), eval_h_patchEnv hdisj, henv_h]
      have hpt : pinSwitches (protectedFn G) S0 (update (applyPartial τ (update env (ei i) true)) u false) = true := by
        apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt (r + 1) _).mpr
        have hσ_old : ∀ v < G0.n, σ v = none := fun v hv => by
          dsimp only [σ, attachLeavesSigma]
          simp [show ¬ (G0.n ≤ v ∧ v < G0.n + (r + 1)) by omega,
                show ¬ (G0.n + (r + 1) + G0.edges.length ≤ v ∧
                        v < G0.n + (r + 1) + G0.edges.length + (r + 1)) by omega]
        refine ⟨hsat_G0_of_edges_true (r + 1) _
                  (fun v hv hvu _ => by
                    rw [update_other _ hvu]
                    simp [applyPartial, τ, show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega, hσ_old v hv,
                          update_other _ (show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega),
                          patchEnv_lt env_h M _ (show v < M by omega), env])
                  (fun j hj => by
                    rw [update_other _ (by omega)]
                    simp [applyPartial, τ, show G0.n + (r + 1) + j ≠ ei i by dsimp only [ei]; rw [hGn]; omega,
                          hσ_old_ed j hj,
                          update_other _ (show G0.n + (r + 1) + j ≠ ei i by dsimp only [ei]; rw [hGn]; omega),
                          patchEnv_lt env_h M _ (show G0.n + (r + 1) + j < M by omega), env]),
                Or.inr (Or.inr ⟨j0, hj0_lt, by
                  have hv : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl; rw [hv]
                  simp [update, hei_ne_u j0, applyPartial, τ, hei_inj j0 i hj0_ne, hσ_ei j0 hj0_lt]⟩),
                fun k hk => ?_⟩
        right
        have hv : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl; rw [hv]
        by_cases hki : k = i
        · subst hki; simp [update, hei_ne_u k, applyPartial, τ]
        · simp [update, hei_ne_u k, applyPartial, τ, hei_inj k i hki, hσ_ei k hk]
      rw [hf0, hht, hpt]; simp
    exact reachesOutAvoiding_of_dependsOn hmin.1 hmin.2.1 U τ hτ_free hhi.1 honly hhi.2.2.1 hU_const hdep_τ
  have hnc_σ : NonConst (restrictPartial F σ) := by
    rcases attachLeavesPinFn_restrict_sigma G0 u hu S0 hS0_lt (r := r + 1) (by omega) hM hdisj with ⟨φ, hφ⟩
    exact nonConst_of_var_equiv φ hnc_G0_true hφ
  have hwc := u_avoiding_wire_count hmin σ hnc_σ U H hU_sub hH_sub hH_path
  refine ⟨g, hf, hg_spec, hh_spec, hpair_disj, hU_sub, ?_⟩
  simp only [hcount_U, hcount_H] at hwc
  dsimp only [U, H] at hwc ⊢
  omega

/-! ## Section 3: Unified Conjoined + Pinned Star-Attachment Theorem -/

/-- Semantic characterization of `pinSwitches (protectedFn (attachEdgeVertex T0 p hp)) S0` at `x_u = true`. -/
theorem attachEdgeVertex_restrict_u_true_pin_iff (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (S0 : List Nat) (hS0_lt : ∀ v ∈ S0, v < T0.n) (env : Nat → Bool) :
    restrictFn (pinSwitches (protectedFn (attachEdgeVertex T0 p hp)) S0) T0.n true env = true ↔
      (∀ v < T0.n, v ≠ p →
        (if v ∈ S0 then false else env v) = true ∨
        ∃ (j : Nat) (hj : j < T0.edges.length),
          edgeIncident T0.edges[j] v = true ∧ env (T0.n + 1 + j) = true) ∧
      ((if p ∈ S0 then false else env p) = true ∨
       env (T0.n + 1 + T0.edges.length) = true ∨
       ∃ (j : Nat) (hj : j < T0.edges.length),
         edgeIncident T0.edges[j] p = true ∧ env (T0.n + 1 + j) = true) := by
  let G0 := attachEdgeVertex T0 p hp
  change restrictFn (pinSwitches (protectedFn G0) S0) T0.n true env = true ↔ _
  simp only [restrictFn, pinSwitches_eval]
  rw [protectedFn_iff]
  have hG0n : G0.n = T0.n + 1 := rfl
  have hG0e : G0.edges.length = T0.edges.length + 1 := by simp [G0, attachEdgeVertex]
  have hge_notS : ∀ y, T0.n ≤ y → y ∉ S0 := fun y hy hm => by have := hS0_lt y hm; omega
  have hedge_old : ∀ (j : Nat) (hj : j < T0.edges.length) (hj' : j < G0.edges.length),
      G0.edges[j]'hj' = T0.edges[j]'hj := fun j hj _ => by simp [G0, attachEdgeVertex, List.getElem_append_left hj]
  have hedge_p : G0.edges[T0.edges.length]'(by omega) = (p, T0.n) := by simp [G0, attachEdgeVertex]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv hvp
      rcases h v (by rw [hG0n]; omega) with hsw | ⟨j, hj, hinc, henv⟩
      · left; simp only [update, show v ≠ T0.n by omega, ite_false] at hsw; exact hsw
      · by_cases hj0 : j < T0.edges.length
        · rw [hedge_old j hj0 hj] at hinc
          right; refine ⟨j, hj0, hinc, ?_⟩
          simp only [hge_notS (G0.n + j) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + j ≠ T0.n by rw [hG0n]; omega] at henv
          exact henv
        · exfalso
          have hjeq : j = T0.edges.length := by omega
          subst hjeq; rw [hedge_p, edgeIncident_iff] at hinc
          rcases hinc with h1 | h2; exact hvp h1.symm; omega
    · rcases h p (by rw [hG0n]; omega) with hsw | ⟨j, hj, hinc, henv⟩
      · left; simp only [update, show p ≠ T0.n by omega, ite_false] at hsw; exact hsw
      · by_cases hj0 : j < T0.edges.length
        · rw [hedge_old j hj0 hj] at hinc
          right; right; refine ⟨j, hj0, hinc, ?_⟩
          simp only [hge_notS (G0.n + j) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + j ≠ T0.n by rw [hG0n]; omega] at henv
          exact henv
        · have hjeq : j = T0.edges.length := by omega
          subst hjeq; right; left
          simp only [hge_notS (G0.n + T0.edges.length) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + T0.edges.length ≠ T0.n by rw [hG0n]; omega] at henv
          exact henv
  · rintro ⟨hother, hp_cl⟩ v hv
    by_cases hvT : v < T0.n
    · by_cases hvp : v = p
      · subst hvp
        rcases hp_cl with hsw | hep | ⟨j, hj, hinc, henv⟩
        · left; simp only [update, show v ≠ T0.n by omega, ite_false]; exact hsw
        · right; refine ⟨T0.edges.length, by omega, by rw [hedge_p]; simp [edgeIncident], ?_⟩
          simp only [hge_notS (G0.n + T0.edges.length) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + T0.edges.length ≠ T0.n by rw [hG0n]; omega]
          exact hep
        · right; refine ⟨j, by omega, by rw [hedge_old j hj (by omega)]; exact hinc, ?_⟩
          simp only [hge_notS (G0.n + j) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + j ≠ T0.n by rw [hG0n]; omega]
          exact henv
      · rcases hother v hvT hvp with hsw | ⟨j, hj, hinc, henv⟩
        · left; simp only [update, show v ≠ T0.n by omega, ite_false]; exact hsw
        · right; refine ⟨j, by omega, by rw [hedge_old j hj (by omega)]; exact hinc, ?_⟩
          simp only [hge_notS (G0.n + j) (by rw [hG0n]; omega), ite_false, update,
                     show G0.n + j ≠ T0.n by rw [hG0n]; omega]
          exact henv
    · have hvu : v = T0.n := by rw [hG0n] at hv; omega
      subst hvu; left; simp [hge_notS T0.n (Nat.le_refl _), update]

/-- **Helper (Case `p ∈ S0`):** When `p ∈ S0`, edge `e_p` literally unpins `x_p`, so
    `H_p` is variable-equivalent to `conj h (pinSwitches (protectedFn T0) (S0.erase p))`! -/
theorem attachEdgeVertex_Hp_of_mem_S0 {h : BoolFn Nat} {M : Nat}
    (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (S0 : List Nat) (hS0_nd : S0.Nodup) (hS0_lt : ∀ v ∈ S0, v < T0.n) (hpS : p ∈ S0)
    (hM : T0.n + T0.edges.length + 2 ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x) :
    let G0 := attachEdgeVertex T0 p hp
    let H_p := restrictFn (conj h (pinSwitches (protectedFn G0) S0)) T0.n true
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      H_p (fun y => env (φ y)) = conj h (pinSwitches (protectedFn T0) (S0.erase p)) env := by
  intro G0 H_p
  let ep := T0.n + 1 + T0.edges.length
  let φ : Nat → Nat := fun y =>
    if y < T0.n then y
    else if y = ep then p
    else if y < ep then T0.n + (y - (T0.n + 1))
    else y
  refine ⟨φ, fun env => ?_⟩
  simp only [H_p, restrictFn, conj]
  have hh_eq : h (update (fun y => env (φ y)) T0.n true) = h env := by
    apply eq_of_agree_ge M hdisj
    intro y hy
    simp [update, show y ≠ T0.n by omega, φ, show ¬ (y < T0.n) by omega,
          show y ≠ ep by dsimp only [ep]; omega, show ¬ (y < ep) by dsimp only [ep]; omega]
  rw [hh_eq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  change restrictFn (pinSwitches (protectedFn G0) S0) T0.n true (fun y => env (φ y)) = true ↔ _
  rw [attachEdgeVertex_restrict_u_true_pin_iff T0 p hp S0 hS0_lt, pinSwitches_eval, protectedFn_iff]
  have hnot_er_p : p ∉ S0.erase p := fun hm => ((mem_erase_iff_of_nodup S0 p p hS0_nd).mp hm).2 rfl
  have hge_notEr : ∀ y, T0.n ≤ y → y ∉ S0.erase p := fun y hy hm => by
    have := hS0_lt y (List.mem_of_mem_erase hm); omega
  have hφ_v : ∀ v < T0.n, φ v = v := fun v hv => by simp [φ, hv]
  have hφ_ep : φ ep = p := by simp [φ, show ¬ (ep < T0.n) by dsimp only [ep]; omega]
  have hφ_ej : ∀ j < T0.edges.length, φ (T0.n + 1 + j) = T0.n + j := fun j hj => by
    simp [φ, show ¬ (T0.n + 1 + j < T0.n) by omega, show T0.n + 1 + j ≠ ep by dsimp only [ep]; omega,
          show T0.n + 1 + j < ep by dsimp only [ep]; omega]
  constructor
  · rintro ⟨hother, hp_cl⟩ v hv
    by_cases hvp : v = p
    · subst hvp
      rcases hp_cl with hsw | hep | ⟨j, hj, hinc, henv⟩
      · simp [hpS] at hsw
      · left; rw [hφ_ep] at hep; simp [hnot_er_p, hep]
      · right; rw [hφ_ej j hj] at henv; exact ⟨j, hj, hinc, by simp [hge_notEr (T0.n + j) (by omega), henv]⟩
    · have hm_iff : v ∈ S0.erase p ↔ v ∈ S0 := by
        rw [mem_erase_iff_of_nodup S0 p v hS0_nd]; exact ⟨fun h => h.1, fun h => ⟨h, hvp⟩⟩
      rcases hother v hv hvp with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hφ_v v hv] at hsw; simpa [hm_iff] using hsw
      · right; rw [hφ_ej j hj] at henv; exact ⟨j, hj, hinc, by simp [hge_notEr (T0.n + j) (by omega), henv]⟩
  · intro h0
    refine ⟨?_, ?_⟩
    · intro v hv hvp
      have hm_iff : v ∈ S0.erase p ↔ v ∈ S0 := by
        rw [mem_erase_iff_of_nodup S0 p v hS0_nd]; exact ⟨fun h => h.1, fun h => ⟨h, hvp⟩⟩
      rcases h0 v hv with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hφ_v v hv]; simpa [hm_iff] using hsw
      · right; simp [hge_notEr (T0.n + j) (by omega)] at henv
        exact ⟨j, hj, hinc, by rw [hφ_ej j hj]; exact henv⟩
    · rcases h0 p hp with hsw | ⟨j, hj, hinc, henv⟩
      · right; left; simp [hnot_er_p] at hsw; rw [hφ_ep]; exact hsw
      · right; right; simp [hge_notEr (T0.n + j) (by omega)] at henv
        exact ⟨j, hj, hinc, by rw [hφ_ej j hj]; exact henv⟩

/-- In any simple graph `G`, if `2 ≤ G.deg v`, then for ANY vertex `p`, `v` has an incident
    edge NOT incident to `p`. -/
theorem exists_edge_inc_not_inc_of_deg_ge_two (G : FinGraph) {v p : Nat} (hvp : v ≠ p)
    (hdeg : 2 ≤ G.deg v) :
    ∃ (j : Nat) (hj : j < G.edges.length),
      edgeIncident (G.edges[j]'hj) v = true ∧ edgeIncident (G.edges[j]'hj) p = false := by
  unfold FinGraph.deg at hdeg
  cases hinc : incidentEdgeIdxs G.edges v with
  | nil => rw [hinc] at hdeg; simp at hdeg
  | cons j1 rest =>
    cases rest with
    | nil => rw [hinc] at hdeg; simp at hdeg
    | cons j2 tail =>
      have hnd := incidentEdgeIdxs_nodup G.edges v
      rw [hinc, List.nodup_cons] at hnd
      have hjne : j1 ≠ j2 := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
      have hm1 : j1 ∈ incidentEdgeIdxs G.edges v := by rw [hinc]; exact List.mem_cons_self ..
      have hm2 : j2 ∈ incidentEdgeIdxs G.edges v := by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rcases (mem_incidentEdgeIdxs_iff G.edges v j1).mp hm1 with ⟨hj1, hinc1⟩
      rcases (mem_incidentEdgeIdxs_iff G.edges v j2).mp hm2 with ⟨hj2, hinc2⟩
      cases hp1 : edgeIncident (G.edges[j1]'hj1) p
      · exact ⟨j1, hj1, hinc1, hp1⟩
      · cases hp2 : edgeIncident (G.edges[j2]'hj2) p
        · exact ⟨j2, hj2, hinc2, hp2⟩
        · exfalso
          have hpair : ∀ (j : Nat) (hj : j < G.edges.length),
              edgeIncident (G.edges[j]'hj) v = true → edgeIncident (G.edges[j]'hj) p = true →
              G.edges[j]'hj = (v, p) ∨ G.edges[j]'hj = (p, v) := by
            intro j hj hv hp'
            rw [edgeIncident_iff] at hv hp'
            rcases hv with a | a <;> rcases hp' with b | b
            · exact (hvp (a.symm.trans b)).elim
            · left; exact Prod.ext a b
            · right; exact Prod.ext b a
            · exact (hvp (a.symm.trans b)).elim
          have heq := unique_edge_of_endpoints hj1 hj2 (hpair j1 hj1 hinc1 hp1) (hpair j2 hj2 hinc2 hp2)
          exact hjne heq

/-- **Helper (Case `p ∉ S0`):** When `p ∉ S0` and every `v ∈ S0` has `2 ≤ T0.deg v`,
    `e_p` is essential in `H_p` and `H_p|_{e_p = 0}` is variable-equivalent to
    `conj h (pinSwitches (protectedFn T0) S0)`, so `PIN_1(e_p = 0)` gives `+ 1`! -/
theorem attachEdgeVertex_Hp_of_not_mem_S0 {h : BoolFn Nat} {M B_T0 : Nat}
    (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (S0 : List Nat) (hS0 : ∀ v ∈ S0, v < T0.n ∧ 2 ≤ T0.deg v) (hpNotS : p ∉ S0)
    (hM : T0.n + T0.edges.length + 2 ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    (hT0_lb : FcLB (conj h (pinSwitches (protectedFn T0) S0)) B_T0) :
    let G0 := attachEdgeVertex T0 p hp
    let H_p := restrictFn (conj h (pinSwitches (protectedFn G0) S0)) T0.n true
    FcLB H_p (B_T0 + 1) ∧ NonConst H_p := by
  intro G0 H_p
  rcases hh_sat with ⟨env_h, henv_h⟩
  have hS0_lt : ∀ v ∈ S0, v < T0.n := fun v hv => (hS0 v hv).1
  let ep := T0.n + 1 + T0.edges.length
  let φ : Nat → Nat := fun y =>
    if y < T0.n then y
    else if y < ep then T0.n + (y - (T0.n + 1))
    else y
  have heq : ∀ env : Nat → Bool,
      restrictFn H_p ep false (fun y => env (φ y)) = conj h (pinSwitches (protectedFn T0) S0) env := by
    intro env
    simp only [H_p, restrictFn, conj]
    have hh_eq : h (update (update (fun y => env (φ y)) ep false) T0.n true) = h env := by
      apply eq_of_agree_ge M hdisj
      intro y hy
      simp [update, show y ≠ T0.n by omega, show y ≠ ep by dsimp only [ep]; omega,
            φ, show ¬ (y < T0.n) by omega, show ¬ (y < ep) by dsimp only [ep]; omega]
    rw [hh_eq]
    congr 1
    apply Bool.eq_iff_iff.mpr
    change restrictFn (pinSwitches (protectedFn G0) S0) T0.n true (update (fun y => env (φ y)) ep false) = true ↔ _
    rw [attachEdgeVertex_restrict_u_true_pin_iff T0 p hp S0 hS0_lt, pinSwitches_eval, protectedFn_iff]
    have hge_notS : ∀ y, T0.n ≤ y → y ∉ S0 := fun y hy hm => by have := hS0_lt y hm; omega
    have hφ_v : ∀ v < T0.n, update (fun y => env (φ y)) ep false v = env v := fun v hv => by
      simp [update, show v ≠ ep by dsimp only [ep]; omega, φ, hv]
    have hφ_ej : ∀ j < T0.edges.length, update (fun y => env (φ y)) ep false (T0.n + 1 + j) = env (T0.n + j) :=
      fun j hj => by
        simp [update, show T0.n + 1 + j ≠ ep by dsimp only [ep]; omega, φ,
              show ¬ (T0.n + 1 + j < T0.n) by omega, show T0.n + 1 + j < ep by dsimp only [ep]; omega]
    constructor
    · rintro ⟨hother, hp_cl⟩ v hv
      by_cases hvp : v = p
      · subst hvp
        rcases hp_cl with hsw | hep | ⟨j, hj, hinc, henv⟩
        · left; rw [hφ_v v hv] at hsw; exact hsw
        · simp [update, ep] at hep
        · right; rw [hφ_ej j hj] at henv; exact ⟨j, hj, hinc, by simp [hge_notS (T0.n + j) (by omega), henv]⟩
      · rcases hother v hv hvp with hsw | ⟨j, hj, hinc, henv⟩
        · left; rw [hφ_v v hv] at hsw; exact hsw
        · right; rw [hφ_ej j hj] at henv; exact ⟨j, hj, hinc, by simp [hge_notS (T0.n + j) (by omega), henv]⟩
    · intro h0
      refine ⟨?_, ?_⟩
      · intro v hv hvp
        rcases h0 v hv with hsw | ⟨j, hj, hinc, henv⟩
        · left; rw [hφ_v v hv]; exact hsw
        · right; simp [hge_notS (T0.n + j) (by omega)] at henv
          exact ⟨j, hj, hinc, by rw [hφ_ej j hj]; exact henv⟩
      · rcases h0 p hp with hsw | ⟨j, hj, hinc, henv⟩
        · left; rw [hφ_v p hp]; exact hsw
        · right; right; simp [hge_notS (T0.n + j) (by omega)] at henv
          exact ⟨j, hj, hinc, by rw [hφ_ej j hj]; exact henv⟩
  have hnc_T0 : NonConst (conj h (pinSwitches (protectedFn T0) S0)) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [conj]
    have hf : pinSwitches (protectedFn T0) S0 (patchEnv env_h M (fun _ => false)) = false := by
      cases hc : pinSwitches (protectedFn T0) S0 (patchEnv env_h M (fun _ => false))
      · rfl
      · exfalso
        rw [pinSwitches_eval, protectedFn_iff] at hc
        rcases hc p hp with h1 | ⟨j, hj, _, h2⟩
        · simp [hpNotS, patchEnv_lt env_h M _ (show p < M by omega)] at h1
        · simp [show T0.n + j ∉ S0 from fun hm => by have := hS0_lt _ hm; omega,
                patchEnv_lt env_h M _ (show T0.n + j < M by omega)] at h2
    have hht : h (patchEnv env_h M (fun _ => true)) = true := by rw [eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn T0) S0 (patchEnv env_h M (fun _ => true)) = true := by
      rw [pinSwitches_eval, protectedFn_iff]
      intro v hv
      by_cases hvS : v ∈ S0
      · rcases exists_edge_incident_of_deg_pos T0 v (by have := (hS0 v hvS).2; omega) with ⟨j, hj, hinc⟩
        exact Or.inr ⟨j, hj, hinc, by
          simp [show T0.n + j ∉ S0 from fun hm => by have := hS0_lt _ hm; omega,
                patchEnv_lt env_h M _ (show T0.n + j < M by omega)]⟩
      · exact Or.inl (by simp [hvS, patchEnv_lt env_h M _ (show v < M by omega)])
    rw [hf, hht, hpt]; simp
  have hdep_ep : DependsOn H_p ep := by
    let fbase : Nat → Bool := fun y =>
      if y < T0.n then decide (y ≠ p)
      else if h1 : T0.n + 1 ≤ y ∧ y < T0.n + 1 + T0.edges.length then
        !edgeIncident (T0.edges[y - (T0.n + 1)]'(by omega)) p
      else false
    let env := patchEnv env_h M fbase
    refine ⟨env, ?_⟩
    simp only [H_p, restrictFn, conj]
    have hf : pinSwitches (protectedFn G0) S0 (update (update env ep false) T0.n true) = false := by
      cases hc : pinSwitches (protectedFn G0) S0 (update (update env ep false) T0.n true)
      · rfl
      · exfalso
        change restrictFn (pinSwitches (protectedFn G0) S0) T0.n true (update env ep false) = true at hc
        rcases ((attachEdgeVertex_restrict_u_true_pin_iff T0 p hp S0 hS0_lt _).mp hc).2 with h1 | h2 | ⟨j, hj, hinc, h3⟩
        · simp [hpNotS, update, show p ≠ ep by dsimp only [ep]; omega, env,
                patchEnv_lt env_h M _ (show p < M by omega), fbase, hp] at h1
        · simp [update, ep] at h2
        · rw [update_other _ (by dsimp only [ep]; omega)] at h3
          dsimp only [env] at h3
          rw [patchEnv_lt env_h M _ (show T0.n + 1 + j < M by omega)] at h3
          simp [fbase, show ¬ (T0.n + 1 + j < T0.n) by omega,
                show T0.n + 1 ≤ T0.n + 1 + j ∧ T0.n + 1 + j < T0.n + 1 + T0.edges.length by omega,
                Nat.add_sub_cancel_left, hinc] at h3
    have hht : h (update (update env ep true) T0.n true) = true := by
      rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (by dsimp only [ep]; omega),
          eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G0) S0 (update (update env ep true) T0.n true) = true := by
      change restrictFn (pinSwitches (protectedFn G0) S0) T0.n true (update env ep true) = true
      rw [attachEdgeVertex_restrict_u_true_pin_iff T0 p hp S0 hS0_lt]
      refine ⟨fun v hv hvp => ?_, Or.inr (Or.inl (by simp [update, ep]))⟩
      by_cases hvS : v ∈ S0
      · rcases exists_edge_inc_not_inc_of_deg_ge_two T0 hvp (hS0 v hvS).2 with ⟨j, hj, hincv, hnotp⟩
        right; refine ⟨j, hj, hincv, ?_⟩
        rw [update_other _ (by dsimp only [ep]; omega)]
        dsimp only [env]
        rw [patchEnv_lt env_h M _ (show T0.n + 1 + j < M by omega)]
        simp [fbase, show ¬ (T0.n + 1 + j < T0.n) by omega,
              show T0.n + 1 ≤ T0.n + 1 + j ∧ T0.n + 1 + j < T0.n + 1 + T0.edges.length by omega,
              Nat.add_sub_cancel_left, hnotp]
      · left; simp [hvS, update, show v ≠ ep by dsimp only [ep]; omega, env,
                    patchEnv_lt env_h M _ (show v < M by omega), fbase, hv, hvp]
    rw [hf, hht, hpt]; simp
  exact ⟨pin1_add hdep_ep (nonConst_of_var_equiv φ hnc_T0 heq) (fcLB_of_var_equiv φ hT0_lb heq),
         dependsOn_nonConst hdep_ep⟩

/-- **Unified Conjoined + Pinned Star-Attachment Theorem (`r ≥ 1`):**
    Given ANY graph `T0`, `p < T0.n`, pinned list `S0` of vertices `< T0.n` with `1 ≤ T0.deg v`,
    and disjoint satisfiable `h`, let `G0 := attachEdgeVertex T0 p hp` and
    `H_p := restrictFn (conj h (pinSwitches (protectedFn G0) S0)) T0.n true`.
    If `FcLB H_p B_Hp` and `NonConst H_p`, then for ALL `r ≥ 1`:
      1. `FcLB (conj h (pinSwitches (protectedFn (starAttach T0 p hp r)) S0)) (B_Hp + 3 * r + 1)`
      2. `FcLB (restrictFn (conj h (pinSwitches (protectedFn (starAttach T0 p hp r)) S0)) T0.n false) (B_Hp + 3 * r)`! -/
theorem star_attach_conj_pin_lb {h : BoolFn Nat} {M B_Hp : Nat}
    (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (S0 : List Nat) (hS0 : ∀ v ∈ S0, v < T0.n ∧ 1 ≤ T0.deg v)
    (r : Nat) (hr : 1 ≤ r)
    (hM : T0.n + T0.edges.length + 2 * r + 2 ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    (hHp_lb : FcLB (restrictFn (conj h (pinSwitches (protectedFn (attachEdgeVertex T0 p hp)) S0)) T0.n true) B_Hp)
    (hHp_nc : NonConst (restrictFn (conj h (pinSwitches (protectedFn (attachEdgeVertex T0 p hp)) S0)) T0.n true)) :
    FcLB (conj h (pinSwitches (protectedFn (starAttach T0 p hp r)) S0)) (B_Hp + 3 * r + 1) ∧
    FcLB (restrictFn (conj h (pinSwitches (protectedFn (starAttach T0 p hp r)) S0)) T0.n false) (B_Hp + 3 * r) := by
  let G0 := attachEdgeVertex T0 p hp
  have hu0 : T0.n < G0.n := by simp [G0, attachEdgeVertex]
  have hG0n : G0.n = T0.n + 1 := rfl
  have hG0e : G0.edges.length = T0.edges.length + 1 := by simp [G0, attachEdgeVertex]
  have hS0_lt : ∀ v ∈ S0, v < T0.n := fun v hv => (hS0 v hv).1
  have hS0_G0 : ∀ v ∈ S0, v < G0.n ∧ v ≠ T0.n ∧ 1 ≤ G0.deg v := by
    intro v hv
    have ⟨hv_lt, hv_deg⟩ := hS0 v hv
    refine ⟨by omega, by omega, ?_⟩
    rcases exists_edge_incident_of_deg_pos T0 v (by omega) with ⟨j, hj, hinc⟩
    have hm : j ∈ incidentEdgeIdxs G0.edges v :=
      (mem_incidentEdgeIdxs_iff G0.edges v j).mpr ⟨by omega, by simp [G0, attachEdgeVertex, List.getElem_append_left hj, hinc]⟩
    unfold FinGraph.deg; cases hi : incidentEdgeIdxs G0.edges v with
    | nil => rw [hi] at hm; simp at hm
    | cons _ _ => simp
  have hS0_G0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ T0.n := fun v hv => ⟨(hS0_G0 v hv).1, (hS0_G0 v hv).2.1⟩
  rcases hh_sat with ⟨env_h, henv_h⟩
  -- Lifting helper: `PIN_1(x_u = 0)` lifts `B_Hp + 3*m` to `B_Hp + 3*m + 1`!
  have hlift : ∀ m ≥ 1, m ≤ r →
      FcLB (attachLeavesPinFn0 h G0 T0.n hu0 S0 m) (B_Hp + 3 * m) →
      FcLB (attachLeavesPinFn h G0 T0.n hu0 S0 m) (B_Hp + 3 * m + 1) := by
    intro m hm hmr hpin
    have hdep_u : DependsOn (attachLeavesPinFn h G0 T0.n hu0 S0 m) T0.n := by
      let fbase : Nat → Bool := fun y =>
        if y < G0.n + m then decide (y ≠ T0.n)
        else if y < G0.n + m + T0.edges.length then true
        else false
      let env := patchEnv env_h M fbase
      refine ⟨env, ?_⟩
      simp only [attachLeavesPinFn, conj]
      have hf : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update env T0.n false) = false := by
        cases hc : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update env T0.n false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt m _).mp hc).2.1 with h1 | ⟨j, hj, hinc, h2⟩ | ⟨i, hi, h3⟩
          · simp [update] at h1
          · by_cases hj0 : j < T0.edges.length
            · simp [G0, attachEdgeVertex, List.getElem_append_left hj0, edgeIncident_iff] at hinc
              have hwf := T0.wf_lt T0.edges[j] (List.getElem_mem hj0)
              rcases hinc with a | b <;> omega
            · have hjeq : j = T0.edges.length := by omega
              subst hjeq
              rw [update_other _ (by omega)] at h2
              dsimp only [env] at h2
              rw [patchEnv_lt env_h M _ (show G0.n + m + T0.edges.length < M by omega)] at h2
              simp [fbase, show ¬ (G0.n + m + T0.edges.length < G0.n + m) by omega] at h2
          · rw [update_other _ (by omega)] at h3
            dsimp only [env] at h3
            rw [patchEnv_lt env_h M _ (show G0.n + m + G0.edges.length + i < M by omega)] at h3
            simp [fbase, show ¬ (G0.n + m + G0.edges.length + i < G0.n + m) by omega,
                  show ¬ (G0.n + m + G0.edges.length + i < G0.n + m + T0.edges.length) by omega] at h3
      have hht : h (update env T0.n true) = true := by
        rw [eval_h_update_lt hdisj _ (by omega), eval_h_patchEnv hdisj, henv_h]
      have hpt : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update env T0.n true) = true := by
        apply (pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt m _).mpr
        refine ⟨fun v hv hvu => ?_, Or.inl (by simp [update]),
                fun i hi => Or.inl (by
                  rw [update_other _ (by omega)]
                  dsimp only [env]
                  rw [patchEnv_lt env_h M _ (show G0.n + i < M by omega)]
                  simp [fbase, show G0.n + i < G0.n + m by omega, show G0.n + i ≠ T0.n by omega])⟩
        by_cases hvS : v ∈ S0
        · rcases exists_edge_incident_of_deg_pos T0 v (by have := (hS0 v hvS).2; omega) with ⟨j, hj, hinc⟩
          right; refine ⟨j, by omega, by simp [G0, attachEdgeVertex, List.getElem_append_left hj, hinc], ?_⟩
          rw [update_other _ (by omega)]
          dsimp only [env]
          rw [patchEnv_lt env_h M _ (show G0.n + m + j < M by omega)]
          simp [fbase, show ¬ (G0.n + m + j < G0.n + m) by omega, show G0.n + m + j < G0.n + m + T0.edges.length by omega]
        · left; simp [hvS, update, hvu, env, patchEnv_lt env_h M _ (show v < M by omega), fbase, show v < G0.n + m by omega]
      rw [hf, hht, hpt]; simp
    have hnc_u0 : NonConst (attachLeavesPinFn0 h G0 T0.n hu0 S0 m) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
      have hf : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update (patchEnv env_h M (fun _ => false)) T0.n false) = false := by
        cases hc : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update (patchEnv env_h M (fun _ => false)) T0.n false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt m _).mp hc).2.2 0 (by omega) with h1 | h2
          · rw [update_other _ (by omega), patchEnv_lt env_h M _ (show G0.n + 0 < M by omega)] at h1; cases h1
          · rw [update_other _ (by omega), patchEnv_lt env_h M _ (show G0.n + m + G0.edges.length + 0 < M by omega)] at h2; cases h2
      have hht : h (update (patchEnv env_h M (fun _ => true)) T0.n false) = true := by
        rw [eval_h_update_lt hdisj _ (by omega), eval_h_patchEnv hdisj, henv_h]
      have hpt : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 m)) S0 (update (patchEnv env_h M (fun _ => true)) T0.n false) = true := by
        apply (pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt m _).mpr
        refine ⟨fun v hv hvu => ?_,
                Or.inr (Or.inr ⟨0, by omega, by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega)⟩),
                fun k hk => Or.inl (by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega))⟩
        by_cases hvS : v ∈ S0
        · rcases exists_edge_incident_of_deg_pos G0 v (by have := (hS0_G0 v hvS).2.2; omega) with ⟨j, hj, hinc⟩
          exact Or.inr ⟨j, hj, hinc, by rw [update_other _ (by omega)]; exact patchEnv_lt env_h M _ (by omega)⟩
        · exact Or.inl (by simp [hvS, update, hvu, patchEnv_lt env_h M _ (show v < M by omega)])
      rw [hf, hht, hpt]; simp
    exact pin1_add hdep_u hnc_u0 hpin
  -- Induct on `m` (`1 ≤ m ≤ r`)!
  suffices hmain : ∀ m, 1 ≤ m → m ≤ r →
      FcLB (attachLeavesPinFn h G0 T0.n hu0 S0 m) (B_Hp + 3 * m + 1) ∧
      FcLB (attachLeavesPinFn0 h G0 T0.n hu0 S0 m) (B_Hp + 3 * m) from
    hmain r hr (Nat.le_refl r)
  intro m hm hmr
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      -- Base `m = 1`: `SPLIT_2(x_1)` on `F1 := attachLeavesPinFn0 h G0 T0.n hu0 S0 1`, pinning `e_1 = true` on BOTH branches!
      let F1 := attachLeavesPinFn0 h G0 T0.n hu0 S0 1
      let x1 := T0.n + 1
      let ep := T0.n + 2 + T0.edges.length
      let e1 := T0.n + 2 + T0.edges.length + 1
      let H_p := restrictFn (conj h (pinSwitches (protectedFn G0) S0)) T0.n true
      have hG0_edge_old : ∀ (j : Nat) (hj : j < T0.edges.length) (hj' : j < G0.edges.length),
          G0.edges[j]'hj' = T0.edges[j]'hj := fun j hj _ => by simp [G0, attachEdgeVertex, List.getElem_append_left hj]
      have hG0_edge_p : G0.edges[T0.edges.length]'(by omega) = (p, T0.n) := by simp [G0, attachEdgeVertex]
      -- Equivalence helper: for BOTH `b1 ∈ {false, true}`, `F1|_{x1 = b1, e1 = true}` is variable-equivalent to `H_p`!
      let φH : Nat → Nat := fun y =>
        if y < T0.n then y
        else if y < T0.n + 2 then y
        else if y < T0.n + 2 + G0.edges.length then T0.n + 1 + (y - (T0.n + 2))
        else y
      have heq_Hp : ∀ (b1 : Bool) (env : Nat → Bool),
          restrictFn (restrictFn F1 x1 b1) e1 true (fun y => env (φH y)) = H_p env := by
        intro b1 env
        simp only [F1, H_p, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hh_eq : h (update (update (update (fun y => env (φH y)) e1 true) x1 b1) T0.n true) = h (update env T0.n true) := by
          apply eq_of_agree_ge M hdisj
          intro y hy
          simp [update, show y ≠ T0.n by omega, show y ≠ x1 by dsimp only [x1]; omega,
                show y ≠ e1 by dsimp only [e1]; omega, φH, show ¬ (y < T0.n) by omega,
                show ¬ (y < T0.n + 2) by omega, show ¬ (y < T0.n + 2 + G0.edges.length) by omega]
        have hh_eq' : h (update (update (update (fun y => env (φH y)) e1 true) x1 b1) T0.n false) = h (update env T0.n true) := by
          rw [← hh_eq]; apply eq_of_agree_ge M hdisj; intro y hy; simp [update, show y ≠ T0.n by omega]
        rw [hh_eq']
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1]
        change _ ↔ restrictFn (pinSwitches (protectedFn G0) S0) T0.n true env = true
        rw [attachEdgeVertex_restrict_u_true_pin_iff T0 p hp S0 hS0_lt]
        have hsw_v : ∀ v < T0.n, update (update (update (fun y => env (φH y)) e1 true) x1 b1) T0.n false v = env v :=
          fun v hv => by simp [update, show v ≠ T0.n by omega, show v ≠ x1 by dsimp only [x1]; omega,
                               show v ≠ e1 by dsimp only [e1]; omega, φH, hv]
        have hed_j : ∀ j < G0.edges.length,
            update (update (update (fun y => env (φH y)) e1 true) x1 b1) T0.n false (G0.n + 1 + j) = env (T0.n + 1 + j) :=
          fun j hj => by
            have h1 : G0.n + 1 + j = T0.n + 2 + j := by omega
            rw [h1]
            simp [update, show T0.n + 2 + j ≠ T0.n by omega, show T0.n + 2 + j ≠ x1 by dsimp only [x1]; omega,
                  show T0.n + 2 + j ≠ e1 by dsimp only [e1]; omega, φH,
                  show ¬ (T0.n + 2 + j < T0.n) by omega, show ¬ (T0.n + 2 + j < T0.n + 2) by omega,
                  show T0.n + 2 + j < T0.n + 2 + G0.edges.length by omega]
        have he1_val : update (update (update (fun y => env (φH y)) e1 true) x1 b1) T0.n false (G0.n + 1 + G0.edges.length + 0) = true := by
          have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
          rw [this]; simp [update, show e1 ≠ T0.n by dsimp only [e1]; omega, show e1 ≠ x1 by dsimp only [e1, x1]; omega]
        constructor
        · rintro ⟨hother, _, _⟩
          refine ⟨fun v hv hvp => ?_, ?_⟩
          · rcases hother v (by omega) (by omega) with hsw | ⟨j, hj, hinc, henv⟩
            · rw [hsw_v v hv] at hsw; exact Or.inl hsw
            · by_cases hj0 : j < T0.edges.length
              · rw [hG0_edge_old j hj0 hj] at hinc; rw [hed_j j hj] at henv
                exact Or.inr ⟨j, hj0, hinc, henv⟩
              · exfalso
                have hjeq : j = T0.edges.length := by omega
                subst hjeq; rw [hG0_edge_p, edgeIncident_iff] at hinc
                rcases hinc with a | b; exact hvp a.symm; omega
          · rcases hother p (by omega) (by omega) with hsw | ⟨j, hj, hinc, henv⟩
            · rw [hsw_v p hp] at hsw; exact Or.inl hsw
            · by_cases hj0 : j < T0.edges.length
              · rw [hG0_edge_old j hj0 hj] at hinc; rw [hed_j j hj] at henv
                exact Or.inr (Or.inr ⟨j, hj0, hinc, henv⟩)
              · have hjeq : j = T0.edges.length := by omega
                subst hjeq; rw [hed_j T0.edges.length hj] at henv
                exact Or.inr (Or.inl henv)
        · rintro ⟨hother, hp_cl⟩
          refine ⟨fun v hv hvu => ?_, Or.inr (Or.inr ⟨0, by omega, he1_val⟩), fun i hi => by
                    have hi0 : i = 0 := by omega
                    subst hi0; exact Or.inr he1_val⟩
          have hvT : v < T0.n := by omega
          by_cases hvp : v = p
          · subst hvp
            rcases hp_cl with hsw | hep' | ⟨j, hj, hinc, henv⟩
            · left; rw [hsw_v v hvT]; exact hsw
            · right; refine ⟨T0.edges.length, by omega, by rw [hG0_edge_p]; simp [edgeIncident], ?_⟩
              rw [hed_j T0.edges.length (by omega)]; exact hep'
            · right; refine ⟨j, by omega, by rw [hG0_edge_old j hj (by omega)]; exact hinc, ?_⟩
              rw [hed_j j (by omega)]; exact henv
          · rcases hother v hvT hvp with hsw | ⟨j, hj, hinc, henv⟩
            · left; rw [hsw_v v hvT]; exact hsw
            · right; refine ⟨j, by omega, by rw [hG0_edge_old j hj (by omega)]; exact hinc, ?_⟩
              rw [hed_j j (by omega)]; exact henv
      -- Witness: `F1` depends on `x1` (at `e1 = false, ep = true`, all `T0`-edges and non-`S0` switches `= true`)!
      have hdep_x1 : DependsOn F1 x1 := by
        let env := patchEnv env_h M (fun y => y != e1)
        refine ⟨env, ?_⟩
        simp only [F1, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0 (update (update env x1 false) T0.n false) = false := by
          cases hc : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0 (update (update env x1 false) T0.n false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mp hc).2.2 0 (by omega) with h1 | h2
            · have : G0.n + 0 = x1 := by dsimp only [x1]; omega
              rw [this, update_other _ (by dsimp only [x1]; omega), update_same] at h1; cases h1
            · have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
              rw [this, update_other _ (by dsimp only [e1]; omega), update_other _ (by dsimp only [e1, x1]; omega)] at h2
              dsimp only [env] at h2
              rw [patchEnv_lt env_h M _ (show e1 < M by dsimp only [e1]; omega)] at h2
              simp at h2
        have hht : h (update (update env x1 true) T0.n false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (by dsimp only [x1]; omega),
              eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0 (update (update env x1 true) T0.n false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mpr
          refine ⟨fun v hv hvu => ?_,
                  Or.inr (Or.inl ⟨T0.edges.length, by omega, by rw [hG0_edge_p]; simp [edgeIncident], by
                    rw [update_other _ (by omega), update_other _ (by dsimp only [x1]; omega)]
                    dsimp only [env]
                    rw [patchEnv_lt env_h M _ (show G0.n + 1 + T0.edges.length < M by omega)]
                    simp [show G0.n + 1 + T0.edges.length ≠ e1 by dsimp only [e1]; omega]⟩),
                  fun i hi => by
                    have hi0 : i = 0 := by omega
                    subst hi0; left; have : G0.n + 0 = x1 := by dsimp only [x1]; omega
                    rw [this, update_other _ (by dsimp only [x1]; omega), update_same]⟩
          by_cases hvS : v ∈ S0
          · rcases exists_edge_incident_of_deg_pos G0 v (by have := (hS0_G0 v hvS).2.2; omega) with ⟨j, hj, hinc⟩
            exact Or.inr ⟨j, hj, hinc, by
              rw [update_other _ (by omega), update_other _ (by dsimp only [x1]; omega)]
              dsimp only [env]
              rw [patchEnv_lt env_h M _ (show G0.n + 1 + j < M by omega)]
              simp [show G0.n + 1 + j ≠ e1 by dsimp only [e1]; omega]⟩
          · exact Or.inl (by
              simp [hvS, update, hvu, show v ≠ x1 by dsimp only [x1]; omega, env,
                    patchEnv_lt env_h M _ (show v < M by omega), show v ≠ e1 by dsimp only [e1]; omega])
        rw [hf, hht, hpt]; simp
      -- Both branches depend on `e1`!
      have hdep_e1_f : DependsOn (restrictFn F1 x1 false) e1 := by
        let env := patchEnv env_h M (fun _ => true)
        refine ⟨env, ?_⟩
        simp only [F1, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
            (update (update (update env e1 false) x1 false) T0.n false) = false := by
          cases hc : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
              (update (update (update env e1 false) x1 false) T0.n false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mp hc).2.2 0 (by omega) with h1 | h2
            · have : G0.n + 0 = x1 := by dsimp only [x1]; omega
              rw [this, update_other _ (by dsimp only [x1]; omega), update_same] at h1; cases h1
            · have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
              rw [this, update_other _ (by dsimp only [e1]; omega), update_other _ (by dsimp only [e1, x1]; omega),
                  update_same] at h2; cases h2
        have hht : h (update (update (update env e1 true) x1 false) T0.n false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (by dsimp only [x1]; omega),
              eval_h_update_lt hdisj _ (by dsimp only [e1]; omega), eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
            (update (update (update env e1 true) x1 false) T0.n false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mpr
          have he1_t : update (update (update env e1 true) x1 false) T0.n false (G0.n + 1 + G0.edges.length + 0) = true := by
            have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
            rw [this, update_other _ (by dsimp only [e1]; omega), update_other _ (by dsimp only [e1, x1]; omega), update_same]
          refine ⟨fun v hv hvu => ?_, Or.inr (Or.inr ⟨0, by omega, he1_t⟩), fun i hi => by
                    have hi0 : i = 0 := by omega
                    subst hi0; exact Or.inr he1_t⟩
          by_cases hvS : v ∈ S0
          · rcases exists_edge_incident_of_deg_pos G0 v (by have := (hS0_G0 v hvS).2.2; omega) with ⟨j, hj, hinc⟩
            exact Or.inr ⟨j, hj, hinc, by
              rw [update_other _ (by omega), update_other _ (by dsimp only [x1]; omega),
                  update_other _ (by dsimp only [e1]; omega)]
              exact patchEnv_lt env_h M _ (by omega)⟩
          · exact Or.inl (by
              simp [hvS, update, hvu, show v ≠ x1 by dsimp only [x1]; omega,
                    show v ≠ e1 by dsimp only [e1]; omega, env, patchEnv_lt env_h M _ (show v < M by omega)])
        rw [hf, hht, hpt]; simp
      have hdep_e1_t : DependsOn (restrictFn F1 x1 true) e1 := by
        let env := patchEnv env_h M (fun y => y != ep)
        refine ⟨env, ?_⟩
        simp only [F1, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj]
        have hf : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
            (update (update (update env e1 false) x1 true) T0.n false) = false := by
          cases hc : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
              (update (update (update env e1 false) x1 true) T0.n false)
          · rfl
          · exfalso
            rcases ((pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mp hc).2.1 with h1 | ⟨j, hj, hinc, h2⟩ | ⟨i, hi, h3⟩
            · simp [update] at h1
            · by_cases hj0 : j < T0.edges.length
              · rw [hG0_edge_old j hj0 hj, edgeIncident_iff] at hinc
                have hwf := T0.wf_lt T0.edges[j] (List.getElem_mem hj0)
                rcases hinc with a | b <;> omega
              · have hjeq : j = T0.edges.length := by omega
                subst hjeq
                have : G0.n + 1 + T0.edges.length = ep := by dsimp only [ep]; omega
                rw [this, update_other _ (by dsimp only [ep]; omega), update_other _ (by dsimp only [ep, x1]; omega),
                    update_other _ (by dsimp only [ep, e1]; omega)] at h2
                dsimp only [env] at h2
                rw [patchEnv_lt env_h M _ (show ep < M by dsimp only [ep]; omega)] at h2
                simp at h2
            · have hi0 : i = 0 := by omega
              subst hi0
              have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
              rw [this, update_other _ (by dsimp only [e1]; omega), update_other _ (by dsimp only [e1, x1]; omega),
                  update_same] at h3; cases h3
        have hht : h (update (update (update env e1 true) x1 true) T0.n false) = true := by
          rw [eval_h_update_lt hdisj _ (by omega), eval_h_update_lt hdisj _ (by dsimp only [x1]; omega),
              eval_h_update_lt hdisj _ (by dsimp only [e1]; omega), eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn (attachLeaves G0 T0.n hu0 1)) S0
            (update (update (update env e1 true) x1 true) T0.n false) = true := by
          apply (pinSwitches_attachLeaves_iff G0 T0.n hu0 S0 hS0_G0_lt 1 _).mpr
          have he1_t : update (update (update env e1 true) x1 true) T0.n false (G0.n + 1 + G0.edges.length + 0) = true := by
            have : G0.n + 1 + G0.edges.length + 0 = e1 := by dsimp only [e1]; omega
            rw [this, update_other _ (by dsimp only [e1]; omega), update_other _ (by dsimp only [e1, x1]; omega), update_same]
          refine ⟨fun v hv hvu => ?_, Or.inr (Or.inr ⟨0, by omega, he1_t⟩), fun i hi => by
                    have hi0 : i = 0 := by omega
                    subst hi0; exact Or.inr he1_t⟩
          by_cases hvS : v ∈ S0
          · rcases exists_edge_incident_of_deg_pos T0 v (by have := (hS0 v hvS).2; omega) with ⟨j, hj, hinc⟩
            exact Or.inr ⟨j, by omega, by rw [hG0_edge_old j hj (by omega)]; exact hinc, by
              rw [update_other _ (by omega), update_other _ (by dsimp only [x1]; omega),
                  update_other _ (by dsimp only [e1]; omega)]
              dsimp only [env]
              rw [patchEnv_lt env_h M _ (show G0.n + 1 + j < M by omega)]
              simp [show G0.n + 1 + j ≠ ep by dsimp only [ep]; omega]⟩
          · exact Or.inl (by
              simp [hvS, update, hvu, show v ≠ x1 by dsimp only [x1]; omega,
                    show v ≠ e1 by dsimp only [e1]; omega, env, patchEnv_lt env_h M _ (show v < M by omega),
                    show v ≠ ep by dsimp only [ep]; omega])
        rw [hf, hht, hpt]; simp
      have hbr_f : FcLB (restrictFn F1 x1 false) (B_Hp + 1) :=
        pin1_add hdep_e1_f (nonConst_of_var_equiv φH hHp_nc (heq_Hp false)) (fcLB_of_var_equiv φH hHp_lb (heq_Hp false))
      have hbr_t : FcLB (restrictFn F1 x1 true) (B_Hp + 1) :=
        pin1_add hdep_e1_t (nonConst_of_var_equiv φH hHp_nc (heq_Hp true)) (fcLB_of_var_equiv φH hHp_lb (heq_Hp true))
      have hF1_lb : FcLB F1 (B_Hp + 3 * 1) :=
        fcLB_mono (split2_add hdep_x1 (dependsOn_nonConst hdep_e1_f) (dependsOn_nonConst hdep_e1_t) hbr_f hbr_t) (by omega)
      exact ⟨hlift 1 (by omega) hmr hF1_lb, hF1_lb⟩
    | succ m0 =>
      -- Inductive step `m1 = m0 + 1 → m1 + 1` via `attachLeaves_wire_count_conj_pin`!
      let m1 := m0 + 1
      have hm1 : 1 ≤ m1 := by omega
      rcases ih hm1 (by omega) with ⟨hlb_full, hlb_pin⟩
      have hM_step : G0.n + G0.edges.length + 2 * (m1 + 1) ≤ M := by omega
      suffices hpin_next : FcLB (attachLeavesPinFn0 h G0 T0.n hu0 S0 (m1 + 1)) (B_Hp + 3 * (m1 + 1)) from
        ⟨hlift (m1 + 1) (by omega) hmr hpin_next, hpin_next⟩
      apply Classical.byContradiction
      intro hnot
      rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
      rcases attachLeaves_wire_count_conj_pin G0 T0.n hu0 S0 hS0_G0 hm1 hM_step hdisj ⟨env_h, henv_h⟩
        (B0_pin := B_Hp + 3 * m1) hlb_full hlb_pin hHp_nc hmin (by omega)
        with ⟨_, _, _, _, _, _, hwc⟩
      rcases attachLeavesPinFn_restrict_sigma G0 T0.n hu0 S0 hS0_G0_lt (r := m1 + 1) (by omega) hM_step hdisj
        with ⟨φσ, hφσ⟩
      have hdead := deadUnder_lb hmin.1 hmin.2.1 (attachLeavesSigma G0 (m1 + 1)) (fcLB_of_var_equiv φσ hHp_lb hφσ)
      omega

/-! ## Section 4: Pinned Vertex Deletion (`x_u = true`) & Pinned Lemma 4C -/

/-- **Pinned `x_u = true` Lower Bound via `deleteVertex`:**
    If every `v ∈ S0` (`v < G.n`, `v ≠ u`) has a degree-1 leaf neighbor in `G`, then pinning
    `x_u = true` in `pinSwitches (protectedFn G) S0` adds `G.deg u` via `PIN_1(e = false)` on
    each edge incident to `u`! -/
theorem fcLB_restrict_switch_true_pinSwitches_of_deleteVertex {G : FinGraph} {u : Nat} (hu : u < G.n)
    {S0 : List Nat}
    (hS0 : ∀ v ∈ S0, v < G.n ∧ v ≠ u ∧ 2 ≤ G.deg v ∧ ∃ w < G.n, G.adj v w ∧ G.deg w = 1)
    {B_del : Nat}
    (hdel : FcLB (pinSwitches (protectedFn (G.deleteVertex u hu)) (S0.map (shiftDownVert u))) B_del) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S0) u true) (B_del + G.deg u) := by
  let incEdges := (incidentEdgeIdxs G.edges u).map (fun j => G.n + j)
  have hS0_lt : ∀ v ∈ S0, v < G.n := fun v hv => (hS0 v hv).1
  have hS0_ne : ∀ v ∈ S0, v ≠ u := fun v hv => (hS0 v hv).2.1
  have hu_notS : u ∉ S0 := fun hm => hS0_ne u hm rfl
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S0 := fun y hy hm => by have := hS0_lt y hm; omega
  have hlen : incEdges.length = G.deg u := by simp [incEdges, FinGraph.deg]
  have hnd : incEdges.Nodup := by
    have hinj : ∀ (L : List Nat), L.Nodup → (L.map (fun j => G.n + j)).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have : b = a := by omega
        exact h.1 (this ▸ hb)
    exact hinj _ (incidentEdgeIdxs_nodup G.edges u)
  -- Helper: every `v ∈ S0` has a private edge NOT incident to `u` and NOT incident to any `w ≠ v, w ≠ u` adjacent to `u`!
  have hpriv_edge : ∀ v ∈ S0, ∀ w, v ≠ w → w ≠ u → G.adj u w →
      ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident (G.edges[j]'hj) v = true ∧
        edgeIncident (G.edges[j]'hj) u = false ∧
        edgeIncident (G.edges[j]'hj) w = false := by
    intro v hvS w hvw hwu huw
    have hvu := hS0_ne v hvS
    rcases (hS0 v hvS).2.2.2 with ⟨wv, hwv_lt, hvwv, hwv_deg⟩
    rcases adj_iff_exists_edge.mp hvwv with ⟨j, hj, he_j⟩
    rcases adj_iff_exists_edge.mp huw with ⟨juw, hjuw, he_juw⟩
    have hincv : edgeIncident (G.edges[j]'hj) v = true := by
      rcases he_j with h | h <;> simp [edgeIncident, h]
    have hincwv : edgeIncident (G.edges[j]'hj) wv = true := by
      rcases he_j with h | h <;> simp [edgeIncident, h]
    have hinc_u : edgeIncident (G.edges[juw]'hjuw) u = true := by
      rcases he_juw with h | h <;> simp [edgeIncident, h]
    have hinc_w : edgeIncident (G.edges[juw]'hjuw) w = true := by
      rcases he_juw with h | h <;> simp [edgeIncident, h]
    rcases deg_eq_one_elim hwv_deg with ⟨j0, _, _, hall0⟩
    have hj0_eq : j = j0 := hall0 j hj hincwv
    have hother_end : ∀ z, edgeIncident (G.edges[j]'hj) z = true → z = v ∨ z = wv := by
      intro z hiz
      rcases he_j with h | h <;> rw [h, edgeIncident_iff] at hiz <;> rcases hiz with a | a
      · exact Or.inl a.symm
      · exact Or.inr a.symm
      · exact Or.inr a.symm
      · exact Or.inl a.symm
    have hnotu : edgeIncident (G.edges[j]'hj) u = false := by
      cases hc : edgeIncident (G.edges[j]'hj) u
      · rfl
      · exfalso
        have hu_eq : u = wv := (hother_end u hc).resolve_left (Ne.symm hvu)
        have hjuw_eq : juw = j0 := hall0 juw hjuw (hu_eq ▸ hinc_u)
        have hjj : juw = j := hjuw_eq.trans hj0_eq.symm
        subst hjj
        have hw_or := hother_end w hinc_w
        rcases hw_or with hwv' | hwwv
        · exact hvw hwv'.symm
        · exact hwu (hwwv.trans hu_eq.symm)
    have hnotw : edgeIncident (G.edges[j]'hj) w = false := by
      cases hc : edgeIncident (G.edges[j]'hj) w
      · rfl
      · exfalso
        have hw_eq : w = wv := (hother_end w hc).resolve_left (Ne.symm hvw)
        have hjuw_eq : juw = j0 := hall0 juw hjuw (hw_eq ▸ hinc_w)
        have hjj : juw = j := hjuw_eq.trans hj0_eq.symm
        subst hjj
        have hu_or := hother_end u hinc_u
        rcases hu_or with huv' | huwv
        · exact hvu huv'.symm
        · exact hwu (hw_eq.trans huwv.symm)
    exact ⟨j, hj, hincv, hnotu, hnotw⟩
  rw [← hlen]
  -- `DependsOn` at every prefix of `incEdges`:
  have hdep_inc : ∀ (pre suf : List Nat) (x : Nat), incEdges = pre ++ x :: suf →
      DependsOn (restrictFalseList (restrictFn (pinSwitches (protectedFn G) S0) u true) pre) x := by
    intro pre suf x hsplit
    have hx_mem : x ∈ incEdges := by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    rcases List.mem_map.mp hx_mem with ⟨j, hj_inc, rfl⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hj_inc with ⟨hj, hinc_u⟩
    let w := if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1
    have hlt := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
    have hw_lt : w < G.n := by unfold w; split; exact hlt.2.1; exact hlt.1
    have hw_ne : w ≠ u := by
      unfold w; split
      · next h => intro heq; exact hlt.2.2 (h.trans heq.symm)
      · next h => exact h
    have hinc_w : edgeIncident (G.edges[j]'hj) w = true := by
      unfold w; rw [edgeIncident_iff]; split; exact Or.inr rfl; exact Or.inl rfl
    have huw : G.adj u w := by
      rw [adj_iff_exists_edge]
      refine ⟨j, hj, ?_⟩
      unfold w; split
      · next h => left; exact Prod.ext h rfl
      · next h =>
        have h2 : (G.edges[j]'hj).2 = u := by
          rw [edgeIncident_iff] at hinc_u; exact hinc_u.resolve_left h
        right; exact Prod.ext rfl h2
    have hx_not_pre : G.n + j ∉ pre := by
      have hnd' := hnd
      rw [hsplit, List.nodup_append] at hnd'
      intro hm; exact hnd'.2.2 (G.n + j) hm (G.n + j) (List.mem_cons_self ..) rfl
    -- Witness `env`: non-`w` switches `true`, `x_w = false`, every edge NOT incident to `u` or `w` is `true`,
    -- every edge incident to `u` or `w` is `false`!
    let env : Nat → Bool := fun y =>
      if y < G.n then decide (y ≠ w)
      else if h1 : G.n ≤ y ∧ y < G.n + G.edges.length then
        !edgeIncident (G.edges[y - G.n]'(by omega)) u && !edgeIncident (G.edges[y - G.n]'(by omega)) w
      else false
    refine ⟨env, ?_⟩
    rw [restrictFalseList_eval, restrictFalseList_eval]
    simp only [restrictFn, pinSwitches_eval]
    have hvert_not_pre : ∀ z < G.n, z ∉ pre := by
      intro z hz hm
      have : z ∈ incEdges := by rw [hsplit]; exact List.mem_append_left _ hm
      rcases List.mem_map.mp this with ⟨k, _, hk⟩; omega
    have hf : protectedFn G
        (fun y => if y ∈ S0 then false else update (fun y => if y ∈ pre then false else update env (G.n + j) false y) u true y) = false := by
      cases hc : protectedFn G
          (fun y => if y ∈ S0 then false else update (fun y => if y ∈ pre then false else update env (G.n + j) false y) u true y)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp hc w hw_lt with h1 | ⟨i, hi, hinc_iw, h2⟩
        · by_cases hwS : w ∈ S0
          · simp [hwS] at h1
          · simp [hwS, update, hw_ne, hvert_not_pre w hw_lt, show w ≠ G.n + j by omega, env, hw_lt] at h1
        · simp only [hge_notS (G.n + i) (by omega), ite_false, update, show G.n + i ≠ u by omega] at h2
          by_cases hip : G.n + i ∈ pre
          · simp [hip] at h2
          · simp only [hip, ite_false] at h2
            by_cases hij : i = j
            · subst hij; simp at h2
            · simp [env, show ¬ (G.n + i < G.n) by omega,
                    show G.n ≤ G.n + i ∧ G.n + i < G.n + G.edges.length by omega, Nat.add_sub_cancel_left, hinc_iw] at h2
    have ht : protectedFn G
        (fun y => if y ∈ S0 then false else update (fun y => if y ∈ pre then false else update env (G.n + j) true y) u true y) = true := by
      apply (protectedFn_iff G _).mpr
      intro v hv
      by_cases hvu : v = u
      · subst hvu; left; simp [hu_notS, update]
      · by_cases hvw : v = w
        · subst hvw; right
          exact ⟨j, hj, hinc_w, by simp [hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hx_not_pre]⟩
        · by_cases hvS : v ∈ S0
          · rcases hpriv_edge v hvS w hvw hw_ne huw with ⟨jv, hjv, hincv, hnotu, hnotw⟩
            have hjv_not_pre : G.n + jv ∉ pre := by
              intro hm
              have hmem : G.n + jv ∈ incEdges := by rw [hsplit]; exact List.mem_append_left _ hm
              rcases List.mem_map.mp hmem with ⟨k, hk_inc, hkeq⟩
              have hkjv : k = jv := by omega
              subst hkjv
              rcases (mem_incidentEdgeIdxs_iff G.edges u k).mp hk_inc with ⟨_, hinc_ku⟩
              rw [hnotu] at hinc_ku; cases hinc_ku
            have hjv_ne_j : jv ≠ j := fun e => by subst e; rw [hinc_u] at hnotu; cases hnotu
            right
            refine ⟨jv, hjv, hincv, ?_⟩
            simp [hge_notS (G.n + jv) (by omega), update, show G.n + jv ≠ u by omega, hjv_not_pre,
                  hjv_ne_j, env, show ¬ (G.n + jv < G.n) by omega,
                  show G.n ≤ G.n + jv ∧ G.n + jv < G.n + G.edges.length by omega,
                  Nat.add_sub_cancel_left, hnotu, hnotw]
          · left; simp [hvS, update, hvu, hvert_not_pre v hv, show v ≠ G.n + j by omega, env, hv, hvw]
    rw [hf, ht]; simp
  -- Exact equivalence after pinning all `incEdges` to `false`:
  let nonInc := nonIncidentIdxsAux G.edges 0 u
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
  have hnonInc_len : nonInc.length = (G.deleteVertex u hu).edges.length := by
    simp only [nonInc, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G.edges 0 u
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert u y
    else (G.n - 1) + findPosAux nonInc 0 (y - G.n)
  have hmem_map_sd : ∀ v < G.n, v ≠ u → (shiftDownVert u v ∈ S0.map (shiftDownVert u) ↔ v ∈ S0) := by
    intro v _ hvu
    constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
      have hav : a = v := shiftDown_inj (hS0_ne a ha) hvu heq
      exact hav ▸ ha
    · intro hv; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  have heq_del : ∀ env,
      restrictFalseList (restrictFn (pinSwitches (protectedFn G) S0) u true) incEdges (fun y => env (φ y)) =
      pinSwitches (protectedFn (G.deleteVertex u hu)) (S0.map (shiftDownVert u)) env := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [restrictFalseList_eval]
    simp only [restrictFn, pinSwitches_eval]
    rw [protectedFn_iff, protectedFn_iff]
    have hge_notMap : ∀ y, (G.deleteVertex u hu).n ≤ y → y ∉ S0.map (shiftDownVert u) := by
      intro y hy hm
      rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
      have ha_lt := hS0_lt a ha; have ha_ne := hS0_ne a ha
      simp only [FinGraph.deleteVertex, shiftDownVert] at hy
      split at hy <;> omega
    have hv_not_inc : ∀ v < G.n, v ∉ incEdges := fun v hv hm => by
      rcases List.mem_map.mp hm with ⟨k, _, hk⟩; omega
    constructor
    · intro h v hv
      have hvn : v < G.n - 1 := hv
      let w := shiftUpVert u v
      have hw_lt : w < G.n := by unfold w shiftUpVert; split <;> omega
      have hw_ne : w ≠ u := by unfold w shiftUpVert; split <;> omega
      have hsd : shiftDownVert u w = v := shiftDownVert_shiftUpVert u v
      rcases h w hw_lt with hsw | ⟨j, hj, hinc_w, henv⟩
      · left
        simp only [update, hw_ne, ite_false, hv_not_inc w hw_lt, φ, hw_lt, ite_true, hsd] at hsw
        by_cases hvM : v ∈ S0.map (shiftDownVert u)
        · have hwS : w ∈ S0 := (hmem_map_sd w hw_lt hw_ne).mp (hsd ▸ hvM)
          simp [hwS] at hsw
        · have hwNotS : w ∉ S0 := fun hm => hvM (hsd ▸ (hmem_map_sd w hw_lt hw_ne).mpr hm)
          simp [hwNotS] at hsw; simp [hvM, hsw]
      · simp only [hge_notS (G.n + j) (by omega), ite_false, update, show G.n + j ≠ u by omega] at henv
        by_cases hj_inc : G.n + j ∈ incEdges
        · simp [hj_inc] at henv
        · simp only [hj_inc, ite_false, φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left] at henv
          have hnot_u : edgeIncident (G.edges[j]'hj) u = false := by
            cases hc : edgeIncident (G.edges[j]'hj) u
            · rfl
            · exact (hj_inc (List.mem_map.mpr ⟨j, (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, hc⟩, rfl⟩)).elim
          have hj_nonInc : j ∈ nonInc :=
            (nonIncidentIdxsAux_mem_iff G.edges 0 u j).mpr ⟨Nat.zero_le j, by simpa using hj, by simpa using hnot_u⟩
          rcases List.getElem_of_mem hj_nonInc with ⟨idx, hidx, hget⟩
          have hpos : findPosAux nonInc 0 j = idx := by rw [← hget]; simpa using findPosAux_get hnonInc_nd 0 idx hidx
          have hidx_del : idx < (G.deleteVertex u hu).edges.length := hnonInc_len ▸ hidx
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 u idx hidx hidx_f with ⟨_, hj_lt0, heq_f, _⟩
          have he_del : (G.deleteVertex u hu).edges[idx]'hidx_del =
              (shiftDownVert u (G.edges[j]'hj).1, shiftDownVert u (G.edges[j]'hj).2) := by
            simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e u))[idx]'hidx_f = G.edges[j]'hj := by
              simpa [nonInc, hget] using heq_f.symm
            rw [hgf]
          have hinc_v : edgeIncident ((G.deleteVertex u hu).edges[idx]'hidx_del) v = true := by
            rw [he_del, edgeIncident_iff]
            rw [edgeIncident_iff] at hinc_w
            rcases hinc_w with h1 | h2
            · left; rw [h1, hsd]
            · right; rw [h2, hsd]
          right
          rw [hpos] at henv
          exact ⟨idx, hidx_del, hinc_v, by simp [hge_notMap ((G.deleteVertex u hu).n + idx) (by omega)]; exact henv⟩
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu; left; simp [hu_notS, update]
      · let v := shiftDownVert u w
        have hv_lt : v < (G.deleteVertex u hu).n := by
          simp only [FinGraph.deleteVertex, v, shiftDownVert]; split <;> omega
        rcases h v hv_lt with hsw | ⟨idx, hidx_del, hinc_v, henv⟩
        · left
          by_cases hwS : w ∈ S0
          · have hvM : v ∈ S0.map (shiftDownVert u) := (hmem_map_sd w hw hwu).mpr hwS
            simp [hvM] at hsw
          · have hvNotM : v ∉ S0.map (shiftDownVert u) := fun hm => hwS ((hmem_map_sd w hw hwu).mp hm)
            simp [hvNotM] at hsw
            simp [hwS, update, hwu, hv_not_inc w hw, φ, hw, v, hsw]
        · have hidx_ni : idx < nonInc.length := hnonInc_len ▸ hidx_del
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 u idx hidx_ni hidx_f with ⟨_, hj_lt0, heq_f, hnot_u0⟩
          let j := nonInc[idx]'hidx_ni
          have hj_lt : j < G.edges.length := by simpa [j, nonInc] using hj_lt0
          have hnot_u : edgeIncident (G.edges[j]'hj_lt) u = false := by simpa [j, nonInc] using hnot_u0
          have hj_not_inc : G.n + j ∉ incEdges := by
            intro hm; rcases List.mem_map.mp hm with ⟨k, hk, hkeq⟩
            have hkj : k = j := by omega
            rcases (mem_incidentEdgeIdxs_iff G.edges u k).mp hk with ⟨hk_lt, hinc_ku⟩
            have heq_e : G.edges[k]'hk_lt = G.edges[j]'hj_lt := by congr 1
            rw [heq_e, hnot_u] at hinc_ku; cases hinc_ku
          have hpos : findPosAux nonInc 0 j = idx := by simpa [j] using findPosAux_get hnonInc_nd 0 idx hidx_ni
          have he_del : (G.deleteVertex u hu).edges[idx]'hidx_del =
              (shiftDownVert u (G.edges[j]'hj_lt).1, shiftDownVert u (G.edges[j]'hj_lt).2) := by
            simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e u))[idx]'hidx_f = G.edges[j]'hj_lt := by
              simpa [j, nonInc] using heq_f.symm
            rw [hgf]
          have hinc_w : edgeIncident (G.edges[j]'hj_lt) w = true := by
            rw [he_del, edgeIncident_iff] at hinc_v
            have h1_ne : (G.edges[j]'hj_lt).1 ≠ u := fun e => by simp [edgeIncident, e] at hnot_u
            have h2_ne : (G.edges[j]'hj_lt).2 ≠ u := fun e => by simp [edgeIncident, e] at hnot_u
            rw [edgeIncident_iff]
            rcases hinc_v with h1 | h2
            · left; exact shiftDown_inj h1_ne hwu h1
            · right; exact shiftDown_inj h2_ne hwu h2
          right
          simp only [hge_notMap ((G.deleteVertex u hu).n + idx) (by omega), ite_false] at henv
          refine ⟨j, hj_lt, hinc_w, ?_⟩
          simp [hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hj_not_inc,
                φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left, hpos]
          exact henv
  -- NonConst of `pinSwitches (protectedFn (G.deleteVertex u hu)) (S0.map (shiftDownVert u))` when `incEdges ≠ []`:
  by_cases hdeg0 : G.deg u = 0
  · have hemp : incEdges = [] := by
      cases h : incEdges
      · rfl
      · rw [h] at hlen; simp at hlen; omega
    have h0 : restrictFn (pinSwitches (protectedFn G) S0) u true =
        restrictFalseList (restrictFn (pinSwitches (protectedFn G) S0) u true) incEdges := by
      rw [hemp]; rfl
    rw [h0, hlen, hdeg0, Nat.add_zero]
    exact fcLB_of_var_equiv φ hdel heq_del
  · -- `1 ≤ G.deg u`, so `(G.deleteVertex u hu).n ≥ 1`, and we apply `pin1_false_list`!
    have hdel_n : 1 ≤ (G.deleteVertex u hu).n := by
      rcases exists_edge_incident_of_deg_pos G u (by omega) with ⟨j, hj, hinc⟩
      have hwf := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
      simp only [FinGraph.deleteVertex]; omega
    have hnc_del : NonConst (pinSwitches (protectedFn (G.deleteVertex u hu)) (S0.map (shiftDownVert u))) := by
      let H := G.deleteVertex u hu
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [pinSwitches_eval]
      have hf : protectedFn H (fun y => if y ∈ S0.map (shiftDownVert u) then false else false) = false := by
        cases hc : protectedFn H (fun y => if y ∈ S0.map (shiftDownVert u) then false else false)
        · rfl
        · exfalso
          have h0H : 0 < H.n := by change 1 ≤ H.n at hdel_n; omega
          rcases (protectedFn_iff H _).mp hc 0 h0H with h1 | ⟨_, _, _, h2⟩
          · split at h1 <;> cases h1
          · split at h2 <;> cases h2
      have ht : protectedFn H (fun y => if y ∈ S0.map (shiftDownVert u) then false else true) = true := by
        apply (protectedFn_iff H _).mpr
        intro v hv
        by_cases hvM : v ∈ S0.map (shiftDownVert u)
        · rcases List.mem_map.mp hvM with ⟨a, haS, rfl⟩
          have ha_ne := hS0_ne a haS
          rcases exists_edge_inc_not_inc_of_deg_ge_two G ha_ne (hS0 a haS).2.2.1 with ⟨ja, hja, hinc_a, hnot_u⟩
          have hja_ni : ja ∈ nonInc :=
            (nonIncidentIdxsAux_mem_iff G.edges 0 u ja).mpr ⟨Nat.zero_le ja, by simpa using hja, by simpa using hnot_u⟩
          rcases List.getElem_of_mem hja_ni with ⟨idx, hidx, hget⟩
          have hidx_del : idx < H.edges.length := hnonInc_len ▸ hidx
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 u idx hidx hidx_f with ⟨_, _, heq_f, _⟩
          have he_del : H.edges[idx]'hidx_del =
              (shiftDownVert u (G.edges[ja]'hja).1, shiftDownVert u (G.edges[ja]'hja).2) := by
            simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e u))[idx]'hidx_f = G.edges[ja]'hja := by
              simpa [nonInc, hget] using heq_f.symm
            rw [hgf]
          have hinc_sd : edgeIncident (H.edges[idx]'hidx_del) (shiftDownVert u a) = true := by
            rw [he_del, edgeIncident_iff]
            rw [edgeIncident_iff] at hinc_a
            rcases hinc_a with h1 | h2
            · left; rw [h1]
            · right; rw [h2]
          have hnot_map : H.n + idx ∉ S0.map (shiftDownVert u) := by
            intro hm; rcases List.mem_map.mp hm with ⟨b, hbS, hbeq⟩
            have hb_lt := hS0_lt b hbS; have hb_ne := hS0_ne b hbS
            simp only [H, FinGraph.deleteVertex, shiftDownVert] at hbeq
            split at hbeq <;> omega
          exact Or.inr ⟨idx, hidx_del, hinc_sd, by simp [hnot_map]⟩
        · exact Or.inl (by simp [hvM])
      rw [hf, ht]; simp
    have hres := pin1_false_list incEdges (restrictFn (pinSwitches (protectedFn G) S0) u true) B_del
      hdep_inc (fun _ => nonConst_of_var_equiv φ hnc_del heq_del) (fcLB_of_var_equiv φ hdel heq_del)
    exact hres

/-- **Pinned Lemma 4C (Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem with Pinned Set `S0`):**
    Powers Theorem 8 Step 3.1 (eliminating `r ≥ 2` leaves at any degree-2 cycle hub `u` with
    arbitrary other pinned hubs `S0` already pinned to `false`). -/
theorem lemma_4C_pinned (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hdeg : G0.deg u = 2)
    (hdel_n : 1 ≤ (G0.deleteVertex u hu).n)
    (S0 : List Nat)
    (hS0_priv : ∀ v ∈ S0, v < G0.n ∧ v ≠ u ∧
      ∃ (j : Nat) (hj : j < G0.edges.length),
        edgeIncident (G0.edges[j]'hj) v = true ∧ edgeIncident (G0.edges[j]'hj) u = false)
    (B_del : Nat)
    (hG0_true_lb : FcLB (restrictFn (pinSwitches (protectedFn G0) S0) u true) (B_del + 2))
    (hbase_full : FcLB (pinSwitches (protectedFn (attachLeaves G0 u hu 1)) S0) (B_del + 7))
    (hbase_pin : FcLB (restrictFn (pinSwitches (protectedFn (attachLeaves G0 u hu 1)) S0) u false) (B_del + 6)) :
    ∀ r ≥ 1,
      FcLB (pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0) (B_del + 3 * r + 4) ∧
      FcLB (restrictFn (pinSwitches (protectedFn (attachLeaves G0 u hu r)) S0) u false) (B_del + 3 * r + 3) := by
  have hS0_lt : ∀ v ∈ S0, v < G0.n ∧ v ≠ u := fun v hv => ⟨(hS0_priv v hv).1, (hS0_priv v hv).2.1⟩
  have hS0_deg : ∀ v ∈ S0, v < G0.n ∧ v ≠ u ∧ 1 ≤ G0.deg v := by
    intro v hv
    rcases hS0_priv v hv with ⟨hv_lt, hv_ne, j, hj, hinc, _⟩
    refine ⟨hv_lt, hv_ne, ?_⟩
    have hm : j ∈ incidentEdgeIdxs G0.edges v := (mem_incidentEdgeIdxs_iff G0.edges v j).mpr ⟨hj, hinc⟩
    unfold FinGraph.deg; cases hi : incidentEdgeIdxs G0.edges v with
    | nil => rw [hi] at hm; simp at hm
    | cons _ _ => simp
  have hG0n_ge2 : 2 ≤ G0.n := by have : (G0.deleteVertex u hu).n = G0.n - 1 := rfl; omega
  have hnc_G0_true : NonConst (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn G0) S0)) u true) := by
    let v0 := if u = 0 then 1 else 0
    have hv0_lt : v0 < G0.n := by unfold v0; split <;> omega
    have hv0_ne : v0 ≠ u := by unfold v0; split <;> omega
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn, conj, Bool.true_and, pinSwitches_eval]
    have hf : protectedFn G0 (fun y => if y ∈ S0 then false else update (fun _ => false) u true y) = false := by
      cases hc : protectedFn G0 (fun y => if y ∈ S0 then false else update (fun _ => false) u true y)
      · rfl
      · exfalso
        rcases (protectedFn_iff G0 _).mp hc v0 hv0_lt with h1 | ⟨j, _, _, h2⟩
        · by_cases h : v0 ∈ S0 <;> simp [h, update, hv0_ne] at h1
        · simp [show G0.n + j ∉ S0 from fun hm => by have := (hS0_lt _ hm).1; omega,
                update, show G0.n + j ≠ u by omega] at h2
    have ht : protectedFn G0 (fun y => if y ∈ S0 then false else update (fun _ => true) u true y) = true := by
      apply (protectedFn_iff G0 _).mpr
      intro v hv
      by_cases hvS : v ∈ S0
      · rcases hS0_priv v hvS with ⟨_, _, j, hj, hinc, _⟩
        exact Or.inr ⟨j, hj, hinc, by
          simp [show G0.n + j ∉ S0 from fun hm => by have := (hS0_lt _ hm).1; omega,
                update, show G0.n + j ≠ u by omega]⟩
      · left
        by_cases hvu : v = u
        · subst hvu; simp [hvS, update]
        · simp [hvS, update, hvu]
    rw [hf, ht]; simp
  have hlb_G0_true' : FcLB (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn G0) S0)) u true) (B_del + 2) :=
    fcLB_of_eq hG0_true_lb (fun env => by simp [restrictFn, conj])
  rcases exists_edge_incident_of_deg_pos G0 u (by omega) with ⟨j0, hj0_lt, hj0_inc⟩
  -- Helper: `PIN_1(x_u = 0)` lifts `B_del + 3*m + 3` to `B_del + 3*m + 4`!
  have hlift : ∀ m ≥ 1,
      FcLB (restrictFn (pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0) u false) (B_del + 3 * m + 3) →
      FcLB (pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0) (B_del + 3 * m + 4) := by
    intro m hm hpin
    have hdep_u : DependsOn (pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0) u := by
      let env : Nat → Bool := fun y =>
        if y < G0.n + m then decide (y ≠ u)
        else if h1 : G0.n + m ≤ y ∧ y < G0.n + m + G0.edges.length then
          !edgeIncident (G0.edges[y - (G0.n + m)]'(by omega)) u
        else false
      refine ⟨env, ?_⟩
      have hf : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update env u false) = false := by
        cases hc : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update env u false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt m _).mp hc).2.1 with h1 | ⟨j, hj, hinc, h2⟩ | ⟨i, hi, h3⟩
          · simp [update] at h1
          · rw [update_other _ (by omega)] at h2
            simp [env, show ¬ (G0.n + m + j < G0.n + m) by omega,
                  show G0.n + m ≤ G0.n + m + j ∧ G0.n + m + j < G0.n + m + G0.edges.length by omega,
                  Nat.add_sub_cancel_left, hinc] at h2
          · rw [update_other _ (by omega)] at h3
            simp [env, show ¬ (G0.n + m + G0.edges.length + i < G0.n + m) by omega,
                  show ¬ (G0.n + m + G0.edges.length + i < G0.n + m + G0.edges.length) by omega] at h3
      have ht : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update env u true) = true := by
        apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt m _).mpr
        refine ⟨fun v hv hvu => ?_, Or.inl (by simp [update]),
                fun i hi => Or.inl (by
                  rw [update_other _ (by omega)]
                  simp [env, show G0.n + i < G0.n + m by omega, show G0.n + i ≠ u by omega])⟩
        by_cases hvS : v ∈ S0
        · rcases hS0_priv v hvS with ⟨_, _, j, hj, hincv, hnotu⟩
          exact Or.inr ⟨j, hj, hincv, by
            rw [update_other _ (by omega)]
            simp [env, show ¬ (G0.n + m + j < G0.n + m) by omega,
                  show G0.n + m ≤ G0.n + m + j ∧ G0.n + m + j < G0.n + m + G0.edges.length by omega,
                  Nat.add_sub_cancel_left, hnotu]⟩
        · exact Or.inl (by simp [hvS, update, hvu, env, show v < G0.n + m by omega])
      rw [hf, ht]; simp
    have hnc_u0 : NonConst (restrictFn (pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0) u false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn]
      have hf : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update (fun _ => false) u false) = false := by
        cases hc : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update (fun _ => false) u false)
        · rfl
        · exfalso
          rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt m _).mp hc).2.2 0 (by omega) with h1 | h2
          · rw [update_other _ (by omega)] at h1; cases h1
          · rw [update_other _ (by omega)] at h2; cases h2
      have ht : pinSwitches (protectedFn (attachLeaves G0 u hu m)) S0 (update (fun _ => true) u false) = true := by
        apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt m _).mpr
        refine ⟨fun v hv hvu => ?_,
                Or.inr (Or.inr ⟨0, by omega, by rw [update_other _ (by omega)]⟩),
                fun k _ => Or.inl (by rw [update_other _ (by omega)])⟩
        by_cases hvS : v ∈ S0
        · rcases hS0_priv v hvS with ⟨_, _, j, hj, hinc, _⟩
          exact Or.inr ⟨j, hj, hinc, by rw [update_other _ (by omega)]⟩
        · exact Or.inl (by simp [hvS, update, hvu])
      rw [hf, ht]; simp
    exact pin1_add hdep_u hnc_u0 hpin
  -- Induct on `r ≥ 1`!
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => exact ⟨hbase_full, hbase_pin⟩
    | succ r0 =>
      let r1 := r0 + 1
      have hr1 : 1 ≤ r1 := by omega
      rcases ih hr1 with ⟨hlb_r_full, hlb_r_pin⟩
      let N := r1 + 1
      have hN2 : 2 ≤ N := by omega
      let G := attachLeaves G0 u hu N
      let F := restrictFn (pinSwitches (protectedFn G) S0) u false
      let Fconj := attachLeavesPinFn0 (fun _ => true) G0 u hu S0 N
      have hFFconj : F = Fconj := funext (fun env => by simp [F, Fconj, attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj, G])
      let σ := attachLeavesSigma G0 N
      let xi (i : Nat) := G0.n + i
      let ei (i : Nat) := G.n + G0.edges.length + i
      have hGn : G.n = G0.n + N := rfl
      let B0_pin := B_del + 3 * r1 + 3
      suffices hpinN : FcLB F (B0_pin + 3) by
        have hpinN' : FcLB F (B_del + 3 * N + 3) := fcLB_mono hpinN (by dsimp only [B0_pin, N]; omega)
        exact ⟨hlift N (by omega) hpinN', hpinN'⟩
      apply Classical.byContradiction
      intro hnot
      rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
      have hmin_conj : IsMinCircuit C Fconj := hFFconj ▸ hmin
      have hlb_full_conj : FcLB (attachLeavesPinFn (fun _ => true) G0 u hu S0 r1) (B0_pin + 1) :=
        fcLB_of_eq (fcLB_mono hlb_r_full (by dsimp only [B0_pin, r1]; omega)) (fun env => by simp [attachLeavesPinFn, conj, r1])
      have hlb_pin_conj : FcLB (attachLeavesPinFn0 (fun _ => true) G0 u hu S0 r1) B0_pin :=
        fcLB_of_eq hlb_r_pin (fun env => by simp [attachLeavesPinFn0, attachLeavesPinFn, restrictFn, conj, r1])
      have hdisj_true : ∀ x < G0.n + G0.edges.length + 2 * (r1 + 1), ¬ DependsOn (fun _ : Nat → Bool => true) x :=
        fun _ _ ⟨_, hne⟩ => hne rfl
      rcases attachLeaves_wire_count_conj_pin G0 u hu S0 hS0_deg hr1 (Nat.le_refl _) hdisj_true ⟨fun _ => true, rfl⟩
        hlb_full_conj hlb_pin_conj hnc_G0_true hmin_conj hsz
        with ⟨g, h, hg_spec, hh_spec, hpair_disj, hU_sub, hwc⟩
      let U := attachLeavesU N g h
      let H := attachLeavesH N h
      let S' : Nat → Bool := fun k => constUnder C σ k && !U k
      let Sstar : Nat → Bool := fun k => S' k && decide (ReachesOutAvoiding C U k)
      let Sdead : Nat → Bool := fun k => S' k && !decide (ReachesOutAvoiding C U k)
      let T : Nat → Bool := fun k => Sstar k || frontierUnder C σ k
      change ∀ i < N, g i < C.size ∧ fanout C (.var (xi i)) = 1 ∧ C.out.wire ≠ .var (xi i) ∧
        (C.gate (g i)).usesWire (.var (xi i)) ∧ (C.gate (g i)).ctrlOfWire (.var (xi i)) = false at hg_spec
      change ∀ i < N, h i < C.size ∧ fanout C (.var (ei i)) = 1 ∧ C.out.wire ≠ .var (ei i) ∧
        (C.gate (h i)).usesWire (.var (ei i)) ∧ (C.gate (h i)).ctrlOfWire (.var (ei i)) = true at hh_spec
      change ∀ i < N, ∀ j < N, (i ≠ j → g i ≠ g j) ∧ (i ≠ j → h i ≠ h j) ∧ g i ≠ h j at hpair_disj
      change ∀ k < C.size, U k = true → constUnder C σ k = true at hU_sub
      change 3 * N + countTrue Sdead C.size +
        sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size ≤
        countTrue (deadUnder C σ) C.size at hwc
      -- Under `σ`, `F|_σ` is `restrictFn (pinSwitches (protectedFn G0) S0) u true`, giving ZERO SLACK!
      rcases attachLeavesPinFn_restrict_sigma G0 u hu S0 hS0_lt (r := N) (by omega) (Nat.le_refl _) hdisj_true with ⟨φσ, hφσ⟩
      have hnc_Fσ : NonConst (restrictPartial F σ) := by rw [hFFconj]; exact nonConst_of_var_equiv φσ hnc_G0_true hφσ
      have hlb_Fσ : FcLB (restrictPartial F σ) (B_del + 2) := by rw [hFFconj]; exact fcLB_of_var_equiv φσ hlb_G0_true' hφσ
      have hdead_lb : B_del + 2 + countTrue (deadUnder C σ) C.size ≤ C.size :=
        deadUnder_lb hmin.1 hmin.2.1 σ hlb_Fσ
      have hdead_cap : countTrue (deadUnder C σ) C.size ≤ 3 * N := by dsimp only [B0_pin, N] at hsz ⊢; omega
      have hSdead_zero : countTrue Sdead C.size = 0 := by omega
      have hfan_zero : sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size = 0 := by omega
      have hSdead_false : ∀ v < C.size, Sdead v = false := (countTrue_eq_zero_iff Sdead C.size).mp hSdead_zero
      have hU_gi : ∀ i < N, U (g i) = true := fun i hi =>
        List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      have hH_gi : ∀ i < N, H (g i) = false := by
        intro i hi; cases hHg : H (g i)
        · rfl
        · exfalso; rcases List.mem_map.mp (List.contains_iff_mem.mp hHg) with ⟨k, hk, hkg⟩
          exact (hpair_disj i hi k (List.mem_range.mp hk)).2.2 hkg.symm
      have hfan_T_gi : ∀ i < N, fanoutInto C T (g i) = 0 := by
        intro i hi
        have hz := (sumNat_eq_zero_iff _ C.size).mp hfan_zero (g i) (hg_spec i hi).1
        simp only [hU_gi i hi, hH_gi i hi, Bool.not_false, Bool.and_true, ite_true] at hz; exact hz
      have honly_xi : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (xi i)) → j = g i :=
        fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hg_spec i hi).2.1; omega)
          hj (hg_spec i hi).1 hu' (hg_spec i hi).2.2.2.1
      have honly_ei : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (ei i)) → j = h i :=
        fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hh_spec i hi).2.1; omega)
          hj (hh_spec i hi).1 hu' (hh_spec i hi).2.2.2.1
      -- Helper: any env with all `G0`-edges `true` and non-`S0` switches `true` satisfies every `v < G0.n, v ≠ u`!
      have hsat_G0 : ∀ (e : Nat → Bool),
          (∀ v < G0.n, v ≠ u → v ∉ S0 → e v = true) →
          (∀ j < G0.edges.length, e (G0.n + N + j) = true) →
          ∀ v < G0.n, v ≠ u →
            (if v ∈ S0 then false else e v) = true ∨
            ∃ (j : Nat) (hj : j < G0.edges.length),
              edgeIncident G0.edges[j] v = true ∧ e (G0.n + N + j) = true := by
        intro e hsw hed v hv hvu
        by_cases hvS : v ∈ S0
        · rcases hS0_priv v hvS with ⟨_, _, j, hj, hinc, _⟩
          exact Or.inr ⟨j, hj, hinc, hed j hj⟩
        · exact Or.inl (by simp [hvS, hsw v hv hvu hvS])
      -- Step 4: Every consumer `v` of `g i` has `U v = true`!
      have hcons_g_in_U : ∀ i < N, ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → U v = true := by
        intro i hi v hv huse
        cases hUv : U v
        · exfalso
          have hgi_lt := (hg_spec i hi).1
          have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi_lt (hU_gi i hi)
          have hTv : T v = true := by
            simp only [T, Bool.or_eq_true]
            cases hcv : constUnder C σ v
            · right; simp only [frontierUnder, hcv, Bool.not_false, Bool.true_and, Bool.or_eq_true]
              rcases huse with hl | hr
              · left; simp [hl, wireConstUnder, hgi_lt, hcgi]
              · right; simp [hr, wireConstUnder, hgi_lt, hcgi]
            · left; have hSdv := hSdead_false v hv
              have hS'v : S' v = true := by simp [S', hcv, hUv]
              simp only [Sdead, hS'v, Bool.true_and, Bool.not_eq_false'] at hSdv
              simp [Sstar, hS'v, hSdv]
          have hpos : 1 ≤ fanoutInto C T (g i) := by
            have hslot : 1 ≤ (if T v then slotUses (C.gate v) (.gate (g i)) else 0) := by
              simp only [hTv, ite_true, slotUses]; rcases huse with h' | h' <;> simp [h']
            exact Nat.le_trans hslot (sumNat_ge_of_elem
              (f := fun w => if T w then slotUses (C.gate w) (.gate (g i)) else 0) hv)
          have hz := hfan_T_gi i hi; omega
        · rfl
      -- Step 5: NO `g i` feeds ANY `g j`!
      have hno_g_to_g : ∀ i < N, ∀ j < N, ¬ (C.gate (g j)).usesWire (.gate (g i)) := by
        intro i hi j hj huse
        have hgi := hg_spec i hi; have hgj := hg_spec j hj
        have hgi_lt_gj : g i < g j := gate_lt_of_uses_gate hmin.1 hgj.1 huse
        have hij : i ≠ j := fun e => by subst e; omega
        let c_gi := (C.gate (g i)).op.ctrlVal
        let c_gj := (C.gate (g j)).op.ctrlVal
        let litA_i := ((C.gate (g i)).otherLit (.var (xi i))).flip c_gi
        have hlitA_lt : litA_i.wire.lt (g i) := Gate.otherLit_lt (hmin.1.1 (g i) hgi.1) (.var (xi i))
        have hlitA_ne_xi : litA_i.wire ≠ .var (xi i) := Gate.otherLit_wire_ne (min_distinct_inputs hmin hgi.1) hgi.2.2.2.1
        have hlitA_ne_xj : litA_i.wire ≠ .var (xi j) := fun heq => by
          have huse_xj : (C.gate (g i)).usesWire (.var (xi j)) := by
            dsimp only [litA_i, Lit.flip] at heq; unfold Gate.otherLit at heq; split at heq
            · exact Or.inr heq
            · exact Or.inl heq
          have := honly_xi j hj (g i) hgi.1 huse_xj; omega
        have hgi_eval : ∀ env, C.evalGate env (g i) = xor (env (xi i) && C.evalLit env litA_i) c_gi :=
          evalGate_of_ctrl_false hmin.1 hgi.1 hgi.2.2.2.1 hgi.2.2.2.2
        have hgj_other_wire : ((C.gate (g j)).otherLit (.var (xi j))).wire = .gate (g i) :=
          Gate.otherLit_wire_eq hgj.2.2.2.1 huse (by simp)
        let neg_gi := (((C.gate (g j)).otherLit (.var (xi j))).flip c_gj).neg
        have hgj_eval : ∀ env, C.evalGate env (g j) =
            xor (env (xi j) && xor (env (xi i) && C.evalLit env litA_i) (xor c_gi neg_gi)) c_gj := by
          intro env
          rw [evalGate_of_ctrl_false hmin.1 hgj.1 hgj.2.2.2.1 hgj.2.2.2.2 env]
          congr 1; congr 1; rw [Circuit.evalLit]
          simp only [neg_gi, Lit.flip, hgj_other_wire, Circuit.evalWire, hgi_eval env]
          exact Bool.xor_assoc _ _ _
        cases hp : xor c_gi neg_gi
        · have hcgj : constUnder C (assign1 (xi i) false) (g j) = true := by
            rw [constUnder_iff]; refine ⟨c_gj, fun env => ?_⟩; rw [hgj_eval, hp]; simp [applyPartial, assign1]
          have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 (xi i) false) hgj.1
            (honly_xi j hj) hgj.2.2.1 hcgj
          rw [hmin.2.1, restrictPartial_assign1] at hnd; apply hnd
          let env : Nat → Bool := fun y => y != ei j
          refine ⟨env, ?_⟩
          simp only [F, restrictFn]
          have hf : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) false) (xi i) false) u false) = false := by
            cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) false) (xi i) false) u false)
            · rfl
            · exfalso
              rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 j hj with h1 | h2
              · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
                rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)] at h2
                simp [env] at h2
          have ht : pinSwitches (protectedFn G) S0 (update (update (update env (xi j) true) (xi i) false) u false) = true := by
            apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
            refine ⟨hsat_G0 _
                      (fun v hv hvu _ => by
                        rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env, show v ≠ ei j by dsimp only [ei]; rw [hGn]; omega])
                      (fun e he => by
                        rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env, show G0.n + N + e ≠ ei j by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inr ⟨i, hi, by
                      have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]
                      rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                          update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega),
                          update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)]
                      simp [env, show ei i ≠ ei j by dsimp only [ei]; omega]⟩),
                    fun k hk => ?_⟩
            by_cases hki : k = i
            · subst hki; right; have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he]
              rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                  update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega),
                  update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)]
              simp [env, show ei k ≠ ei j by dsimp only [ei]; omega]
            · left; have hx : G0.n + k = xi k := rfl; rw [hx]
              rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
              by_cases hkj : k = j
              · subst hkj; rw [update_same]
              · rw [update_other _ (by dsimp only [xi]; omega)]
                simp [env, show xi k ≠ ei j by dsimp only [xi, ei]; rw [hGn]; omega]
          rw [hf, ht]; simp
        · let env0 : Nat → Bool := fun y => (y != ei i) && (y != ei j)
          let e01 := update (update env0 (xi j) true) (xi i) false
          let e11 := update (update env0 (xi j) true) (xi i) true
          let e10 := update (update env0 (xi i) true) (xi j) false
          have hF_e01 : F e01 = false := by
            cases hc : F e01
            · rfl
            · exfalso; simp only [F, restrictFn] at hc
              rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 i hi with h1 | h2
              · have hx : G0.n + i = xi i := rfl; rw [hx] at h1; dsimp only [e01] at h1
                rw [update_other _ (by dsimp only [xi]; omega), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2; dsimp only [e01] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)] at h2
                simp [env0] at h2
          have hF_e11 : F e11 = true := by
            simp only [F, restrictFn]
            apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
            refine ⟨hsat_G0 _
                      (fun v hv hvu _ => by
                        dsimp only [e11]; rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env0, show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega, show v ≠ ei j by dsimp only [ei]; rw [hGn]; omega])
                      (fun e he => by
                        dsimp only [e11]; rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env0, show G0.n + N + e ≠ ei i by dsimp only [ei]; rw [hGn]; omega, show G0.n + N + e ≠ ei j by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inl ⟨j0, hj0_lt, hj0_inc, by
                      dsimp only [e11]; rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega)]
                      simp [env0, show G0.n + N + j0 ≠ ei i by dsimp only [ei]; rw [hGn]; omega, show G0.n + N + j0 ≠ ei j by dsimp only [ei]; rw [hGn]; omega]⟩),
                    fun k hk => Or.inl (by
                      have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [e11]
                      rw [update_other _ (by dsimp only [xi]; omega)]
                      by_cases hki : k = i
                      · subst hki; rw [update_same]
                      · rw [update_other _ (by dsimp only [xi]; omega)]
                        by_cases hkj : k = j
                        · subst hkj; rw [update_same]
                        · rw [update_other _ (by dsimp only [xi]; omega)]
                          simp [env0, show xi k ≠ ei i by dsimp only [xi, ei]; rw [hGn]; omega, show xi k ≠ ei j by dsimp only [xi, ei]; rw [hGn]; omega])⟩
          have hF_e10 : F e10 = false := by
            cases hc : F e10
            · rfl
            · exfalso; simp only [F, restrictFn] at hc
              rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 j hj with h1 | h2
              · have hx : G0.n + j = xi j := rfl; rw [hx] at h1; dsimp only [e10] at h1
                rw [update_other _ (by dsimp only [xi]; omega), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he] at h2; dsimp only [e10] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)] at h2
                simp [env0] at h2
          have hA_indep_xi : ∀ env b, C.evalLit (update env (xi i) b) litA_i = C.evalLit env litA_i :=
            fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
              (fun m hm hlt hu' => by have := honly_xi i hi m hlt hu'; omega)
              (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xi
          have hA_indep_xj : ∀ env b, C.evalLit (update env (xi j) b) litA_i = C.evalLit env litA_i :=
            fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
              (fun m hm hlt hu' => by have := honly_xi j hj m hlt hu'; omega)
              (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xj
          have hA_env0 : C.evalLit env0 litA_i = true := by
            cases hA : C.evalLit env0 litA_i
            · exfalso
              have hA01 : C.evalLit e01 litA_i = false := by dsimp only [e01]; rw [hA_indep_xi, hA_indep_xj, hA]
              have hA11 : C.evalLit e11 litA_i = false := by dsimp only [e11]; rw [hA_indep_xi, hA_indep_xj, hA]
              have hgi_eq : C.evalGate e01 (g i) = C.evalGate e11 (g i) := by rw [hgi_eval e01, hgi_eval e11, hA01, hA11]; simp
              have hev_eq : C.eval e01 = C.eval e11 :=
                evalLit_eq_of_unique_var_agree hmin.1 (honly_xi i hi) (fun y hy => by simp [e01, e11, update, hy]) hgi_eq hmin.1.2 hgi.2.2.1
              rw [hmin.2.1] at hev_eq; change F e01 = F e11 at hev_eq; rw [hF_e01, hF_e11] at hev_eq; cases hev_eq
            · rfl
          have hA10 : C.evalLit e10 litA_i = true := by dsimp only [e10]; rw [hA_indep_xj, hA_indep_xi, hA_env0]
          have hA11 : C.evalLit e11 litA_i = true := by dsimp only [e11]; rw [hA_indep_xi, hA_indep_xj, hA_env0]
          have hgj_eq : C.evalGate e10 (g j) = C.evalGate e11 (g j) := by
            rw [hgj_eval e10, hgj_eval e11, hp, hA10, hA11]
            have h1 : e10 (xi i) = true := by dsimp only [e10]; rw [update_other _ (by dsimp only [xi]; omega), update_same]
            have h2 : e11 (xi i) = true := by dsimp only [e11]; rw [update_same]
            rw [h1, h2]; simp
          have hagree_xj : ∀ y, y ≠ xi j → e10 y = e11 y := by
            intro y hy; dsimp only [e10, e11]
            by_cases hyi : y = xi i
            · subst hyi; rw [update_other _ hy, update_same, update_same]
            · rw [update_other _ hy, update_other _ hyi, update_other _ hyi, update_other _ hy]
          have hev_eq : C.eval e10 = C.eval e11 :=
            evalLit_eq_of_unique_var_agree hmin.1 (honly_xi j hj) hagree_xj hgj_eq hmin.1.2 hgj.2.2.1
          rw [hmin.2.1] at hev_eq; change F e10 = F e11 at hev_eq; rw [hF_e10, hF_e11] at hev_eq; cases hev_eq
      -- Step 6: Pigeonhole → `h i` is the UNIQUE consumer of `g i`!
      have hcons_g_in_H : ∀ i < N, ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → ∃ k < N, v = h k := by
        intro i hi v hv huse
        have hmem := List.contains_iff_mem.mp (hcons_g_in_U i hi v hv huse)
        rw [List.mem_append] at hmem
        rcases hmem with hmg | hmh
        · rcases List.mem_map.mp hmg with ⟨j, hj, rfl⟩; exact (hno_g_to_g i hi j (List.mem_range.mp hj) huse).elim
        · rcases List.mem_map.mp hmh with ⟨k, hk, rfl⟩; exact ⟨k, List.mem_range.mp hk, rfl⟩
      let ind (i k : Nat) : Nat := if (C.gate (h k)).usesWire (.gate (g i)) then 1 else 0
      have hrow_ge : ∀ i < N, 1 ≤ sumNat (ind i) N := by
        intro i hi
        have hgi_lt := (hg_spec i hi).1
        rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi_lt (hU_sub (g i) hgi_lt (hU_gi i hi)) with ⟨v, _, hv_lt, huse⟩
        rcases hcons_g_in_H i hi v hv_lt huse with ⟨k, hk, rfl⟩
        exact Nat.le_trans (by simp [ind, huse]) (sumNat_ge_of_elem (f := ind i) hk)
      have hcol_le : ∀ k < N, sumNat (fun i => ind i k) N ≤ 1 := by
        intro k hk
        apply sumNat_ind_le_one (fun i => (C.gate (h k)).usesWire (.gate (g i))) N
        intro i1 hi1 i2 hi2 hu1 hu2
        have hhk := hh_spec k hk
        have hgeq : g i1 = g i2 := Wire.gate.inj ((Gate.otherLit_wire_eq hhk.2.2.2.1 hu1 (by simp)).symm.trans
          (Gate.otherLit_wire_eq hhk.2.2.2.1 hu2 (by simp)))
        apply Classical.byContradiction; intro hne; exact (hpair_disj i1 hi1 i2 hi2).1 hne hgeq
      have hrow_eq1 : ∀ i < N, sumNat (ind i) N = 1 :=
        eq_one_of_sumNat_le hrow_ge (by
          rw [sumNat_swap]
          have h1 := sumNat_le (f := fun k => sumNat (fun i => ind i k) N) (g := fun _ => 1) hcol_le
          rw [sumNat_const_one] at h1; exact h1)
      have hgi_to_hi : ∀ i < N, (C.gate (h i)).usesWire (.gate (g i)) ∧
          (∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → v = h i) := by
        intro i hi
        have hgi := hg_spec i hi
        have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi.1 (hU_gi i hi)
        rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi.1 hcgi with ⟨v0, _, hv0_lt, huse0⟩
        rcases hcons_g_in_H i hi v0 hv0_lt huse0 with ⟨k, hk, rfl⟩
        have honly_gi : ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → v = h k := by
          intro v hv husev
          rcases hcons_g_in_H i hi v hv husev with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · rw [hkk']
          · exfalso
            have hge2 := sumNat_ge_two_of_ne (ind i) hk hk' (Ne.symm hkk') (by simp [ind, huse0]) (by simp [ind, husev])
            have heq1 := hrow_eq1 i hi; omega
        have hki : k = i := by
          apply Classical.byContradiction; intro hne
          have hhk := hh_spec k hk
          have hchk : constUnder C (assign1 (ei k) true) (h k) = true :=
            constUnder_of_ctrl_var hmin.1 (assign1 (ei k) true) hhk.1 hhk.2.2.2.1 (by simp [assign1, hhk.2.2.2.2])
          have hgi_ne_out : C.out.wire ≠ .gate (g i) := constUnder_not_out hmin.2.1 σ hnc_Fσ hcgi
          have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 (ei k) true)
            (honly_xi i hi) hgi.2.2.1 honly_gi hgi_ne_out hchk
          rw [hmin.2.1, restrictPartial_assign1] at hnd; apply hnd
          let env : Nat → Bool := fun y => y != ei i
          refine ⟨env, ?_⟩
          simp only [F, restrictFn]
          have hf : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) false) (ei k) true) u false) = false := by
            cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) false) (ei k) true) u false)
            · rfl
            · exfalso
              rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 i hi with h1 | h2
              · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
                rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega), update_other _ (by dsimp only [ei]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)] at h2
                simp [env] at h2
          have ht : pinSwitches (protectedFn G) S0 (update (update (update env (xi i) true) (ei k) true) u false) = true := by
            apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
            refine ⟨hsat_G0 _
                      (fun v hv hvu _ => by
                        rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env, show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega])
                      (fun e he => by
                        rw [update_other _ (by omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega), update_other _ (by dsimp only [xi]; omega)]
                        simp [env, show G0.n + N + e ≠ ei i by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inr ⟨k, hk, by
                      have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he]
                      rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega), update_same]⟩),
                    fun t ht' => Or.inl (by
                      have hx : G0.n + t = xi t := rfl; rw [hx]
                      rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega)]
                      by_cases hti : t = i
                      · subst hti; rw [update_same]
                      · rw [update_other _ (by dsimp only [xi]; omega)]
                        simp [env, show xi t ≠ ei i by dsimp only [xi, ei]; rw [hGn]; omega])⟩
          rw [hf, ht]; simp
        subst k; exact ⟨huse0, honly_gi⟩
      -- Exact algebraic formula for `g i` and `h i`:
      let litA (i : Nat) : Lit Nat := ((C.gate (g i)).otherLit (.var (xi i))).flip (C.gate (g i)).op.ctrlVal
      have hgi_lt_hi : ∀ i < N, g i < h i := fun i hi => gate_lt_of_uses_gate hmin.1 (hh_spec i hi).1 (hgi_to_hi i hi).1
      have hgi_eval : ∀ i < N, ∀ env,
          C.evalGate env (g i) = xor (env (xi i) && C.evalLit env (litA i)) (C.gate (g i)).op.ctrlVal :=
        fun i hi => evalGate_of_ctrl_false hmin.1 (hg_spec i hi).1 (hg_spec i hi).2.2.2.1 (hg_spec i hi).2.2.2.2
      have hhi_eval : ∀ i < N, ∀ env,
          C.evalGate env (h i) =
            xor (env (ei i) || (env (xi i) && C.evalLit env (litA i))) (!(C.gate (h i)).op.ctrlVal) := by
        intro i hi
        have hhi := hh_spec i hi
        have hoth_w : ((C.gate (h i)).otherLit (.var (ei i))).wire = .gate (g i) :=
          Gate.otherLit_wire_eq hhi.2.2.2.1 (hgi_to_hi i hi).1 (by simp)
        let c_gi := (C.gate (g i)).op.ctrlVal
        let c_hi := (C.gate (h i)).op.ctrlVal
        let neg_gi := (((C.gate (h i)).otherLit (.var (ei i))).flip (!c_hi)).neg
        have hraw : ∀ env, C.evalGate env (h i) =
            xor (env (ei i) || xor (env (xi i) && C.evalLit env (litA i)) (xor c_gi neg_gi)) (!c_hi) := by
          intro env
          rw [evalGate_of_ctrl_true hmin.1 hhi.1 hhi.2.2.2.1 hhi.2.2.2.2 env]
          congr 1; congr 1; rw [Circuit.evalLit]
          simp only [neg_gi, Lit.flip, hoth_w, Circuit.evalWire, hgi_eval i hi env]
          exact Bool.xor_assoc _ _ _
        have hpol : xor c_gi neg_gi = false := by
          cases hp : xor c_gi neg_gi
          · rfl
          · exfalso
            have hchi : constUnder C (assign1 (xi i) false) (h i) = true := by
              rw [constUnder_iff]; refine ⟨xor true (!c_hi), fun env => ?_⟩; rw [hraw, hp]; simp [applyPartial, assign1]
            have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 (xi i) false) hhi.1
              (honly_ei i hi) hhi.2.2.1 hchi
            rw [hmin.2.1, restrictPartial_assign1] at hnd; apply hnd
            let env : Nat → Bool := fun y => y != xi i
            refine ⟨env, ?_⟩
            simp only [F, restrictFn]
            have hf : pinSwitches (protectedFn G) S0 (update (update (update env (ei i) false) (xi i) false) u false) = false := by
              cases hc : pinSwitches (protectedFn G) S0 (update (update (update env (ei i) false) (xi i) false) u false)
              · rfl
              · exfalso
                rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 i hi with h1 | h2
                · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
                  rw [update_other _ (by dsimp only [xi]; omega), update_same] at h1; cases h1
                · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                      update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega), update_same] at h2; cases h2
            have ht : pinSwitches (protectedFn G) S0 (update (update (update env (ei i) true) (xi i) false) u false) = true := by
              apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
              refine ⟨hsat_G0 _
                        (fun v hv hvu _ => by
                          rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                          simp [env, show v ≠ xi i by dsimp only [xi]; omega])
                        (fun e he => by
                          rw [update_other _ (by omega), update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                          simp [env, show G0.n + N + e ≠ xi i by dsimp only [xi]; omega]),
                      Or.inr (Or.inr ⟨i, hi, by
                        have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                            update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega), update_same]⟩),
                      fun t ht' => ?_⟩
              by_cases hti : t = i
              · subst hti; right; have he : G0.n + N + G0.edges.length + t = ei t := rfl; rw [he]
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega), update_same]
              · left; have hx : G0.n + t = xi t := rfl; rw [hx]
                rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi]; omega),
                    update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega)]
                simp [env, show xi t ≠ xi i by dsimp only [xi]; omega]
            rw [hf, ht]; simp
        intro env; rw [hraw env, hpol, Bool.xor_false]
      -- Step 7 (Audit-Patched `base b`): set non-`u`-incident `G0`-edges to `true` so every `v ∈ S0` is covered!
      have hhj_lt_gi : ∀ i < N, ∀ j < N, i ≠ j → h j < g i := by
        intro i hi j hj hij
        have hgi := hg_spec i hi; have hhi := hh_spec i hi
        have hlitA_lt : (litA i).wire.lt (g i) := Gate.otherLit_lt (hmin.1.1 (g i) hgi.1) (.var (xi i))
        have hlitA_ne_xi : (litA i).wire ≠ .var (xi i) := Gate.otherLit_wire_ne (min_distinct_inputs hmin hgi.1) hgi.2.2.2.1
        have hlitA_ne_e : ∀ k < N, (litA i).wire ≠ .var (ei k) := fun k hk heq => by
          have huse_ek : (C.gate (g i)).usesWire (.var (ei k)) := by
            dsimp only [litA, Lit.flip] at heq; unfold Gate.otherLit at heq; split at heq
            · exact Or.inr heq
            · exact Or.inl heq
          exact (hpair_disj i hi k hk).2.2 (honly_ei k hk (g i) hgi.1 huse_ek)
        let isNonUEdge (y : Nat) : Bool :=
          if h1 : G.n ≤ y ∧ y < G.n + G0.edges.length then !edgeIncident (G0.edges[y - G.n]'(by omega)) u else false
        let base (b : Bool) : Nat → Bool := fun y =>
          decide (y < G.n ∧ y ≠ u) || isNonUEdge y || decide (y = ei j ∧ b = true)
        have hsat_base : ∀ (b : Bool) (e : Nat → Bool),
            (∀ v < G0.n, v ≠ u → e v = true) →
            (∀ (k : Nat) (hk : k < G0.edges.length), e (G.n + k) = !edgeIncident (G0.edges[k]'hk) u) →
            ∀ v < G0.n, v ≠ u →
              (if v ∈ S0 then false else e v) = true ∨
              ∃ (k : Nat) (hk : k < G0.edges.length),
                edgeIncident G0.edges[k] v = true ∧ e (G0.n + N + k) = true := by
          intro b e hsw hed v hv hvu
          by_cases hvS : v ∈ S0
          · rcases hS0_priv v hvS with ⟨_, _, k, hk, hincv, hnotu⟩
            exact Or.inr ⟨k, hk, hincv, by rw [← hGn, hed k hk, hnotu]; rfl⟩
          · exact Or.inl (by simp [hvS, hsw v hv hvu])
        -- Claim A: `C.evalLit (base true) (litA i) = true`
        have hA_true : C.evalLit (base true) (litA i) = true := by
          cases hA : C.evalLit (base true) (litA i)
          · exfalso
            let ef := update (base true) (xi i) false
            let et := update (base true) (xi i) true
            have hF_ef : F ef = false := by
              cases hc : F ef
              · rfl
              · exfalso; simp only [F, restrictFn] at hc
                rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.2 i hi with h1 | h2
                · have hx : G0.n + i = xi i := rfl; rw [hx] at h1; dsimp only [ef] at h1
                  rw [update_other _ (by dsimp only [xi]; omega), update_same] at h1; cases h1
                · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2; dsimp only [ef] at h2
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                      update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)] at h2
                  simp [base, isNonUEdge, show ¬ (ei i < G.n) by dsimp only [ei]; omega,
                        show ¬ (ei i < G.n + G0.edges.length) by dsimp only [ei]; omega,
                        show ei i ≠ ei j by dsimp only [ei]; omega] at h2
            have hF_et : F et = true := by
              simp only [F, restrictFn]
              apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
              refine ⟨hsat_base true _
                        (fun v hv hvu => by
                          dsimp only [et]; rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega)]
                          simp [base, show v < G.n by rw [hGn]; omega, hvu])
                        (fun k hk => by
                          dsimp only [et]; rw [update_other _ (by rw [hGn]; omega), update_other _ (by dsimp only [xi]; rw [hGn]; omega)]
                          simp [base, isNonUEdge, show ¬ (G.n + k < G.n) by omega,
                                show G.n ≤ G.n + k ∧ G.n + k < G.n + G0.edges.length by omega,
                                Nat.add_sub_cancel_left, show G.n + k ≠ ei j by dsimp only [ei]; omega]),
                      Or.inr (Or.inr ⟨j, hj, by
                        have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he]; dsimp only [et]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega),
                            update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega)]
                        simp [base]⟩),
                      fun k hk => Or.inl (by
                        have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [et]
                        rw [update_other _ (by dsimp only [xi]; omega)]
                        by_cases hki : k = i
                        · subst hki; rw [update_same]
                        · rw [update_other _ (by dsimp only [xi]; omega)]
                          simp [base, show xi k < G.n by dsimp only [xi]; rw [hGn]; omega,
                                show xi k ≠ u by dsimp only [xi]; omega])⟩
            have hA_indep : ∀ b, C.evalLit (update (base true) (xi i) b) (litA i) = false := fun b => by
              rw [← hA]
              exact evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
                (fun m hm hlt hu' => by have := honly_xi i hi m hlt hu'; omega)
                (fun y hy => update_other (base true) hy b) hlitA_lt hlitA_ne_xi
            have hgi_eq : C.evalGate ef (g i) = C.evalGate et (g i) := by
              rw [hgi_eval i hi ef, hgi_eval i hi et, hA_indep false, hA_indep true]; simp
            have hev_eq : C.eval ef = C.eval et :=
              evalLit_eq_of_unique_var_agree hmin.1 (honly_xi i hi)
                (fun y hy => by simp [ef, et, update, hy]) hgi_eq hmin.1.2 hgi.2.2.1
            rw [hmin.2.1] at hev_eq; change F ef = F et at hev_eq; rw [hF_ef, hF_et] at hev_eq; cases hev_eq
          · rfl
        -- Claim B: `C.evalLit (base false) (litA i) = false`
        have hA_false : C.evalLit (base false) (litA i) = false := by
          cases hA : C.evalLit (base false) (litA i)
          · rfl
          · exfalso
            let e_f := update (base false) (ei i) false
            let e_t := update (base false) (ei i) true
            have hF_ef : F e_f = false := by
              cases hc : F e_f
              · rfl
              · exfalso; simp only [F, restrictFn] at hc
                rcases ((pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mp hc).2.1 with h1 | ⟨k, hk, hinc, h2⟩ | ⟨k, hk, h3⟩
                · simp [update] at h1
                · dsimp only [e_f] at h2
                  rw [update_other _ (by omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega)] at h2
                  simp [base, isNonUEdge, hGn, show ¬ (G0.n + N + k < G0.n + N) by omega,
                        show G0.n + N ≤ G0.n + N + k ∧ G0.n + N + k < G0.n + N + G0.edges.length by omega,
                        Nat.add_sub_cancel_left, hinc, show G0.n + N + k ≠ ei j by dsimp only [ei]; rw [hGn]; omega] at h2
                · have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he] at h3; dsimp only [e_f] at h3
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega)] at h3
                  by_cases hki : k = i
                  · subst hki; rw [update_same] at h3; cases h3
                  · rw [update_other _ (by dsimp only [ei]; omega)] at h3
                    simp [base, isNonUEdge, show ¬ (ei k < G.n) by dsimp only [ei]; omega,
                          show ¬ (ei k < G.n + G0.edges.length) by dsimp only [ei]; omega] at h3
            have hF_et : F e_t = true := by
              simp only [F, restrictFn]
              apply (pinSwitches_attachLeaves_iff G0 u hu S0 hS0_lt N _).mpr
              refine ⟨hsat_base false _
                        (fun v hv hvu => by
                          dsimp only [e_t]; rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                          simp [base, show v < G.n by rw [hGn]; omega, hvu])
                        (fun k hk => by
                          dsimp only [e_t]; rw [update_other _ (by rw [hGn]; omega), update_other _ (by dsimp only [ei]; rw [hGn]; omega)]
                          simp [base, isNonUEdge, show ¬ (G.n + k < G.n) by omega,
                                show G.n ≤ G.n + k ∧ G.n + k < G.n + G0.edges.length by omega,
                                Nat.add_sub_cancel_left]),
                      Or.inr (Or.inr ⟨i, hi, by
                        have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]; dsimp only [e_t]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega), update_same]⟩),
                      fun k hk => Or.inl (by
                        have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [e_t]
                        rw [update_other _ (by dsimp only [xi]; omega), update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega)]
                        simp [base, show xi k < G.n by dsimp only [xi]; rw [hGn]; omega, show xi k ≠ u by dsimp only [xi]; omega])⟩
            have hA_indep : ∀ b, C.evalLit (update (base false) (ei i) b) (litA i) = true := fun b => by
              rw [← hA]
              exact evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
                (fun m hm hlt hu' => by
                  have hmeq := honly_ei i hi m hlt hu'
                  have hlt_gi := hgi_lt_hi i hi; omega)
                (fun y hy => update_other (base false) hy b) hlitA_lt (hlitA_ne_e i hi)
            have hhi_eq : C.evalGate e_f (h i) = C.evalGate e_t (h i) := by
              rw [hhi_eval i hi e_f, hhi_eval i hi e_t, hA_indep false, hA_indep true]
              have hxf : e_f (xi i) = true := by
                dsimp only [e_f]; rw [update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega)]
                simp [base, show xi i < G.n by dsimp only [xi]; rw [hGn]; omega, show xi i ≠ u by dsimp only [xi]; omega]
              have hxt : e_t (xi i) = true := by
                dsimp only [e_t]; rw [update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega)]
                simp [base, show xi i < G.n by dsimp only [xi]; rw [hGn]; omega, show xi i ≠ u by dsimp only [xi]; omega]
              rw [hxf, hxt]; simp
            have hev_eq : C.eval e_f = C.eval e_t :=
              evalLit_eq_of_unique_var_agree hmin.1 (honly_ei i hi)
                (fun y hy => by simp [e_f, e_t, update, hy]) hhi_eq hmin.1.2 hhi.2.2.1
            rw [hmin.2.1] at hev_eq; change F e_f = F e_t at hev_eq; rw [hF_ef, hF_et] at hev_eq; cases hev_eq
        -- `base true` and `base false` differ ONLY at `ei j`, yet `litA i` differs → `h j < g i`!
        apply Classical.byContradiction
        intro hnot_lt
        have hagree_ej : ∀ y, y ≠ ei j → base true y = base false y := fun y hy => by simp [base, hy]
        have heq_lit : C.evalLit (base true) (litA i) = C.evalLit (base false) (litA i) :=
          evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
            (fun m hm hlt hu' => by have := honly_ei j hj m hlt hu'; omega)
            hagree_ej hlitA_lt (hlitA_ne_e j hj)
        rw [hA_true, hA_false] at heq_lit; cases heq_lit
      -- DAG cycle on `i = 0, j = 1`: `h 1 < g 0 < h 0 < g 1 < h 1`!
      have h1 : h 1 < g 0 := hhj_lt_gi 0 (by omega) 1 (by omega) (by omega)
      have h2 : g 0 < h 0 := hgi_lt_hi 0 (by omega)
      have h3 : h 0 < g 1 := hhj_lt_gi 1 (by omega) 0 (by omega) (by omega)
      have h4 : g 1 < h 1 := hgi_lt_hi 1 (by omega)
      omega

end FcKernel

