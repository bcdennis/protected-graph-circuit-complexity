import Nct3

/-!
# Verified Exact Distance Table Checker for 3-Bit NCT Circuits (`Nct3Checker`)

Defines a fast, tail-recursive, executable checker `checkNct3Table (D : Array Nat) : Bool`
that verifies an array of 40,320 candidate distances against the 12 elementary 3-bit NCT
generators on `S_8`, and proves `checkNct3Table_sound` in pure kernel-checked Lean 4
(standard axioms only):

  `checkNct3Table D = true → ∀ p : Perm8, NctExact p (D[(permToIdx p).val]!)`
-/

namespace Nct3

/-- Tail-recursive universal check over `[start, start + rem)`. -/
def allRange (P : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 => if P i then allRange P (i + 1) rem else false

theorem allRange_eq_true {P : Nat → Bool} {start rem : Nat}
    (h : allRange P start rem = true) :
    ∀ j : Nat, start ≤ j → j < start + rem → P j = true := by
  induction rem generalizing start with
  | zero =>
    intro j h1 h2
    omega
  | succ r ih =>
    unfold allRange at h
    cases hP : P start with
    | false =>
      rw [hP] at h
      cases h
    | true =>
      rw [hP] at h
      simp only [↓reduceIte] at h
      intro j h1 h2
      by_cases hj : j = start
      · subst hj
        exact hP
      · exact ih h j (by omega) (by omega)

/-- Single-pass check over a list of NCT generators for permutation `p` with distance `d`:
    - verifies Lipschitz upper step `D[g ∘ p] ≤ d + 1` for every generator `g` in `gs`,
    - when `needPred = true`, verifies at least one generator `g` in `gs` satisfies `D[g ∘ p] = d - 1`. -/
def checkNeighbors (D : Array Nat) (p : Perm8) (d : Nat) (needPred : Bool) :
    List NctGate → Bool → Bool
  | [], hasPred => !needPred || hasPred
  | g :: gs, hasPred =>
    let nd := D[(permToIdx (Perm8.comp (gatePerm g) p)).val]!
    if nd <= d + 1 then
      let hasPred' := hasPred || (needPred && nd == d - 1)
      checkNeighbors D p d needPred gs hasPred'
    else
      false

theorem checkNeighbors_lip {D : Array Nat} {p : Perm8} {d : Nat} {needPred : Bool}
    {gs : List NctGate} {hasPred : Bool}
    (h : checkNeighbors D p d needPred gs hasPred = true) :
    ∀ g ∈ gs, D[(permToIdx (Perm8.comp (gatePerm g) p)).val]! ≤ d + 1 := by
  induction gs generalizing hasPred with
  | nil =>
    intro g hg
    cases hg
  | cons g0 gs ih =>
    unfold checkNeighbors at h
    dsimp only at h
    by_cases hle : D[(permToIdx (Perm8.comp (gatePerm g0) p)).val]! ≤ d + 1
    · simp only [hle, ↓reduceIte] at h
      intro g hg
      cases hg with
      | head => exact hle
      | tail _ hmem => exact ih h g hmem
    · simp only [hle, ↓reduceIte] at h
      cases h

theorem checkNeighbors_pred {D : Array Nat} {p : Perm8} {d : Nat}
    {gs : List NctGate} {hasPred : Bool}
    (h : checkNeighbors D p d true gs hasPred = true) :
    hasPred = true ∨ ∃ g ∈ gs, D[(permToIdx (Perm8.comp (gatePerm g) p)).val]! = d - 1 := by
  induction gs generalizing hasPred with
  | nil =>
    unfold checkNeighbors at h
    simp only [Bool.not_true, Bool.false_or] at h
    exact Or.inl h
  | cons g0 gs ih =>
    unfold checkNeighbors at h
    dsimp only at h
    by_cases hle : D[(permToIdx (Perm8.comp (gatePerm g0) p)).val]! ≤ d + 1
    · simp only [hle, ↓reduceIte, Bool.true_and] at h
      rcases ih h with hpred | ⟨g, hmem, heq⟩
      · cases hasPred with
        | true => exact Or.inl rfl
        | false =>
          simp only [Bool.false_or, beq_iff_eq] at hpred
          exact Or.inr ⟨g0, List.Mem.head gs, hpred⟩
      · exact Or.inr ⟨g, List.Mem.tail g0 hmem, heq⟩
    · simp only [hle, ↓reduceIte] at h
      cases h

/-- Verify all local distance constraints at Lehmer index `i < 40320`. -/
def checkEntry (D : Array Nat) (i : Nat) : Bool :=
  if h : i < 40320 then
    let d := D[i]!
    if i == 0 then
      if d == 0 then
        checkNeighbors D (idxToPerm ⟨i, h⟩) 0 false allGates false
      else
        false
    else
      if 0 < d then
        checkNeighbors D (idxToPerm ⟨i, h⟩) d true allGates false
      else
        false
  else
    false

/-- Complete verified checker for the 40,320-entry exact 3-bit NCT distance table:
    (i) `D.size == 40320`,
    (ii) `D[permToIdx Perm8.id]! == 0` and `D[i]! > 0` for all `i ≠ 0`,
    (iii) every `i > 0` with `D[i]! = k + 1` has a generator neighbor at distance `k`,
    (iv) every `i < 40320` and generator `g` satisfies `D[g ∘ idxToPerm i]! ≤ D[i]! + 1`. -/
def checkNct3Table (D : Array Nat) : Bool :=
  (D.size == 40320) && allRange (checkEntry D) 0 40320

/-! ## Soundness Extraction Lemmas -/

theorem checkNct3Table_size {D : Array Nat} (h : checkNct3Table D = true) :
    D.size = 40320 := by
  unfold checkNct3Table at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem checkNct3Table_entry {D : Array Nat} (h : checkNct3Table D = true)
    (i : Fin 40320) : checkEntry D i.val = true := by
  unfold checkNct3Table at h
  simp only [Bool.and_eq_true] at h
  exact allRange_eq_true h.2 i.val (Nat.zero_le _) i.isLt

theorem checkNct3Table_id_zero {D : Array Nat} (h : checkNct3Table D = true) :
    D[(permToIdx Perm8.id).val]! = 0 := by
  rw [permToIdx_id]
  have h0 := checkNct3Table_entry h ⟨0, by decide⟩
  unfold checkEntry at h0
  simp only [show (0 : Nat) < 40320 by decide, ↓reduceDIte, beq_self_eq_true, ↓reduceIte] at h0
  cases hd : (D[0]! == 0) with
  | false =>
    rw [hd] at h0
    cases h0
  | true =>
    exact beq_iff_eq.mp hd

theorem checkNct3Table_zero_imp_id {D : Array Nat} (h : checkNct3Table D = true)
    {p : Perm8} (h0 : D[(permToIdx p).val]! = 0) : p = Perm8.id := by
  have he := checkNct3Table_entry h (permToIdx p)
  unfold checkEntry at he
  simp only [(permToIdx p).isLt, ↓reduceDIte] at he
  by_cases hi : (permToIdx p).val = 0
  · apply permToIdx_inj
    rw [permToIdx_id]
    exact Fin.ext hi
  · have hne : ((permToIdx p).val == 0) = false := beq_false_of_ne hi
    rw [hne] at he
    simp only [Bool.false_eq_true, ↓reduceIte, h0] at he
    cases he

theorem checkNct3Table_has_pred {D : Array Nat} (h : checkNct3Table D = true)
    {p : Perm8} {k : Nat} (hk : D[(permToIdx p).val]! = k + 1) :
    ∃ g : NctGate, D[(permToIdx (Perm8.comp (gatePerm g) p)).val]! = k := by
  have he := checkNct3Table_entry h (permToIdx p)
  unfold checkEntry at he
  simp only [(permToIdx p).isLt, ↓reduceDIte] at he
  have hi : (permToIdx p).val ≠ 0 := by
    intro hzero
    have hpid : p = Perm8.id := by
      apply permToIdx_inj
      rw [permToIdx_id]
      exact Fin.ext hzero
    subst hpid
    have hd0 := checkNct3Table_id_zero h
    omega
  have hne : ((permToIdx p).val == 0) = false := beq_false_of_ne hi
  rw [hne] at he
  simp only [Bool.false_eq_true, ↓reduceIte, hk, show 0 < k + 1 by omega, ↓reduceIte] at he
  rw [idxToPerm_permToIdx] at he
  rcases checkNeighbors_pred he with hbad | ⟨g, _, hpred⟩
  · cases hbad
  · refine ⟨g, ?_⟩
    simpa using hpred

theorem checkNct3Table_step_le {D : Array Nat} (h : checkNct3Table D = true)
    (p : Perm8) (g : NctGate) :
    D[(permToIdx (Perm8.comp (gatePerm g) p)).val]! ≤ D[(permToIdx p).val]! + 1 := by
  have he := checkNct3Table_entry h (permToIdx p)
  unfold checkEntry at he
  simp only [(permToIdx p).isLt, ↓reduceDIte] at he
  rw [idxToPerm_permToIdx] at he
  by_cases hi : (permToIdx p).val = 0
  · have hbeq : ((permToIdx p).val == 0) = true := beq_iff_eq.mpr hi
    rw [hbeq] at he
    simp only [↓reduceIte] at he
    cases hd : (D[(permToIdx p).val]! == 0) with
    | false =>
      rw [hd] at he
      cases he
    | true =>
      rw [hd] at he
      simp only [↓reduceIte] at he
      have hd0 : D[(permToIdx p).val]! = 0 := beq_iff_eq.mp hd
      rw [hd0]
      exact checkNeighbors_lip he g (mem_allGates g)
  · have hbeq : ((permToIdx p).val == 0) = false := beq_false_of_ne hi
    rw [hbeq] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    by_cases hd : 0 < D[(permToIdx p).val]!
    · simp only [hd, ↓reduceIte] at he
      exact checkNeighbors_lip he g (mem_allGates g)
    · simp only [hd, ↓reduceIte] at he
      cases he

/-! ## Upper Bound, Lower Bound, Soundness, and Uniqueness Theorems -/

/-- Upper bound proof by induction on `k = D[permToIdx p]!` using (ii) + (iii) + `gatePerm_involutive`. -/
theorem checkNct3Table_ub_aux {D : Array Nat} (h : checkNct3Table D = true) :
    ∀ (k : Nat) (p : Perm8), D[(permToIdx p).val]! = k → NctUB p k
  | 0, p, hp => by
    have hpid : p = Perm8.id := checkNct3Table_zero_imp_id h hp
    subst hpid
    exact ⟨[], Nat.le_refl 0, rfl⟩
  | k + 1, p, hp => by
    rcases checkNct3Table_has_pred h hp with ⟨g, hg⟩
    rcases checkNct3Table_ub_aux h k (Perm8.comp (gatePerm g) p) hg with ⟨L, hlen, hev⟩
    refine ⟨g :: L, ?_, ?_⟩
    · exact Nat.succ_le_succ hlen
    · simp only [evalNctCircuit]
      rw [hev, ← Perm8.comp_assoc, gatePerm_involutive, Perm8.id_comp]

theorem checkNct3Table_ub {D : Array Nat} (h : checkNct3Table D = true) (p : Perm8) :
    NctUB p (D[(permToIdx p).val]!) :=
  checkNct3Table_ub_aux h (D[(permToIdx p).val]!) p rfl

/-- Circuit-length lower bound by induction on `L` using (ii) + (iv). -/
theorem checkNct3Table_circuit_lb {D : Array Nat} (h : checkNct3Table D = true) :
    ∀ L : List NctGate, D[(permToIdx (evalNctCircuit L)).val]! ≤ L.length
  | [] => by
    simp only [evalNctCircuit, List.length_nil]
    rw [checkNct3Table_id_zero h]
    exact Nat.le_refl 0
  | g :: gs => by
    simp only [evalNctCircuit, List.length_cons]
    have ih := checkNct3Table_circuit_lb h gs
    have hstep := checkNct3Table_step_le h (evalNctCircuit gs) g
    exact Nat.le_trans hstep (Nat.succ_le_succ ih)

theorem checkNct3Table_lb {D : Array Nat} (h : checkNct3Table D = true) (p : Perm8) :
    NctLB p (D[(permToIdx p).val]!) := by
  intro L hev
  rw [← hev]
  exact checkNct3Table_circuit_lb h L

/-- Headline soundness theorem: any table accepted by `checkNct3Table` gives the
    EXACT minimum NCT gate count for EVERY 3-bit reversible permutation `p ∈ S_8`. -/
theorem checkNct3Table_sound {D : Array Nat} (h : checkNct3Table D = true) :
    ∀ p : Perm8, NctExact p (D[(permToIdx p).val]!) :=
  fun p => ⟨checkNct3Table_ub h p, checkNct3Table_lb h p⟩

/-- Uniqueness corollary: any two accepted tables are identical (so every nonzero perturbation is rejected). -/
theorem checkNct3Table_unique {D1 D2 : Array Nat}
    (h1 : checkNct3Table D1 = true) (h2 : checkNct3Table D2 = true) : D1 = D2 := by
  have hs1 : D1.size = 40320 := checkNct3Table_size h1
  have hs2 : D2.size = 40320 := checkNct3Table_size h2
  apply Array.ext
  · rw [hs1, hs2]
  · intro i hi1 hi2
    have hi : i < 40320 := hs1 ▸ hi1
    let idx : Fin 40320 := ⟨i, hi⟩
    let p : Perm8 := idxToPerm idx
    have hp : (permToIdx p).val = i := by
      change (permToIdx (idxToPerm idx)).val = i
      rw [permToIdx_idxToPerm]
    have he1 := checkNct3Table_sound h1 p
    have he2 := checkNct3Table_sound h2 p
    have heq := nctExact_unique he1 he2
    rw [hp] at heq
    have hget1 : D1[i]! = D1[i] := getElem!_pos D1 i hi1
    have hget2 : D2[i]! = D2[i] := getElem!_pos D2 i hi2
    rw [hget1, hget2] at heq
    exact heq

/-! ## Kernel Negative-Test Theorems -/

/-- Empty table is rejected by kernel reduction (`rfl`). -/
theorem checkNct3Table_empty_false : checkNct3Table #[] = false := rfl

/-- Wrong-size table is rejected by kernel reduction (`rfl`). -/
theorem checkNct3Table_wrong_size_false : checkNct3Table #[0, 1, 2] = false := rfl

/-- Entry check with `D[0] = 1` is rejected by kernel reduction (`rfl`). -/
theorem checkEntry_bad_id_false : checkEntry #[1] 0 = false := rfl

/-- Any table with `D[0]! ≠ 0` (e.g., `D[0] = 1`) is rejected by `checkNct3Table`. -/
theorem checkNct3Table_bad_id_false (D : Array Nat) (h : D[0]! ≠ 0) :
    checkNct3Table D = false := by
  cases hc : checkNct3Table D with
  | false => rfl
  | true =>
    exfalso
    have h0 := checkNct3Table_id_zero hc
    rw [permToIdx_id] at h0
    exact h h0

end Nct3
