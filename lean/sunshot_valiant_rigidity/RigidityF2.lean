/-!
# RigidityF2: Exact F2 Matrices, Factorization Rank, Gaussian Elimination, and Rigidity

100% pure `Init`/`Std` Lean 4.36.0 (zero Mathlib, complete machine-checked proofs).

Provides:
1. `MatF2 m n`, F2 matrix addition `matAdd`, multiplication `matMul`, and exact sparsity `nnz`.
2. Exact factorization rank `HasRankLe M r` and computable F2 Gaussian elimination
   `gaussRank` with BOTH directions proved:
   - `gaussRank_sound : HasRankLe M (gaussRank M)`
   - `gaussRank_le_of_factor : HasRankLe M r → gaussRank M ≤ r`
3. Rigidity upper and lower bounds `RigidityUB` and `RigidityLB`.
4. Compact bitmask representation `BitMat`, computable witness verifier `checkRigidityUB`,
   and soundness theorem `checkRigidityUB_sound`.
5. Pure-kernel (`rfl`) 16×16 full-rank circulant witnesses (`circulant16_full_rank`,
   `circulant16_rigidity_ub`, `circulant16_rigidity_ub_r4`) and forged-witness rejections
   (`invalid_decomp_rejected_bitflip`, `invalid_decomp_rejected_sparsity`).
-/

namespace SunshotRigidity

/-! ## Section 1: Finite XOR, Counting, and Summation over `Fin n` -/

/-- Matrix over GF(2) represented functionally. -/
abbrev MatF2 (m n : Nat) := Fin m → Fin n → Bool

/-- XOR fold over `Fin n` (snoc recursion). -/
def xorFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFin (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Count of `true` entries over `Fin n` (snoc recursion). -/
def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    countFin (fun i : Fin n => f i.castSucc) + (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Sum of `Nat` values over `Fin n` (snoc recursion). -/
def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Maximum of `Nat` values over `Fin n` (0 when `n = 0`). -/
def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (maxFin (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-! ### `xorFin` Algebraic Lemmas -/

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin f = xorFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem xorFin_false (n : Nat) : xorFin (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorFin, ih]

theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases xorFin (fun i : Fin n => f i.castSucc) <;>
    cases xorFin (fun i : Fin n => g i.castSucc) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;>
    cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem xorFin_and_left {n : Nat} (c : Bool) (f : Fin n → Bool) :
    xorFin (fun i => c && f i) = (c && xorFin f) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.castSucc)]
    cases c <;> cases xorFin (fun i : Fin n => f i.castSucc) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem xorFin_and_right {n : Nat} (f : Fin n → Bool) (c : Bool) :
    xorFin (fun i => f i && c) = (xorFin f && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.castSucc)]
    cases c <;> cases xorFin (fun i : Fin n => f i.castSucc) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem xorFin_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorFin (fun i => xorFin (fun j => f i j)) = xorFin (fun j => xorFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [xorFin]
    symm
    exact xorFin_false n
  | succ m ih =>
    simp only [xorFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← xorFin_xor]

theorem xorFin_single {n : Nat} (j : Fin n) (v : Bool) :
    xorFin (fun i : Fin n => decide (i = j) && v) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [xorFin]
    by_cases hj : j.val = n
    · have hjEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hjEq
      have hZero : xorFin (fun i : Fin n => decide (i.castSucc = ⟨n, Nat.lt_succ_self n⟩) && v) = false := by
        rw [xorFin_congr (g := fun _ => false)]
        · exact xorFin_false n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h
            have hval : i.val = n := by
              simpa [Fin.val_castSucc] using congrArg Fin.val h
            omega
          simp [hne]
      rw [hZero]
      simp
    · have hjLt : j.val < n := by omega
      let j' : Fin n := ⟨j.val, hjLt⟩
      have hCast : j = j'.castSucc := Fin.ext rfl
      have hLast : decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j) = false := by
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
          intro h
          have hval : n = j.val := congrArg Fin.val h
          omega
        simp [hne]
      have hRec : xorFin (fun i : Fin n => decide (i.castSucc = j) && v) =
          xorFin (fun i : Fin n => decide (i = j') && v) := by
        apply xorFin_congr
        intro i
        rw [hCast]
        have hiff : (i.castSucc = j'.castSucc) ↔ (i = j') := by
          constructor
          · intro h
            exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
          · intro h; rw [h]
        by_cases hi : i = j'
        · simp [hi]
        · have hne : i.castSucc ≠ j'.castSucc := fun h => hi (hiff.mp h)
          simp [hi, hne]
      rw [hRec, ih j', hLast]
      simp

theorem xorFin_single_symm {n : Nat} (j : Fin n) (v : Bool) :
    xorFin (fun i : Fin n => decide (j = i) && v) = v := by
  rw [xorFin_congr (g := fun i => decide (i = j) && v)]
  · exact xorFin_single j v
  · intro i
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']

/-! ### `skipIdx` and Splitting Lemmas -/

/-- Injection `Fin n → Fin (n + 1)` skipping index `k0`. -/
def skipIdx {n : Nat} (k0 : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k0.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Partial inverse of `skipIdx k0` on indices `k ≠ k0`. -/
def unskipIdx {n : Nat} (k0 k : Fin (n + 1)) (h : k ≠ k0) : Fin n :=
  if hlt : k.val < k0.val then
    ⟨k.val, by omega⟩
  else
    ⟨k.val - 1, by
      have hne : k.val ≠ k0.val := fun heq => h (Fin.ext heq)
      omega⟩

theorem skipIdx_ne {n : Nat} (k0 : Fin (n + 1)) (i : Fin n) : skipIdx k0 i ≠ k0 := by
  unfold skipIdx
  split <;> rename_i hlt
  · intro h
    have hval : i.val = k0.val := congrArg Fin.val h
    omega
  · intro h
    have hval : i.val + 1 = k0.val := congrArg Fin.val h
    omega

theorem unskipIdx_skipIdx {n : Nat} (k0 : Fin (n + 1)) (i : Fin n) :
    unskipIdx k0 (skipIdx k0 i) (skipIdx_ne k0 i) = i := by
  apply Fin.ext
  unfold skipIdx unskipIdx
  by_cases h1 : i.val < k0.val
  · simp [h1]
  · have h2 : ¬ (i.val + 1 < k0.val) := by omega
    simp [h1, h2]

theorem skipIdx_unskipIdx {n : Nat} (k0 k : Fin (n + 1)) (h : k ≠ k0) :
    skipIdx k0 (unskipIdx k0 k h) = k := by
  apply Fin.ext
  have hne : k.val ≠ k0.val := fun heq => h (Fin.ext heq)
  unfold skipIdx unskipIdx
  by_cases h1 : k.val < k0.val
  · simp [h1]
  · have h2 : ¬ (k.val - 1 < k0.val) := by omega
    simp [h1, h2]
    omega

theorem xorFin_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorFin f = xor (xorFin (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) := rfl

theorem xorFin_split_at {n : Nat} (k0 : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    xorFin f = xor (f k0) (xorFin (fun i : Fin n => f (skipIdx k0 i))) := by
  induction n with
  | zero =>
    have hk0 : k0 = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst hk0
    simp [xorFin]
  | succ n ih =>
    by_cases hlast : k0.val = n + 1
    · have hk0 : k0 = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hk0
      rw [xorFin_succ f]
      have hskip : ∀ i : Fin (n + 1), skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i = i.castSucc := by
        intro i
        apply Fin.ext
        unfold skipIdx
        have hi : i.val < n + 1 := i.isLt
        simp [hi]
      rw [xorFin_congr (g := fun i : Fin (n + 1) => f (skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i))
        (fun i => by rw [hskip i])]
      exact Bool.xor_comm _ _
    · have hk0Lt : k0.val < n + 1 := by omega
      let k0' : Fin (n + 1) := ⟨k0.val, hk0Lt⟩
      have hk0Eq : k0 = k0'.castSucc := Fin.ext rfl
      rw [xorFin_succ f]
      have h1 := ih k0' (fun i : Fin (n + 1) => f i.castSucc)
      rw [h1]
      rw [xorFin_succ (fun i : Fin (n + 1) => f (skipIdx k0 i))]
      have hskipLast : skipIdx k0 ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (n < k0.val) := by omega
        simp [hnot]
      have hskipCast : ∀ i : Fin n, skipIdx k0 i.castSucc = (skipIdx k0' i).castSucc := by
        intro i
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc, k0']
        split <;> rfl
      have hEqRec : xorFin (fun i : Fin n => f (skipIdx k0 i.castSucc)) =
          xorFin (fun i : Fin n => f (skipIdx k0' i).castSucc) :=
        xorFin_congr (fun i => by rw [hskipCast i])
      rw [hskipLast, hEqRec, ← hk0Eq]
      exact Bool.xor_assoc _ _ _

/-! ### `countFin`, `sumFin`, and `maxFin` Lemmas -/

theorem countFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    countFin f = countFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem countFin_false (n : Nat) : countFin (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, ih]

theorem countFin_true (n : Nat) : countFin (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, ih]

theorem countFin_le (n : Nat) (f : Fin n → Bool) : countFin f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countFin]
    have h := ih (fun i => f i.castSucc)
    split <;> omega

theorem countFin_not {n : Nat} (f : Fin n → Bool) :
    countFin (fun i => !f i) + countFin f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin]
    have h := ih (fun i => f i.castSucc)
    by_cases hfn : f ⟨n, Nat.lt_succ_self n⟩ = true
    · simp [hfn]; omega
    · have hf : f ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hfn
      simp [hf]; omega

theorem countFin_xor_le {n : Nat} (f g : Fin n → Bool) :
    countFin (fun i => xor (f i) (g i)) ≤ countFin f + countFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countFin]
    have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
    by_cases hfn : f ⟨n, Nat.lt_succ_self n⟩ = true <;>
    by_cases hgn : g ⟨n, Nat.lt_succ_self n⟩ = true
    · simp [hfn, hgn]; omega
    · have hg : g ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hgn
      simp [hfn, hg]; omega
    · have hf : f ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hfn
      simp [hf, hgn]; omega
    · have hf : f ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hfn
      have hg : g ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hgn
      simp [hf, hg]; omega

theorem countFin_single {n : Nat} (j : Fin n) :
    countFin (fun i : Fin n => decide (i = j)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [countFin]
    by_cases hj : j.val = n
    · have hjEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hjEq
      have hZero : countFin (fun i : Fin n => decide (i.castSucc = ⟨n, Nat.lt_succ_self n⟩)) = 0 := by
        rw [countFin_congr (g := fun _ => false)]
        · exact countFin_false n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h
            have hval : i.val = n := by simpa [Fin.val_castSucc] using congrArg Fin.val h
            omega
          simp [hne]
      simp [hZero]
    · have hjLt : j.val < n := by omega
      let j' : Fin n := ⟨j.val, hjLt⟩
      have hCast : j = j'.castSucc := Fin.ext rfl
      have hneLast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h
        have hval : n = j.val := congrArg Fin.val h
        omega
      have hRec : countFin (fun i : Fin n => decide (i.castSucc = j)) =
          countFin (fun i : Fin n => decide (i = j')) := by
        apply countFin_congr
        intro i
        rw [hCast]
        by_cases hi : i = j'
        · simp [hi]
        · have hne : i.castSucc ≠ j'.castSucc := fun h =>
            hi (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h))
          simp [hi, hne]
      rw [hRec, ih j']
      simp [hneLast]

theorem countFin_single_symm {n : Nat} (j : Fin n) :
    countFin (fun i : Fin n => decide (j = i)) = 1 := by
  rw [countFin_congr (g := fun i => decide (i = j))]
  · exact countFin_single j
  · intro i
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']

theorem countFin_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    countFin f = countFin (fun i : Fin n => f i.castSucc) + (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := rfl

theorem countFin_split_at {n : Nat} (k0 : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    countFin f = (if f k0 then 1 else 0) + countFin (fun i : Fin n => f (skipIdx k0 i)) := by
  induction n with
  | zero =>
    have hk0 : k0 = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst hk0
    simp [countFin]
  | succ n ih =>
    by_cases hlast : k0.val = n + 1
    · have hk0 : k0 = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hk0
      rw [countFin_succ f]
      have hskip : ∀ i : Fin (n + 1), skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i = i.castSucc := by
        intro i; apply Fin.ext; unfold skipIdx; have hi := i.isLt; simp [hi]
      rw [countFin_congr (g := fun i : Fin (n + 1) => f (skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i))
        (fun i => by rw [hskip i])]
      omega
    · have hk0Lt : k0.val < n + 1 := by omega
      let k0' : Fin (n + 1) := ⟨k0.val, hk0Lt⟩
      have hk0Eq : k0 = k0'.castSucc := Fin.ext rfl
      rw [countFin_succ f]
      have h1 := ih k0' (fun i : Fin (n + 1) => f i.castSucc)
      rw [h1]
      rw [countFin_succ (fun i : Fin (n + 1) => f (skipIdx k0 i))]
      have hskipLast : skipIdx k0 ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (n < k0.val) := by omega
        simp [hnot]
      have hskipCast : ∀ i : Fin n, skipIdx k0 i.castSucc = (skipIdx k0' i).castSucc := by
        intro i
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc, k0']
        split <;> rfl
      have hEqRec : countFin (fun i : Fin n => f (skipIdx k0 i.castSucc)) =
          countFin (fun i : Fin n => f (skipIdx k0' i).castSucc) :=
        countFin_congr (fun i => by rw [hskipCast i])
      rw [hskipLast, hEqRec, ← hk0Eq]
      omega

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_le_const {n : Nat} (c : Nat) (f : Fin n → Nat) (h : ∀ i, f i ≤ c) :
    sumFin f ≤ n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    rw [Nat.succ_mul]
    omega

theorem sumFin_ge_const {n : Nat} (c : Nat) (f : Fin n → Nat) (h : ∀ i, c ≤ f i) :
    n * c ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    rw [Nat.succ_mul]
    omega

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_split_at {n : Nat} (k0 : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin f = f k0 + sumFin (fun i : Fin n => f (skipIdx k0 i)) := by
  induction n with
  | zero =>
    have hk0 : k0 = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst hk0
    simp [sumFin]
  | succ n ih =>
    by_cases hlast : k0.val = n + 1
    · have hk0 : k0 = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hlast
      subst hk0
      rw [sumFin_succ f]
      have hskip : ∀ i : Fin (n + 1), skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i = i.castSucc := by
        intro i; apply Fin.ext; unfold skipIdx; have hi := i.isLt; simp [hi]
      rw [sumFin_congr (g := fun i : Fin (n + 1) => f (skipIdx ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i))
        (fun i => by rw [hskip i])]
      omega
    · have hk0Lt : k0.val < n + 1 := by omega
      let k0' : Fin (n + 1) := ⟨k0.val, hk0Lt⟩
      have hk0Eq : k0 = k0'.castSucc := Fin.ext rfl
      rw [sumFin_succ f]
      have h1 := ih k0' (fun i : Fin (n + 1) => f i.castSucc)
      rw [h1]
      rw [sumFin_succ (fun i : Fin (n + 1) => f (skipIdx k0 i))]
      have hskipLast : skipIdx k0 ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (n < k0.val) := by omega
        simp [hnot]
      have hskipCast : ∀ i : Fin n, skipIdx k0 i.castSucc = (skipIdx k0' i).castSucc := by
        intro i
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc, k0']
        split <;> rfl
      have hEqRec : sumFin (fun i : Fin n => f (skipIdx k0 i.castSucc)) =
          sumFin (fun i : Fin n => f (skipIdx k0' i).castSucc) :=
        sumFin_congr (fun i => by rw [hskipCast i])
      rw [hskipLast, hEqRec, ← hk0Eq]
      omega

theorem le_maxFin {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ maxFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [maxFin]
    by_cases hi : i.val = n
    · have hEq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [hEq]
      exact Nat.le_max_right _ _
    · have hiLt : i.val < n := by omega
      let i' : Fin n := ⟨i.val, hiLt⟩
      have hEq : i = i'.castSucc := Fin.ext rfl
      rw [hEq]
      exact Nat.le_trans (ih (fun j => f j.castSucc) i') (Nat.le_max_left _ _)

theorem maxFin_le {n : Nat} (f : Fin n → Nat) (b : Nat) (h : ∀ i, f i ≤ b) :
    maxFin f ≤ b := by
  induction n with
  | zero => exact Nat.zero_le b
  | succ n ih =>
    simp only [maxFin]
    exact Nat.max_le.mpr ⟨ih (fun i => f i.castSucc) (fun i => h i.castSucc),
      h ⟨n, Nat.lt_succ_self n⟩⟩

/-! ## Section 2: GF(2) Matrix Operations, Sparsity, Rank, and Rigidity -/

/-- Zero matrix over GF(2). -/
def matZero {m n : Nat} : MatF2 m n := fun _ _ => false

/-- Entrywise XOR matrix addition over GF(2). -/
def matAdd {m n : Nat} (A B : MatF2 m n) : MatF2 m n :=
  fun i j => xor (A i j) (B i j)

/-- Matrix multiplication over GF(2). -/
def matMul {m k n : Nat} (A : MatF2 m k) (B : MatF2 k n) : MatF2 m n :=
  fun i j => xorFin (fun t => A i t && B t j)

/-- Number of `true` entries in row `i`. -/
def rowNnz {m n : Nat} (S : MatF2 m n) (i : Fin m) : Nat :=
  countFin (fun j => S i j)

/-- Total number of `true` (non-zero) entries of a GF(2) matrix. -/
def nnz {m n : Nat} (S : MatF2 m n) : Nat :=
  sumFin (fun i => rowNnz S i)

theorem matAdd_comm {m n : Nat} (A B : MatF2 m n) : matAdd A B = matAdd B A := by
  funext i j
  exact Bool.xor_comm (A i j) (B i j)

theorem matAdd_assoc {m n : Nat} (A B C : MatF2 m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j
  exact Bool.xor_assoc (A i j) (B i j) (C i j)

theorem matAdd_self {m n : Nat} (A : MatF2 m n) : matAdd A A = matZero := by
  funext i j
  exact Bool.xor_self (A i j)

theorem matAdd_zero_right {m n : Nat} (A : MatF2 m n) : matAdd A matZero = A := by
  funext i j
  simp [matAdd, matZero]

theorem matAdd_zero_left {m n : Nat} (A : MatF2 m n) : matAdd matZero A = A := by
  funext i j
  simp [matAdd, matZero]

theorem matAdd_cancel_right {m n : Nat} (A B : MatF2 m n) :
    matAdd (matAdd A B) B = A := by
  rw [matAdd_assoc, matAdd_self, matAdd_zero_right]

theorem matMul_assoc {m k p n : Nat} (A : MatF2 m k) (B : MatF2 k p) (C : MatF2 p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : xorFin (fun t => xorFin (fun s => A i s && B s t) && C t j) =
      xorFin (fun t => xorFin (fun s => (A i s && B s t) && C t j)) := by
    apply xorFin_congr; intro t; rw [xorFin_and_right]
  have hR : xorFin (fun s => A i s && xorFin (fun t => B s t && C t j)) =
      xorFin (fun s => xorFin (fun t => A i s && (B s t && C t j))) := by
    apply xorFin_congr; intro s; rw [xorFin_and_left]
  rw [hL, hR, xorFin_swap]
  apply xorFin_congr; intro s
  apply xorFin_congr; intro t
  exact Bool.and_assoc (A i s) (B s t) (C t j)

/-- Exact GF(2) factorization rank bound: `rank(M) ≤ r`. -/
def HasRankLe {m n : Nat} (M : MatF2 m n) (r : Nat) : Prop :=
  ∃ (U : MatF2 m r) (V : MatF2 r n), M = matMul U V

theorem hasRankLe_zero {m n : Nat} : HasRankLe (matZero : MatF2 m n) 0 := by
  refine ⟨fun _ t => Fin.elim0 t, fun t _ => Fin.elim0 t, ?_⟩
  funext i j
  rfl

theorem hasRankLe_mono {m n r r' : Nat} {M : MatF2 m n}
    (h : HasRankLe M r) (hle : r ≤ r') : HasRankLe M r' := by
  rcases h with ⟨U, V, hEq⟩
  let U' : MatF2 m r' := fun i t => if ht : t.val < r then U i ⟨t.val, ht⟩ else false
  let V' : MatF2 r' n := fun t j => if ht : t.val < r then V ⟨t.val, ht⟩ j else false
  refine ⟨U', V', ?_⟩
  rw [hEq]
  funext i j
  simp only [matMul]
  have hpad : ∀ (d : Nat),
      xorFin (fun t : Fin r => U i t && V t j) =
      xorFin (fun t : Fin (r + d) =>
        (if ht : t.val < r then U i ⟨t.val, ht⟩ else false) &&
        (if ht : t.val < r then V ⟨t.val, ht⟩ j else false)) := by
    intro d
    induction d with
    | zero =>
      apply xorFin_congr
      intro t
      simp [t.isLt]
    | succ d ih =>
      simp only [xorFin]
      have hnot : ¬ (r + d < r) := by omega
      simp [hnot]
      exact ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  subst hd
  exact hpad d

/-- Valiant rigidity upper bound: `M = L + S` with `rank(L) ≤ r` and `nnz(S) ≤ s`. -/
def RigidityUB {n : Nat} (M : MatF2 n n) (r s : Nat) : Prop :=
  ∃ L S : MatF2 n n, HasRankLe L r ∧ M = matAdd L S ∧ nnz S ≤ s

/-- Valiant rigidity lower bound: every `M = L + S` with `rank(L) ≤ r` has `nnz(S) ≥ s`. -/
def RigidityLB {n : Nat} (M : MatF2 n n) (r s : Nat) : Prop :=
  ∀ L S : MatF2 n n, HasRankLe L r → M = matAdd L S → s ≤ nnz S

theorem rigidityUB_mono_rank {n r r' s : Nat} {M : MatF2 n n}
    (h : RigidityUB M r s) (hle : r ≤ r') : RigidityUB M r' s := by
  rcases h with ⟨L, S, hRank, hEq, hNnz⟩
  exact ⟨L, S, hasRankLe_mono hRank hle, hEq, hNnz⟩

theorem rigidityUB_mono_sparsity {n r s s' : Nat} {M : MatF2 n n}
    (h : RigidityUB M r s) (hle : s ≤ s') : RigidityUB M r s' := by
  rcases h with ⟨L, S, hRank, hEq, hNnz⟩
  exact ⟨L, S, hRank, hEq, Nat.le_trans hNnz hle⟩

theorem rigidity_ub_lb_contradiction {n r s : Nat} {M : MatF2 n n}
    (hUB : RigidityUB M r s) (hLB : RigidityLB M r (s + 1)) : False := by
  rcases hUB with ⟨L, S, hRank, hEq, hNnz⟩
  have hGe := hLB L S hRank hEq
  omega

/-! ## Section 3: Linear Independence and Rank Lower Bound over GF(2) -/

/-- Row linear independence over GF(2). -/
def RowsLinIndep {p n : Nat} (A : MatF2 p n) : Prop :=
  ∀ a : Fin p → Bool,
    (∀ j : Fin n, xorFin (fun k => a k && A k j) = false) →
    ∀ k : Fin p, a k = false

/-- Elementary GF(2) column-elimination proof that `p` linearly independent rows in GF(2)^r
satisfy `p ≤ r`. Zero Mathlib, elementary constructive proof. -/
theorem rowsLinIndep_le_cols : ∀ {p r : Nat} (C : MatF2 p r), RowsLinIndep C → p ≤ r := by
  intro p r
  induction r generalizing p with
  | zero =>
    intro C hIndep
    cases p with
    | zero => exact Nat.le_refl 0
    | succ p' =>
      have hzero := hIndep (fun _ => true) (fun j => Fin.elim0 j) ⟨0, Nat.zero_lt_succ p'⟩
      cases hzero
  | succ r' ih =>
    intro C hIndep
    cases p with
    | zero => exact Nat.zero_le _
    | succ p' =>
      let last : Fin (r' + 1) := ⟨r', Nat.lt_succ_self r'⟩
      by_cases hex : ∃ k0 : Fin (p' + 1), C k0 last = true
      · rcases hex with ⟨k0, hk0⟩
        let C' : MatF2 p' r' := fun i t =>
          xor (C (skipIdx k0 i) t.castSucc) (C (skipIdx k0 i) last && C k0 t.castSucc)
        have hIndep' : RowsLinIndep C' := by
          intro a' hZero'
          let a0 : Bool := xorFin (fun i : Fin p' => a' i && C (skipIdx k0 i) last)
          let a : Fin (p' + 1) → Bool := fun k =>
            if hk : k = k0 then a0 else a' (unskipIdx k0 k hk)
          have ha_k0 : a k0 = a0 := by simp [a]
          have ha_skip : ∀ i : Fin p', a (skipIdx k0 i) = a' i := by
            intro i
            simp only [a, skipIdx_ne k0 i, ↓reduceDIte, unskipIdx_skipIdx]
          have hAllZero : ∀ t : Fin (r' + 1), xorFin (fun k => a k && C k t) = false := by
            intro t
            rw [xorFin_split_at k0]
            rw [ha_k0]
            rw [xorFin_congr (g := fun i => a' i && C (skipIdx k0 i) t) (fun i => by rw [ha_skip i])]
            by_cases ht : t.val = r'
            · have htEq : t = last := Fin.ext ht
              rw [htEq, hk0]
              simp only [Bool.and_true]
              exact Bool.xor_self a0
            · have htLt : t.val < r' := by omega
              let t' : Fin r' := ⟨t.val, htLt⟩
              have htEq : t = t'.castSucc := Fin.ext rfl
              rw [htEq]
              have h1 : (a0 && C k0 t'.castSucc) =
                  xorFin (fun i : Fin p' => a' i && (C (skipIdx k0 i) last && C k0 t'.castSucc)) := by
                simp only [a0]
                rw [← xorFin_and_right]
                apply xorFin_congr
                intro i
                exact Bool.and_assoc _ _ _
              rw [h1, ← xorFin_xor]
              have h2 : xorFin (fun i : Fin p' =>
                    xor (a' i && (C (skipIdx k0 i) last && C k0 t'.castSucc))
                        (a' i && C (skipIdx k0 i) t'.castSucc)) =
                  xorFin (fun i : Fin p' => a' i && C' i t') := by
                apply xorFin_congr
                intro i
                simp only [C']
                rw [Bool.and_xor_distrib_left, Bool.xor_comm]
              rw [h2]
              exact hZero' t'
          intro i
          have h := hIndep a hAllZero (skipIdx k0 i)
          rw [ha_skip i] at h
          exact h
        have hle := ih C' hIndep'
        omega
      · have hAllFalse : ∀ k : Fin (p' + 1), C k last = false := by
          intro k
          cases hck : C k last
          · rfl
          · exact absurd ⟨k, hck⟩ hex
        let C' : MatF2 (p' + 1) r' := fun k t => C k t.castSucc
        have hIndep' : RowsLinIndep C' := by
          intro a hZero'
          apply hIndep a
          intro t
          by_cases ht : t.val = r'
          · have htEq : t = last := Fin.ext ht
            rw [htEq]
            rw [xorFin_congr (g := fun _ => false) (fun k => by rw [hAllFalse k]; simp)]
            exact xorFin_false (p' + 1)
          · have htLt : t.val < r' := by omega
            let t' : Fin r' := ⟨t.val, htLt⟩
            have htEq : t = t'.castSucc := Fin.ext rfl
            rw [htEq]
            exact hZero' t'
        have hle := ih C' hIndep'
        omega

/-- If `p` linearly independent rows factor through `r` rows (`P = C * V`), then `p ≤ r`. -/
theorem rowsLinIndep_le_of_factor {p n r : Nat} (P : MatF2 p n) (C : MatF2 p r) (V : MatF2 r n)
    (hP : RowsLinIndep P) (hEq : P = matMul C V) : p ≤ r := by
  apply rowsLinIndep_le_cols C
  intro a hAC
  apply hP a
  intro j
  rw [hEq]
  simp only [matMul]
  have h1 : xorFin (fun k => a k && xorFin (fun t => C k t && V t j)) =
      xorFin (fun k => xorFin (fun t => (a k && C k t) && V t j)) := by
    apply xorFin_congr
    intro k
    rw [← xorFin_and_left]
    apply xorFin_congr
    intro t
    exact (Bool.and_assoc _ _ _).symm
  rw [h1, xorFin_swap]
  have h2 : xorFin (fun t => xorFin (fun k => (a k && C k t) && V t j)) =
      xorFin (fun _ : Fin r => false) := by
    apply xorFin_congr
    intro t
    rw [xorFin_and_right, hAC t]
    rfl
  rw [h2]
  exact xorFin_false r

/-! ## Section 4: Computable Exact GF(2) Gaussian Elimination -/

/-- Interpret a bitmask `Nat` as a length-`n` Boolean vector. -/
def bitRow (n : Nat) (x : Nat) : Fin n → Bool :=
  fun j => x.testBit j.val

/-- Pack a Boolean vector `Fin n → Bool` into a `Nat` bitmask `< 2 ^ n`. -/
def packRow : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, v =>
    packRow (fun j : Fin n => v j.castSucc) + (if v ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0)

theorem packRow_lt {n : Nat} (v : Fin n → Bool) : packRow v < 2 ^ n := by
  induction n with
  | zero => simp [packRow]
  | succ n ih =>
    simp only [packRow]
    have h := ih (fun j => v j.castSucc)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    cases v ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem packRow_testBit {n : Nat} (v : Fin n → Bool) (j : Nat) :
    (packRow v).testBit j = if h : j < n then v ⟨j, h⟩ else false := by
  induction n with
  | zero =>
    simp [packRow]
  | succ n ih =>
    simp only [packRow]
    have hlt := packRow_lt (fun i : Fin n => v i.castSucc)
    cases hlast : v ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih (fun i => v i.castSucc)]
      by_cases hj : j < n
      · have hj' : j < n + 1 := Nat.lt_trans hj (Nat.lt_succ_self n)
        simp [hj, hj']
      · by_cases hjeq : j = n
        · subst hjeq
          simp [hlast]
        · have hj' : ¬ (j < n + 1) := by omega
          simp [hj, hj']
    · simp only [↓reduceIte]
      have hxor : packRow (fun i : Fin n => v i.castSucc) + 2 ^ n =
          packRow (fun i : Fin n => v i.castSucc) ||| 2 ^ n := by
        -- Prove bitwise via `Nat.testBit`? Simpler: arithmetic mod/div!
        -- Actually prove directly on `testBit` using div/mod by `2 ^ n`!
        exact Eq.symm (by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hk : k < n
          · have h1 : (packRow (fun i : Fin n => v i.castSucc) + 2 ^ n) % 2 ^ n =
                packRow (fun i : Fin n => v i.castSucc) % 2 ^ n := Nat.add_mod_right _ _
            have h2 := congrArg (fun x => x.testBit k) h1
            rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h2
            have hne : ¬ (n = k) := by omega
            simp [hk, hne] at h2 ⊢
            exact h2.symm
          · by_cases hkeq : k = n
            · rw [hkeq]
              have hdiv : (packRow (fun i : Fin n => v i.castSucc) + 2 ^ n) / 2 ^ n = 1 := by
                rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
              have htb : (packRow (fun i : Fin n => v i.castSucc) + 2 ^ n).testBit n =
                  ((packRow (fun i : Fin n => v i.castSucc) + 2 ^ n) / 2 ^ n).testBit 0 := by
                rw [Nat.testBit_div_two_pow]
                simp
              rw [htb, hdiv]
              simp
            · have hkgt : n < k := by omega
              have hsumlt : packRow (fun i : Fin n => v i.castSucc) + 2 ^ n < 2 ^ k := by
                have h2 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
                have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
                omega
              have h1 := Nat.testBit_lt_two_pow hsumlt
              have h2 := Nat.testBit_lt_two_pow (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by omega) hkgt))
              have hne : ¬ (n = k) := by omega
              simp [h1, h2, hne])
      rw [hxor, Nat.testBit_or, Nat.testBit_two_pow, ih (fun i => v i.castSucc)]
      by_cases hj : j < n
      · have hj' : j < n + 1 := Nat.lt_trans hj (Nat.lt_succ_self n)
        have hne : ¬ (n = j) := by omega
        simp [hj, hj', hne]
      · by_cases hjeq : j = n
        · subst hjeq
          simp [hlast]
        · have hj' : ¬ (j < n + 1) := by omega
          have hne : ¬ (n = j) := by omega
          simp [hj, hj', hne]

/-- Convert a functional `MatF2 m n` into a list of `m` bitmask rows. -/
def matToBitRows : {m n : Nat} → MatF2 m n → List Nat
  | 0, _, _ => []
  | m + 1, _, M => matToBitRows (fun i : Fin m => M i.castSucc) ++ [packRow (M ⟨m, Nat.lt_succ_self m⟩)]

theorem matToBitRows_length {m n : Nat} (M : MatF2 m n) : (matToBitRows M).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [matToBitRows, ih]

theorem matToBitRows_getElem {m n : Nat} (M : MatF2 m n) (i : Nat) (hi : i < (matToBitRows M).length) :
    (matToBitRows M)[i]'hi = packRow (M ⟨i, by rw [matToBitRows_length] at hi; exact hi⟩) := by
  induction m generalizing i with
  | zero => simp [matToBitRows] at hi
  | succ m ih =>
    simp only [matToBitRows]
    have hlen : (matToBitRows (fun k : Fin m => M k.castSucc)).length = m := matToBitRows_length _
    by_cases hlt : i < m
    · have hlt' : i < (matToBitRows (fun k : Fin m => M k.castSucc)).length := by omega
      rw [List.getElem_append_left hlt']
      exact ih (fun k => M k.castSucc) i hlt'
    · have heq : i = m := by rw [matToBitRows_length] at hi; omega
      have hge : (matToBitRows (fun k : Fin m => M k.castSucc)).length ≤ i := by omega
      rw [List.getElem_append_right hge]
      have hsub : i - (matToBitRows (fun k : Fin m => M k.castSucc)).length = 0 := by omega
      have hfin : (⟨i, by rw [matToBitRows_length] at hi; exact hi⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
      simp [hsub, hfin]

/-- Extract the first row in `rows` whose bit `c` is `true`. -/
def extractPivot (c : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | r :: rs =>
    if r.testBit c then some (r, rs)
    else
      match extractPivot c rs with
      | none => none
      | some (p, rest) => some (p, r :: rest)

/-- XOR `piv` into every row in `rows` whose bit `c` is `true`. -/
def elimBit (c : Nat) (piv : Nat) : List Nat → List Nat
  | [] => []
  | r :: rs => (if r.testBit c then r ^^^ piv else r) :: elimBit c piv rs

/-- Column-by-column GF(2) Gaussian elimination over columns `cols - k .. cols - 1`,
returning the list of `(pivotCol, pivotRow)` pairs in strictly ascending pivot column order. -/
def gaussElimLoop (cols : Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, rows =>
    let c := cols - (k + 1)
    match extractPivot c rows with
    | none => gaussElimLoop cols k rows
    | some (piv, rest) => (c, piv) :: gaussElimLoop cols k (elimBit c piv rest)

/-- Exact computable GF(2) rank via Gaussian elimination. -/
def gaussRank {m n : Nat} (M : MatF2 m n) : Nat :=
  (gaussElimLoop n n (matToBitRows M)).length

/-! ### Proofs of `gaussRank_sound` and `gaussRank_le_of_factor` -/

/-- `InSpan n bs v` means vector `v : Fin n → Bool` is a GF(2)-linear combination of `bs`. -/
inductive InSpan (n : Nat) : List Nat → (Fin n → Bool) → Prop
  | zero (bs : List Nat) : InSpan n bs (fun _ => false)
  | head (b : Nat) (bs : List Nat) {v : Fin n → Bool} :
      InSpan n bs v → InSpan n (b :: bs) (fun j => xor (b.testBit j.val) (v j))
  | tail (b : Nat) (bs : List Nat) {v : Fin n → Bool} :
      InSpan n bs v → InSpan n (b :: bs) v

theorem inSpan_congr {n : Nat} {bs : List Nat} {u v : Fin n → Bool}
    (h : InSpan n bs u) (heq : ∀ j, u j = v j) : InSpan n bs v := by
  have : u = v := funext heq
  rw [← this]
  exact h

theorem inSpan_mem {n : Nat} {bs : List Nat} {b : Nat} (hb : b ∈ bs) :
    InSpan n bs (bitRow n b) := by
  induction bs with
  | nil => cases hb
  | cons x xs ih =>
    cases hb with
    | head =>
      exact inSpan_congr (InSpan.head b xs (InSpan.zero xs)) (fun j => by simp [bitRow])
    | tail _ hmem =>
      exact InSpan.tail x xs (ih hmem)

theorem inSpan_xor {n : Nat} {bs : List Nat} {u v : Fin n → Bool}
    (hu : InSpan n bs u) (hv : InSpan n bs v) :
    InSpan n bs (fun j => xor (u j) (v j)) := by
  induction bs generalizing u v with
  | nil =>
    cases hu
    cases hv
    exact inSpan_congr (InSpan.zero []) (fun _ => rfl)
  | cons b bs ih =>
    cases hu with
    | zero =>
      exact inSpan_congr hv (fun j => by simp)
    | head _ _ hu' =>
      rename_i u'
      cases hv with
      | zero =>
        exact inSpan_congr (InSpan.head b bs hu') (fun j => by simp)
      | head _ _ hv' =>
        rename_i v'
        refine inSpan_congr (InSpan.tail b bs (ih hu' hv')) (fun j => ?_)
        dsimp only
        cases b.testBit j.val <;> cases u' j <;> cases v' j <;> rfl
      | tail _ _ hv' =>
        refine inSpan_congr (InSpan.head b bs (ih hu' hv')) (fun j => ?_)
        exact (Bool.xor_assoc _ _ _).symm
    | tail _ _ hu' =>
      cases hv with
      | zero =>
        exact inSpan_congr (InSpan.tail b bs hu') (fun j => by simp)
      | head _ _ hv' =>
        rename_i v'
        refine inSpan_congr (InSpan.head b bs (ih hu' hv')) (fun j => ?_)
        dsimp only
        cases b.testBit j.val <;> cases u j <;> cases v' j <;> rfl
      | tail _ _ hv' =>
        exact InSpan.tail b bs (ih hu' hv')

theorem inSpan_to_xorFin {n : Nat} {bs : List Nat} {v : Fin n → Bool}
    (h : InSpan n bs v) :
    ∃ a : Fin bs.length → Bool,
      ∀ j : Fin n, v j = xorFin (fun k : Fin bs.length => a k && bs[k.val].testBit j.val) := by
  induction h with
  | zero bs =>
    refine ⟨fun _ => false, fun j => ?_⟩
    symm
    exact xorFin_false bs.length
  | head b bs hsub ih =>
    rcases ih with ⟨a, ha⟩
    let a' : Fin (b :: bs).length → Bool := fun k =>
      if hk : k.val = 0 then true
      else a ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩
    refine ⟨a', fun j => ?_⟩
    dsimp only
    rw [ha j]
    rw [xorFin_split_at (⟨0, Nat.zero_lt_succ bs.length⟩ : Fin (bs.length + 1))]
    simp only [a', ↓reduceDIte, Bool.true_and, List.getElem_cons_zero]
    congr 1
  | tail b bs hsub ih =>
    rcases ih with ⟨a, ha⟩
    let a' : Fin (b :: bs).length → Bool := fun k =>
      if hk : k.val = 0 then false
      else a ⟨k.val - 1, by have := k.isLt; simp only [List.length_cons] at this; omega⟩
    refine ⟨a', fun j => ?_⟩
    rw [ha j]
    rw [xorFin_split_at (⟨0, Nat.zero_lt_succ bs.length⟩ : Fin (bs.length + 1))]
    simp only [a', ↓reduceDIte, Bool.false_and, Bool.false_xor]
    apply xorFin_congr
    intro i
    have hskip : (skipIdx ⟨0, Nat.zero_lt_succ bs.length⟩ i).val = i.val + 1 := by
      unfold skipIdx; simp
    simp only [hskip, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, List.getElem_cons_succ]

theorem extractPivot_none {c : Nat} {rows : List Nat}
    (h : extractPivot c rows = none) :
    ∀ r ∈ rows, r.testBit c = false := by
  induction rows with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
    unfold extractPivot at h
    split at h
    · cases h
    · rename_i hx
      have hxf : x.testBit c = false := Bool.eq_false_iff.mpr hx
      cases hm : extractPivot c xs with
      | none =>
        intro r hr
        cases hr with
        | head => exact hxf
        | tail _ hr' => exact ih hm r hr'
      | some p =>
        rw [hm] at h
        cases h

theorem extractPivot_some {c : Nat} {rows : List Nat} {piv : Nat} {rest : List Nat}
    (h : extractPivot c rows = some (piv, rest)) :
    piv.testBit c = true ∧ piv ∈ rows ∧
    (∀ r ∈ rest, r ∈ rows) ∧
    (∀ r ∈ rows, r = piv ∨ r ∈ rest) := by
  induction rows generalizing rest with
  | nil => cases h
  | cons x xs ih =>
    unfold extractPivot at h
    split at h
    · rename_i hx
      injection h with hpair
      injection hpair with hp hr
      subst hp; subst hr
      refine ⟨hx, List.Mem.head _, fun r hmem => List.Mem.tail _ hmem, fun r hmem => ?_⟩
      cases hmem with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    · cases hm : extractPivot c xs with
      | none =>
        rw [hm] at h
        cases h
      | some pr =>
        rw [hm] at h
        injection h with hpair
        injection hpair with hp hr
        subst hp; subst hr
        rcases ih hm with ⟨hbit, hpivMem, hrestSub, hcover⟩
        refine ⟨hbit, List.Mem.tail _ hpivMem, ?_, ?_⟩
        · intro r hmem
          cases hmem with
          | head => exact List.Mem.head _
          | tail _ hm' => exact List.Mem.tail _ (hrestSub r hm')
        · intro r hmem
          cases hmem with
          | head => exact Or.inr (List.Mem.head _)
          | tail _ hm' =>
            rcases hcover r hm' with rfl | hmem'
            · exact Or.inl rfl
            · exact Or.inr (List.Mem.tail _ hmem')

theorem elimBit_mem_iff {c piv : Nat} {rows : List Nat} {r' : Nat} :
    r' ∈ elimBit c piv rows ↔ ∃ r ∈ rows, r' = (if r.testBit c then r ^^^ piv else r) := by
  induction rows with
  | nil => simp [elimBit]
  | cons x xs ih =>
    simp only [elimBit, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | htail
      · exact ⟨x, Or.inl rfl, rfl⟩
      · rcases ih.mp htail with ⟨r, hmem, rfl⟩
        exact ⟨r, Or.inr hmem, rfl⟩
    · intro ⟨r, hmem, hr'⟩
      rcases hmem with rfl | htail
      · exact Or.inl hr'
      · exact Or.inr (ih.mpr ⟨r, htail, hr'⟩)

theorem elimBit_clears {c piv : Nat} (hpiv : piv.testBit c = true) (rows : List Nat) :
    ∀ r' ∈ elimBit c piv rows, r'.testBit c = false := by
  intro r' hr'
  rcases elimBit_mem_iff.mp hr' with ⟨r, _, rfl⟩
  split
  · rename_i hrc
    rw [Nat.testBit_xor, hrc, hpiv]; rfl
  · rename_i hrc
    exact Bool.eq_false_iff.mpr hrc

theorem elimBit_preserves_zero {c d piv : Nat} (hpiv : piv.testBit d = false)
    {rows : List Nat} (hrows : ∀ r ∈ rows, r.testBit d = false) :
    ∀ r' ∈ elimBit c piv rows, r'.testBit d = false := by
  intro r' hr'
  rcases elimBit_mem_iff.mp hr' with ⟨r, hr, rfl⟩
  have hrd := hrows r hr
  split
  · rw [Nat.testBit_xor, hrd, hpiv]; rfl
  · exact hrd

/-- Every row in `rows` (with all bits `< cols - k` already zero) lies in the GF(2) span
of the pivot rows returned by `gaussElimLoop cols k rows`. -/
theorem gaussElimLoop_span (cols : Nat) :
    ∀ (k : Nat), k ≤ cols → ∀ (rows : List Nat),
      (∀ r ∈ rows, ∀ j < cols - k, r.testBit j = false) →
      ∀ r ∈ rows, InSpan cols ((gaussElimLoop cols k rows).map Prod.snd) (bitRow cols r) := by
  intro k
  induction k with
  | zero =>
    intro _ rows hzero r hr
    simp only [gaussElimLoop, List.map_nil]
    refine inSpan_congr (InSpan.zero []) (fun j => ?_)
    have hj : j.val < cols - 0 := by omega
    exact (hzero r hr j.val hj).symm
  | succ k ih =>
    intro hk rows hzero r hr
    simp only [gaussElimLoop]
    let c := cols - (k + 1)
    cases hex : extractPivot c rows with
    | none =>
      have hc0 := extractPivot_none hex
      apply ih (by omega) rows
      · intro r' hr' j hj
        by_cases hlt : j < cols - (k + 1)
        · exact hzero r' hr' j hlt
        · have heq : j = c := by omega
          rw [heq]
          exact hc0 r' hr'
      · exact hr
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      simp only [List.map_cons]
      rcases extractPivot_some hex with ⟨hpivBit, hpivMem, hrestSub, hcover⟩
      have hElimZero : ∀ r' ∈ elimBit c piv rest, ∀ j < cols - k, r'.testBit j = false := by
        intro r' hr' j hj
        by_cases hlt : j < cols - (k + 1)
        · exact elimBit_preserves_zero (hzero piv hpivMem j hlt)
            (fun w hw => hzero w (hrestSub w hw) j hlt) r' hr'
        · have heq : j = c := by omega
          rw [heq]
          exact elimBit_clears hpivBit rest r' hr'
      have hTailSpan := ih (by omega) (elimBit c piv rest) hElimZero
      rcases hcover r hr with rfl | hrest
      · exact inSpan_mem (List.Mem.head _)
      · have hImgMem : (if r.testBit c then r ^^^ piv else r) ∈ elimBit c piv rest :=
          elimBit_mem_iff.mpr ⟨r, hrest, rfl⟩
        have hImgSpan := hTailSpan _ hImgMem
        by_cases hrc : r.testBit c = true
        · simp only [hrc, ↓reduceIte] at hImgSpan
          have h1 : InSpan cols (piv :: (gaussElimLoop cols k (elimBit c piv rest)).map Prod.snd)
              (bitRow cols (r ^^^ piv)) := InSpan.tail piv _ hImgSpan
          have h2 : InSpan cols (piv :: (gaussElimLoop cols k (elimBit c piv rest)).map Prod.snd)
              (bitRow cols piv) := inSpan_mem (List.Mem.head _)
          refine inSpan_congr (inSpan_xor h1 h2) (fun j => ?_)
          simp only [bitRow, Nat.testBit_xor]
          cases r.testBit j.val <;> cases piv.testBit j.val <;> rfl
        · have hrcf : r.testBit c = false := Bool.eq_false_iff.mpr hrc
          simp only [hrcf, Bool.false_eq_true, ↓reduceIte] at hImgSpan
          exact InSpan.tail piv _ hImgSpan

theorem xorFin_cast {a b : Nat} (h : a = b) (f : Fin a → Bool) :
    xorFin f = xorFin (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

/-- Soundness of `gaussRank`: every matrix `M` has factorization rank `≤ gaussRank M`. -/
theorem gaussRank_sound {m n : Nat} (M : MatF2 m n) : HasRankLe M (gaussRank M) := by
  let pivPairs := gaussElimLoop n n (matToBitRows M)
  let pivRows := pivPairs.map Prod.snd
  have hlen : pivRows.length = gaussRank M := by simp [pivRows, pivPairs, gaussRank]
  have hspan : ∀ i : Fin m, InSpan n pivRows (M i) := by
    intro i
    have hi : i.val < (matToBitRows M).length := by rw [matToBitRows_length]; exact i.isLt
    have hmem : (matToBitRows M)[i.val]'hi ∈ matToBitRows M := List.getElem_mem hi
    have hIn := gaussElimLoop_span n n (Nat.le_refl n) (matToBitRows M)
      (fun _ _ j hj => by omega) _ hmem
    refine inSpan_congr hIn (fun j => ?_)
    rw [matToBitRows_getElem M i.val hi]
    simp only [bitRow, packRow_testBit, j.isLt, ↓reduceDIte]
  have hCoeffs : ∀ i : Fin m, ∃ a : Fin pivRows.length → Bool,
      ∀ j : Fin n, M i j = xorFin (fun k : Fin pivRows.length => a k && pivRows[k.val].testBit j.val) :=
    fun i => inSpan_to_xorFin (hspan i)
  let U : MatF2 m (gaussRank M) := fun i k =>
    Classical.choose (hCoeffs i) ⟨k.val, hlen.symm ▸ k.isLt⟩
  let V : MatF2 (gaussRank M) n := fun k j =>
    pivRows[k.val]'(hlen.symm ▸ k.isLt) |>.testBit j.val
  refine ⟨U, V, ?_⟩
  funext i j
  have hspec := Classical.choose_spec (hCoeffs i) j
  rw [hspec]
  exact xorFin_cast hlen (fun k : Fin pivRows.length =>
    Classical.choose (hCoeffs i) k && pivRows[k.val].testBit j.val)

/-- Subspace membership in the row span of a `MatF2 r n` matrix `V`. -/
def InRowSpanMat {r n : Nat} (V : MatF2 r n) (v : Fin n → Bool) : Prop :=
  ∃ c : Fin r → Bool, ∀ j : Fin n, v j = xorFin (fun t => c t && V t j)

theorem inRowSpanMat_xor {r n : Nat} {V : MatF2 r n} {u v : Fin n → Bool}
    (hu : InRowSpanMat V u) (hv : InRowSpanMat V v) :
    InRowSpanMat V (fun j => xor (u j) (v j)) := by
  rcases hu with ⟨c1, hc1⟩
  rcases hv with ⟨c2, hc2⟩
  refine ⟨fun t => xor (c1 t) (c2 t), fun j => ?_⟩
  dsimp only
  rw [hc1 j, hc2 j, ← xorFin_xor]
  apply xorFin_congr
  intro t
  exact (Bool.and_xor_distrib_right (c1 t) (c2 t) (V t j)).symm

/-- Every pivot produced by `gaussElimLoop` stays inside any GF(2) subspace containing `rows`. -/
theorem gaussElimLoop_in_subspace {r n : Nat} (V : MatF2 r n) :
    ∀ (k : Nat) (rows : List Nat),
      (∀ row ∈ rows, InRowSpanMat V (bitRow n row)) →
      ∀ p ∈ gaussElimLoop n k rows, InRowSpanMat V (bitRow n p.2) := by
  intro k
  induction k with
  | zero => intro rows _ p hp; cases hp
  | succ k ih =>
    intro rows hrows p hp
    simp only [gaussElimLoop] at hp
    cases hex : extractPivot (n - (k + 1)) rows with
    | none =>
      rw [hex] at hp
      exact ih rows hrows p hp
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      rw [hex] at hp
      rcases extractPivot_some hex with ⟨_, hpivMem, hrestSub, _⟩
      cases hp with
      | head => exact hrows piv hpivMem
      | tail _ htail =>
        apply ih (elimBit (n - (k + 1)) piv rest) _ p htail
        intro row' hrow'
        rcases elimBit_mem_iff.mp hrow' with ⟨row, hmem, rfl⟩
        split
        · have h1 := hrows row (hrestSub row hmem)
          have h2 := hrows piv hpivMem
          have hxor := inRowSpanMat_xor h1 h2
          rcases hxor with ⟨c, hc⟩
          exact ⟨c, fun j => by rw [← hc j]; simp [bitRow, Nat.testBit_xor]⟩
        · exact hrows row (hrestSub row hmem)

/-- If every row in `rows` has bit `d = false`, then every pivot produced by `gaussElimLoop`
also has bit `d = false`. -/
theorem gaussElimLoop_preserves_zero (cols d : Nat) :
    ∀ (k : Nat) (rows : List Nat),
      (∀ r ∈ rows, r.testBit d = false) →
      ∀ p ∈ gaussElimLoop cols k rows, p.2.testBit d = false := by
  intro k
  induction k with
  | zero => intro _ _ _ hp; cases hp
  | succ k ih =>
    intro rows hzero p hp
    simp only [gaussElimLoop] at hp
    cases hex : extractPivot (cols - (k + 1)) rows with
    | none =>
      rw [hex] at hp
      exact ih rows hzero p hp
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      rw [hex] at hp
      rcases extractPivot_some hex with ⟨_, hpivMem, hrestSub, _⟩
      cases hp with
      | head => exact hzero piv hpivMem
      | tail _ htail =>
        apply ih (elimBit (cols - (k + 1)) piv rest) _ p htail
        exact elimBit_preserves_zero (hzero piv hpivMem) (fun w hw => hzero w (hrestSub w hw))

/-- Upper-triangular invariant of `gaussElimLoop`:
each pivot `(c, piv)` has `c < cols`, `piv.testBit c = true`, and every subsequent pivot
has bit `c = false`. -/
inductive PivotTriangular (cols : Nat) : List (Nat × Nat) → Prop
  | nil : PivotTriangular cols []
  | cons (c piv : Nat) (rest : List (Nat × Nat))
      (hc : c < cols)
      (hbit : piv.testBit c = true)
      (hbelow : ∀ p ∈ rest, p.2.testBit c = false)
      (hrest : PivotTriangular cols rest) :
      PivotTriangular cols ((c, piv) :: rest)

theorem gaussElimLoop_triangular (cols : Nat) :
    ∀ (k : Nat), k ≤ cols → ∀ (rows : List Nat),
      PivotTriangular cols (gaussElimLoop cols k rows) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact PivotTriangular.nil
  | succ k ih =>
    intro hk rows
    simp only [gaussElimLoop]
    let c := cols - (k + 1)
    cases hex : extractPivot c rows with
    | none => exact ih (by omega) rows
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      rcases extractPivot_some hex with ⟨hpivBit, _, _, _⟩
      refine PivotTriangular.cons c piv _ (by omega) hpivBit ?_ (ih (by omega) _)
      exact gaussElimLoop_preserves_zero cols c k (elimBit c piv rest) (elimBit_clears hpivBit rest)

/-- Triangular pivots are linearly independent over GF(2). -/
theorem pivotTriangular_rowsLinIndep {cols : Nat} {pivs : List (Nat × Nat)}
    (htri : PivotTriangular cols pivs) :
    RowsLinIndep (fun (i : Fin pivs.length) (j : Fin cols) => pivs[i.val].2.testBit j.val) := by
  induction htri with
  | nil =>
    intro a _ k
    exact Fin.elim0 k
  | cons c piv rest hc hbit hbelow _ ih =>
    intro a hZero
    -- Evaluate at column `c` to force `a 0 = false`
    have ha0 : a ⟨0, Nat.zero_lt_succ rest.length⟩ = false := by
      have hcol := hZero ⟨c, hc⟩
      rw [xorFin_split_at (⟨0, Nat.zero_lt_succ rest.length⟩ : Fin (rest.length + 1))] at hcol
      have hTailZero : xorFin (fun i : Fin rest.length =>
          a (skipIdx ⟨0, Nat.zero_lt_succ rest.length⟩ i) &&
          ((c, piv) :: rest)[(skipIdx ⟨0, Nat.zero_lt_succ rest.length⟩ i).val].2.testBit c) = false := by
        rw [xorFin_congr (g := fun _ => false)]
        · exact xorFin_false rest.length
        · intro i
          have hskip : (skipIdx ⟨0, Nat.zero_lt_succ rest.length⟩ i).val = i.val + 1 := by
            unfold skipIdx; simp
          have hmem : rest[i.val] ∈ rest := List.getElem_mem i.isLt
          have h0 : rest[i.val].2.testBit c = false := hbelow _ hmem
          simp only [hskip, List.getElem_cons_succ, h0, Bool.and_false]
      simp only [List.getElem_cons_zero, hbit, Bool.and_true, hTailZero, Bool.xor_false] at hcol
      exact hcol
    -- Now the tail coefficients vanish on every column
    let a' : Fin rest.length → Bool := fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hTailAll : ∀ j : Fin cols, xorFin (fun i : Fin rest.length => a' i && rest[i.val].2.testBit j.val) = false := by
      intro j
      have hj := hZero j
      rw [xorFin_split_at (⟨0, Nat.zero_lt_succ rest.length⟩ : Fin (rest.length + 1))] at hj
      simp only [ha0, Bool.false_and, Bool.false_xor] at hj
      rw [← hj]
      apply xorFin_congr
      intro i
      have hskip : (skipIdx ⟨0, Nat.zero_lt_succ rest.length⟩ i) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        apply Fin.ext; unfold skipIdx; simp
      simp only [a', hskip, List.getElem_cons_succ]
    have hInd := ih a' hTailAll
    intro k
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, Nat.zero_lt_succ rest.length⟩ := Fin.ext hk
      rw [hk0]
      exact ha0
    | succ k' =>
      have hkLt : k' < rest.length := by
        have h := k.isLt
        simp only [List.length_cons] at h
        omega
      have hkEq : k = ⟨k' + 1, Nat.succ_lt_succ hkLt⟩ := Fin.ext hk
      rw [hkEq]
      exact hInd ⟨k', hkLt⟩

/-- Exact lower bound: if `HasRankLe M r` (i.e. `M = U * V`), then `gaussRank M ≤ r`.
Together with `gaussRank_sound`, this proves `gaussRank` is the exact GF(2) rank! -/
theorem gaussRank_le_of_factor {m n r : Nat} {M : MatF2 m n}
    (h : HasRankLe M r) : gaussRank M ≤ r := by
  rcases h with ⟨U, V, hEq⟩
  let pivs := gaussElimLoop n n (matToBitRows M)
  have hrowsIn : ∀ row ∈ matToBitRows M, InRowSpanMat V (bitRow n row) := by
    intro row hmem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [matToBitRows_getElem M idx hidx]
    let i : Fin m := ⟨idx, by rw [matToBitRows_length] at hidx; exact hidx⟩
    refine ⟨fun t => U i t, fun j => ?_⟩
    simp only [bitRow, packRow_testBit, j.isLt, ↓reduceDIte]
    have hij := congrFun (congrFun hEq i) j
    exact hij
  have hpivsIn : ∀ p ∈ pivs, InRowSpanMat V (bitRow n p.2) :=
    gaussElimLoop_in_subspace V n (matToBitRows M) hrowsIn
  let P : MatF2 pivs.length n := fun i j => pivs[i.val].2.testBit j.val
  have hPIndep : RowsLinIndep P :=
    pivotTriangular_rowsLinIndep (gaussElimLoop_triangular n n (Nat.le_refl n) (matToBitRows M))
  have hPIn : ∀ i : Fin pivs.length, InRowSpanMat V (P i) :=
    fun i => hpivsIn (pivs[i.val]) (List.getElem_mem i.isLt)
  let C : MatF2 pivs.length r := fun i t => Classical.choose (hPIn i) t
  have hFactor : P = matMul C V := by
    funext i j
    exact Classical.choose_spec (hPIn i) j
  exact rowsLinIndep_le_of_factor P C V hPIndep hFactor

/-! ## Section 5: Compact Bitmask Matrices (`BitMat`) & Witness Checker -/

/-- Compact row-bitmask representation of an `rows × cols` GF(2) matrix for fast kernel `rfl`. -/
structure BitMat where
  rows : Nat
  cols : Nat
  data : List Nat
  deriving Repr, DecidableEq

/-- Semantic map from `BitMat` to `MatF2 m n`. -/
def toMatF2 (m n : Nat) (M : BitMat) : MatF2 m n :=
  fun i j => (M.data.getD i.val 0).testBit j.val

/-- Bitmask well-formedness: exact row count and all entries fit in `cols` bits. -/
def bitMatWf (M : BitMat) : Bool :=
  (M.data.length == M.rows) && M.data.all (fun x => decide (x < 2 ^ M.cols))

/-- Entrywise XOR addition of two `BitMat`s. -/
def bitMatAdd (A B : BitMat) : BitMat :=
  { rows := A.rows
    cols := A.cols
    data := List.zipWith (· ^^^ ·) A.data B.data }

/-- XOR together all rows `V[t]` selected by bits `t` of `mask` starting at `offset`. -/
def xorSelectedRows (mask : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | vrow :: vs, offset =>
    let rest := xorSelectedRows mask vs (offset + 1)
    if mask.testBit offset then vrow ^^^ rest else rest

/-- Fast bitmask matrix multiplication over GF(2). -/
def bitMatMul (U V : BitMat) : BitMat :=
  { rows := U.rows
    cols := V.cols
    data := U.data.map (fun urow => xorSelectedRows urow V.data 0) }

/-- Popcount of the low `k` bits of `x`. -/
def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => popcountBits k x + (if x.testBit k then 1 else 0)

/-- Total non-zero entries in a `BitMat` (over its `cols` columns). -/
def bitMatNnz (S : BitMat) : Nat :=
  S.data.foldl (fun acc row => acc + popcountBits S.cols row) 0

/-- Exact GF(2) Gaussian rank directly on a `BitMat`. -/
def bitGaussRank (M : BitMat) : Nat :=
  (gaussElimLoop M.cols M.cols M.data).length

/-- Check equality of two `n × n` `BitMat`s on their low `n` bits per row. -/
def bitMatEq (n : Nat) (A B : BitMat) : Bool :=
  (A.rows == n) && (A.cols == n) && (B.rows == n) && (B.cols == n) &&
  (A.data.length == n) && (B.data.length == n) &&
  (List.zip A.data B.data).all (fun p => (p.1 % 2 ^ n) == (p.2 % 2 ^ n))

/-- Computable verifier for a rigidity upper bound witness `(U, V, S)` proving
`M = U * V + S` with `rank(U * V) ≤ r` and `nnz(S) ≤ s`. -/
def checkRigidityUB (n r s : Nat) (M U V S : BitMat) : Bool :=
  (M.rows == n) && (M.cols == n) && (M.data.length == n) &&
  (U.rows == n) && (U.cols == r) && (U.data.length == n) &&
  (V.rows == r) && (V.cols == n) && (V.data.length == r) &&
  (S.rows == n) && (S.cols == n) && (S.data.length == n) &&
  bitMatEq n M (bitMatAdd (bitMatMul U V) S) &&
  decide (bitMatNnz S ≤ s)

/-! ### Semantic Soundness Lemmas for `BitMat` -/

theorem popcountBits_eq_countFin (k x : Nat) :
    popcountBits k x = countFin (fun j : Fin k => x.testBit j.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcountBits, countFin, ih, Fin.val_castSucc]

theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem foldl_popcount_eq_sumFin (cols : Nat) (xs : List Nat) :
    xs.foldl (fun acc row => acc + popcountBits cols row) 0 =
    sumFin (fun i : Fin xs.length => countFin (fun j : Fin cols => (xs.getD i.val 0).testBit j.val)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (fun row => popcountBits cols row) xs (popcountBits cols a)]
    rw [ih, popcountBits_eq_countFin]
    rw [sumFin_split_at (⟨0, Nat.zero_lt_succ xs.length⟩ : Fin (xs.length + 1))]
    have h0 : (a :: xs).getD 0 0 = a := rfl
    have htail : sumFin (fun i : Fin xs.length =>
          countFin (fun j : Fin cols => ((a :: xs).getD (skipIdx ⟨0, Nat.zero_lt_succ xs.length⟩ i).val 0).testBit j.val)) =
        sumFin (fun i : Fin xs.length =>
          countFin (fun j : Fin cols => (xs.getD i.val 0).testBit j.val)) := by
      apply sumFin_congr
      intro i
      have hskip : (skipIdx ⟨0, Nat.zero_lt_succ xs.length⟩ i).val = i.val + 1 := by
        unfold skipIdx; simp
      apply countFin_congr
      intro j
      simp only [hskip, List.getD, List.getElem?_cons_succ]
    rw [h0, htail]

theorem bitMatNnz_eq_nnz (n : Nat) (S : BitMat) (hrows : S.data.length = n) (hcols : S.cols = n) :
    bitMatNnz S = nnz (toMatF2 n n S) := by
  unfold bitMatNnz nnz rowNnz toMatF2
  rw [hcols, foldl_popcount_eq_sumFin]
  cases hrows
  rfl

theorem xorSelectedRows_testBit (mask : Nat) (vs : List Nat) (offset j : Nat) :
    (xorSelectedRows mask vs offset).testBit j =
    xorFin (fun t : Fin vs.length => mask.testBit (offset + t.val) && (vs.getD t.val 0).testBit j) := by
  induction vs generalizing offset with
  | nil => simp [xorSelectedRows, xorFin]
  | cons v vs ih =>
    simp only [xorSelectedRows]
    rw [xorFin_split_at (⟨0, Nat.zero_lt_succ vs.length⟩ : Fin (vs.length + 1))]
    have htail : xorFin (fun i : Fin vs.length =>
          mask.testBit (offset + (skipIdx ⟨0, Nat.zero_lt_succ vs.length⟩ i).val) &&
          ((v :: vs).getD (skipIdx ⟨0, Nat.zero_lt_succ vs.length⟩ i).val 0).testBit j) =
        xorFin (fun i : Fin vs.length =>
          mask.testBit (offset + 1 + i.val) && (vs.getD i.val 0).testBit j) := by
      apply xorFin_congr
      intro i
      have hskip : (skipIdx ⟨0, Nat.zero_lt_succ vs.length⟩ i).val = i.val + 1 := by
        unfold skipIdx; simp
      have hadd : offset + (i.val + 1) = offset + 1 + i.val := by omega
      simp only [hskip, hadd, List.getD, List.getElem?_cons_succ]
    rw [htail, ← ih (offset + 1)]
    have h0 : (v :: vs).getD 0 0 = v := rfl
    simp only [Nat.add_zero, h0]
    cases hbit : mask.testBit offset
    · simp
    · simp [Nat.testBit_xor]

theorem toMatF2_bitMatMul (n r : Nat) (U V : BitMat)
    (hU : U.data.length = n) (hV : V.data.length = r) :
    toMatF2 n n (bitMatMul U V) = matMul (toMatF2 n r U) (toMatF2 r n V) := by
  funext i j
  simp only [toMatF2, bitMatMul, matMul]
  have hi : i.val < U.data.length := by omega
  have hget : (U.data.map (fun urow => xorSelectedRows urow V.data 0)).getD i.val 0 =
      xorSelectedRows (U.data.getD i.val 0) V.data 0 := by
    simp [List.getD, hi]
  rw [hget, xorSelectedRows_testBit]
  have hcast : ∀ (m : Nat) (hm : V.data.length = m),
      xorFin (fun t : Fin V.data.length =>
        (U.data.getD i.val 0).testBit (0 + t.val) && (V.data.getD t.val 0).testBit j.val) =
      xorFin (fun t : Fin m =>
        (U.data.getD i.val 0).testBit t.val && (V.data.getD t.val 0).testBit j.val) := by
    intro m hm
    cases hm
    apply xorFin_congr
    intro t
    simp
  exact hcast r hV

theorem toMatF2_bitMatAdd (n : Nat) (A B : BitMat)
    (hA : A.data.length = n) (hB : B.data.length = n) :
    toMatF2 n n (bitMatAdd A B) = matAdd (toMatF2 n n A) (toMatF2 n n B) := by
  funext i j
  simp only [toMatF2, bitMatAdd, matAdd]
  have hiA : i.val < A.data.length := by omega
  have hiB : i.val < B.data.length := by omega
  have hiZ : i.val < (List.zipWith (· ^^^ ·) A.data B.data).length := by
    simp [List.length_zipWith, hA, hB, i.isLt]
  have hget : (List.zipWith (· ^^^ ·) A.data B.data).getD i.val 0 =
      (A.data.getD i.val 0) ^^^ (B.data.getD i.val 0) := by
    simp only [List.getD, List.getElem?_eq_getElem hiZ, List.getElem?_eq_getElem hiA,
      List.getElem?_eq_getElem hiB, Option.getD_some, List.getElem_zipWith]
  rw [hget, Nat.testBit_xor]

theorem bitMatEq_sound (n : Nat) (A B : BitMat) (h : bitMatEq n A B = true) :
    toMatF2 n n A = toMatF2 n n B := by
  simp only [bitMatEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAlen⟩, hBlen⟩, hall⟩
  funext i j
  simp only [toMatF2]
  have hiA : i.val < A.data.length := by omega
  have hiB : i.val < B.data.length := by omega
  have hiZ : i.val < (List.zip A.data B.data).length := by simp [List.length_zip, hAlen, hBlen, i.isLt]
  have hmem : (A.data[i.val]'hiA, B.data[i.val]'hiB) ∈ List.zip A.data B.data := by
    have := List.getElem_mem hiZ
    simpa [List.getElem_zip] using this
  have hmod : (A.data[i.val]'hiA) % 2 ^ n = (B.data[i.val]'hiB) % 2 ^ n := hall _ hmem
  have htb := congrArg (fun x => x.testBit j.val) hmod
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
  simp only [j.isLt, decide_true, Bool.true_and] at htb
  simpa [List.getD, hiA, hiB] using htb

/-- Soundness of the computable witness verifier `checkRigidityUB`. -/
theorem checkRigidityUB_sound (n r s : Nat) (M U V S : BitMat)
    (h : checkRigidityUB n r s M U V S = true) :
    RigidityUB (toMatF2 n n M) r s := by
  simp only [checkRigidityUB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hUlen⟩, _⟩, _⟩, hVlen⟩, _⟩, hScols⟩, hSlen⟩, hEq⟩, hNnz⟩
  have hMatEq := bitMatEq_sound n M (bitMatAdd (bitMatMul U V) S) hEq
  have hMulLen : (bitMatMul U V).data.length = n := by
    simp [bitMatMul, hUlen]
  rw [toMatF2_bitMatAdd n (bitMatMul U V) S hMulLen hSlen] at hMatEq
  rw [toMatF2_bitMatMul n r U V hUlen hVlen] at hMatEq
  refine ⟨matMul (toMatF2 n r U) (toMatF2 r n V), toMatF2 n n S, ?_, hMatEq, ?_⟩
  · exact ⟨toMatF2 n r U, toMatF2 r n V, rfl⟩
  · rw [← bitMatNnz_eq_nnz n S hSlen hScols]
    exact hNnz

/-- Exact agreement between `bitGaussRank` and semantic `gaussRank (toMatF2 ...)` for
well-formed `BitMat`s. -/
theorem packRow_bitRow_eq (n x : Nat) (hx : x < 2 ^ n) :
    packRow (bitRow n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [packRow_testBit]
  by_cases hj : j < n
  · simp [hj, bitRow]
  · simp only [hj, ↓reduceDIte]
    have hlt : x < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

theorem matToBitRows_toMatF2 (M : BitMat) (hwf : bitMatWf M = true) :
    matToBitRows (toMatF2 M.rows M.cols M) = M.data := by
  simp only [bitMatWf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨hlen, hbound⟩
  apply List.ext_getElem
  · rw [matToBitRows_length, hlen]
  · intro i h1 h2
    rw [matToBitRows_getElem]
    have hmem : M.data[i]'h2 ∈ M.data := List.getElem_mem h2
    have hlt : M.data[i]'h2 < 2 ^ M.cols := hbound _ hmem
    have hrow : toMatF2 M.rows M.cols M ⟨i, by omega⟩ = bitRow M.cols (M.data[i]'h2) := by
      funext j
      simp [toMatF2, bitRow, List.getD, h2]
    rw [hrow, packRow_bitRow_eq M.cols _ hlt]

theorem bitGaussRank_eq_gaussRank (M : BitMat) (hwf : bitMatWf M = true) :
    bitGaussRank M = gaussRank (toMatF2 M.rows M.cols M) := by
  unfold bitGaussRank gaussRank
  rw [matToBitRows_toMatF2 M hwf]

/-! ## Section 6: Pure-Kernel (`rfl`) 16×16 Circulant Rigidity Witnesses & Rejections -/

/-- Explicit 16×16 full-rank dense GF(2) circulant matrix: cyclic shifts of 9 consecutive ones (`0x01FF`).
Since 9 is odd and `x^16 - 1 = (x + 1)^16` over GF(2), this circulant is invertible (rank 16)
with `nnz = 16 * 9 = 144 ≥ 128`. -/
def circulant16 : BitMat :=
  { rows := 16
    cols := 16
    data := [
      0x01FF, 0x03FE, 0x07FC, 0x0FF8,
      0x1FF0, 0x3FE0, 0x7FC0, 0xFF80,
      0xFF01, 0xFE03, 0xFC07, 0xF80F,
      0xF01F, 0xE03F, 0xC07F, 0x80FF
    ] }

/-- Rank-8 left factor `U8` (`16 × 8`): pairs adjacent rows `2k, 2k+1` onto basis row `k`. -/
def circulant16_U8 : BitMat :=
  { rows := 16
    cols := 8
    data := [1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128] }

/-- Rank-8 right factor `V8` (`8 × 16`): the 8 even rows of `circulant16`. -/
def circulant16_V8 : BitMat :=
  { rows := 8
    cols := 16
    data := [0x01FF, 0x07FC, 0x1FF0, 0x7FC0, 0xFF01, 0xFC07, 0xF01F, 0xC07F] }

/-- Sparse residual `S8` (`16 × 16`) with exact `nnz = 16` (0 on even rows, 2 on odd rows). -/
def circulant16_S8 : BitMat :=
  { rows := 16
    cols := 16
    data := [
      0x0000, 0x0201, 0x0000, 0x0804,
      0x0000, 0x2010, 0x0000, 0x8040,
      0x0000, 0x0102, 0x0000, 0x0408,
      0x0000, 0x1020, 0x0000, 0x4080
    ] }

/-- Rank-4 left factor `U4` (`16 × 4`) mapping each row to the nearest multiple-of-4 row. -/
def circulant16_U4 : BitMat :=
  { rows := 16
    cols := 4
    data := [1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 8, 8, 8, 8, 1] }

/-- Rank-4 right factor `V4` (`4 × 16`): rows `0, 4, 8, 12` of `circulant16`. -/
def circulant16_V4 : BitMat :=
  { rows := 4
    cols := 16
    data := [0x01FF, 0x1FF0, 0xFF01, 0xF01F] }

/-- Sparse residual `S4` (`16 × 16`) with exact `nnz = 32`. -/
def circulant16_S4 : BitMat :=
  { rows := 16
    cols := 16
    data := [
      0x0000, 0x0201, 0x0603, 0x1008,
      0x0000, 0x2010, 0x6030, 0x0081,
      0x0000, 0x0102, 0x0306, 0x0810,
      0x0000, 0x1020, 0x3060, 0x8100
    ] }

/-- Forged residual obtained by flipping 1 bit (`(0, 0)`) of `circulant16_S8`. -/
def circulant16_S8_bitflip : BitMat :=
  { rows := 16
    cols := 16
    data := [
      0x0001, 0x0201, 0x0000, 0x0804,
      0x0000, 0x2010, 0x0000, 0x8040,
      0x0000, 0x0102, 0x0000, 0x0408,
      0x0000, 0x1020, 0x0000, 0x4080
    ] }

/-- Pure-kernel (`rfl`) check that `circulant16` is well-formed. -/
theorem circulant16_wf : bitMatWf circulant16 = true := rfl

/-- Pure-kernel (`rfl`) exact Gaussian rank check: `bitGaussRank circulant16 = 16`. -/
theorem circulant16_bitGaussRank : bitGaussRank circulant16 = 16 := rfl

/-- Full semantic GF(2) rank: `gaussRank (toMatF2 16 16 circulant16) = 16`. -/
theorem circulant16_full_rank : gaussRank (toMatF2 16 16 circulant16) = 16 := by
  have h := bitGaussRank_eq_gaussRank circulant16 circulant16_wf
  exact h.symm.trans circulant16_bitGaussRank

/-- `circulant16` cannot have rank ≤ 15. -/
theorem circulant16_not_rank_15 : ¬ HasRankLe (toMatF2 16 16 circulant16) 15 := by
  intro h
  have hle := gaussRank_le_of_factor h
  rw [circulant16_full_rank] at hle
  omega

/-- Pure-kernel density check: `nnz (toMatF2 16 16 circulant16) = 144` (≥ 128). -/
theorem circulant16_nnz : nnz (toMatF2 16 16 circulant16) = 144 := by
  rw [← bitMatNnz_eq_nnz 16 circulant16 rfl rfl]
  rfl

/-- Pure-kernel witness check for rank-8 rigidity upper bound (`r = 8, s = 16`). -/
theorem circulant16_check_r8 :
    checkRigidityUB 16 8 16 circulant16 circulant16_U8 circulant16_V8 circulant16_S8 = true := rfl

/-- Verified rigidity upper bound for full-rank `circulant16`: `R_{M}(8) ≤ 16` (down from `nnz = 144`). -/
theorem circulant16_rigidity_ub : RigidityUB (toMatF2 16 16 circulant16) 8 16 :=
  checkRigidityUB_sound 16 8 16 circulant16 circulant16_U8 circulant16_V8 circulant16_S8
    circulant16_check_r8

/-- Pure-kernel witness check for rank-4 rigidity upper bound (`r = 4, s = 32`). -/
theorem circulant16_check_r4 :
    checkRigidityUB 16 4 32 circulant16 circulant16_U4 circulant16_V4 circulant16_S4 = true := rfl

/-- Verified rigidity upper bound at rank 4: `R_{M}(4) ≤ 32`. -/
theorem circulant16_rigidity_ub_r4 : RigidityUB (toMatF2 16 16 circulant16) 4 32 :=
  checkRigidityUB_sound 16 4 32 circulant16 circulant16_U4 circulant16_V4 circulant16_S4
    circulant16_check_r4

/-- Forged witness rejection (1 flipped bit breaks `U * V + S = M`, even with generous `s = 32`). -/
theorem invalid_decomp_rejected_bitflip :
    checkRigidityUB 16 8 32 circulant16 circulant16_U8 circulant16_V8 circulant16_S8_bitflip = false := rfl

/-- Forged witness rejection (claimed sparsity `s = 15 < nnz(S8) = 16` rejected). -/
theorem invalid_decomp_rejected_sparsity :
    checkRigidityUB 16 8 15 circulant16 circulant16_U8 circulant16_V8 circulant16_S8 = false := rfl

/-- Combined forged-witness rejection theorem. -/
theorem invalid_decomp_rejected :
    checkRigidityUB 16 8 32 circulant16 circulant16_U8 circulant16_V8 circulant16_S8_bitflip = false ∧
    checkRigidityUB 16 8 15 circulant16 circulant16_U8 circulant16_V8 circulant16_S8 = false :=
  ⟨invalid_decomp_rejected_bitflip, invalid_decomp_rejected_sparsity⟩

end SunshotRigidity
