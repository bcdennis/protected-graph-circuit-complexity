/-
  WindingCert.lean
  Pure Init Lean 4.36.0 Exact Dyadic-Rational Interval Arithmetic &
  4-Half-Plane Discrete Covering-Space Winding Number Verifier.

  Standalone Init-only formalization with pure-kernel proofs and self-tests.
-/

namespace GalaxyRhNewman

/-! ## Section 0: Elementary Integer Arithmetic Helpers -/

private theorem two_pow_pos : ∀ n : Nat, (0 : Int) < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_pos n
    rw [Int.pow_succ]
    omega

private theorem two_pow_nonneg (n : Nat) : (0 : Int) ≤ (2 : Int) ^ n :=
  Int.le_of_lt (two_pow_pos n)

private theorem two_pow_add (m : Nat) : ∀ n : Nat,
    (2 : Int) ^ (m + n) = (2 : Int) ^ m * (2 : Int) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, two_pow_add m n, Int.mul_assoc]

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ (b - a) * c := Int.mul_nonneg h1 hc
  rw [Int.sub_mul] at h2
  omega

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rw [Int.mul_comm c a, Int.mul_comm c b]
  exact int_mul_le_mul_of_nonneg_right hab hc

private theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < (b - a) * c := Int.mul_pos h1 hc
  rw [Int.sub_mul] at h2
  omega

private theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul := int_mul_lt_mul_of_pos_right hlt hc
    omega

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul := int_mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)
    omega

private theorem int_eq_of_mul_eq_mul_right {a b c : Int} (h : a * c = b * c) (hc : 0 < c) :
    a = b := by
  have h1 : a ≤ b := int_le_of_mul_le_mul_right (by omega) hc
  have h2 : b ≤ a := int_le_of_mul_le_mul_right (by omega) hc
  omega

/-! ## Section 1: Exact Dyadic-Rational Arithmetic (`Dyadic`) -/

/-- Exact dyadic rational representing `mant / 2^shift`. -/
structure Dyadic where
  mant : Int
  shift : Nat
  deriving DecidableEq, Repr

namespace Dyadic

def zero : Dyadic := ⟨0, 0⟩
def one : Dyadic := ⟨1, 0⟩

def le (a b : Dyadic) : Prop :=
  a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift)

def lt (a b : Dyadic) : Prop :=
  a.mant * ((2 : Int) ^ b.shift) < b.mant * ((2 : Int) ^ a.shift)

def eqv (a b : Dyadic) : Prop :=
  a.mant * ((2 : Int) ^ b.shift) = b.mant * ((2 : Int) ^ a.shift)

instance : LE Dyadic := ⟨Dyadic.le⟩
instance : LT Dyadic := ⟨Dyadic.lt⟩

/-- Shift-normalized executable `≤` comparison: avoids exponentiation when shifts match. -/
def leB (a b : Dyadic) : Bool :=
  if a.shift == b.shift then
    decide (a.mant ≤ b.mant)
  else if a.shift < b.shift then
    decide (a.mant * ((2 : Int) ^ (b.shift - a.shift)) ≤ b.mant)
  else
    decide (a.mant ≤ b.mant * ((2 : Int) ^ (a.shift - b.shift)))

/-- Shift-normalized executable `<` comparison: avoids exponentiation when shifts match. -/
def ltB (a b : Dyadic) : Bool :=
  if a.shift == b.shift then
    decide (a.mant < b.mant)
  else if a.shift < b.shift then
    decide (a.mant * ((2 : Int) ^ (b.shift - a.shift)) < b.mant)
  else
    decide (a.mant < b.mant * ((2 : Int) ^ (a.shift - b.shift)))

/-- Shift-normalized executable equivalence check. -/
def eqvB (a b : Dyadic) : Bool :=
  if a.shift == b.shift then
    decide (a.mant = b.mant)
  else if a.shift < b.shift then
    decide (a.mant * ((2 : Int) ^ (b.shift - a.shift)) = b.mant)
  else
    decide (a.mant = b.mant * ((2 : Int) ^ (a.shift - b.shift)))

theorem leB_eq_true_iff (a b : Dyadic) : a.leB b = true ↔ Dyadic.le a b := by
  unfold leB Dyadic.le
  by_cases heq : a.shift = b.shift
  · simp [heq]
    constructor
    · intro h
      exact int_mul_le_mul_of_nonneg_right h (two_pow_nonneg b.shift)
    · intro h
      exact int_le_of_mul_le_mul_right h (two_pow_pos b.shift)
  · have hbeq : (a.shift == b.shift) = false := by
      cases h : (a.shift == b.shift)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.shift < b.shift
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : b.shift = (b.shift - a.shift) + a.shift := by omega
      constructor
      · intro h
        have hmul := int_mul_le_mul_of_nonneg_right h (two_pow_nonneg a.shift)
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_le_of_mul_le_mul_right h (two_pow_pos a.shift)
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : a.shift = (a.shift - b.shift) + b.shift := by omega
      constructor
      · intro h
        have hmul := int_mul_le_mul_of_nonneg_right h (two_pow_nonneg b.shift)
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_le_of_mul_le_mul_right h (two_pow_pos b.shift)

theorem ltB_eq_true_iff (a b : Dyadic) : a.ltB b = true ↔ Dyadic.lt a b := by
  unfold ltB Dyadic.lt
  by_cases heq : a.shift = b.shift
  · simp [heq]
    constructor
    · intro h
      exact int_mul_lt_mul_of_pos_right h (two_pow_pos b.shift)
    · intro h
      exact int_lt_of_mul_lt_mul_right h (two_pow_pos b.shift)
  · have hbeq : (a.shift == b.shift) = false := by
      cases h : (a.shift == b.shift)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.shift < b.shift
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : b.shift = (b.shift - a.shift) + a.shift := by omega
      constructor
      · intro h
        have hmul := int_mul_lt_mul_of_pos_right h (two_pow_pos a.shift)
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_lt_of_mul_lt_mul_right h (two_pow_pos a.shift)
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : a.shift = (a.shift - b.shift) + b.shift := by omega
      constructor
      · intro h
        have hmul := int_mul_lt_mul_of_pos_right h (two_pow_pos b.shift)
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_lt_of_mul_lt_mul_right h (two_pow_pos b.shift)

theorem eqvB_eq_true_iff (a b : Dyadic) : a.eqvB b = true ↔ Dyadic.eqv a b := by
  unfold eqvB Dyadic.eqv
  by_cases heq : a.shift = b.shift
  · simp [heq]
    constructor
    · intro h; rw [h]
    · intro h; exact int_eq_of_mul_eq_mul_right h (two_pow_pos b.shift)
  · have hbeq : (a.shift == b.shift) = false := by
      cases h : (a.shift == b.shift)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.shift < b.shift
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : b.shift = (b.shift - a.shift) + a.shift := by omega
      constructor
      · intro h
        have hmul := congrArg (· * (2 : Int) ^ a.shift) h
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_eq_of_mul_eq_mul_right h (two_pow_pos a.shift)
    · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
      have hsplit : a.shift = (a.shift - b.shift) + b.shift := by omega
      constructor
      · intro h
        have hmul := congrArg (· * (2 : Int) ^ b.shift) h
        rw [Int.mul_assoc, ← two_pow_add, ← hsplit] at hmul
        exact hmul
      · intro h
        rw [hsplit, two_pow_add, ← Int.mul_assoc] at h
        exact int_eq_of_mul_eq_mul_right h (two_pow_pos b.shift)

instance : DecidableRel Dyadic.le := fun a b =>
  if h : a.leB b = true then isTrue ((leB_eq_true_iff a b).mp h)
  else isFalse (fun hle => h ((leB_eq_true_iff a b).mpr hle))

instance : DecidableRel Dyadic.lt := fun a b =>
  if h : a.ltB b = true then isTrue ((ltB_eq_true_iff a b).mp h)
  else isFalse (fun hlt => h ((ltB_eq_true_iff a b).mpr hlt))

instance : DecidableRel Dyadic.eqv := fun a b =>
  if h : a.eqvB b = true then isTrue ((eqvB_eq_true_iff a b).mp h)
  else isFalse (fun heqv => h ((eqvB_eq_true_iff a b).mpr heqv))

def neg (a : Dyadic) : Dyadic :=
  ⟨-a.mant, a.shift⟩

def add (a b : Dyadic) : Dyadic :=
  ⟨a.mant * ((2 : Int) ^ b.shift) + b.mant * ((2 : Int) ^ a.shift), a.shift + b.shift⟩

def sub (a b : Dyadic) : Dyadic :=
  add a (neg b)

def mul (a b : Dyadic) : Dyadic :=
  ⟨a.mant * b.mant, a.shift + b.shift⟩

def min (a b : Dyadic) : Dyadic :=
  if a.leB b then a else b

def max (a b : Dyadic) : Dyadic :=
  if a.leB b then b else a

/-! ### Order & Equivalence Laws for `Dyadic` -/

theorem le_refl (a : Dyadic) : a ≤ a :=
  Int.le_refl _

theorem le_trans {a b c : Dyadic} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.mant * ((2 : Int) ^ c.shift) ≤ c.mant * ((2 : Int) ^ a.shift)
  have h1 : a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift) := hab
  have h2 : b.mant * ((2 : Int) ^ c.shift) ≤ c.mant * ((2 : Int) ^ b.shift) := hbc
  have h1' := int_mul_le_mul_of_nonneg_right h1 (two_pow_nonneg c.shift)
  have h2' := int_mul_le_mul_of_nonneg_right h2 (two_pow_nonneg a.shift)
  have heq1 : a.mant * (2 : Int) ^ b.shift * (2 : Int) ^ c.shift =
              a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have heq2 : b.mant * (2 : Int) ^ a.shift * (2 : Int) ^ c.shift =
              b.mant * (2 : Int) ^ c.shift * (2 : Int) ^ a.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.shift), ← Int.mul_assoc]
  have heq3 : c.mant * (2 : Int) ^ b.shift * (2 : Int) ^ a.shift =
              c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have hchain : a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift ≤
                c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [← heq1, ← heq3]
    exact Int.le_trans h1' (heq2 ▸ h2')
  exact int_le_of_mul_le_mul_right hchain (two_pow_pos b.shift)

theorem le_total (a b : Dyadic) : a ≤ b ∨ b ≤ a := by
  change a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift) ∨
         b.mant * ((2 : Int) ^ a.shift) ≤ a.mant * ((2 : Int) ^ b.shift)
  omega

theorem le_of_lt {a b : Dyadic} (h : a < b) : a ≤ b := by
  change a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift)
  have h' : a.mant * ((2 : Int) ^ b.shift) < b.mant * ((2 : Int) ^ a.shift) := h
  omega

theorem lt_of_lt_of_le {a b c : Dyadic} (hab : a < b) (hbc : b ≤ c) : a < c := by
  change a.mant * ((2 : Int) ^ c.shift) < c.mant * ((2 : Int) ^ a.shift)
  have h1 : a.mant * ((2 : Int) ^ b.shift) < b.mant * ((2 : Int) ^ a.shift) := hab
  have h2 : b.mant * ((2 : Int) ^ c.shift) ≤ c.mant * ((2 : Int) ^ b.shift) := hbc
  have h1' := int_mul_lt_mul_of_pos_right h1 (two_pow_pos c.shift)
  have h2' := int_mul_le_mul_of_nonneg_right h2 (two_pow_nonneg a.shift)
  have heq1 : a.mant * (2 : Int) ^ b.shift * (2 : Int) ^ c.shift =
              a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have heq2 : b.mant * (2 : Int) ^ a.shift * (2 : Int) ^ c.shift =
              b.mant * (2 : Int) ^ c.shift * (2 : Int) ^ a.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.shift), ← Int.mul_assoc]
  have heq3 : c.mant * (2 : Int) ^ b.shift * (2 : Int) ^ a.shift =
              c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have hchain : a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift <
                c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [← heq1, ← heq3]
    exact Int.lt_of_lt_of_le h1' (heq2 ▸ h2')
  exact int_lt_of_mul_lt_mul_right hchain (two_pow_pos b.shift)

theorem lt_of_le_of_lt {a b c : Dyadic} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.mant * ((2 : Int) ^ c.shift) < c.mant * ((2 : Int) ^ a.shift)
  have h1 : a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift) := hab
  have h2 : b.mant * ((2 : Int) ^ c.shift) < c.mant * ((2 : Int) ^ b.shift) := hbc
  have h1' := int_mul_le_mul_of_nonneg_right h1 (two_pow_nonneg c.shift)
  have h2' := int_mul_lt_mul_of_pos_right h2 (two_pow_pos a.shift)
  have heq1 : a.mant * (2 : Int) ^ b.shift * (2 : Int) ^ c.shift =
              a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have heq2 : b.mant * (2 : Int) ^ a.shift * (2 : Int) ^ c.shift =
              b.mant * (2 : Int) ^ c.shift * (2 : Int) ^ a.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.shift), ← Int.mul_assoc]
  have heq3 : c.mant * (2 : Int) ^ b.shift * (2 : Int) ^ a.shift =
              c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ b.shift), ← Int.mul_assoc]
  have hchain : a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ b.shift <
                c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ b.shift := by
    rw [← heq1, ← heq3]
    exact Int.lt_of_le_of_lt h1' (heq2 ▸ h2')
  exact int_lt_of_mul_lt_mul_right hchain (two_pow_pos b.shift)

theorem ne_eqv_of_lt {a b : Dyadic} (h : a < b) : ¬ Dyadic.eqv a b := by
  intro heqv
  have h1 : a.mant * ((2 : Int) ^ b.shift) < b.mant * ((2 : Int) ^ a.shift) := h
  have h2 : a.mant * ((2 : Int) ^ b.shift) = b.mant * ((2 : Int) ^ a.shift) := heqv
  omega

theorem zero_le_iff (a : Dyadic) : zero ≤ a ↔ 0 ≤ a.mant := by
  change (0 : Int) * ((2 : Int) ^ a.shift) ≤ a.mant * ((2 : Int) ^ 0) ↔ 0 ≤ a.mant
  simp

theorem le_zero_iff (a : Dyadic) : a ≤ zero ↔ a.mant ≤ 0 := by
  change a.mant * ((2 : Int) ^ 0) ≤ (0 : Int) * ((2 : Int) ^ a.shift) ↔ a.mant ≤ 0
  simp

theorem zero_lt_iff (a : Dyadic) : zero < a ↔ 0 < a.mant := by
  change (0 : Int) * ((2 : Int) ^ a.shift) < a.mant * ((2 : Int) ^ 0) ↔ 0 < a.mant
  simp

theorem lt_zero_iff (a : Dyadic) : a < zero ↔ a.mant < 0 := by
  change a.mant * ((2 : Int) ^ 0) < (0 : Int) * ((2 : Int) ^ a.shift) ↔ a.mant < 0
  simp

theorem eqv_zero_iff (a : Dyadic) : eqv a zero ↔ a.mant = 0 := by
  change a.mant * ((2 : Int) ^ 0) = (0 : Int) * ((2 : Int) ^ a.shift) ↔ a.mant = 0
  simp

theorem neg_le_neg {a b : Dyadic} (h : a ≤ b) : neg b ≤ neg a := by
  change (-b.mant) * ((2 : Int) ^ a.shift) ≤ (-a.mant) * ((2 : Int) ^ b.shift)
  have h' : a.mant * ((2 : Int) ^ b.shift) ≤ b.mant * ((2 : Int) ^ a.shift) := h
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem add_le_add {a b c d : Dyadic} (hab : a ≤ b) (hcd : c ≤ d) :
    add a c ≤ add b d := by
  change (a.mant * (2 : Int) ^ c.shift + c.mant * (2 : Int) ^ a.shift) *
         (2 : Int) ^ (b.shift + d.shift) ≤
         (b.mant * (2 : Int) ^ d.shift + d.mant * (2 : Int) ^ b.shift) *
         (2 : Int) ^ (a.shift + c.shift)
  have h1 : a.mant * (2 : Int) ^ b.shift ≤ b.mant * (2 : Int) ^ a.shift := hab
  have h2 : c.mant * (2 : Int) ^ d.shift ≤ d.mant * (2 : Int) ^ c.shift := hcd
  have h1' := int_mul_le_mul_of_nonneg_right h1 (two_pow_nonneg (c.shift + d.shift))
  have h2' := int_mul_le_mul_of_nonneg_right h2 (two_pow_nonneg (a.shift + b.shift))
  rw [Int.add_mul, Int.add_mul]
  have eL1 : a.mant * (2 : Int) ^ c.shift * (2 : Int) ^ (b.shift + d.shift) =
             a.mant * (2 : Int) ^ b.shift * (2 : Int) ^ (c.shift + d.shift) := by
    rw [two_pow_add, two_pow_add, Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ c.shift), Int.mul_assoc]
  have eR1 : b.mant * (2 : Int) ^ d.shift * (2 : Int) ^ (a.shift + c.shift) =
             b.mant * (2 : Int) ^ a.shift * (2 : Int) ^ (c.shift + d.shift) := by
    rw [two_pow_add, two_pow_add, Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [Int.mul_comm ((2 : Int) ^ d.shift), Int.mul_assoc,
        Int.mul_comm ((2 : Int) ^ c.shift)]
  have eL2 : c.mant * (2 : Int) ^ a.shift * (2 : Int) ^ (b.shift + d.shift) =
             c.mant * (2 : Int) ^ d.shift * (2 : Int) ^ (a.shift + b.shift) := by
    rw [two_pow_add, two_pow_add, Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ a.shift * (2 : Int) ^ b.shift)]
  have eR2 : d.mant * (2 : Int) ^ b.shift * (2 : Int) ^ (a.shift + c.shift) =
             d.mant * (2 : Int) ^ c.shift * (2 : Int) ^ (a.shift + b.shift) := by
    rw [two_pow_add, two_pow_add, Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [Int.mul_comm ((2 : Int) ^ a.shift), ← Int.mul_assoc,
        Int.mul_comm ((2 : Int) ^ b.shift), Int.mul_assoc,
        Int.mul_comm ((2 : Int) ^ b.shift)]
  rw [eL1, eL2, eR1, eR2]
  exact Int.add_le_add h1' h2'

theorem mul_le_mul_of_nonneg_right {a b c : Dyadic} (hab : a ≤ b) (hc : zero ≤ c) :
    mul a c ≤ mul b c := by
  change (a.mant * c.mant) * (2 : Int) ^ (b.shift + c.shift) ≤
         (b.mant * c.mant) * (2 : Int) ^ (a.shift + c.shift)
  have h1 : a.mant * (2 : Int) ^ b.shift ≤ b.mant * (2 : Int) ^ a.shift := hab
  have hcm : 0 ≤ c.mant := (zero_le_iff c).mp hc
  have h2 := int_mul_le_mul_of_nonneg_right h1 hcm
  have h3 := int_mul_le_mul_of_nonneg_right h2 (two_pow_nonneg c.shift)
  have eL : a.mant * c.mant * (2 : Int) ^ (b.shift + c.shift) =
            a.mant * (2 : Int) ^ b.shift * c.mant * (2 : Int) ^ c.shift := by
    rw [two_pow_add]
    rw [Int.mul_assoc a.mant c.mant, ← Int.mul_assoc c.mant,
        Int.mul_comm c.mant ((2 : Int) ^ b.shift), Int.mul_assoc,
        ← Int.mul_assoc a.mant, ← Int.mul_assoc]
  have eR : b.mant * c.mant * (2 : Int) ^ (a.shift + c.shift) =
            b.mant * (2 : Int) ^ a.shift * c.mant * (2 : Int) ^ c.shift := by
    rw [two_pow_add]
    rw [Int.mul_assoc b.mant c.mant, ← Int.mul_assoc c.mant,
        Int.mul_comm c.mant ((2 : Int) ^ a.shift), Int.mul_assoc,
        ← Int.mul_assoc b.mant, ← Int.mul_assoc]
  rw [eL, eR]
  exact h3

theorem mul_comm_le_eq (a b : Dyadic) : mul a b ≤ mul b a := by
  change (a.mant * b.mant) * (2 : Int) ^ (b.shift + a.shift) ≤
         (b.mant * a.mant) * (2 : Int) ^ (a.shift + b.shift)
  rw [Int.mul_comm a.mant b.mant, Nat.add_comm b.shift a.shift]
  exact Int.le_refl _

theorem mul_le_mul_of_nonneg_left {a b c : Dyadic} (hc : zero ≤ c) (hab : a ≤ b) :
    mul c a ≤ mul c b :=
  le_trans (mul_comm_le_eq c a) (le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_comm_le_eq b c))

theorem mul_le_mul_of_nonpos_right {a b c : Dyadic} (hab : a ≤ b) (hc : c ≤ zero) :
    mul b c ≤ mul a c := by
  have hnc : zero ≤ neg c := by
    rw [zero_le_iff]
    have hcm := (le_zero_iff c).mp hc
    show 0 ≤ -c.mant
    omega
  have h := mul_le_mul_of_nonneg_right hab hnc
  change (b.mant * c.mant) * (2 : Int) ^ (a.shift + c.shift) ≤
         (a.mant * c.mant) * (2 : Int) ^ (b.shift + c.shift)
  have h' : (a.mant * (-c.mant)) * (2 : Int) ^ (b.shift + c.shift) ≤
            (b.mant * (-c.mant)) * (2 : Int) ^ (a.shift + c.shift) := h
  rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_mul] at h'
  omega

theorem mul_le_mul_of_nonpos_left {a b c : Dyadic} (hc : c ≤ zero) (hab : a ≤ b) :
    mul c b ≤ mul c a :=
  le_trans (mul_comm_le_eq c b) (le_trans (mul_le_mul_of_nonpos_right hab hc) (mul_comm_le_eq a c))

theorem mul_le_mul {a b c d : Dyadic} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : zero ≤ c) (hb : zero ≤ b) : mul a c ≤ mul b d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hb hcd)

theorem min_le_left (a b : Dyadic) : min a b ≤ a := by
  unfold min
  cases h : a.leB b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a ≤ b) := fun hle => by
      have ht := (leB_eq_true_iff a b).mpr hle
      rw [h] at ht
      contradiction
    cases le_total a b with
    | inl hab => exact absurd hab hnot
    | inr hba => exact hba
  · simp only [↓reduceIte]
    exact le_refl a

theorem min_le_right (a b : Dyadic) : min a b ≤ b := by
  unfold min
  cases h : a.leB b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_refl b
  · simp only [↓reduceIte]
    exact (leB_eq_true_iff a b).mp h

theorem le_max_left (a b : Dyadic) : a ≤ max a b := by
  unfold max
  cases h : a.leB b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_refl a
  · simp only [↓reduceIte]
    exact (leB_eq_true_iff a b).mp h

theorem le_max_right (a b : Dyadic) : b ≤ max a b := by
  unfold max
  cases h : a.leB b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a ≤ b) := fun hle => by
      have ht := (leB_eq_true_iff a b).mpr hle
      rw [h] at ht
      contradiction
    cases le_total a b with
    | inl hab => exact absurd hab hnot
    | inr hba => exact hba
  · simp only [↓reduceIte]
    exact le_refl b

end Dyadic

/-! ## Section 2: Exact Dyadic Interval Arithmetic (`DyadicInterval`) -/

structure DyadicInterval where
  lo : Dyadic
  hi : Dyadic
  deriving DecidableEq, Repr

namespace DyadicInterval

def WellFormed (I : DyadicInterval) : Prop :=
  I.lo ≤ I.hi

def wfB (I : DyadicInterval) : Bool :=
  I.lo.leB I.hi

def Contains (I : DyadicInterval) (x : Dyadic) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def StrictPos (I : DyadicInterval) : Prop :=
  Dyadic.zero < I.lo

def StrictNeg (I : DyadicInterval) : Prop :=
  I.hi < Dyadic.zero

def strictPosB (I : DyadicInterval) : Bool :=
  decide (0 < I.lo.mant)

def strictNegB (I : DyadicInterval) : Bool :=
  decide (I.hi.mant < 0)

theorem wfB_eq_true_iff (I : DyadicInterval) : I.wfB = true ↔ I.WellFormed :=
  Dyadic.leB_eq_true_iff I.lo I.hi

theorem strictPosB_eq_true_iff (I : DyadicInterval) : I.strictPosB = true ↔ I.StrictPos := by
  unfold strictPosB StrictPos
  rw [decide_eq_true_eq, Dyadic.zero_lt_iff]

theorem strictNegB_eq_true_iff (I : DyadicInterval) : I.strictNegB = true ↔ I.StrictNeg := by
  unfold strictNegB StrictNeg
  rw [decide_eq_true_eq, Dyadic.lt_zero_iff]

def add (I J : DyadicInterval) : DyadicInterval :=
  ⟨Dyadic.add I.lo J.lo, Dyadic.add I.hi J.hi⟩

def neg (I : DyadicInterval) : DyadicInterval :=
  ⟨Dyadic.neg I.hi, Dyadic.neg I.lo⟩

def sub (I J : DyadicInterval) : DyadicInterval :=
  add I (neg J)

def mul (I J : DyadicInterval) : DyadicInterval :=
  let p1 := Dyadic.mul I.lo J.lo
  let p2 := Dyadic.mul I.lo J.hi
  let p3 := Dyadic.mul I.hi J.lo
  let p4 := Dyadic.mul I.hi J.hi
  ⟨Dyadic.min (Dyadic.min p1 p2) (Dyadic.min p3 p4),
   Dyadic.max (Dyadic.max p1 p2) (Dyadic.max p3 p4)⟩

theorem contains_add {I J : DyadicInterval} {x y : Dyadic}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (Dyadic.add x y) :=
  ⟨Dyadic.add_le_add hx.1 hy.1, Dyadic.add_le_add hx.2 hy.2⟩

theorem contains_neg {I : DyadicInterval} {x : Dyadic}
    (hx : I.Contains x) :
    I.neg.Contains (Dyadic.neg x) :=
  ⟨Dyadic.neg_le_neg hx.2, Dyadic.neg_le_neg hx.1⟩

theorem contains_sub {I J : DyadicInterval} {x y : Dyadic}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (Dyadic.sub x y) :=
  contains_add hx (contains_neg hy)

theorem contains_mul {I J : DyadicInterval} {x y : Dyadic}
    (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (Dyadic.mul x y) := by
  dsimp only [mul, Contains]
  let p1 := Dyadic.mul I.lo J.lo
  let p2 := Dyadic.mul I.lo J.hi
  let p3 := Dyadic.mul I.hi J.lo
  let p4 := Dyadic.mul I.hi J.hi
  have hp1_lo : Dyadic.min (Dyadic.min p1 p2) (Dyadic.min p3 p4) ≤ p1 :=
    Dyadic.le_trans (Dyadic.min_le_left _ _) (Dyadic.min_le_left _ _)
  have hp2_lo : Dyadic.min (Dyadic.min p1 p2) (Dyadic.min p3 p4) ≤ p2 :=
    Dyadic.le_trans (Dyadic.min_le_left _ _) (Dyadic.min_le_right _ _)
  have hp3_lo : Dyadic.min (Dyadic.min p1 p2) (Dyadic.min p3 p4) ≤ p3 :=
    Dyadic.le_trans (Dyadic.min_le_right _ _) (Dyadic.min_le_left _ _)
  have hp4_lo : Dyadic.min (Dyadic.min p1 p2) (Dyadic.min p3 p4) ≤ p4 :=
    Dyadic.le_trans (Dyadic.min_le_right _ _) (Dyadic.min_le_right _ _)
  have hp1_hi : p1 ≤ Dyadic.max (Dyadic.max p1 p2) (Dyadic.max p3 p4) :=
    Dyadic.le_trans (Dyadic.le_max_left _ _) (Dyadic.le_max_left _ _)
  have hp2_hi : p2 ≤ Dyadic.max (Dyadic.max p1 p2) (Dyadic.max p3 p4) :=
    Dyadic.le_trans (Dyadic.le_max_right _ _) (Dyadic.le_max_left _ _)
  have hp3_hi : p3 ≤ Dyadic.max (Dyadic.max p1 p2) (Dyadic.max p3 p4) :=
    Dyadic.le_trans (Dyadic.le_max_left _ _) (Dyadic.le_max_right _ _)
  have hp4_hi : p4 ≤ Dyadic.max (Dyadic.max p1 p2) (Dyadic.max p3 p4) :=
    Dyadic.le_trans (Dyadic.le_max_right _ _) (Dyadic.le_max_right _ _)
  cases Dyadic.le_total Dyadic.zero y with
  | inl hy0 =>
    have hlo_xy : Dyadic.mul I.lo y ≤ Dyadic.mul x y :=
      Dyadic.mul_le_mul_of_nonneg_right hx.1 hy0
    have hhi_xy : Dyadic.mul x y ≤ Dyadic.mul I.hi y :=
      Dyadic.mul_le_mul_of_nonneg_right hx.2 hy0
    constructor
    · cases Dyadic.le_total Dyadic.zero I.lo with
      | inl hIlo =>
        exact Dyadic.le_trans hp1_lo
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonneg_left hIlo hy.1) hlo_xy)
      | inr hIlo =>
        exact Dyadic.le_trans hp2_lo
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonpos_left hIlo hy.2) hlo_xy)
    · cases Dyadic.le_total Dyadic.zero I.hi with
      | inl hIhi =>
        exact Dyadic.le_trans hhi_xy
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonneg_left hIhi hy.2) hp4_hi)
      | inr hIhi =>
        exact Dyadic.le_trans hhi_xy
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonpos_left hIhi hy.1) hp3_hi)
  | inr hy0 =>
    have hlo_xy : Dyadic.mul I.hi y ≤ Dyadic.mul x y :=
      Dyadic.mul_le_mul_of_nonpos_right hx.2 hy0
    have hhi_xy : Dyadic.mul x y ≤ Dyadic.mul I.lo y :=
      Dyadic.mul_le_mul_of_nonpos_right hx.1 hy0
    constructor
    · cases Dyadic.le_total Dyadic.zero I.hi with
      | inl hIhi =>
        exact Dyadic.le_trans hp3_lo
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonneg_left hIhi hy.1) hlo_xy)
      | inr hIhi =>
        exact Dyadic.le_trans hp4_lo
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonpos_left hIhi hy.2) hlo_xy)
    · cases Dyadic.le_total Dyadic.zero I.lo with
      | inl hIlo =>
        exact Dyadic.le_trans hhi_xy
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonneg_left hIlo hy.2) hp2_hi)
      | inr hIlo =>
        exact Dyadic.le_trans hhi_xy
          (Dyadic.le_trans (Dyadic.mul_le_mul_of_nonpos_left hIlo hy.1) hp1_hi)

theorem strictPos_implies_pos {I : DyadicInterval} {x : Dyadic}
    (hpos : I.StrictPos) (hx : I.Contains x) : Dyadic.zero < x :=
  Dyadic.lt_of_lt_of_le hpos hx.1

theorem strictNeg_implies_neg {I : DyadicInterval} {x : Dyadic}
    (hneg : I.StrictNeg) (hx : I.Contains x) : x < Dyadic.zero :=
  Dyadic.lt_of_le_of_lt hx.2 hneg

theorem wf_add {I J : DyadicInterval} (hI : I.WellFormed) (hJ : J.WellFormed) :
    (I.add J).WellFormed :=
  Dyadic.add_le_add hI hJ

theorem wf_neg {I : DyadicInterval} (hI : I.WellFormed) : I.neg.WellFormed :=
  Dyadic.neg_le_neg hI

theorem wf_sub {I J : DyadicInterval} (hI : I.WellFormed) (hJ : J.WellFormed) :
    (I.sub J).WellFormed :=
  wf_add hI (wf_neg hJ)

theorem wf_mul {I J : DyadicInterval} (hI : I.WellFormed) (hJ : J.WellFormed) :
    (I.mul J).WellFormed := by
  have hc := contains_mul (I := I) (J := J) ⟨Dyadic.le_refl I.lo, hI⟩ ⟨Dyadic.le_refl J.lo, hJ⟩
  exact Dyadic.le_trans hc.1 hc.2

end DyadicInterval

/-! ## Section 3: Complex Boxes & Half-Plane Sector Classification -/

structure ComplexBox where
  re : DyadicInterval
  im : DyadicInterval
  deriving DecidableEq, Repr

namespace ComplexBox

def WellFormed (B : ComplexBox) : Prop :=
  B.re.WellFormed ∧ B.im.WellFormed

def AvoidsZero (B : ComplexBox) : Prop :=
  ∀ x y, B.re.Contains x → B.im.Contains y →
    ¬ (Dyadic.eqv x Dyadic.zero ∧ Dyadic.eqv y Dyadic.zero)

end ComplexBox

/-- 4 open half-plane sectors:
  `0 = East (re > 0)`, `1 = North (im > 0)`, `2 = West (re < 0)`, `3 = South (im < 0)`. -/
abbrev Sector := Fin 4

def sectorOfBox (B : ComplexBox) : Option (Fin 4) :=
  if !(B.re.wfB && B.im.wfB) then
    none
  else if B.re.strictPosB then
    some 0
  else if B.im.strictPosB then
    some 1
  else if B.re.strictNegB then
    some 2
  else if B.im.strictNegB then
    some 3
  else
    none

theorem sectorOfBox_avoidsZero {B : ComplexBox} {s : Fin 4}
    (h : sectorOfBox B = some s) : B.WellFormed ∧ B.AvoidsZero := by
  unfold sectorOfBox at h
  cases hwf : (B.re.wfB && B.im.wfB)
  · simp [hwf] at h
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hre_wf : B.re.WellFormed :=
      (DyadicInterval.wfB_eq_true_iff B.re).mp (Bool.and_eq_true _ _ |>.mp hwf).1
    have him_wf : B.im.WellFormed :=
      (DyadicInterval.wfB_eq_true_iff B.im).mp (Bool.and_eq_true _ _ |>.mp hwf).2
    refine ⟨⟨hre_wf, him_wf⟩, ?_⟩
    intro x y hx hy hzero
    cases h1 : B.re.strictPosB
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : B.im.strictPosB
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : B.re.strictNegB
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases h4 : B.im.strictNegB
          · simp [h4] at h
          · have hneg : B.im.StrictNeg :=
              (DyadicInterval.strictNegB_eq_true_iff B.im).mp h4
            have hy_lt : y < Dyadic.zero := DyadicInterval.strictNeg_implies_neg hneg hy
            exact Dyadic.ne_eqv_of_lt hy_lt hzero.2
        · have hneg : B.re.StrictNeg :=
            (DyadicInterval.strictNegB_eq_true_iff B.re).mp h3
          have hx_lt : x < Dyadic.zero := DyadicInterval.strictNeg_implies_neg hneg hx
          exact Dyadic.ne_eqv_of_lt hx_lt hzero.1
      · have hpos : B.im.StrictPos :=
          (DyadicInterval.strictPosB_eq_true_iff B.im).mp h2
        have hy_gt : Dyadic.zero < y := DyadicInterval.strictPos_implies_pos hpos hy
        have hzero_sym : Dyadic.eqv Dyadic.zero y := hzero.2.symm
        exact Dyadic.ne_eqv_of_lt hy_gt hzero_sym
    · have hpos : B.re.StrictPos :=
        (DyadicInterval.strictPosB_eq_true_iff B.re).mp h1
      have hx_gt : Dyadic.zero < x := DyadicInterval.strictPos_implies_pos hpos hx
      have hzero_sym : Dyadic.eqv Dyadic.zero x := hzero.1.symm
      exact Dyadic.ne_eqv_of_lt hx_gt hzero_sym

/-! ## Section 4: Signed Quarter-Turn Steps & Universal Covering-Space Lift -/

/-- Signed quarter-turn step on `ℤ/4ℤ`; opposite half-plane jumps (`±2`) are rejected (`none`). -/
def sectorDelta (s1 s2 : Fin 4) : Option Int :=
  if s2 == s1 then
    some 0
  else if (s1.val + 1) % 4 == s2.val then
    some 1
  else if (s1.val + 3) % 4 == s2.val then
    some (-1)
  else
    none

theorem sectorDelta_bound {s1 s2 : Fin 4} {d : Int} (h : sectorDelta s1 s2 = some d) :
    d.natAbs ≤ 1 := by
  unfold sectorDelta at h
  split at h
  · injection h with hd; subst hd; decide
  · split at h
    · injection h with hd; subst hd; decide
    · split at h
      · injection h with hd; subst hd; decide
      · contradiction

theorem sectorDelta_mod {s1 s2 : Fin 4} {d : Int} (h : sectorDelta s1 s2 = some d) :
    ∀ k : Int, k % 4 = (s1.val : Int) → (k + d) % 4 = (s2.val : Int) := by
  intro k hk
  have hs1 : s1.val < 4 := s1.isLt
  have hs2 : s2.val < 4 := s2.isLt
  unfold sectorDelta at h
  split at h
  · rename_i heq
    have hse : s2 = s1 := eq_of_beq heq
    injection h with hd
    subst hd; subst hse
    omega
  · split at h
    · rename_i _ hplus
      have hp : (s1.val + 1) % 4 = s2.val := Nat.eq_of_beq_eq_true hplus
      injection h with hd
      subst hd
      omega
    · split at h
      · rename_i _ _ hminus
        have hm : (s1.val + 3) % 4 = s2.val := Nat.eq_of_beq_eq_true hminus
        injection h with hd
        subst hd
        omega
      · contradiction

theorem sectorDelta_unique {s1 s2 : Fin 4} {k1 k2 : Int}
    (h1 : k1 % 4 = (s1.val : Int)) (h2 : k2 % 4 = (s2.val : Int))
    (hstep : (k2 - k1).natAbs ≤ 1) :
    sectorDelta s1 s2 = some (k2 - k1) := by
  have hs1 : s1.val < 4 := s1.isLt
  have hs2 : s2.val < 4 := s2.isLt
  have hdiff : k2 - k1 = 0 ∨ k2 - k1 = 1 ∨ k2 - k1 = -1 := by omega
  rcases hdiff with h0 | hpos | hneg
  · have hval : s2.val = s1.val := by omega
    have hse : s2 = s1 := Fin.ext hval
    subst hse
    simp [sectorDelta, h0]
  · have hval : s2.val = (s1.val + 1) % 4 := by omega
    have hne : (s2 == s1) = false := by
      cases hc : (s2 == s1)
      · rfl
      · have hse : s2 = s1 := eq_of_beq hc
        omega
    have hplus : ((s1.val + 1) % 4 == s2.val) = true := by
      rw [hval]; simp
    simp [sectorDelta, hne, hplus, hpos]
  · have hval : s2.val = (s1.val + 3) % 4 := by omega
    have hne : (s2 == s1) = false := by
      cases hc : (s2 == s1)
      · rfl
      · have hse : s2 = s1 := eq_of_beq hc
        omega
    have hplus : ((s1.val + 1) % 4 == s2.val) = false := by
      cases hc : ((s1.val + 1) % 4 == s2.val)
      · rfl
      · have hp := Nat.eq_of_beq_eq_true hc
        omega
    have hminus : ((s1.val + 3) % 4 == s2.val) = true := by
      rw [hval]; simp
    simp [sectorDelta, hne, hplus, hminus, hneg]

/-- Tail-recursive quarter-turn sum over a sequence of sectors (with closing edge `last → first`). -/
def quarterTurnSumAux (first prev : Fin 4) (acc : Int) : List (Fin 4) → Option Int
  | [] =>
    match sectorDelta prev first with
    | some d => some (acc + d)
    | none => none
  | s :: rest =>
    match sectorDelta prev s with
    | some d => quarterTurnSumAux first s (acc + d) rest
    | none => none

def sectorQuarterTurnSum : List (Fin 4) → Option Int
  | [] => none
  | s0 :: rest => quarterTurnSumAux s0 s0 0 rest

/-- Single-pass, O(1)-stack tail-recursive quarter-turn sum directly over `List ComplexBox`. -/
def computeQuarterTurnSumAux (first prev : Fin 4) (acc : Int) : List ComplexBox → Option Int
  | [] =>
    match sectorDelta prev first with
    | some d => some (acc + d)
    | none => none
  | b :: rest =>
    match sectorOfBox b with
    | none => none
    | some s =>
      match sectorDelta prev s with
      | some d => computeQuarterTurnSumAux first s (acc + d) rest
      | none => none

def computeQuarterTurnSum : List ComplexBox → Option Int
  | [] => none
  | b0 :: rest =>
    match sectorOfBox b0 with
    | none => none
    | some s0 => computeQuarterTurnSumAux s0 s0 0 rest

private theorem mapM_option_nil {α β : Type} (f : α → Option β) :
    ([] : List α).mapM f = some [] := rfl

private theorem mapM_option_cons {α β : Type} (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).mapM f =
      match f x with
      | none => none
      | some y => (xs.mapM f).map (y :: ·) := by
  simp only [List.mapM_cons]
  cases f x with
  | none => rfl
  | some y =>
    cases List.mapM f xs <;> rfl

private theorem computeQuarterTurnSumAux_eq_bind (first prev : Fin 4) (acc : Int)
    (boxes : List ComplexBox) :
    computeQuarterTurnSumAux first prev acc boxes =
      (boxes.mapM sectorOfBox).bind (quarterTurnSumAux first prev acc) := by
  induction boxes generalizing prev acc with
  | nil =>
    simp [computeQuarterTurnSumAux, quarterTurnSumAux]
  | cons b rest ih =>
    rw [mapM_option_cons]
    simp only [computeQuarterTurnSumAux]
    cases hb : sectorOfBox b with
    | none =>
      simp
    | some s =>
      simp only
      cases hd : sectorDelta prev s with
      | none =>
        cases hrest : rest.mapM sectorOfBox with
        | none => simp
        | some ss => simp [quarterTurnSumAux, hd]
      | some d =>
        simp only [ih s (acc + d)]
        cases hrest : rest.mapM sectorOfBox with
        | none => simp
        | some ss => simp [quarterTurnSumAux, hd]

theorem computeQuarterTurnSum_eq_bind (boxes : List ComplexBox) :
    computeQuarterTurnSum boxes = (boxes.mapM sectorOfBox).bind sectorQuarterTurnSum := by
  cases boxes with
  | nil =>
    simp [computeQuarterTurnSum, sectorQuarterTurnSum]
  | cons b0 rest =>
    rw [mapM_option_cons]
    simp only [computeQuarterTurnSum]
    cases hb0 : sectorOfBox b0 with
    | none => simp
    | some s0 =>
      simp only [computeQuarterTurnSumAux_eq_bind s0 s0 0 rest]
      cases hrest : rest.mapM sectorOfBox with
      | none => simp
      | some ss => simp [sectorQuarterTurnSum]

theorem mapM_sectorOfBox_mem {boxes : List ComplexBox} {sectors : List (Fin 4)}
    (h : boxes.mapM sectorOfBox = some sectors) :
    ∀ B ∈ boxes, ∃ s, sectorOfBox B = some s := by
  induction boxes generalizing sectors with
  | nil =>
    intro B hmem
    cases hmem
  | cons b rest ih =>
    rw [mapM_option_cons] at h
    cases hb : sectorOfBox b with
    | none => rw [hb] at h; contradiction
    | some s =>
      rw [hb] at h
      cases hrest : rest.mapM sectorOfBox with
      | none => rw [hrest] at h; contradiction
      | some ss =>
        intro B hmem
        cases hmem with
        | head => exact ⟨s, hb⟩
        | tail _ hmem' => exact ih hrest B hmem'

/-! ### Exact Discrete Covering-Space Lift (`ValidSheetLift`) -/

/--
  Exact discrete covering-space lift on the universal cover `ℤ → ℤ/4ℤ`:
  - `sectors` is non-empty,
  - `lift.length = sectors.length + 1`,
  - `∀ i, lift[i] % 4 = sectors[i % sectors.length]`,
  - `∀ i, |lift[i+1] - lift[i]| ≤ 1` (never jumps across opposite half-planes).
-/
def ValidSheetLift (sectors : List (Fin 4)) (lift : List Int) : Prop :=
  ∃ (hne : 0 < sectors.length),
    lift.length = sectors.length + 1 ∧
    (∀ (i : Nat) (hi : i < lift.length),
      lift[i] % 4 = ((sectors[i % sectors.length]'(Nat.mod_lt i hne)).val : Int)) ∧
    (∀ (i : Nat) (hi : i + 1 < lift.length),
      (lift[i + 1] - lift[i]).natAbs ≤ 1)

private def buildLiftAux (first prev : Fin 4) (cur : Int) : List (Fin 4) → Option (List Int)
  | [] =>
    match sectorDelta prev first with
    | some d => some [cur, cur + d]
    | none => none
  | s :: rest =>
    match sectorDelta prev s with
    | some d => (buildLiftAux first s (cur + d) rest).map (cur :: ·)
    | none => none

private theorem buildLiftAux_spec (first prev : Fin 4) (acc cur : Int) (xs : List (Fin 4))
    {total : Int}
    (hsum : quarterTurnSumAux first prev acc xs = some total)
    (hcur : cur % 4 = (prev.val : Int)) :
    ∃ lift,
      buildLiftAux first prev cur xs = some lift ∧
      lift.length = xs.length + 2 ∧
      lift.head? = some cur ∧
      lift.getLast? = some (cur + (total - acc)) ∧
      (∀ (i : Nat) (hi : i < lift.length),
        lift[i] % 4 =
          if hi0 : i < (prev :: xs).length then
            ((prev :: xs)[i].val : Int)
          else
            (first.val : Int)) ∧
      (∀ (i : Nat) (hi : i + 1 < lift.length),
        (lift[i + 1] - lift[i]).natAbs ≤ 1) := by
  induction xs generalizing prev acc cur with
  | nil =>
    unfold quarterTurnSumAux at hsum
    cases hd : sectorDelta prev first with
    | none => rw [hd] at hsum; contradiction
    | some d =>
      rw [hd] at hsum
      injection hsum with htot
      refine ⟨[cur, cur + d], ?_, rfl, rfl, ?_, ?_, ?_⟩
      · simp [buildLiftAux, hd]
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton]
        congr 1; omega
      · intro i hi
        cases i with
        | zero =>
          simpa using hcur
        | succ i' =>
          cases i' with
          | zero =>
            simp only [List.length_singleton, Nat.lt_irrefl, ↓reduceDIte, List.getElem_cons_succ,
              List.getElem_cons_zero]
            exact sectorDelta_mod hd cur hcur
          | succ _ =>
            simp at hi
            omega
      · intro i hi
        cases i with
        | zero =>
          have hsub : cur + d - cur = d := by omega
          simpa [hsub] using sectorDelta_bound hd
        | succ _ =>
          simp at hi
          omega
  | cons s rest ih =>
    unfold quarterTurnSumAux at hsum
    cases hd : sectorDelta prev s with
    | none => rw [hd] at hsum; contradiction
    | some d =>
      rw [hd] at hsum
      have hcur' : (cur + d) % 4 = (s.val : Int) := sectorDelta_mod hd cur hcur
      obtain ⟨tail, hbuild, hlen, hhead, hlast, hmod, hstep⟩ :=
        ih s (acc + d) (cur + d) hsum hcur'
      have htail_ne : tail ≠ [] := by
        intro hnil; subst hnil; simp at hlen
      refine ⟨cur :: tail, ?_, ?_, rfl, ?_, ?_, ?_⟩
      · simp [buildLiftAux, hd, hbuild]
      · simp [hlen]
      · have hgl : (cur :: tail).getLast? = tail.getLast? := by
          cases tail with
          | nil => exact absurd rfl htail_ne
          | cons t ts => simp
        rw [hgl, hlast]
        congr 1; omega
      · intro i hi
        cases i with
        | zero =>
          simpa using hcur
        | succ i' =>
          have hi' : i' < tail.length := by simpa using hi
          have hm := hmod i' hi'
          by_cases hlt : i' < (s :: rest).length
          · have hlt2 : i' + 1 < (prev :: s :: rest).length := by simpa using hlt
            simpa [hlt, hlt2] using hm
          · have hlt2 : ¬ (i' + 1 < (prev :: s :: rest).length) := by simpa using hlt
            simpa [hlt, hlt2] using hm
      · intro i hi
        cases i with
        | zero =>
          cases tail with
          | nil => exact absurd rfl htail_ne
          | cons t ts =>
            simp at hhead
            subst hhead
            have hsub : cur + d - cur = d := by omega
            simpa [hsub] using sectorDelta_bound hd
        | succ i' =>
          have hi' : i' + 1 < tail.length := by simpa using hi
          simpa using hstep i' hi'

private theorem int_eq_of_mod4_and_step {k a b : Int}
    (hmod : a % 4 = b % 4)
    (ha : (a - k).natAbs ≤ 1)
    (hb : (b - k).natAbs ≤ 1) : a = b := by
  omega

/-- Any two valid covering-space lifts with the same starting sheet are identical. -/
theorem sheetLift_eq_of_head {sectors : List (Fin 4)} {l1 l2 : List Int}
    (h1 : ValidSheetLift sectors l1) (h2 : ValidSheetLift sectors l2)
    (hhead : l1.head? = l2.head?) : l1 = l2 := by
  rcases h1 with ⟨hne1, hlen1, hmod1, hstep1⟩
  rcases h2 with ⟨hne2, hlen2, hmod2, hstep2⟩
  have hlen : l1.length = l2.length := by omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  induction i with
  | zero =>
    cases l1 with
    | nil => simp at hi1
    | cons a1 as1 =>
      cases l2 with
      | nil => simp at hi2
      | cons a2 as2 =>
        simp at hhead
        exact hhead
  | succ i' ih =>
    have hi1' : i' < l1.length := by omega
    have hi2' : i' < l2.length := by omega
    have hprev : l1[i'] = l2[i'] := ih hi1' hi2'
    have hm1 := hmod1 (i' + 1) hi1
    have hm2 := hmod2 (i' + 1) hi2
    have hmeq : l1[i' + 1] % 4 = l2[i' + 1] % 4 := by rw [hm1, hm2]
    have hs1 := hstep1 i' hi1
    have hs2 := hstep2 i' hi2
    rw [← hprev] at hs2
    exact int_eq_of_mod4_and_step hmeq hs1 hs2

/--
  Existence, uniqueness, and net-displacement theorem for the covering-space lift:
  given `sectorQuarterTurnSum (s0 :: rest) = some q` and starting sheet `k0` with `k0 % 4 = s0`,
  there is a unique valid lift `lift` starting at `k0`, and it satisfies `lift.getLast - k0 = q`.
-/
theorem sheetLift_unique {s0 : Fin 4} {rest : List (Fin 4)} {q k0 : Int}
    (hq : sectorQuarterTurnSum (s0 :: rest) = some q)
    (hk0 : k0 % 4 = (s0.val : Int)) :
    ∃ lift,
      ValidSheetLift (s0 :: rest) lift ∧
      lift.head? = some k0 ∧
      (∀ (hne : lift ≠ []), lift.getLast hne - k0 = q) ∧
      (∀ lift', ValidSheetLift (s0 :: rest) lift' → lift'.head? = some k0 → lift' = lift) := by
  obtain ⟨lift, _hbuild, hlen, hhead, hlast, hmod, hstep⟩ :=
    buildLiftAux_spec s0 s0 0 k0 rest hq hk0
  have hvalid : ValidSheetLift (s0 :: rest) lift := by
    refine ⟨by simp, by simpa using hlen, ?_, hstep⟩
    intro i hi
    have hm := hmod i hi
    by_cases hlt : i < (s0 :: rest).length
    · have hmod_i : i % (s0 :: rest).length = i := Nat.mod_eq_of_lt hlt
      simp only [hlt, ↓reduceDIte] at hm
      simp only [hm, hmod_i]
    · have hieq : i = (s0 :: rest).length := by
        simp at hlt hlen hi ⊢
        omega
      have hmod_i : i % (s0 :: rest).length = 0 := by
        rw [hieq, Nat.mod_self]
      simp only [hlt, ↓reduceDIte] at hm
      simp only [hm, hmod_i, List.getElem_cons_zero]
  refine ⟨lift, hvalid, hhead, ?_, ?_⟩
  · intro hne
    rw [List.getLast?_eq_some_getLast hne] at hlast
    injection hlast with hl
    omega
  · intro lift' hvalid' hhead'
    exact sheetLift_eq_of_head hvalid' hvalid (by rw [hhead', hhead])

theorem sheetLift_displacement {s0 : Fin 4} {rest : List (Fin 4)} {lift : List Int} {q k0 : Int}
    (hq : sectorQuarterTurnSum (s0 :: rest) = some q)
    (hvalid : ValidSheetLift (s0 :: rest) lift)
    (hhead : lift.head? = some k0) :
    ∀ (hne : lift ≠ []), lift.getLast hne - k0 = q := by
  have hk0 : k0 % 4 = (s0.val : Int) := by
    rcases hvalid with ⟨hne_s, hlen, hmod, _⟩
    cases lift with
    | nil => simp at hhead
    | cons a as =>
      simp at hhead
      subst hhead
      have hm0 := hmod 0 (by simp)
      simpa using hm0
  obtain ⟨lift0, _, _, hdisp, huniq⟩ := sheetLift_unique hq hk0
  have heq : lift = lift0 := huniq lift hvalid hhead
  subst heq
  exact hdisp

/-- Completeness converse: any valid covering-space lift yields the exact quarter-turn sum. -/
theorem validSheetLift_implies_quarterTurnSum {sectors : List (Fin 4)} {lift : List Int}
    (hvalid : ValidSheetLift sectors lift) :
    ∀ (hne : lift ≠ []), sectorQuarterTurnSum sectors = some (lift.getLast hne - lift.head hne) := by
  rcases hvalid with ⟨hne_s, hlen, hmod, hstep⟩
  cases sectors with
  | nil => simp at hne_s
  | cons s0 rest =>
    have hlen' : lift.length = rest.length + 2 := by simpa using hlen
    -- Prove auxiliary invariant for suffix traversal
    have aux : ∀ (k : Nat) (acc : Int) (prev : Fin 4) (xs : List (Fin 4))
        (hk : k + xs.length = rest.length)
        (hprev_mod : lift[k]'(by omega) % 4 = (prev.val : Int))
        (hxs : ∀ (j : Nat) (hj : j < xs.length),
          lift[k + 1 + j]'(by omega) % 4 = (xs[j].val : Int)),
        quarterTurnSumAux s0 prev acc xs =
          some (acc + (lift[rest.length + 1]'(by omega) - lift[k]'(by omega))) := by
      intro k acc prev xs
      induction xs generalizing k acc prev with
      | nil =>
        intro hk hprev_mod _
        have hk_eq : k = rest.length := by simpa using hk
        have hlast_mod : lift[k + 1]'(by omega) % 4 = (s0.val : Int) := by
          have hm := hmod (k + 1) (by omega)
          have hdiv : (k + 1) % (s0 :: rest).length = 0 := by
            have : k + 1 = (s0 :: rest).length := by simp; omega
            rw [this, Nat.mod_self]
          simp only [hm, hdiv, List.getElem_cons_zero]
        have hs := hstep k (by omega)
        have hdel := sectorDelta_unique hprev_mod hlast_mod hs
        dsimp only [quarterTurnSumAux]
        rw [hdel]
        congr 1
        have hidx : lift[k + 1]'(by omega) = lift[rest.length + 1]'(by omega) := by
          congr 1; omega
        rw [hidx]
      | cons s xs' ih =>
        intro hk hprev_mod hxs
        have hs_mod : lift[k + 1]'(by omega) % 4 = (s.val : Int) := by
          have hm := hxs 0 (by simp)
          simpa only [Nat.add_zero, List.getElem_cons_zero] using hm
        have hst := hstep k (by omega)
        have hdel := sectorDelta_unique hprev_mod hs_mod hst
        dsimp only [quarterTurnSumAux]
        rw [hdel]
        have hrec := ih (k + 1) (acc + (lift[k + 1]'(by omega) - lift[k]'(by omega))) s
          (by simp at hk; omega) hs_mod
          (fun j hj => by
            have hj' : j + 1 < (s :: xs').length := by simp; omega
            have hm := hxs (j + 1) hj'
            have hidx : k + 1 + 1 + j = k + 1 + (j + 1) := by omega
            simpa [hidx] using hm)
        simp only [hrec]
        congr 1
        omega
    intro hne
    dsimp only [sectorQuarterTurnSum]
    have h0_mod : lift[0]'(by omega) % 4 = (s0.val : Int) := by
      have hm := hmod 0 (by omega)
      simpa using hm
    have hxs_mod : ∀ (j : Nat) (hj : j < rest.length),
        lift[0 + 1 + j]'(by omega) % 4 = (rest[j].val : Int) := by
      intro j hj
      have hm := hmod (j + 1) (by omega)
      have hdiv : (j + 1) % (s0 :: rest).length = j + 1 :=
        Nat.mod_eq_of_lt (by simp; omega)
      have hidx : 0 + 1 + j = j + 1 := by omega
      have hget : lift[0 + 1 + j]'(by omega) = lift[j + 1]'(by omega) := by
        congr 1
      rw [hget]
      simp only [hm, hdiv, List.getElem_cons_succ]
    have hres := aux 0 0 s0 rest (by omega) h0_mod hxs_mod
    rw [hres]
    congr 1
    have hhead_eq : lift.head hne = lift[0]'(by omega) := List.head_eq_getElem hne
    have hlast_eq : lift.getLast hne = lift[rest.length + 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [hhead_eq, hlast_eq]
    omega

/-! ### Winding Number Divisibility, Soundness, and Non-Zero Detection -/

theorem sectorQuarterTurnSum_mod_4_eq_zero {sectors : List (Fin 4)} {q : Int}
    (h : sectorQuarterTurnSum sectors = some q) : q % 4 = 0 := by
  cases sectors with
  | nil => simp [sectorQuarterTurnSum] at h
  | cons s0 rest =>
    have hk0 : (s0.val : Int) % 4 = (s0.val : Int) := by
      have := s0.isLt; omega
    obtain ⟨lift, hvalid, _hhead, hdisp, _⟩ := sheetLift_unique h hk0
    rcases hvalid with ⟨_, hlen, hmod, _⟩
    have hne : lift ≠ [] := by intro hnil; subst hnil; simp at hlen
    have hd := hdisp hne
    have hlast_idx : lift.length - 1 < lift.length := by omega
    have hm_last := hmod (lift.length - 1) hlast_idx
    have hdiv : (lift.length - 1) % (s0 :: rest).length = 0 := by
      have : lift.length - 1 = (s0 :: rest).length := by omega
      rw [this, Nat.mod_self]
    have hlast_mod : lift.getLast hne % 4 = (s0.val : Int) := by
      rw [List.getLast_eq_getElem]
      simp only [hm_last, hdiv, List.getElem_cons_zero]
    omega

theorem quarterTurnSum_mod_4_eq_zero {boxes : List ComplexBox} {q : Int}
    (h : computeQuarterTurnSum boxes = some q) : q % 4 = 0 := by
  rw [computeQuarterTurnSum_eq_bind] at h
  cases hm : boxes.mapM sectorOfBox with
  | none => rw [hm] at h; contradiction
  | some sectors =>
    rw [hm] at h
    exact sectorQuarterTurnSum_mod_4_eq_zero h

/-- Exact integer winding number of a discrete half-plane loop (quarter-turn sum divided by 4). -/
def computeWinding (boxes : List ComplexBox) : Option Int :=
  (computeQuarterTurnSum boxes).map (· / 4)

theorem computeWinding_mul_four {boxes : List ComplexBox} {w : Int}
    (hw : computeWinding boxes = some w) :
    computeQuarterTurnSum boxes = some (4 * w) := by
  unfold computeWinding at hw
  cases hq : computeQuarterTurnSum boxes with
  | none => rw [hq] at hw; contradiction
  | some q =>
    rw [hq] at hw
    simp at hw
    have hmod := quarterTurnSum_mod_4_eq_zero hq
    have h4 : 4 * w = q := by omega
    rw [h4]

theorem computeQuarterTurnSum_eq_four_mul_winding {boxes : List ComplexBox} {q : Int}
    (hq : computeQuarterTurnSum boxes = some q) :
    computeWinding boxes = some (q / 4) ∧ 4 * (q / 4) = q := by
  have hmod := quarterTurnSum_mod_4_eq_zero hq
  refine ⟨by simp [computeWinding, hq], by omega⟩

/-- Boolean verifier returning `true` iff `boxes` is a valid zero-free loop with winding `0`. -/
def checkWindingLoop (boxes : List ComplexBox) : Bool :=
  computeWinding boxes == some 0

/-- General soundness theorem for any computed winding number `w : Int`. -/
theorem computeWinding_sound {boxes : List ComplexBox} {w : Int}
    (h : computeWinding boxes = some w) :
    boxes ≠ [] ∧
    (∀ B ∈ boxes, B.WellFormed ∧ B.AvoidsZero) ∧
    (∃ sectors lift,
      boxes.mapM sectorOfBox = some sectors ∧
      ValidSheetLift sectors lift ∧
      ∀ (hne : lift ≠ []), lift.getLast hne - lift.head hne = 4 * w) := by
  have hq : computeQuarterTurnSum boxes = some (4 * w) := computeWinding_mul_four h
  have hne_boxes : boxes ≠ [] := by
    intro hnil; subst hnil; simp [computeQuarterTurnSum] at hq
  rw [computeQuarterTurnSum_eq_bind] at hq
  cases hm : boxes.mapM sectorOfBox with
  | none => rw [hm] at hq; contradiction
  | some sectors =>
    rw [hm] at hq
    have hbox_ok : ∀ B ∈ boxes, B.WellFormed ∧ B.AvoidsZero := by
      intro B hmem
      obtain ⟨s, hs⟩ := mapM_sectorOfBox_mem hm B hmem
      exact sectorOfBox_avoidsZero hs
    cases sectors with
    | nil => simp [sectorQuarterTurnSum] at hq
    | cons s0 rest =>
      have hk0 : (s0.val : Int) % 4 = (s0.val : Int) := by
        have := s0.isLt; omega
      obtain ⟨lift, hvalid, hhead, hdisp, _⟩ := sheetLift_unique hq hk0
      refine ⟨hne_boxes, hbox_ok, s0 :: rest, lift, rfl, hvalid, ?_⟩
      intro hne
      have hhead_val : lift.head hne = (s0.val : Int) := by
        rw [List.head?_eq_some_head hne] at hhead
        injection hhead
      rw [hhead_val]
      exact hdisp hne

/--
  Main Soundness Theorem:
  If `checkWindingLoop boxes = true`, then `boxes` is non-empty, every box is well-formed
  and strictly avoids `(0, 0)`, and the half-plane sector sequence possesses a closed discrete
  covering-space lift on `ℤ → ℤ/4ℤ` (`lift.head? = lift.getLast?`), certifying zero net winding.
-/
theorem checkWindingLoop_sound {boxes : List ComplexBox}
    (h : checkWindingLoop boxes = true) :
    boxes ≠ [] ∧
    (∀ B ∈ boxes, B.WellFormed ∧ B.AvoidsZero) ∧
    (∃ sectors lift,
      boxes.mapM sectorOfBox = some sectors ∧
      ValidSheetLift sectors lift ∧
      lift.head? = lift.getLast?) := by
  unfold checkWindingLoop at h
  have hw : computeWinding boxes = some 0 := eq_of_beq h
  obtain ⟨hne_boxes, hbox_ok, sectors, lift, hm, hvalid, hdisp⟩ := computeWinding_sound hw
  refine ⟨hne_boxes, hbox_ok, sectors, lift, hm, hvalid, ?_⟩
  rcases hvalid with ⟨_, hlen, _, _⟩
  have hne : lift ≠ [] := by intro hnil; subst hnil; simp at hlen
  have h0 : lift.getLast hne - lift.head hne = 0 := by simpa using hdisp hne
  have heq : lift.head hne = lift.getLast hne := by omega
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, heq]

/-- Non-Zero Winding Detection: any valid loop with winding `w ≠ 0` is rejected. -/
theorem checkWindingLoop_nonzero_detected {boxes : List ComplexBox} {w : Int}
    (hw : computeWinding boxes = some w) (hne : w ≠ 0) :
    checkWindingLoop boxes = false := by
  unfold checkWindingLoop
  rw [hw]
  cases hc : (some w == some (0 : Int))
  · rfl
  · have heq : some w = some (0 : Int) := eq_of_beq hc
    injection heq with hw0
    exact absurd hw0 hne

/-- Invalid Loop Rejection: any loop failing half-plane/step checks is rejected. -/
theorem checkWindingLoop_none_rejected {boxes : List ComplexBox}
    (h : computeWinding boxes = none) :
    checkWindingLoop boxes = false := by
  unfold checkWindingLoop
  rw [h]
  rfl

/-! ## Section 5: Pure-Kernel (`rfl`) Positive & Negative Self-Tests -/

private def mkIntBox (reLo reHi imLo imHi : Int) : ComplexBox :=
  ⟨⟨⟨reLo, 0⟩, ⟨reHi, 0⟩⟩, ⟨⟨imLo, 0⟩, ⟨imHi, 0⟩⟩⟩

/-- Zero-free loop oscillating East → North → East → South (winding 0). -/
def sampleZeroFreeLoop : List ComplexBox :=
  [ mkIntBox 1 2 (-1) 1,   -- East  (re > 0)
    mkIntBox (-1) 2 1 2,   -- North (im > 0)
    mkIntBox 1 2 (-1) 1,   -- East  (re > 0)
    mkIntBox (-1) 2 (-2) (-1) ] -- South (im < 0)

/-- Counterclockwise 4-box loop East → North → West → South enclosing `(0, 0)` (winding +1). -/
def sampleZeroEnclosingLoop : List ComplexBox :=
  [ mkIntBox 1 2 (-1) 1,      -- East  (0)
    mkIntBox (-1) 1 1 2,      -- North (1)
    mkIntBox (-2) (-1) (-1) 1, -- West  (2)
    mkIntBox (-1) 1 (-2) (-1) ] -- South (3)

/-- Clockwise 4-box loop East → South → West → North enclosing `(0, 0)` (winding -1). -/
def sampleCwZeroLoop : List ComplexBox :=
  [ mkIntBox 1 2 (-1) 1,      -- East  (0)
    mkIntBox (-1) 1 (-2) (-1), -- South (3)
    mkIntBox (-2) (-1) (-1) 1, -- West  (2)
    mkIntBox (-1) 1 1 2 ]      -- North (1)

/-- Illegal opposite half-plane jump East → West (rejected). -/
def sampleOppositeJumpLoop : List ComplexBox :=
  [ mkIntBox 1 2 (-1) 1,      -- East (0)
    mkIntBox (-2) (-1) (-1) 1 ] -- West (2): opposite jump!

/-- Loop containing a box straddling `(0, 0)` (rejected). -/
def sampleOriginBoxLoop : List ComplexBox :=
  [ mkIntBox 1 2 (-1) 1,   -- East (0)
    mkIntBox (-1) 1 (-1) 1, -- Contains (0, 0)!
    mkIntBox (-1) 1 1 2 ]  -- North (1)

/-- Loop containing an inverted / malformed interval `lo > hi` (rejected). -/
def sampleMalformedBoxLoop : List ComplexBox :=
  [ mkIntBox 2 1 1 2 ]

theorem sample_zero_free_loop_verified :
    checkWindingLoop sampleZeroFreeLoop = true := rfl

theorem zero_enclosing_loop_winding_one :
    computeWinding sampleZeroEnclosingLoop = some 1 := rfl

theorem zero_enclosing_loop_rejected :
    checkWindingLoop sampleZeroEnclosingLoop = false := rfl

theorem cw_zero_enclosing_loop_winding_neg_one :
    computeWinding sampleCwZeroLoop = some (-1) := rfl

theorem opposite_jump_loop_rejected :
    checkWindingLoop sampleOppositeJumpLoop = false := rfl

theorem origin_box_loop_rejected :
    checkWindingLoop sampleOriginBoxLoop = false := rfl

theorem malformed_box_loop_rejected :
    checkWindingLoop sampleMalformedBoxLoop = false := rfl

end GalaxyRhNewman
