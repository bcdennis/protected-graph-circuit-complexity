/-
  Sunshot 1 — Frankl Union-Closed Conjecture:
  2-Way Entropy Bound, Exact Rational Arithmetic, Piecewise-Linear Binary Entropy
  Envelopes, and Finite Chain-Rule Reduction in 100% Pure Init/Std Lean 4.36.0.
-/

namespace SunshotFrankl

/-! ## Section 1: Exact Rational Arithmetic (`RatQ`) -/

/-- Exact rational numbers represented as `num / den` with strictly positive denominator. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatQ

/-- Construct a rational from an integer. -/
def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.one_pos⟩

/-- Construct a rational from a natural number. -/
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.one_pos⟩

/-- Construct a reduced rational `n / d` (`0 < d`) by cancelling `gcd |n| d`. -/
def mkRat (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  let g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hle : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)
  ⟨n / (g : Int), d / g, Nat.div_pos hle hg⟩

/-- Canonical zero, one, and one-half constants. -/
def zero : RatQ := ⟨0, 1, Nat.one_pos⟩
def one : RatQ := ⟨1, 1, Nat.one_pos⟩
def half : RatQ := ⟨1, 2, by decide⟩

instance : OfNat RatQ n where
  ofNat := RatQ.ofNat n

/-- Rational addition. -/
def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational negation. -/
def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Rational subtraction. -/
def sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational multiplication. -/
def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational division by a strictly positive rational (`0 < b.num`). -/
def div (a b : RatQ) (hb : 0 < b.num) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
   Nat.mul_pos a.den_pos (by omega)⟩

/-- Division by a strictly positive natural number. -/
def divNat (a : RatQ) (k : Nat) (hk : 0 < k) : RatQ :=
  ⟨a.num, a.den * k, Nat.mul_pos a.den_pos hk⟩

/-- Natural-number exponentiation of a rational. -/
def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | k + 1 => mul a (pow a k)

instance : Add RatQ := ⟨RatQ.add⟩
instance : Neg RatQ := ⟨RatQ.neg⟩
instance : Sub RatQ := ⟨RatQ.sub⟩
instance : Mul RatQ := ⟨RatQ.mul⟩

/-- Exact order `a ≤ b` via cross-multiplication. -/
def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact strict order `a < b` via cross-multiplication. -/
def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Mathematical rational equality (equivalence relation up to scaling). -/
def eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance : LE RatQ := ⟨RatQ.le⟩
instance : LT RatQ := ⟨RatQ.lt⟩

instance (a b : RatQ) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : RatQ) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance : DecidableRel RatQ.le := fun a b => inferInstanceAs (Decidable (a ≤ b))

instance : DecidableRel RatQ.lt := fun a b => inferInstanceAs (Decidable (a < b))

instance : DecidableRel RatQ.eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

/-- Computable Boolean `≤` check. -/
def leB (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Computable Boolean `<` check. -/
def ltB (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Computable Boolean equivalence check. -/
def eqvB (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

/-- Minimum of two rationals. -/
def min (a b : RatQ) : RatQ :=
  if a.leB b then a else b

/-- Maximum of two rationals. -/
def max (a b : RatQ) : RatQ :=
  if a.leB b then b else a

/-! ### Core Order & Algebraic Lemmas for `RatQ` -/

theorem den_pos_int (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega

theorem den_nonneg_int (a : RatQ) : (0 : Int) ≤ (a.den : Int) := by
  have := a.den_pos
  omega

theorem le_iff_leB (a b : RatQ) : a ≤ b ↔ a.leB b = true := by
  simp [LE.le, RatQ.le, RatQ.leB]

theorem lt_iff_ltB (a b : RatQ) : a < b ↔ a.ltB b = true := by
  simp [LT.lt, RatQ.lt, RatQ.ltB]

theorem eqv_iff_eqvB (a b : RatQ) : eqv a b ↔ a.eqvB b = true := by
  simp [RatQ.eqv, RatQ.eqvB]

theorem le_refl (a : RatQ) : a ≤ a :=
  Int.le_refl _

theorem le_of_lt {a b : RatQ} (h : a < b) : a ≤ b :=
  Int.le_of_lt h

theorem not_lt_of_le {a b : RatQ} (h : b ≤ a) : ¬ (a < b) := by
  show ¬ (a.num * (b.den : Int) < b.num * (a.den : Int))
  have hb : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := h
  omega

theorem le_of_not_lt {a b : RatQ} (h : ¬ (b < a)) : a ≤ b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have hb : ¬ (b.num * (a.den : Int) < a.num * (b.den : Int)) := h
  omega

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨
       b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem lt_or_ge (a b : RatQ) : a < b ∨ b ≤ a := by
  show a.num * (b.den : Int) < b.num * (a.den : Int) ∨
       b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

private theorem int_le_of_mul_le_mul_pos {x y c : Int} (hc : 0 < c)
    (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := by omega
    have hlt : y * c < x * c := Int.mul_lt_mul_of_pos_right hyx hc
    omega

private theorem int_lt_of_mul_lt_mul_pos {x y c : Int} (hc : 0 < c)
    (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hyx : y ≤ x := by omega
    have hle : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right hyx (by omega)
    omega

theorem le_trans {a b c : RatQ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hb_pos : (0 : Int) < (b.den : Int) := den_pos_int b
  have ha_nn : (0 : Int) ≤ (a.den : Int) := den_nonneg_int a
  have hc_nn : (0 : Int) ≤ (c.den : Int) := den_nonneg_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc_nn
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha_nn
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.le_trans h1 (hmid ▸ h2)
  exact int_le_of_mul_le_mul_pos hb_pos h3

theorem lt_of_le_of_lt {a b c : RatQ} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hb_pos : (0 : Int) < (b.den : Int) := den_pos_int b
  have ha_pos : (0 : Int) < (a.den : Int) := den_pos_int a
  have hc_nn : (0 : Int) ≤ (c.den : Int) := den_nonneg_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc_nn
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha_pos
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_of_le_of_lt h1 (hmid ▸ h2)
  exact int_lt_of_mul_lt_mul_pos hb_pos h3

theorem lt_of_lt_of_le {a b c : RatQ} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hb_pos : (0 : Int) < (b.den : Int) := den_pos_int b
  have ha_nn : (0 : Int) ≤ (a.den : Int) := den_nonneg_int a
  have hc_pos : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc_pos
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha_nn
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_of_lt_of_le h1 (hmid ▸ h2)
  exact int_lt_of_mul_lt_mul_pos hb_pos h3

theorem lt_trans {a b c : RatQ} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_iff_le_and_le (a b : RatQ) : eqv a b ↔ a ≤ b ∧ b ≤ a := by
  constructor
  · intro h
    exact ⟨Int.le_of_eq h, Int.le_of_eq h.symm⟩
  · intro ⟨h1, h2⟩
    exact Int.le_antisymm h1 h2

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  rw [eqv_iff_le_and_le] at hab hbc ⊢
  exact ⟨le_trans hab.1 hbc.1, le_trans hbc.2 hab.2⟩

theorem nonneg_iff_num_nonneg (a : RatQ) : (0 : RatQ) ≤ a ↔ 0 ≤ a.num := by
  show (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  omega

theorem pos_iff_num_pos (a : RatQ) : (0 : RatQ) < a ↔ 0 < a.num := by
  show (0 : Int) * (a.den : Int) < a.num * (1 : Int) ↔ 0 < a.num
  omega

theorem le_one_iff (a : RatQ) : a ≤ (1 : RatQ) ↔ a.num ≤ (a.den : Int) := by
  show a.num * (1 : Int) ≤ (1 : Int) * (a.den : Int) ↔ a.num ≤ (a.den : Int)
  omega

theorem lt_one_iff (a : RatQ) : a < (1 : RatQ) ↔ a.num < (a.den : Int) := by
  show a.num * (1 : Int) < (1 : Int) * (a.den : Int) ↔ a.num < (a.den : Int)
  omega

theorem le_half_iff (a : RatQ) : a ≤ half ↔ 2 * a.num ≤ (a.den : Int) := by
  show a.num * (2 : Int) ≤ (1 : Int) * (a.den : Int) ↔ 2 * a.num ≤ (a.den : Int)
  omega

theorem lt_half_iff (a : RatQ) : a < half ↔ 2 * a.num < (a.den : Int) := by
  show a.num * (2 : Int) < (1 : Int) * (a.den : Int) ↔ 2 * a.num < (a.den : Int)
  omega

theorem half_le_iff (a : RatQ) : half ≤ a ↔ (a.den : Int) ≤ 2 * a.num := by
  show (1 : Int) * (a.den : Int) ≤ a.num * (2 : Int) ↔ (a.den : Int) ≤ 2 * a.num
  omega

theorem add_le_add {a b c d : RatQ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  have hsum := Int.add_le_add h1 h2
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hsum

theorem add_lt_add_of_le_of_lt {a b c d : RatQ} (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) <
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos (den_pos_int a) (den_pos_int b))
  have hsum : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
              c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) <
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by omega
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hsum

theorem add_comm_eqv (a b : RatQ) : eqv (a + b) (b + a) := by
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]

theorem sub_le_sub {a b c d : RatQ} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    show (-c.num) * (d.den : Int) ≤ (-d.num) * (c.den : Int)
    have h : d.num * (c.den : Int) ≤ c.num * (d.den : Int) := hdc
    rw [Int.neg_mul, Int.neg_mul]
    omega
  have h : (a.num * (c.den : Int) + (-c.num) * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
           (b.num * (d.den : Int) + (-d.num) * (b.den : Int)) * ((a.den * c.den : Nat) : Int) :=
    add_le_add hab hneg
  show (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.neg_mul, Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h
  exact h

theorem sub_lt_sub_of_le_of_lt {a b c d : RatQ} (hab : a ≤ b) (hdc : d < c) : a - c < b - d := by
  have hneg : -c < -d := by
    show (-c.num) * (d.den : Int) < (-d.num) * (c.den : Int)
    have h : d.num * (c.den : Int) < c.num * (d.den : Int) := hdc
    rw [Int.neg_mul, Int.neg_mul]
    omega
  have h : (a.num * (c.den : Int) + (-c.num) * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
           (b.num * (d.den : Int) + (-d.num) * (b.den : Int)) * ((a.den * c.den : Nat) : Int) :=
    add_lt_add_of_le_of_lt hab hneg
  show (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
       (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.neg_mul, Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h
  exact h

theorem sub_nonneg {a b : RatQ} (h : b ≤ a) : (0 : RatQ) ≤ a - b := by
  rw [nonneg_iff_num_nonneg]
  show 0 ≤ a.num * (b.den : Int) - b.num * (a.den : Int)
  have h' : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := h
  omega

theorem sub_pos {a b : RatQ} (h : b < a) : (0 : RatQ) < a - b := by
  rw [pos_iff_num_pos]
  show 0 < a.num * (b.den : Int) - b.num * (a.den : Int)
  have h' : b.num * (a.den : Int) < a.num * (b.den : Int) := h
  omega

theorem mul_comm_eqv (a b : RatQ) : eqv (a * b) (b * a) := by
  show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
       (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_nonneg {a b : RatQ} (ha : (0 : RatQ) ≤ a) (hb : (0 : RatQ) ≤ b) :
    (0 : RatQ) ≤ a * b := by
  rw [nonneg_iff_num_nonneg] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : (0 : RatQ) < a) (hb : (0 : RatQ) < b) :
    (0 : RatQ) < a * b := by
  rw [pos_iff_num_pos] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : (0 : RatQ) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rw [nonneg_iff_num_nonneg] at hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int)) ≤
            b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (den_nonneg_int c))
  have hL : (c.num * a.num) * ((c.den * b.den : Nat) : Int) =
            a.num * (b.den : Int) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : (c.num * b.num) * ((c.den * a.den : Nat) : Int) =
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact h1

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : (0 : RatQ) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h1 := mul_le_mul_of_nonneg_left hc hab
  have hL := (eqv_iff_le_and_le (a * c) (c * a)).mp (mul_comm_eqv a c)
  have hR := (eqv_iff_le_and_le (c * b) (b * c)).mp (mul_comm_eqv c b)
  exact le_trans hL.1 (le_trans h1 hR.1)

theorem mul_le_mul_of_nonneg {a b c d : RatQ}
    (ha : (0 : RatQ) ≤ a) (hc : (0 : RatQ) ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have hb : (0 : RatQ) ≤ b := le_trans ha hab
  exact le_trans (mul_le_mul_of_nonneg_right hc hab) (mul_le_mul_of_nonneg_left hb hcd)

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hc : (0 : RatQ) < c) (hab : a < b) :
    c * a < c * b := by
  rw [pos_iff_num_pos] at hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int)) <
            b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc (den_pos_int c))
  have hL : (c.num * a.num) * ((c.den * b.den : Nat) : Int) =
            a.num * (b.den : Int) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : (c.num * b.num) * ((c.den * a.den : Nat) : Int) =
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    rw [Int.natCast_mul]; ac_rfl
  rw [hL, hR]
  exact h1

theorem mul_one_eqv (a : RatQ) : eqv (a * 1) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem one_mul_eqv (a : RatQ) : eqv (1 * a) a := by
  exact eqv_trans (mul_comm_eqv 1 a) (mul_one_eqv a)

theorem zero_add_eqv (a : RatQ) : eqv (0 + a) a := by
  show ((0 : Int) * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
       a.num * ((1 * a.den : Nat) : Int)
  simp

theorem one_sub_one_sub_eqv (a : RatQ) : eqv (1 - (1 - a)) a := by
  show ((1 : Int) * ((1 * a.den : Nat) : Int) -
        ((1 : Int) * (a.den : Int) - a.num * (1 : Int)) * (1 : Int)) * (a.den : Int) =
       a.num * ((1 * (1 * a.den) : Nat) : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
  have h : (a.den : Int) - ((a.den : Int) - a.num) = a.num := by omega
  rw [h]

theorem divNat_le_divNat {a b : RatQ} {k : Nat} (hk : 0 < k) (h : a ≤ b) :
    a.divNat k hk ≤ b.divNat k hk := by
  show a.num * ((b.den * k : Nat) : Int) ≤ b.num * ((a.den * k : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (by omega)

theorem divNat_lt_divNat {a b : RatQ} {k : Nat} (hk : 0 < k) (h : a < b) :
    a.divNat k hk < b.divNat k hk := by
  show a.num * ((b.den * k : Nat) : Int) < b.num * ((a.den * k : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right h (by omega)

theorem divNat_two_lt_iff (a b : RatQ) :
    a.divNat 2 (by decide) < b ↔ a < 2 * b := by
  show a.num * (b.den : Int) < b.num * ((a.den * 2 : Nat) : Int) ↔
       a.num * ((1 * b.den : Nat) : Int) < (2 * b.num) * (a.den : Int)
  have h1 : b.num * ((a.den * 2 : Nat) : Int) = (2 * b.num) * (a.den : Int) := by
    rw [Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]; ac_rfl
  have h2 : ((1 * b.den : Nat) : Int) = (b.den : Int) := by simp
  rw [h1, h2]

theorem divNat_two_le_of_le_of_le {a b c : RatQ} (ha : a ≤ c) (hb : b ≤ c) :
    (a + b).divNat 2 (by decide) ≤ c := by
  have hsum : a + b ≤ c + c := add_le_add ha hb
  have h2 : eqv ((c + c).divNat 2 (by decide)) c := by
    show (c.num * (c.den : Int) + c.num * (c.den : Int)) * (c.den : Int) =
         c.num * ((c.den * c.den * 2 : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul]
    have h2n : ((2 : Nat) : Int) = 2 := rfl
    rw [h2n, Int.add_mul]
    have hL : c.num * (c.den : Int) * (c.den : Int) + c.num * (c.den : Int) * (c.den : Int) =
              c.num * (c.den : Int) * (c.den : Int) * 2 := by omega
    rw [hL]; ac_rfl
  exact le_trans (divNat_le_divNat (by decide) hsum) ((eqv_iff_le_and_le _ _).mp h2).1

theorem mkRat_eqv (n : Int) (d : Nat) (hd : 0 < d) :
    eqv (mkRat n d hd) ⟨n, d, hd⟩ := by
  unfold mkRat
  dsimp only
  let g := Nat.gcd n.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hg_dvd_n_abs : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_n : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hg_dvd_n_abs
  have hn_eq : (n / (g : Int)) * (g : Int) = n := Int.ediv_mul_cancel hg_dvd_n
  have hd_eq : (d / g) * g = d := Nat.div_mul_cancel hg_dvd_d
  show (n / (g : Int)) * (d : Int) = n * ((d / g : Nat) : Int)
  calc
    (n / (g : Int)) * (d : Int)
      = (n / (g : Int)) * (((d / g) * g : Nat) : Int) := by rw [hd_eq]
    _ = (n / (g : Int)) * (((d / g : Nat) : Int) * (g : Int)) := by rw [Int.natCast_mul]
    _ = ((n / (g : Int)) * (g : Int)) * ((d / g : Nat) : Int) := by ac_rfl
    _ = n * ((d / g : Nat) : Int) := by rw [hn_eq]

theorem min_le_left (a b : RatQ) : min a b ≤ a := by
  unfold min
  split
  · exact le_refl a
  · rename_i h
    have hnot : ¬ (a ≤ b) := by
      intro hab
      exact h ((le_iff_leB a b).mp hab)
    exact le_of_not_lt (fun hlt => hnot (le_of_lt hlt))

theorem min_le_right (a b : RatQ) : min a b ≤ b := by
  unfold min
  split
  · rename_i h
    exact (le_iff_leB a b).mpr h
  · exact le_refl b

theorem le_min {c a b : RatQ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  unfold min
  split
  · exact ha
  · exact hb

theorem min_le_min {a b c d : RatQ} (hac : a ≤ c) (hbd : b ≤ d) : min a b ≤ min c d :=
  le_min (le_trans (min_le_left a b) hac) (le_trans (min_le_right a b) hbd)

theorem min_comm_eqv (a b : RatQ) : eqv (min a b) (min b a) := by
  rw [eqv_iff_le_and_le]
  exact ⟨le_min (min_le_right a b) (min_le_left a b),
         le_min (min_le_right b a) (min_le_left b a)⟩

theorem pow_nonneg {a : RatQ} (ha : (0 : RatQ) ≤ a) : ∀ k : Nat, (0 : RatQ) ≤ a.pow k
  | 0 => by show (0 : Int) * 1 ≤ 1 * 1; omega
  | k + 1 => mul_nonneg ha (pow_nonneg ha k)

theorem pow_le_one {a : RatQ} (ha0 : (0 : RatQ) ≤ a) (ha1 : a ≤ 1) : ∀ k : Nat, a.pow k ≤ 1
  | 0 => le_refl 1
  | k + 1 => by
      have h1 : a * a.pow k ≤ 1 * 1 :=
        mul_le_mul_of_nonneg ha0 (pow_nonneg ha0 k) ha1 (pow_le_one ha0 ha1 k)
      exact le_trans h1 ((eqv_iff_le_and_le _ _).mp (mul_one_eqv 1)).1

theorem pow_le_pow_of_le {a b : RatQ} (ha : (0 : RatQ) ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a.pow k ≤ b.pow k
  | 0 => le_refl 1
  | k + 1 => mul_le_mul_of_nonneg ha (pow_nonneg ha k) hab (pow_le_pow_of_le ha hab k)

theorem pow_lt_self {a : RatQ} (ha0 : (0 : RatQ) < a) (ha1 : a < 1) :
    ∀ {k : Nat}, 2 ≤ k → a.pow k < a
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
      have h1 : a * a < a * 1 := mul_lt_mul_of_pos_left ha0 ha1
      have h2 : eqv (a.pow 2) (a * a) := by
        show (a.num * (a.num * 1)) * ((a.den * a.den : Nat) : Int) =
             (a.num * a.num) * ((a.den * (a.den * 1) : Nat) : Int)
        simp
      exact lt_of_le_of_lt ((eqv_iff_le_and_le _ _).mp h2).1
        (lt_of_lt_of_le h1 ((eqv_iff_le_and_le _ _).mp (mul_one_eqv a)).1)
  | k + 3, _ => by
      have ih : a.pow (k + 2) < a := pow_lt_self ha0 ha1 (by omega)
      have h1 : a * a.pow (k + 2) < a * a := mul_lt_mul_of_pos_left ha0 ih
      have h2 : a * a < a * 1 := mul_lt_mul_of_pos_left ha0 ha1
      exact lt_trans h1 (lt_of_lt_of_le h2 ((eqv_iff_le_and_le _ _).mp (mul_one_eqv a)).1)

end RatQ

/-! ### Union Probability Maps on `RatQ` -/

/-- 2-way union probability `x + y - x * y`. -/
def unionProb2 (x y : RatQ) : RatQ := x + y - x * y

/-- Symmetric k-way independent union probability `1 - (1 - p)^k`. -/
def unionProbK (k : Nat) (p : RatQ) : RatQ := 1 - (1 - p).pow k

theorem one_sub_unionProb2_eqv (x y : RatQ) :
    RatQ.eqv (1 - unionProb2 x y) ((1 - x) * (1 - y)) := by
  show ((1 : Int) * (((x.den * y.den) * (x.den * y.den) : Nat) : Int) -
        ((x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x.den * y.den : Nat) : Int) -
         (x.num * y.num) * ((x.den * y.den : Nat) : Int)) * (1 : Int)) *
       (((1 * x.den) * (1 * y.den) : Nat) : Int) =
       (((1 : Int) * (x.den : Int) - x.num * (1 : Int)) *
        ((1 : Int) * (y.den : Int) - y.num * (1 : Int))) *
       ((1 * ((x.den * y.den) * (x.den * y.den)) : Nat) : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
  let dx : Int := x.den
  let dy : Int := y.den
  let xn : Int := x.num
  let yn : Int := y.num
  have h1 : dx * dy * (dx * dy) - ((xn * dy + yn * dx) * (dx * dy) - xn * yn * (dx * dy)) =
            (dx - xn) * (dy - yn) * (dx * dy) := by
    have hL : (dx - xn) * (dy - yn) = dx * dy - dx * yn - (xn * dy - xn * yn) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : dx * yn = yn * dx := Int.mul_comm dx yn
    have hbase : dx * dy - (xn * dy + yn * dx - xn * yn) = (dx - xn) * (dy - yn) := by
      rw [hL, hcomm]; omega
    calc
      dx * dy * (dx * dy) - ((xn * dy + yn * dx) * (dx * dy) - xn * yn * (dx * dy))
        = (dx * dy - (xn * dy + yn * dx - xn * yn)) * (dx * dy) := by
            rw [Int.sub_mul, Int.sub_mul]
      _ = (dx - xn) * (dy - yn) * (dx * dy) := by rw [hbase]
  show (dx * dy * (dx * dy) - ((xn * dy + yn * dx) * (dx * dy) - xn * yn * (dx * dy))) * (dx * dy) =
       (dx - xn) * (dy - yn) * (dx * dy * (dx * dy))
  rw [h1, Int.mul_assoc]

theorem unionProb2_comm_eqv (x y : RatQ) :
    RatQ.eqv (unionProb2 x y) (unionProb2 y x) := by
  have h1 := one_sub_unionProb2_eqv x y
  have h2 := one_sub_unionProb2_eqv y x
  have h3 := RatQ.mul_comm_eqv (1 - x) (1 - y)
  have h4 : RatQ.eqv (1 - unionProb2 x y) (1 - unionProb2 y x) :=
    RatQ.eqv_trans h1 (RatQ.eqv_trans h3 (RatQ.eqv_symm h2))
  have h5 : RatQ.eqv (1 - (1 - unionProb2 x y)) (1 - (1 - unionProb2 y x)) := by
    rw [RatQ.eqv_iff_le_and_le] at h4 ⊢
    exact ⟨RatQ.sub_le_sub (RatQ.le_refl 1) h4.2, RatQ.sub_le_sub (RatQ.le_refl 1) h4.1⟩
  exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.one_sub_one_sub_eqv _))
    (RatQ.eqv_trans h5 (RatQ.one_sub_one_sub_eqv _))

theorem unionProbK_two_eqv (p : RatQ) :
    RatQ.eqv (unionProbK 2 p) (2 * p - p * p) := by
  have h1 : RatQ.eqv (1 - unionProb2 p p) ((1 - p) * (1 - p)) :=
    one_sub_unionProb2_eqv p p
  have hpow : RatQ.eqv ((1 - p).pow 2) ((1 - p) * (1 - p)) := by
    show ((1 - p).num * ((1 - p).num * 1)) * (((1 - p).den * (1 - p).den : Nat) : Int) =
         ((1 - p).num * (1 - p).num) * (((1 - p).den * ((1 - p).den * 1) : Nat) : Int)
    simp
  have hsub : RatQ.eqv (unionProbK 2 p) (unionProb2 p p) := by
    have h' : RatQ.eqv ((1 - p).pow 2) (1 - unionProb2 p p) :=
      RatQ.eqv_trans hpow (RatQ.eqv_symm h1)
    rw [RatQ.eqv_iff_le_and_le] at h'
    have h'' : RatQ.eqv (1 - (1 - p).pow 2) (1 - (1 - unionProb2 p p)) := by
      rw [RatQ.eqv_iff_le_and_le]
      exact ⟨RatQ.sub_le_sub (RatQ.le_refl 1) h'.2, RatQ.sub_le_sub (RatQ.le_refl 1) h'.1⟩
    exact RatQ.eqv_trans h'' (RatQ.one_sub_one_sub_eqv _)
  have h2p : RatQ.eqv (p + p) (2 * p) := by
    show (p.num * (p.den : Int) + p.num * (p.den : Int)) * ((1 * p.den : Nat) : Int) =
         (2 * p.num) * ((p.den * p.den : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]
    have : (p.num * (p.den : Int) + p.num * (p.den : Int)) * (p.den : Int) =
           2 * p.num * ((p.den : Int) * (p.den : Int)) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
      omega
    exact this
  have hpp : RatQ.eqv (unionProb2 p p) (2 * p - p * p) := by
    rw [RatQ.eqv_iff_le_and_le] at h2p ⊢
    exact ⟨RatQ.sub_le_sub h2p.1 (RatQ.le_refl _), RatQ.sub_le_sub h2p.2 (RatQ.le_refl _)⟩
  exact RatQ.eqv_trans hsub hpp

theorem unionProbK_mono {k : Nat} {a b : RatQ}
    (hab : a ≤ b) (hb : b ≤ 1) :
    unionProbK k a ≤ unionProbK k b := by
  have h1b : (0 : RatQ) ≤ 1 - b := RatQ.sub_nonneg hb
  have hba : 1 - b ≤ 1 - a := RatQ.sub_le_sub (RatQ.le_refl 1) hab
  have hpow : (1 - b).pow k ≤ (1 - a).pow k := RatQ.pow_le_pow_of_le h1b hba k
  exact RatQ.sub_le_sub (RatQ.le_refl 1) hpow

theorem unionProbK_in_unit {k : Nat} {p : RatQ} (hp0 : (0 : RatQ) ≤ p) (hp1 : p ≤ 1) :
    (0 : RatQ) ≤ unionProbK k p ∧ unionProbK k p ≤ 1 := by
  have h1p0 : (0 : RatQ) ≤ 1 - p := RatQ.sub_nonneg hp1
  have h1p1 : 1 - p ≤ 1 := by
    have h := RatQ.sub_le_sub (RatQ.le_refl 1) hp0
    have hz : RatQ.eqv ((1 : RatQ) - 0) 1 := by decide
    exact RatQ.le_trans h ((RatQ.eqv_iff_le_and_le _ _).mp hz).1
  have hpow0 : (0 : RatQ) ≤ (1 - p).pow k := RatQ.pow_nonneg h1p0 k
  have hpow1 : (1 - p).pow k ≤ 1 := RatQ.pow_le_one h1p0 h1p1 k
  constructor
  · exact RatQ.sub_nonneg hpow1
  · have h := RatQ.sub_le_sub (RatQ.le_refl 1) hpow0
    have hz : RatQ.eqv ((1 : RatQ) - 0) 1 := by decide
    exact RatQ.le_trans h ((RatQ.eqv_iff_le_and_le _ _).mp hz).1

theorem unionProbK_gt_self {k : Nat} {p : RatQ} (hk : 2 ≤ k)
    (hp0 : (0 : RatQ) < p) (hp1 : p < 1) :
    p < unionProbK k p := by
  have h1p0 : (0 : RatQ) < 1 - p := RatQ.sub_pos hp1
  have h1p1 : 1 - p < 1 := by
    have h := RatQ.sub_lt_sub_of_le_of_lt (RatQ.le_refl 1) hp0
    have hz : RatQ.eqv ((1 : RatQ) - 0) 1 := by decide
    exact RatQ.lt_of_lt_of_le h ((RatQ.eqv_iff_le_and_le _ _).mp hz).1
  have hlt : (1 - p).pow k < 1 - p := RatQ.pow_lt_self h1p0 h1p1 hk
  have hsub : 1 - (1 - p) < 1 - (1 - p).pow k :=
    RatQ.sub_lt_sub_of_le_of_lt (RatQ.le_refl 1) hlt
  exact RatQ.lt_of_le_of_lt ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv p)).2 hsub

theorem unionProb2_ge_right {x y : RatQ} (hx : (0 : RatQ) ≤ x) (hy : y ≤ 1) :
    y ≤ unionProb2 x y := by
  have h1 : (1 - x) * (1 - y) ≤ 1 * (1 - y) := by
    have h1x : 1 - x ≤ 1 := by
      have h := RatQ.sub_le_sub (RatQ.le_refl 1) hx
      have hz : RatQ.eqv ((1 : RatQ) - 0) 1 := by decide
      exact RatQ.le_trans h ((RatQ.eqv_iff_le_and_le _ _).mp hz).1
    exact RatQ.mul_le_mul_of_nonneg_right (RatQ.sub_nonneg hy) h1x
  have h2 : 1 - unionProb2 x y ≤ 1 - y :=
    RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (one_sub_unionProb2_eqv x y)).1
      (RatQ.le_trans h1 ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_mul_eqv _)).1)
  have h3 : 1 - (1 - y) ≤ 1 - (1 - unionProb2 x y) :=
    RatQ.sub_le_sub (RatQ.le_refl 1) h2
  exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv y)).2
    (RatQ.le_trans h3 ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv _)).1)

theorem unionProb2_mono_left {x1 x2 y : RatQ} (hx : x1 ≤ x2) (hy : y ≤ 1) :
    unionProb2 x1 y ≤ unionProb2 x2 y := by
  have h1 : 1 - x2 ≤ 1 - x1 := RatQ.sub_le_sub (RatQ.le_refl 1) hx
  have h2 : (1 - x2) * (1 - y) ≤ (1 - x1) * (1 - y) :=
    RatQ.mul_le_mul_of_nonneg_right (RatQ.sub_nonneg hy) h1
  have h3 : 1 - unionProb2 x2 y ≤ 1 - unionProb2 x1 y :=
    RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (one_sub_unionProb2_eqv x2 y)).1
      (RatQ.le_trans h2 ((RatQ.eqv_iff_le_and_le _ _).mp (one_sub_unionProb2_eqv x1 y)).2)
  have h4 : 1 - (1 - unionProb2 x1 y) ≤ 1 - (1 - unionProb2 x2 y) :=
    RatQ.sub_le_sub (RatQ.le_refl 1) h3
  exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv _)).2
    (RatQ.le_trans h4 ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv _)).1)

theorem unionProb2_in_unit {x y : RatQ}
    (hx0 : (0 : RatQ) ≤ x) (hx1 : x ≤ 1) (hy0 : (0 : RatQ) ≤ y) (hy1 : y ≤ 1) :
    (0 : RatQ) ≤ unionProb2 x y ∧ unionProb2 x y ≤ 1 := by
  have hge := unionProb2_ge_right hx0 hy1
  have hprod : (0 : RatQ) ≤ (1 - x) * (1 - y) :=
    RatQ.mul_nonneg (RatQ.sub_nonneg hx1) (RatQ.sub_nonneg hy1)
  have h1 : (0 : RatQ) ≤ 1 - unionProb2 x y :=
    RatQ.le_trans hprod ((RatQ.eqv_iff_le_and_le _ _).mp (one_sub_unionProb2_eqv x y)).2
  have hle : unionProb2 x y ≤ 1 := by
    have hsub : 1 - (1 - unionProb2 x y) ≤ 1 - 0 := RatQ.sub_le_sub (RatQ.le_refl 1) h1
    have hz : RatQ.eqv ((1 : RatQ) - 0) 1 := by decide
    exact RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp (RatQ.one_sub_one_sub_eqv _)).2
      (RatQ.le_trans hsub ((RatQ.eqv_iff_le_and_le _ _).mp hz).1)
  exact ⟨RatQ.le_trans hy0 hge, hle⟩

/-! ## Section 2: Finite Union-Closed Families (`UnionClosedFamily`) -/

/-- A finite union-closed family of subsets of `{0, ..., n - 1}`, represented by `Nat` bitmasks
    `< 2 ^ n` with distinct sets, non-empty family, at least one non-empty set, and closure
    under bitwise union (`|||`). -/
structure UnionClosedFamily (n : Nat) where
  sets : List Nat
  lt_pow : ∀ S ∈ sets, S < 2 ^ n
  nodup : sets.Nodup
  nonempty : sets ≠ []
  hasNonEmptySet : ∃ S ∈ sets, S ≠ 0
  union_closed : ∀ A ∈ sets, ∀ B ∈ sets, (A ||| B) ∈ sets

theorem UnionClosedFamily.length_pos {n : Nat} (F : UnionClosedFamily n) :
    0 < F.sets.length := by
  cases h : F.sets with
  | nil => exact absurd h F.nonempty
  | cons _ _ => simp

/-- Number of sets in `F` containing element `i`. -/
def elemCount {n : Nat} (F : UnionClosedFamily n) (i : Fin n) : Nat :=
  (F.sets.filter (fun S => Nat.testBit S i.val)).length

/-- Exact rational frequency `count(i ∈ S) / |F|` of element `i` in `F`. -/
def elemFreq {n : Nat} (F : UnionClosedFamily n) (i : Fin n) : RatQ :=
  ⟨(elemCount F i : Int), F.sets.length, F.length_pos⟩

/-- Every element in `F` has frequency at most `c`. -/
def maxFreqLe {n : Nat} (F : UnionClosedFamily n) (c : RatQ) : Prop :=
  ∀ i : Fin n, elemFreq F i ≤ c

theorem elemFreq_nonneg {n : Nat} (F : UnionClosedFamily n) (i : Fin n) :
    (0 : RatQ) ≤ elemFreq F i := by
  rw [RatQ.nonneg_iff_num_nonneg]
  exact Int.natCast_nonneg _

theorem elemFreq_le_one {n : Nat} (F : UnionClosedFamily n) (i : Fin n) :
    elemFreq F i ≤ 1 := by
  rw [RatQ.le_one_iff]
  have hle : elemCount F i ≤ F.sets.length := List.length_filter_le _ _
  exact Int.ofNat_le.mpr hle

/-- Every non-zero bitmask `< 2 ^ n` has at least one set bit `< n`. -/
theorem exists_elem_in_nonzero_mask :
    ∀ {n S : Nat}, S < 2 ^ n → S ≠ 0 → ∃ i : Fin n, Nat.testBit S i.val = true
  | 0, S, hlt, hne => by
      have : S = 0 := by omega
      exact absurd this hne
  | n + 1, S, hlt, hne => by
      by_cases hodd : S % 2 = 1
      · refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
        rw [Nat.testBit_zero]
        simp [hodd]
      · have hdiv_ne : S / 2 ≠ 0 := by omega
        have hdiv_lt : S / 2 < 2 ^ n := by
          have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        obtain ⟨i, hi⟩ := exists_elem_in_nonzero_mask hdiv_lt hdiv_ne
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
        rw [Nat.testBit_succ]
        exact hi

/-- A singleton union-closed family `{S}` with `S ≠ 0` contains an element of frequency `1`. -/
theorem singleton_family_has_freq_one {n : Nat} (F : UnionClosedFamily n)
    (hlen : F.sets.length = 1) :
    ∃ i : Fin n, RatQ.eqv (elemFreq F i) 1 := by
  cases hsets : F.sets with
  | nil => exact absurd hsets F.nonempty
  | cons S rest =>
      have hrest : rest = [] := by
        rw [hsets] at hlen
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hrest
      obtain ⟨S', hmem, hne⟩ := F.hasNonEmptySet
      rw [hsets] at hmem
      have hEq : S' = S := by simpa using hmem
      subst hEq
      have hlt : S' < 2 ^ n := F.lt_pow S' (by rw [hsets]; simp)
      obtain ⟨i, hi⟩ := exists_elem_in_nonzero_mask hlt hne
      refine ⟨i, ?_⟩
      show (elemCount F i : Int) * 1 = 1 * (F.sets.length : Int)
      unfold elemCount
      rw [hsets]
      simp [hi]

/-- Concrete 4-set union-closed family `{∅, {0}, {1}, {0,1}}` on `n = 2`. -/
def exampleFamily2 : UnionClosedFamily 2 where
  sets := [0, 1, 2, 3]
  lt_pow := by decide
  nodup := by decide
  nonempty := by decide
  hasNonEmptySet := ⟨1, by decide, by decide⟩
  union_closed := by decide

/-! ## Section 3: Piecewise-Linear Binary Entropy Envelopes (`hLo`, `hHi`) -/

/-- Uniform grid denominator `M = 1000` (`N = 500` subintervals of width `1/1000` on `[0, 1/2]`). -/
def gridM : Nat := 1000
def gridN : Nat := 500
def gridScale : Nat := 10000000

/-- Lower binary entropy knots `L[j] = ⌊10^7 · h(j / 1000)⌋ - 1` (`L[0] = 0`) for `j = 0..499`,
    packed in 20 blocks of 25 for fast O(1)-depth kernel lookup. -/
private def hLoBlocks : List (List Nat) := [
  [0, 114076, 208139, 294639, 376222, 454145, 529149, 601723, 672214, 740882, 807930, 873518, 937778, 1000819, 1062735, 1123606, 1183499, 1242475, 1300587, 1357883, 1414404, 1470189, 1525272, 1579684, 1633454],
  [1686608, 1739170, 1791162, 1842604, 1893517, 1943917, 1993821, 2043245, 2092203, 2140709, 2188776, 2236415, 2283639, 2330457, 2376881, 2422920, 2468584, 2513880, 2558818, 2603405, 2647649, 2691557, 2735137, 2778394, 2821336],
  [2863968, 2906296, 2948327, 2990064, 3031514, 3072682, 3113572, 3154189, 3194538, 3234623, 3274448, 3314017, 3353334, 3392403, 3431228, 3469811, 3508158, 3546270, 3584152, 3621806, 3659235, 3696443, 3733432, 3770205, 3806765],
  [3843114, 3879255, 3915191, 3950924, 3986456, 4021790, 4056928, 4091873, 4126625, 4161188, 4195563, 4229753, 4263760, 4297585, 4331230, 4364697, 4397988, 4431104, 4464048, 4496821, 4529424, 4561860, 4594129, 4626233, 4658175],
  [4689954, 4721574, 4753034, 4784337, 4815484, 4846476, 4877314, 4908001, 4938536, 4968921, 4999158, 5029248, 5059191, 5088989, 5118644, 5148155, 5177525, 5206754, 5235843, 5264794, 5293607, 5322284, 5350825, 5379231, 5407503],
  [5435643, 5463651, 5491527, 5519274, 5546891, 5574380, 5601742, 5628976, 5656085, 5683069, 5709928, 5736664, 5763277, 5789768, 5816137, 5842387, 5868516, 5894526, 5920418, 5946192, 5971849, 5997390, 6022815, 6048124, 6073320],
  [6098402, 6123370, 6148226, 6172970, 6197603, 6222125, 6246537, 6270839, 6295032, 6319117, 6343094, 6366964, 6390726, 6414383, 6437934, 6461379, 6484720, 6507957, 6531090, 6554119, 6577046, 6599871, 6622594, 6645216, 6667736],
  [6690157, 6712477, 6734698, 6756820, 6778844, 6800769, 6822596, 6844327, 6865960, 6887497, 6908937, 6930282, 6951532, 6972687, 6993747, 7014713, 7035586, 7056365, 7077051, 7097644, 7118145, 7138554, 7158872, 7179099, 7199234],
  [7219279, 7239234, 7259100, 7278875, 7298562, 7318159, 7337668, 7357089, 7376422, 7395668, 7414826, 7433897, 7452882, 7471780, 7490592, 7509318, 7527959, 7546515, 7564986, 7583372, 7601674, 7619891, 7638025, 7656076, 7674043],
  [7691927, 7709728, 7727447, 7745084, 7762639, 7780112, 7797503, 7814813, 7832043, 7849191, 7866260, 7883248, 7900155, 7916984, 7933732, 7950401, 7966991, 7983503, 7999935, 8016290, 8032565, 8048763, 8064884, 8080926, 8096892],
  [8112780, 8128591, 8144325, 8159983, 8175565, 8191070, 8206500, 8221854, 8237132, 8252335, 8267462, 8282515, 8297493, 8312396, 8327225, 8341979, 8356660, 8371267, 8385799, 8400259, 8414645, 8428958, 8443197, 8457364, 8471459],
  [8485480, 8499430, 8513307, 8527112, 8540845, 8554507, 8568097, 8581615, 8595062, 8608439, 8621744, 8634978, 8648142, 8661235, 8674258, 8687211, 8700094, 8712906, 8725649, 8738323, 8750926, 8763461, 8775926, 8788322, 8800649],
  [8812907, 8825097, 8837218, 8849271, 8861255, 8873171, 8885019, 8896799, 8908511, 8920156, 8931733, 8943243, 8954685, 8966060, 8977368, 8988609, 8999783, 9010890, 9021931, 9032905, 9043813, 9054655, 9065430, 9076139, 9086782],
  [9097360, 9107871, 9118317, 9128698, 9139013, 9149262, 9159447, 9169566, 9179620, 9189609, 9199533, 9209393, 9219188, 9228918, 9238584, 9248186, 9257723, 9267196, 9276605, 9285949, 9295230, 9304447, 9313601, 9322690, 9331716],
  [9340679, 9349578, 9358414, 9367187, 9375896, 9384542, 9393126, 9401646, 9410104, 9418498, 9426830, 9435100, 9443307, 9451451, 9459533, 9467553, 9475510, 9483406, 9491239, 9499010, 9506719, 9514367, 9521952, 9529476, 9536938],
  [9544339, 9551677, 9558955, 9566171, 9573325, 9580419, 9587451, 9594422, 9601332, 9608180, 9614968, 9621695, 9628361, 9634966, 9641510, 9647994, 9654417, 9660779, 9667081, 9673323, 9679504, 9685625, 9691685, 9697685, 9703625],
  [9709504, 9715324, 9721084, 9726783, 9732423, 9738002, 9743522, 9748982, 9754382, 9759722, 9765003, 9770224, 9775386, 9780488, 9785530, 9790513, 9795437, 9800301, 9805106, 9809851, 9814537, 9819164, 9823732, 9828241, 9832691],
  [9837081, 9841413, 9845685, 9849899, 9854053, 9858149, 9862186, 9866164, 9870083, 9873943, 9877745, 9881488, 9885172, 9888798, 9892365, 9895874, 9899324, 9902715, 9906048, 9909323, 9912539, 9915696, 9918795, 9921836, 9924819],
  [9927743, 9930609, 9933417, 9936166, 9938857, 9941490, 9944065, 9946582, 9949040, 9951441, 9953783, 9956067, 9958293, 9960461, 9962571, 9964624, 9966618, 9968554, 9970432, 9972252, 9974014, 9975719, 9977365, 9978954, 9980484],
  [9981957, 9983372, 9984729, 9986029, 9987270, 9988454, 9989580, 9990648, 9991658, 9992611, 9993505, 9994342, 9995122, 9995843, 9996507, 9997113, 9997661, 9998152, 9998585, 9998960, 9999277, 9999537, 9999739, 9999883, 9999970]
]

/-- Upper binary entropy knots `U[j]` with rigorous curvature padding
    `δ_{j-1} = (Δ² / (8 ln 2)) · (1/t_{j-1} + 1/(1 - t_{j-1}))` (`U[0] = U[1] ≥ h(1/1000) + δ₁`). -/
private def hHiBlocks : List (List Nat) := [
  [115884, 115884, 209947, 295546, 376828, 454601, 529515, 602028, 672476, 741113, 808135, 873703, 937946, 1000974, 1062879, 1123739, 1183624, 1242592, 1300698, 1357988, 1414504, 1470284, 1525363, 1579771, 1633537],
  [1686688, 1739247, 1791236, 1842676, 1893586, 1943984, 1993886, 2043308, 2092264, 2140769, 2188834, 2236472, 2283694, 2330511, 2376934, 2422972, 2468634, 2513929, 2558865, 2603452, 2647695, 2691602, 2735181, 2778438, 2821378],
  [2864010, 2906337, 2948367, 2990104, 3031553, 3072720, 3113610, 3154227, 3194575, 3234659, 3274483, 3314052, 3353368, 3392437, 3431261, 3469844, 3508190, 3546302, 3584184, 3621837, 3659266, 3696473, 3733462, 3770235, 3806794],
  [3843143, 3879284, 3915220, 3950952, 3986484, 4021818, 4056956, 4091900, 4126652, 4161215, 4195590, 4229780, 4263786, 4297610, 4331255, 4364722, 4398013, 4431129, 4464072, 4496845, 4529448, 4561884, 4594153, 4626257, 4658198],
  [4689978, 4721597, 4753057, 4784360, 4815506, 4846498, 4877337, 4908023, 4938558, 4968943, 4999180, 5029269, 5059212, 5089010, 5118665, 5148176, 5177545, 5206774, 5235864, 5264814, 5293627, 5322304, 5350845, 5379251, 5407523],
  [5435663, 5463670, 5491547, 5519293, 5546911, 5574399, 5601761, 5628995, 5656104, 5683087, 5709947, 5736682, 5763295, 5789786, 5816156, 5842405, 5868534, 5894544, 5920436, 5946210, 5971867, 5997407, 6022832, 6048142, 6073337],
  [6098419, 6123387, 6148243, 6172987, 6197620, 6222142, 6246554, 6270856, 6295049, 6319134, 6343111, 6366980, 6390743, 6414399, 6437950, 6461395, 6484736, 6507973, 6531106, 6554135, 6577062, 6599887, 6622610, 6645231, 6667752],
  [6690172, 6712493, 6734714, 6756836, 6778859, 6800784, 6822612, 6844342, 6865975, 6887512, 6908952, 6930297, 6951547, 6972702, 6993762, 7014728, 7035600, 7056379, 7077065, 7097659, 7118160, 7138569, 7158887, 7179113, 7199249],
  [7219294, 7239249, 7259114, 7278889, 7298576, 7318173, 7337682, 7357103, 7376436, 7395682, 7414840, 7433911, 7452895, 7471794, 7490606, 7509332, 7527973, 7546528, 7564999, 7583385, 7601687, 7619905, 7638039, 7656089, 7674056],
  [7691940, 7709742, 7727460, 7745097, 7762652, 7780125, 7797516, 7814827, 7832056, 7849205, 7866273, 7883261, 7900168, 7916996, 7933745, 7950414, 7967004, 7983516, 7999948, 8016302, 8032578, 8048776, 8064896, 8080939, 8096904],
  [8112792, 8128604, 8144338, 8159996, 8175577, 8191083, 8206512, 8221866, 8237144, 8252347, 8267475, 8282527, 8297505, 8312408, 8327237, 8341992, 8356672, 8371279, 8385812, 8400271, 8414657, 8428970, 8443210, 8457376, 8471471],
  [8485492, 8499442, 8513319, 8527124, 8540857, 8554519, 8568108, 8581627, 8595074, 8608450, 8621756, 8634990, 8648154, 8661247, 8674270, 8687223, 8700105, 8712918, 8725661, 8738334, 8750938, 8763472, 8775938, 8788334, 8800661],
  [8812919, 8825109, 8837230, 8849282, 8861267, 8873183, 8885031, 8896811, 8908523, 8920168, 8931745, 8943254, 8954696, 8966071, 8977379, 8988620, 8999794, 9010902, 9021942, 9032917, 9043824, 9054666, 9065441, 9076150, 9086794],
  [9097371, 9107883, 9118328, 9128709, 9139024, 9149273, 9159458, 9169577, 9179631, 9189620, 9199545, 9209404, 9219199, 9228929, 9238595, 9248197, 9257734, 9267207, 9276616, 9285960, 9295241, 9304458, 9313612, 9322701, 9331727],
  [9340690, 9349589, 9358425, 9367198, 9375907, 9384553, 9393137, 9401657, 9410114, 9418509, 9426841, 9435111, 9443318, 9451462, 9459544, 9467564, 9475521, 9483417, 9491250, 9499021, 9506730, 9514377, 9521963, 9529487, 9536949],
  [9544349, 9551688, 9558966, 9566181, 9573336, 9580429, 9587461, 9594432, 9601342, 9608191, 9614979, 9621705, 9628371, 9634977, 9641521, 9648005, 9654428, 9660790, 9667092, 9673333, 9679514, 9685635, 9691695, 9697695, 9703635],
  [9709515, 9715335, 9721094, 9726794, 9732433, 9738013, 9743532, 9748992, 9754392, 9759733, 9765014, 9770235, 9775396, 9780498, 9785541, 9790524, 9795447, 9800311, 9805116, 9809862, 9814548, 9819175, 9823743, 9828251, 9832701],
  [9837092, 9841423, 9845695, 9849909, 9854064, 9858159, 9862196, 9866174, 9870093, 9873954, 9877755, 9881498, 9885183, 9888808, 9892376, 9895884, 9899334, 9902725, 9906058, 9909333, 9912549, 9915706, 9918806, 9921847, 9924829],
  [9927753, 9930619, 9933427, 9936176, 9938868, 9941500, 9944075, 9946592, 9949050, 9951451, 9953793, 9956077, 9958304, 9960472, 9962582, 9964634, 9966628, 9968564, 9970442, 9972262, 9974025, 9975729, 9977375, 9978964, 9980495],
  [9981968, 9983382, 9984740, 9986039, 9987280, 9988464, 9989590, 9990658, 9991668, 9992621, 9993516, 9994353, 9995132, 9995853, 9996517, 9997123, 9997671, 9998162, 9998595, 9998970, 9999287, 9999547, 9999749, 9999893, 9999980]
]

private def lookupBlock (blocks : List (List Nat)) (fallback : Nat) (j : Nat) : Nat :=
  match blocks[j / 25]? with
  | some blk =>
      match blk[j % 25]? with
      | some v => v
      | none => fallback
  | none => fallback

/-- Lower entropy table `hLoTable j` (scaled by `10^7`), clamped to `9999999` for `j ≥ 500`. -/
def hLoTable (j : Nat) : Nat :=
  if j < 500 then lookupBlock hLoBlocks 9999999 j else 9999999

/-- Upper entropy table `hHiTable j` (scaled by `10^7`), clamped to `10000009` for `j ≥ 500`. -/
def hHiTable (j : Nat) : Nat :=
  if j < 500 then lookupBlock hHiBlocks 10000009 j else 10000009

/-- Structurally recursive binary-tree range checker (`depth = d`, covers `[lo, lo + 2^d)`). -/
private def checkPow2 (P : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => P lo
  | d + 1 => checkPow2 P lo d && checkPow2 P (lo + 2 ^ d) d

private theorem checkPow2_sound (P : Nat → Bool) :
    ∀ d lo, checkPow2 P lo d = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true
  | 0, lo, hchk, k, hlo, hhi => by
      have hk : k = lo := by omega
      subst hk; exact hchk
  | d + 1, lo, hchk, k, hlo, hhi => by
      simp only [checkPow2, Bool.and_eq_true] at hchk
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ]; omega
      by_cases hlt : k < lo + 2 ^ d
      · exact checkPow2_sound P d lo hchk.1 k hlo hlt
      · exact checkPow2_sound P d (lo + 2 ^ d) hchk.2 k (by omega) (by omega)

private theorem hLoTable_step_mono_lt :
    checkPow2 (fun k => decide (hLoTable k ≤ hLoTable (k + 1))) 0 9 = true := rfl
private theorem hHiTable_step_mono_lt :
    checkPow2 (fun k => decide (hHiTable k ≤ hHiTable (k + 1))) 0 9 = true := rfl
private theorem hLo_le_hHi_lt :
    checkPow2 (fun k => decide (hLoTable k ≤ hHiTable k)) 0 9 = true := rfl

private theorem step_mono_to_mono {f : Nat → Nat} (hstep : ∀ k, f k ≤ f (k + 1)) :
    ∀ {i j : Nat}, i ≤ j → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (hstep m)

theorem hLoTable_mono : ∀ {i j : Nat}, i ≤ j → hLoTable i ≤ hLoTable j := by
  apply step_mono_to_mono
  intro k
  by_cases hk : k < 500
  · exact of_decide_eq_true
      (checkPow2_sound _ 9 0 hLoTable_step_mono_lt k (Nat.zero_le k) (by omega))
  · have hk1 : ¬ (k + 1 < 500) := by omega
    simp [hLoTable, hk, hk1]

theorem hHiTable_mono : ∀ {i j : Nat}, i ≤ j → hHiTable i ≤ hHiTable j := by
  apply step_mono_to_mono
  intro k
  by_cases hk : k < 500
  · exact of_decide_eq_true
      (checkPow2_sound _ 9 0 hHiTable_step_mono_lt k (Nat.zero_le k) (by omega))
  · have hk1 : ¬ (k + 1 < 500) := by omega
    simp [hHiTable, hk, hk1]

theorem hLoTable_le_hHiTable (k : Nat) : hLoTable k ≤ hHiTable k := by
  by_cases hk : k < 500
  · exact of_decide_eq_true
      (checkPow2_sound _ 9 0 hLo_le_hHi_lt k (Nat.zero_le k) (by omega))
  · simp [hLoTable, hHiTable, hk]

/-- Fold `p ∈ [0, 1]` by symmetry `p ↦ min(p, 1 - p)` into `[0, 1/2]`. -/
def foldHalf (p : RatQ) : RatQ :=
  RatQ.min p (1 - p)

/-- Piecewise-linear interpolation of `table` on `[0, 1/2]` with grid step `1 / gridM`,
    returning `0` on `(-∞, 0]` and `table gridN / gridScale` on `[1/2, ∞)`. -/
def pwLinear (table : Nat → Nat) (q : RatQ) : RatQ :=
  if q.num ≤ 0 then
    RatQ.zero
  else if RatQ.half.leB q then
    ⟨(table gridN : Int), gridScale, by decide⟩
  else
    let a : Nat := q.num.toNat
    let b : Nat := q.den
    let m : Nat := gridM * a
    let k : Nat := m / b
    let r : Nat := m % b
    ⟨(((b - r) * table k + r * table (k + 1) : Nat) : Int), gridScale * b,
     Nat.mul_pos (by decide) q.den_pos⟩

/-- Computable exact rational lower envelope for binary entropy `h(p)`. -/
def hLo (p : RatQ) : RatQ :=
  pwLinear hLoTable (foldHalf p)

/-- Computable exact rational upper envelope for binary entropy `h(p)`. -/
def hHi (p : RatQ) : RatQ :=
  pwLinear hHiTable (foldHalf p)

theorem pwLinear_nonneg (table : Nat → Nat) (q : RatQ) : (0 : RatQ) ≤ pwLinear table q := by
  unfold pwLinear
  split
  · exact RatQ.le_refl _
  · split
    · rw [RatQ.nonneg_iff_num_nonneg]; exact Int.natCast_nonneg _
    · rw [RatQ.nonneg_iff_num_nonneg]; exact Int.natCast_nonneg _

theorem pwLinear_le_top {table : Nat → Nat}
    (hmono : ∀ {i j : Nat}, i ≤ j → table i ≤ table j) (q : RatQ) :
    pwLinear table q ≤ ⟨(table gridN : Int), gridScale, by decide⟩ := by
  unfold pwLinear
  split
  · show (0 : Int) * (gridScale : Int) ≤ (table gridN : Int) * 1
    rw [Int.zero_mul, Int.mul_one]
    exact Int.natCast_nonneg _
  · rename_i hpos
    split
    · exact RatQ.le_refl _
    · rename_i hlt
      have hnot : ¬ (RatQ.half ≤ q) := by
        intro hle; exact hlt ((RatQ.le_iff_leB _ _).mp hle)
      have h2q : 2 * q.num < (q.den : Int) := by
        have h' : ¬ ((q.den : Int) ≤ 2 * q.num) := fun h => hnot ((RatQ.half_le_iff q).mpr h)
        omega
      have ha_lt : 2 * q.num.toNat < q.den := by omega
      have hm_lt : gridM * q.num.toNat < q.den * gridN := by
        show 1000 * q.num.toNat < q.den * 500
        omega
      have hk_lt : (gridM * q.num.toNat) / q.den < gridN :=
        Nat.div_lt_of_lt_mul hm_lt
      let b := q.den
      let m := gridM * q.num.toNat
      let k := m / b
      let r := m % b
      have hr_lt : r < b := Nat.mod_lt m q.den_pos
      have hvk : table k ≤ table gridN := hmono (Nat.le_of_lt hk_lt)
      have hvk1 : table (k + 1) ≤ table gridN := hmono hk_lt
      have hnat : (b - r) * table k + r * table (k + 1) ≤ b * table gridN := by
        calc
          (b - r) * table k + r * table (k + 1)
            ≤ (b - r) * table gridN + r * table gridN :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hvk) (Nat.mul_le_mul_left _ hvk1)
          _ = ((b - r) + r) * table gridN := (Nat.add_mul _ _ _).symm
          _ = b * table gridN := by rw [Nat.sub_add_cancel (Nat.le_of_lt hr_lt)]
      show (((b - r) * table k + r * table (k + 1) : Nat) : Int) * (gridScale : Int) ≤
           (table gridN : Int) * ((gridScale * b : Nat) : Int)
      have hR : (table gridN : Int) * ((gridScale * b : Nat) : Int) =
                ((b * table gridN : Nat) : Int) * (gridScale : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
      rw [hR]
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hnat) (Int.natCast_nonneg _)

/-- Key theorem: `pwLinear table` is globally monotone on `RatQ` whenever `table` is monotone. -/
theorem pwLinear_mono {table : Nat → Nat}
    (hmono : ∀ {i j : Nat}, i ≤ j → table i ≤ table j)
    {x y : RatQ} (hxy : x ≤ y) :
    pwLinear table x ≤ pwLinear table y := by
  by_cases hx0 : x.num ≤ 0
  · have hpx : pwLinear table x = RatQ.zero := by simp [pwLinear, hx0]
    rw [hpx]
    exact pwLinear_nonneg table y
  · have hy0 : ¬ (y.num ≤ 0) := by
      have hpos : (0 : RatQ) < x := (RatQ.pos_iff_num_pos x).mpr (by omega)
      have hypos : (0 : RatQ) < y := RatQ.lt_of_lt_of_le hpos hxy
      have := (RatQ.pos_iff_num_pos y).mp hypos
      omega
    by_cases hyh : RatQ.half.leB y = true
    · have hpy : pwLinear table y = ⟨(table gridN : Int), gridScale, by decide⟩ := by
        simp [pwLinear, hy0, hyh]
      rw [hpy]
      exact pwLinear_le_top hmono x
    · have hxh : RatQ.half.leB x ≠ true := by
        intro hxht
        have h1 : RatQ.half ≤ x := (RatQ.le_iff_leB _ _).mpr hxht
        have h2 : RatQ.half ≤ y := RatQ.le_trans h1 hxy
        exact hyh ((RatQ.le_iff_leB _ _).mp h2)
      have hxh_f : RatQ.half.leB x = false := Bool.eq_false_iff.mpr hxh
      have hyh_f : RatQ.half.leB y = false := Bool.eq_false_iff.mpr hyh
      simp only [pwLinear, hx0, hy0, hxh_f, hyh_f, ↓reduceIte, Bool.false_eq_true]
      let a1 := x.num.toNat
      let b1 := x.den
      let m1 := gridM * a1
      let k1 := m1 / b1
      let r1 := m1 % b1
      let a2 := y.num.toNat
      let b2 := y.den
      let m2 := gridM * a2
      let k2 := m2 / b2
      let r2 := m2 % b2
      have hdiv1 : k1 * b1 + r1 = m1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m1 b1
      have hdiv2 : k2 * b2 + r2 = m2 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m2 b2
      have hr1_lt : r1 < b1 := Nat.mod_lt m1 x.den_pos
      have hr2_lt : r2 < b2 := Nat.mod_lt m2 y.den_pos
      have ha1_eq : (a1 : Int) = x.num := by omega
      have ha2_eq : (a2 : Int) = y.num := by omega
      have hcross_nat : a1 * b2 ≤ a2 * b1 := by
        have h' : (a1 : Int) * (b2 : Int) ≤ (a2 : Int) * (b1 : Int) := by
          rw [ha1_eq, ha2_eq]; exact hxy
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h')
      have hm_cross : m1 * b2 ≤ m2 * b1 := by
        calc
          m1 * b2 = gridM * (a1 * b2) := by rw [Nat.mul_assoc]
          _ ≤ gridM * (a2 * b1) := Nat.mul_le_mul_left gridM hcross_nat
          _ = m2 * b1 := by rw [← Nat.mul_assoc]
      have hk_le : k1 ≤ k2 := by
        by_cases hle : k1 ≤ k2
        · exact hle
        · have hgt : k2 + 1 ≤ k1 := by omega
          have h1 : m2 * b1 < (k2 + 1) * b2 * b1 := by
            have hm2_lt : m2 < (k2 + 1) * b2 := by
              rw [← hdiv2, Nat.add_mul, Nat.one_mul]; omega
            exact Nat.mul_lt_mul_of_pos_right hm2_lt x.den_pos
          have h2 : (k2 + 1) * b2 * b1 ≤ m1 * b2 := by
            have : (k2 + 1) * b1 * b2 ≤ (k1 * b1 + r1) * b2 :=
              Nat.mul_le_mul_right b2 (Nat.le_trans (Nat.mul_le_mul_right b1 hgt) (Nat.le_add_right _ _))
            rw [hdiv1] at this
            simpa [Nat.mul_assoc, Nat.mul_comm b2 b1] using this
          omega
      have hnat_goal : ((b1 - r1) * table k1 + r1 * table (k1 + 1)) * b2 ≤
                       ((b2 - r2) * table k2 + r2 * table (k2 + 1)) * b1 := by
        by_cases hkeq : k1 = k2
        · rw [← hkeq]
          have hr_cross : r1 * b2 ≤ r2 * b1 := by
            have h1 : (k1 * b1 + r1) * b2 ≤ (k1 * b2 + r2) * b1 := by
              rw [hdiv1, hkeq, hdiv2]; exact hm_cross
            rw [Nat.add_mul, Nat.add_mul] at h1
            have hsame : k1 * b1 * b2 = k1 * b2 * b1 := by ac_rfl
            omega
          have hstep : table k1 ≤ table (k1 + 1) := hmono (Nat.le_succ k1)
          let d := table (k1 + 1) - table k1
          have hV1 : table (k1 + 1) = table k1 + d := (Nat.add_sub_of_le hstep).symm
          have hL : (b1 - r1) * table k1 + r1 * table (k1 + 1) = b1 * table k1 + r1 * d := by
            rw [hV1, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul,
                Nat.sub_add_cancel (Nat.le_of_lt hr1_lt)]
          have hR : (b2 - r2) * table k1 + r2 * table (k1 + 1) = b2 * table k1 + r2 * d := by
            rw [hV1, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul,
                Nat.sub_add_cancel (Nat.le_of_lt hr2_lt)]
          rw [hL, hR, Nat.add_mul, Nat.add_mul]
          have hsame : b1 * table k1 * b2 = b2 * table k1 * b1 := by ac_rfl
          have hd_le : r1 * d * b2 ≤ r2 * d * b1 := by
            have h' := Nat.mul_le_mul_right d hr_cross
            have hL2 : r1 * d * b2 = r1 * b2 * d := by ac_rfl
            have hR2 : r2 * d * b1 = r2 * b1 * d := by ac_rfl
            rw [hL2, hR2]
            exact h'
          omega
        · have hk_lt : k1 + 1 ≤ k2 := by omega
          have hL_le : (b1 - r1) * table k1 + r1 * table (k1 + 1) ≤ b1 * table (k1 + 1) := by
            calc
              (b1 - r1) * table k1 + r1 * table (k1 + 1)
                ≤ (b1 - r1) * table (k1 + 1) + r1 * table (k1 + 1) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmono (Nat.le_succ k1))) _
              _ = ((b1 - r1) + r1) * table (k1 + 1) := (Nat.add_mul _ _ _).symm
              _ = b1 * table (k1 + 1) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hr1_lt)]
          have hR_ge : b2 * table k2 ≤ (b2 - r2) * table k2 + r2 * table (k2 + 1) := by
            calc
              b2 * table k2
                = ((b2 - r2) + r2) * table k2 := by rw [Nat.sub_add_cancel (Nat.le_of_lt hr2_lt)]
              _ = (b2 - r2) * table k2 + r2 * table k2 := Nat.add_mul _ _ _
              _ ≤ (b2 - r2) * table k2 + r2 * table (k2 + 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ (hmono (Nat.le_succ k2))) _
          have hmid : b1 * table (k1 + 1) * b2 ≤ b2 * table k2 * b1 := by
            have hV := hmono hk_lt
            have h' := Nat.mul_le_mul_left (b1 * b2) hV
            have hL2 : b1 * table (k1 + 1) * b2 = b1 * b2 * table (k1 + 1) := by ac_rfl
            have hR2 : b2 * table k2 * b1 = b1 * b2 * table k2 := by ac_rfl
            rw [hL2, hR2]; exact h'
          exact Nat.le_trans (Nat.mul_le_mul_right b2 hL_le)
            (Nat.le_trans hmid (Nat.mul_le_mul_right b1 hR_ge))
      show (((b1 - r1) * table k1 + r1 * table (k1 + 1) : Nat) : Int) * ((gridScale * b2 : Nat) : Int) ≤
           (((b2 - r2) * table k2 + r2 * table (k2 + 1) : Nat) : Int) * ((gridScale * b1 : Nat) : Int)
      have hL : (((b1 - r1) * table k1 + r1 * table (k1 + 1) : Nat) : Int) * ((gridScale * b2 : Nat) : Int) =
                ((((b1 - r1) * table k1 + r1 * table (k1 + 1)) * b2 : Nat) : Int) * (gridScale : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
      have hR : (((b2 - r2) * table k2 + r2 * table (k2 + 1) : Nat) : Int) * ((gridScale * b1 : Nat) : Int) =
                ((((b2 - r2) * table k2 + r2 * table (k2 + 1)) * b1 : Nat) : Int) * (gridScale : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hnat_goal) (Int.natCast_nonneg _)

theorem foldHalf_eqv_self {p : RatQ} (hp : p ≤ RatQ.half) :
    RatQ.eqv (foldHalf p) p := by
  have h1p : p ≤ 1 - p := by
    rw [RatQ.le_half_iff] at hp
    show p.num * ((1 * p.den : Nat) : Int) ≤ ((1 : Int) * (p.den : Int) - p.num * (1 : Int)) * (p.den : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (RatQ.den_nonneg_int p)
  rw [RatQ.eqv_iff_le_and_le]
  exact ⟨RatQ.min_le_left p (1 - p), RatQ.le_min (RatQ.le_refl p) h1p⟩

theorem foldHalf_eqv_one_sub {p : RatQ} (hp : RatQ.half ≤ p) :
    RatQ.eqv (foldHalf p) (1 - p) := by
  have h1p : 1 - p ≤ p := by
    rw [RatQ.half_le_iff] at hp
    show ((1 : Int) * (p.den : Int) - p.num * (1 : Int)) * (p.den : Int) ≤ p.num * ((1 * p.den : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (RatQ.den_nonneg_int p)
  rw [RatQ.eqv_iff_le_and_le]
  exact ⟨RatQ.min_le_right p (1 - p), RatQ.le_min h1p (RatQ.le_refl (1 - p))⟩

theorem foldHalf_symm (p : RatQ) : RatQ.eqv (foldHalf (1 - p)) (foldHalf p) := by
  unfold foldHalf
  have h1 := RatQ.one_sub_one_sub_eqv p
  rw [RatQ.eqv_iff_le_and_le] at h1
  have h2 : RatQ.eqv (RatQ.min (1 - p) (1 - (1 - p))) (RatQ.min (1 - p) p) := by
    rw [RatQ.eqv_iff_le_and_le]
    exact ⟨RatQ.min_le_min (RatQ.le_refl _) h1.1, RatQ.min_le_min (RatQ.le_refl _) h1.2⟩
  exact RatQ.eqv_trans h2 (RatQ.min_comm_eqv (1 - p) p)

theorem hLo_congr {x y : RatQ} (h : RatQ.eqv x y) : RatQ.eqv (hLo x) (hLo y) := by
  rw [RatQ.eqv_iff_le_and_le] at h ⊢
  have hf1 : foldHalf x ≤ foldHalf y :=
    RatQ.min_le_min h.1 (RatQ.sub_le_sub (RatQ.le_refl 1) h.2)
  have hf2 : foldHalf y ≤ foldHalf x :=
    RatQ.min_le_min h.2 (RatQ.sub_le_sub (RatQ.le_refl 1) h.1)
  exact ⟨pwLinear_mono hLoTable_mono hf1, pwLinear_mono hLoTable_mono hf2⟩

theorem hHi_congr {x y : RatQ} (h : RatQ.eqv x y) : RatQ.eqv (hHi x) (hHi y) := by
  rw [RatQ.eqv_iff_le_and_le] at h ⊢
  have hf1 : foldHalf x ≤ foldHalf y :=
    RatQ.min_le_min h.1 (RatQ.sub_le_sub (RatQ.le_refl 1) h.2)
  have hf2 : foldHalf y ≤ foldHalf x :=
    RatQ.min_le_min h.2 (RatQ.sub_le_sub (RatQ.le_refl 1) h.1)
  exact ⟨pwLinear_mono hHiTable_mono hf1, pwLinear_mono hHiTable_mono hf2⟩

theorem hLo_mono {x y : RatQ} (hxy : x ≤ y) (hy : y ≤ RatQ.half) : hLo x ≤ hLo y := by
  have hx : x ≤ RatQ.half := RatQ.le_trans hxy hy
  have hf1 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_self hx)
  have hf2 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_self hy)
  exact pwLinear_mono hLoTable_mono (RatQ.le_trans hf1.1 (RatQ.le_trans hxy hf2.2))

theorem hHi_mono {x y : RatQ} (hxy : x ≤ y) (hy : y ≤ RatQ.half) : hHi x ≤ hHi y := by
  have hx : x ≤ RatQ.half := RatQ.le_trans hxy hy
  have hf1 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_self hx)
  have hf2 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_self hy)
  exact pwLinear_mono hHiTable_mono (RatQ.le_trans hf1.1 (RatQ.le_trans hxy hf2.2))

theorem hHi_antitone {x y : RatQ} (hx : RatQ.half ≤ x) (hxy : x ≤ y) : hHi y ≤ hHi x := by
  have hy : RatQ.half ≤ y := RatQ.le_trans hx hxy
  have hf1 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_one_sub hx)
  have hf2 := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_eqv_one_sub hy)
  have hsub : 1 - y ≤ 1 - x := RatQ.sub_le_sub (RatQ.le_refl 1) hxy
  exact pwLinear_mono hHiTable_mono (RatQ.le_trans hf2.1 (RatQ.le_trans hsub hf1.2))

theorem hLo_symm (p : RatQ) : RatQ.eqv (hLo (1 - p)) (hLo p) := by
  have hf := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_symm p)
  rw [RatQ.eqv_iff_le_and_le]
  exact ⟨pwLinear_mono hLoTable_mono hf.1, pwLinear_mono hLoTable_mono hf.2⟩

theorem hHi_symm (p : RatQ) : RatQ.eqv (hHi (1 - p)) (hHi p) := by
  have hf := (RatQ.eqv_iff_le_and_le _ _).mp (foldHalf_symm p)
  rw [RatQ.eqv_iff_le_and_le]
  exact ⟨pwLinear_mono hHiTable_mono hf.1, pwLinear_mono hHiTable_mono hf.2⟩

theorem hLo_nonneg (p : RatQ) : (0 : RatQ) ≤ hLo p :=
  pwLinear_nonneg hLoTable _

theorem hHi_nonneg (p : RatQ) : (0 : RatQ) ≤ hHi p :=
  pwLinear_nonneg hHiTable _

theorem hLo_le_one (p : RatQ) : hLo p ≤ 1 := by
  have htop := pwLinear_le_top hLoTable_mono (foldHalf p)
  have h1 : (⟨(hLoTable gridN : Int), gridScale, by decide⟩ : RatQ) ≤ 1 := by decide
  exact RatQ.le_trans htop h1

theorem one_lt_hHi_half : (1 : RatQ) < hHi RatQ.half := by decide

theorem hLo_lt_hHi_half (p : RatQ) : hLo p < hHi RatQ.half :=
  RatQ.lt_of_le_of_lt (hLo_le_one p) one_lt_hHi_half

theorem hHi_le_hHi_half (p : RatQ) : hHi p ≤ hHi RatQ.half := by
  have htop := pwLinear_le_top hHiTable_mono (foldHalf p)
  have hhalf : RatQ.eqv (⟨(hHiTable gridN : Int), gridScale, by decide⟩ : RatQ) (hHi RatQ.half) := by
    decide
  exact RatQ.le_trans htop ((RatQ.eqv_iff_le_and_le _ _).mp hhalf).1

/-- Interval upper bound for `hHi` over `[a, b]` (accounting for the peak at `1/2`). -/
def hHiMaxOn (a b : RatQ) : RatQ :=
  if b.leB RatQ.half then hHi b
  else if RatQ.half.leB a then hHi a
  else hHi RatQ.half

theorem hHi_le_hHiMaxOn {a b p : RatQ} (hap : a ≤ p) (hpb : p ≤ b) :
    hHi p ≤ hHiMaxOn a b := by
  unfold hHiMaxOn
  split
  · rename_i hb
    exact hHi_mono hpb ((RatQ.le_iff_leB _ _).mpr hb)
  · split
    · rename_i ha
      exact hHi_antitone ((RatQ.le_iff_leB _ _).mpr ha) hap
    · exact hHi_le_hHi_half p

/-- Interval lower bound for `hLo (u p)` whenever `ua ≤ u p ≤ ub`. -/
theorem hLo_ge_of_bounds {u ua ub : RatQ} (hlo : ua ≤ u) (hhi : u ≤ ub) :
    hLo (RatQ.min ua (1 - ub)) ≤ hLo u := by
  have h1 : RatQ.min ua (1 - ub) ≤ foldHalf u :=
    RatQ.min_le_min hlo (RatQ.sub_le_sub (RatQ.le_refl 1) hhi)
  have h2 : foldHalf (RatQ.min ua (1 - ub)) ≤ RatQ.min ua (1 - ub) :=
    RatQ.min_le_left _ _
  exact pwLinear_mono hLoTable_mono (RatQ.le_trans h2 h1)

theorem hLo_le_hHi (p : RatQ) : hLo p ≤ hHi p := by
  unfold hLo hHi pwLinear
  let q := foldHalf p
  show (if q.num ≤ 0 then RatQ.zero
        else if RatQ.half.leB q then ⟨(hLoTable gridN : Int), gridScale, by decide⟩
        else
          let a := q.num.toNat; let b := q.den; let m := gridM * a
          let k := m / b; let r := m % b
          ⟨(((b - r) * hLoTable k + r * hLoTable (k + 1) : Nat) : Int), gridScale * b,
           Nat.mul_pos (by decide) q.den_pos⟩) ≤
       (if q.num ≤ 0 then RatQ.zero
        else if RatQ.half.leB q then ⟨(hHiTable gridN : Int), gridScale, by decide⟩
        else
          let a := q.num.toNat; let b := q.den; let m := gridM * a
          let k := m / b; let r := m % b
          ⟨(((b - r) * hHiTable k + r * hHiTable (k + 1) : Nat) : Int), gridScale * b,
           Nat.mul_pos (by decide) q.den_pos⟩)
  split
  · exact RatQ.le_refl _
  · split
    · show (hLoTable gridN : Int) * (gridScale : Int) ≤ (hHiTable gridN : Int) * (gridScale : Int)
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hLoTable_le_hHiTable gridN))
        (Int.natCast_nonneg _)
    · let b := q.den
      let m := gridM * q.num.toNat
      let k := m / b
      let r := m % b
      have h1 : hLoTable k ≤ hHiTable k := hLoTable_le_hHiTable k
      have h2 : hLoTable (k + 1) ≤ hHiTable (k + 1) := hLoTable_le_hHiTable (k + 1)
      have hnat : (b - r) * hLoTable k + r * hLoTable (k + 1) ≤
                  (b - r) * hHiTable k + r * hHiTable (k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      show (((b - r) * hLoTable k + r * hLoTable (k + 1) : Nat) : Int) * ((gridScale * b : Nat) : Int) ≤
           (((b - r) * hHiTable k + r * hHiTable (k + 1) : Nat) : Int) * ((gridScale * b : Nat) : Int)
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hnat) (Int.natCast_nonneg _)

/-! ## Section 4: Continuous Rational 1D & 2D Entropy Threshold Certifications -/

/-- Check that a list of knots `[t₀, ..., tₘ]` is strictly increasing and satisfies a pairwise
    Boolean predicate `stepPred a b` on every consecutive interval `[a, b]`. -/
def checkKnotChain (stepPred : RatQ → RatQ → Bool) : List RatQ → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => a.ltB b && stepPred a b && checkKnotChain stepPred (b :: rest)

/-- Last element of a non-empty list of knots. -/
def lastKnot : List RatQ → RatQ
  | [] => RatQ.zero
  | [x] => x
  | _ :: b :: rest => lastKnot (b :: rest)

private theorem checkKnotChain_head_le_last (stepPred : RatQ → RatQ → Bool) :
    ∀ (x y : RatQ) (rs : List RatQ),
      checkKnotChain stepPred (x :: y :: rs) = true → x ≤ lastKnot (x :: y :: rs)
  | x, y, [], h => by
      unfold checkKnotChain at h
      simp only [Bool.and_eq_true] at h
      exact RatQ.le_of_lt ((RatQ.lt_iff_ltB x y).mpr h.1.1)
  | x, y, z :: rs', h => by
      unfold checkKnotChain at h
      simp only [Bool.and_eq_true] at h
      have hxy : x ≤ y := RatQ.le_of_lt ((RatQ.lt_iff_ltB x y).mpr h.1.1)
      exact RatQ.le_trans hxy (checkKnotChain_head_le_last stepPred y z rs' h.2)

/-- Coverage lemma for knot lists of length ≥ 2, propagating `[lo, hi]` bounds onto `[u, v]`. -/
theorem checkKnotChain_covers_bounded (stepPred : RatQ → RatQ → Bool) :
    ∀ (a b : RatQ) (rest : List RatQ),
      checkKnotChain stepPred (a :: b :: rest) = true →
      ∀ p : RatQ, a ≤ p → p ≤ lastKnot (a :: b :: rest) →
        ∃ u v : RatQ, a ≤ u ∧ u ≤ p ∧ p ≤ v ∧ v ≤ lastKnot (a :: b :: rest) ∧ stepPred u v = true
  | a, b, [], hchk, p, hap, hpb => by
      unfold checkKnotChain at hchk
      simp only [Bool.and_eq_true] at hchk
      exact ⟨a, b, RatQ.le_refl a, hap, hpb, RatQ.le_refl b, hchk.1.2⟩
  | a, b, c :: rest, hchk, p, hap, hplast => by
      unfold checkKnotChain at hchk
      simp only [Bool.and_eq_true] at hchk
      have hab : a ≤ b := RatQ.le_of_lt ((RatQ.lt_iff_ltB a b).mpr hchk.1.1)
      have hb_le_last : b ≤ lastKnot (b :: c :: rest) :=
        checkKnotChain_head_le_last stepPred b c rest hchk.2
      rcases RatQ.le_total p b with hpb | hbp
      · exact ⟨a, b, RatQ.le_refl a, hap, hpb, hb_le_last, hchk.1.2⟩
      · obtain ⟨u, v, hbu, hup, hpv, hvlast, hstep⟩ :=
          checkKnotChain_covers_bounded stepPred b c rest hchk.2 p hbp hplast
        exact ⟨u, v, RatQ.le_trans hab hbu, hup, hpv, hvlast, hstep⟩

/-- Helper to construct a reduced rational literal. -/
def q (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := ⟨n, d, hd⟩

/-- Threshold constants `1/1000`, `2/1000`, `381/1000`, `3819/10000`. -/
def eps1000 : RatQ := ⟨1, 1000, by decide⟩
def eps500 : RatQ := ⟨1, 500, by decide⟩
def theta381 : RatQ := ⟨381, 1000, by decide⟩
def theta3819 : RatQ := ⟨3819, 10000, by decide⟩

/-- Pairwise interval step predicate for `hHi p < hLo (unionProbK 2 p)`. -/
def step2Way (a b : RatQ) : Bool :=
  (hHiMaxOn a b).ltB (hLo (RatQ.min (unionProbK 2 a) (1 - unionProbK 2 b)))

/-- 10-interval partition of `[1/1000, 381/1000]` certifying 2-way entropy expansion. -/
def knots2Way381 : List RatQ :=
  [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
   q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 381 1000]

/-- 10-interval partition of `[1/1000, 3819/10000]` certifying 2-way entropy expansion. -/
def knots2Way3819 : List RatQ :=
  [q 1 1000, q 19 10000, q 37 10000, q 73 10000, q 29 2000,
   q 287 10000, q 113 2000, q 549 5000, q 83 400, q 3719 10000, q 3819 10000]

private theorem check_knots2Way381 : checkKnotChain step2Way knots2Way381 = true := rfl
private theorem check_knots2Way3819 : checkKnotChain step2Way knots2Way3819 = true := rfl

/-- **Theorem `frankl_1d_rational_381`**: For EVERY rational `p ∈ [1/1000, 381/1000]`,
    `hHi p < hLo (2 * p - p * p)`. -/
theorem frankl_1d_rational_381 :
    ∀ p : RatQ, eps1000 ≤ p → p ≤ theta381 →
      hHi p < hLo (2 * p - p * p) := by
  intro p hlo hhi
  obtain ⟨u, v, _, hup, hpv, hv1, hstep⟩ :=
    checkKnotChain_covers_bounded step2Way _ _ _ check_knots2Way381 p hlo hhi
  have hv_le1 : v ≤ 1 := RatQ.le_trans hv1 (by decide : theta381 ≤ 1)
  have hp_le1 : p ≤ 1 := RatQ.le_trans hpv hv_le1
  have hua : unionProbK 2 u ≤ unionProbK 2 p := unionProbK_mono hup hp_le1
  have hub : unionProbK 2 p ≤ unionProbK 2 v := unionProbK_mono hpv hv_le1
  have h1 : hHi p ≤ hHiMaxOn u v := hHi_le_hHiMaxOn hup hpv
  have h2 : hHiMaxOn u v < hLo (RatQ.min (unionProbK 2 u) (1 - unionProbK 2 v)) :=
    (RatQ.lt_iff_ltB _ _).mpr hstep
  have h3 : hLo (RatQ.min (unionProbK 2 u) (1 - unionProbK 2 v)) ≤ hLo (unionProbK 2 p) :=
    hLo_ge_of_bounds hua hub
  have h4 : RatQ.eqv (hLo (unionProbK 2 p)) (hLo (2 * p - p * p)) :=
    hLo_congr (unionProbK_two_eqv p)
  exact RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt h1 (RatQ.lt_of_lt_of_le h2 h3))
    ((RatQ.eqv_iff_le_and_le _ _).mp h4).1

/-- **Theorem `frankl_1d_rational_3819`**: Tighter 1D certification for EVERY rational
    `p ∈ [1/1000, 3819/10000]`, within `6.6 × 10⁻⁵` of `(3 - √5)/2`. -/
theorem frankl_1d_rational_3819 :
    ∀ p : RatQ, eps1000 ≤ p → p ≤ theta3819 →
      hHi p < hLo (2 * p - p * p) := by
  intro p hlo hhi
  obtain ⟨u, v, _, hup, hpv, hv1, hstep⟩ :=
    checkKnotChain_covers_bounded step2Way _ _ _ check_knots2Way3819 p hlo hhi
  have hv_le1 : v ≤ 1 := RatQ.le_trans hv1 (by decide : theta3819 ≤ 1)
  have hp_le1 : p ≤ 1 := RatQ.le_trans hpv hv_le1
  have hua : unionProbK 2 u ≤ unionProbK 2 p := unionProbK_mono hup hp_le1
  have hub : unionProbK 2 p ≤ unionProbK 2 v := unionProbK_mono hpv hv_le1
  have h1 : hHi p ≤ hHiMaxOn u v := hHi_le_hHiMaxOn hup hpv
  have h2 : hHiMaxOn u v < hLo (RatQ.min (unionProbK 2 u) (1 - unionProbK 2 v)) :=
    (RatQ.lt_iff_ltB _ _).mpr hstep
  have h3 : hLo (RatQ.min (unionProbK 2 u) (1 - unionProbK 2 v)) ≤ hLo (unionProbK 2 p) :=
    hLo_ge_of_bounds hua hub
  have h4 : RatQ.eqv (hLo (unionProbK 2 p)) (hLo (2 * p - p * p)) :=
    hLo_congr (unionProbK_two_eqv p)
  exact RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt h1 (RatQ.lt_of_lt_of_le h2 h3))
    ((RatQ.eqv_iff_le_and_le _ _).mp h4).1

/-! ### 2D Rational Theorem via Pure 1D Reduction (`frankl_2d_rational_381`) -/

/-- Auxiliary map `uHalf y = unionProb2 (y / 2) y = (3/2)y - (1/2)y²`. -/
def uHalf (y : RatQ) : RatQ :=
  unionProb2 (y.divNat 2 (by decide)) y

private theorem uHalf_mono {a b : RatQ} (hab : a ≤ b) (hb : b ≤ 1) :
    uHalf a ≤ uHalf b := by
  have ha2 : a.divNat 2 (by decide) ≤ b.divNat 2 (by decide) :=
    RatQ.divNat_le_divNat (by decide) hab
  have h1 : unionProb2 (a.divNat 2 (by decide)) a ≤ unionProb2 (b.divNat 2 (by decide)) a :=
    unionProb2_mono_left ha2 (RatQ.le_trans hab hb)
  have hb2_le1 : b.divNat 2 (by decide) ≤ 1 := by
    have h12 : (1 : RatQ).divNat 2 (by decide) ≤ 1 := by decide
    exact RatQ.le_trans (RatQ.divNat_le_divNat (by decide) hb) h12
  have h2 : unionProb2 a (b.divNat 2 (by decide)) ≤ unionProb2 b (b.divNat 2 (by decide)) :=
    unionProb2_mono_left hab hb2_le1
  have hc1 := (RatQ.eqv_iff_le_and_le _ _).mp (unionProb2_comm_eqv (b.divNat 2 (by decide)) a)
  have hc2 := (RatQ.eqv_iff_le_and_le _ _).mp (unionProb2_comm_eqv b (b.divNat 2 (by decide)))
  exact RatQ.le_trans h1 (RatQ.le_trans hc1.1 (RatQ.le_trans h2 hc2.1))

private def stepAux2 (a b : RatQ) : Bool :=
  (hHiMaxOn a b).ltB (hLo (RatQ.min (uHalf a) (1 - uHalf b)))

private def stepAux3 (a b : RatQ) : Bool :=
  (hHi (b.divNat 2 (by decide)) + hHi b).ltB (2 * hLo a)

private def knotsAux2 : List RatQ :=
  [q 1 1000, q 7 5000, q 1 500, q 29 10000, q 43 10000, q 4 625,
   q 19 2000, q 71 5000, q 211 10000, q 157 5000, q 233 5000, q 43 625,
   q 63 625, q 1461 10000, q 521 2500, q 727 2500, q 381 1000]

private def knotsAux3 : List RatQ :=
  [q 1 500, q 13 5000, q 17 5000, q 9 2000, q 3 500, q 1 125,
   q 107 10000, q 9 625, q 97 5000, q 131 5000, q 71 2000, q 481 10000,
   q 327 5000, q 223 2500, q 611 5000, q 337 2000, q 2349 10000, q 1677 5000, q 381 1000]

private theorem check_knotsAux2 : checkKnotChain stepAux2 knotsAux2 = true := rfl
private theorem check_knotsAux3 : checkKnotChain stepAux3 knotsAux3 = true := rfl

private theorem aux2_bound :
    ∀ y : RatQ, eps1000 ≤ y → y ≤ theta381 → hHi y < hLo (uHalf y) := by
  intro y hlo hhi
  obtain ⟨u, v, _, huy, hyv, hv1, hstep⟩ :=
    checkKnotChain_covers_bounded stepAux2 _ _ _ check_knotsAux2 y hlo hhi
  have hv_le1 : v ≤ 1 := RatQ.le_trans hv1 (by decide : theta381 ≤ 1)
  have hy_le1 : y ≤ 1 := RatQ.le_trans hyv hv_le1
  have hua : uHalf u ≤ uHalf y := uHalf_mono huy hy_le1
  have hub : uHalf y ≤ uHalf v := uHalf_mono hyv hv_le1
  have h1 : hHi y ≤ hHiMaxOn u v := hHi_le_hHiMaxOn huy hyv
  have h2 : hHiMaxOn u v < hLo (RatQ.min (uHalf u) (1 - uHalf v)) :=
    (RatQ.lt_iff_ltB _ _).mpr hstep
  have h3 : hLo (RatQ.min (uHalf u) (1 - uHalf v)) ≤ hLo (uHalf y) :=
    hLo_ge_of_bounds hua hub
  exact RatQ.lt_of_le_of_lt h1 (RatQ.lt_of_lt_of_le h2 h3)

private theorem aux3_bound :
    ∀ y : RatQ, eps500 ≤ y → y ≤ theta381 →
      hHi (y.divNat 2 (by decide)) + hHi y < 2 * hLo y := by
  intro y hlo hhi
  obtain ⟨u, v, h0u, huy, hyv, hv1, hstep⟩ :=
    checkKnotChain_covers_bounded stepAux3 _ _ _ check_knotsAux3 y hlo hhi
  have hv_half : v ≤ RatQ.half := RatQ.le_trans hv1 (by decide : theta381 ≤ RatQ.half)
  have hv2_half : v.divNat 2 (by decide) ≤ RatQ.half := by
    have h12 : RatQ.half.divNat 2 (by decide) ≤ RatQ.half := by decide
    exact RatQ.le_trans (RatQ.divNat_le_divNat (by decide) hv_half) h12
  have hHi_y : hHi y ≤ hHi v := hHi_mono hyv hv_half
  have hHi_y2 : hHi (y.divNat 2 (by decide)) ≤ hHi (v.divNat 2 (by decide)) :=
    hHi_mono (RatQ.divNat_le_divNat (by decide) hyv) hv2_half
  have hLo_u : hLo u ≤ hLo y := hLo_mono huy (RatQ.le_trans hyv hv_half)
  have h2Lo : 2 * hLo u ≤ 2 * hLo y :=
    RatQ.mul_le_mul_of_nonneg_left (by decide : (0 : RatQ) ≤ 2) hLo_u
  have hlt : hHi (v.divNat 2 (by decide)) + hHi v < 2 * hLo u :=
    (RatQ.lt_iff_ltB _ _).mpr hstep
  exact RatQ.lt_of_le_of_lt (RatQ.add_le_add hHi_y2 hHi_y) (RatQ.lt_of_lt_of_le hlt h2Lo)

private theorem frankl_2d_ordered {x y : RatQ}
    (hx0 : eps1000 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ theta381) :
    (hHi x + hHi y).divNat 2 (by decide) < hLo (unionProb2 x y) := by
  have hy_half : y ≤ RatQ.half := RatQ.le_trans hy1 (by decide : theta381 ≤ RatQ.half)
  have hy_le1 : y ≤ 1 := RatQ.le_trans hy1 (by decide : theta381 ≤ 1)
  have hy0 : eps1000 ≤ y := RatQ.le_trans hx0 hxy
  have hx_nn : (0 : RatQ) ≤ x := RatQ.le_trans (by decide : (0 : RatQ) ≤ eps1000) hx0
  have havg_le_y : (hHi x + hHi y).divNat 2 (by decide) ≤ hHi y :=
    RatQ.divNat_two_le_of_le_of_le (hHi_mono hxy hy_half) (RatQ.le_refl _)
  rcases RatQ.le_total (unionProb2 x y) RatQ.half with hu_le | hu_ge
  · -- Case A: u = x + y - xy ≤ 1/2. Split on x ≥ y/2 vs x ≤ y/2.
    rcases RatQ.le_total (y.divNat 2 (by decide)) x with hge_half | hle_half
    · -- Subcase A1: y / 2 ≤ x, so uHalf y ≤ unionProb2 x y ≤ 1/2.
      have hu_ge_uh : uHalf y ≤ unionProb2 x y := unionProb2_mono_left hge_half hy_le1
      have hlo_le : hLo (uHalf y) ≤ hLo (unionProb2 x y) := hLo_mono hu_ge_uh hu_le
      exact RatQ.lt_of_le_of_lt havg_le_y (RatQ.lt_of_lt_of_le (aux2_bound y hy0 hy1) hlo_le)
    · -- Subcase A2: x ≤ y / 2, which forces y ≥ 2/1000 = 1/500.
      have hy_ge500 : eps500 ≤ y := by
        have h1 : eps1000 ≤ y.divNat 2 (by decide) := RatQ.le_trans hx0 hle_half
        show (1 : Int) * (y.den : Int) ≤ y.num * 500
        have h1' : (1 : Int) * ((y.den * 2 : Nat) : Int) ≤ y.num * 1000 := h1
        rw [Int.natCast_mul] at h1'
        omega
      have hy2_half : y.divNat 2 (by decide) ≤ RatQ.half := by
        have h12 : RatQ.half.divNat 2 (by decide) ≤ RatQ.half := by decide
        exact RatQ.le_trans (RatQ.divNat_le_divNat (by decide) hy_half) h12
      have hHix : hHi x ≤ hHi (y.divNat 2 (by decide)) := hHi_mono hle_half hy2_half
      have hsum_lt : hHi x + hHi y < 2 * hLo y :=
        RatQ.lt_of_le_of_lt (RatQ.add_le_add hHix (RatQ.le_refl _)) (aux3_bound y hy_ge500 hy1)
      have havg_lt : (hHi x + hHi y).divNat 2 (by decide) < hLo y :=
        (RatQ.divNat_two_lt_iff _ _).mpr hsum_lt
      have hu_ge_y : y ≤ unionProb2 x y := unionProb2_ge_right hx_nn hy_le1
      exact RatQ.lt_of_lt_of_le havg_lt (hLo_mono hu_ge_y hu_le)
  · -- Case B: u = x + y - xy ≥ 1/2. Then 1 - u = (1 - x)(1 - y) ≥ (1 - y)² = 1 - (2y - y²).
    have h1u_le_half : 1 - unionProb2 x y ≤ RatQ.half := by
      have h := RatQ.sub_le_sub (RatQ.le_refl 1) hu_ge
      have hh : RatQ.eqv ((1 : RatQ) - RatQ.half) RatQ.half := by decide
      exact RatQ.le_trans h ((RatQ.eqv_iff_le_and_le _ _).mp hh).1
    have h1y_nn : (0 : RatQ) ≤ 1 - y := RatQ.sub_nonneg hy_le1
    have h1y_le_1x : 1 - y ≤ 1 - x := RatQ.sub_le_sub (RatQ.le_refl 1) hxy
    have hsq_le : (1 - y) * (1 - y) ≤ 1 - unionProb2 x y := by
      have h1 := RatQ.mul_le_mul_of_nonneg_right h1y_nn h1y_le_1x
      exact RatQ.le_trans h1 ((RatQ.eqv_iff_le_and_le _ _).mp (one_sub_unionProb2_eqv x y)).2
    have h2y_eqv : RatQ.eqv (1 - (2 * y - y * y)) ((1 - y) * (1 - y)) := by
      have h1 := RatQ.eqv_symm (unionProbK_two_eqv y)
      have h2 : RatQ.eqv (1 - (2 * y - y * y)) (1 - unionProbK 2 y) := by
        rw [RatQ.eqv_iff_le_and_le] at h1 ⊢
        exact ⟨RatQ.sub_le_sub (RatQ.le_refl 1) h1.2, RatQ.sub_le_sub (RatQ.le_refl 1) h1.1⟩
      have h3 : RatQ.eqv (1 - unionProbK 2 y) ((1 - y).pow 2) := RatQ.one_sub_one_sub_eqv _
      have h4 : RatQ.eqv ((1 - y).pow 2) ((1 - y) * (1 - y)) := by
        show ((1 - y).num * ((1 - y).num * 1)) * (((1 - y).den * (1 - y).den : Nat) : Int) =
             ((1 - y).num * (1 - y).num) * (((1 - y).den * ((1 - y).den * 1) : Nat) : Int)
        simp
      exact RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4)
    have h1_2y_le : 1 - (2 * y - y * y) ≤ 1 - unionProb2 x y :=
      RatQ.le_trans ((RatQ.eqv_iff_le_and_le _ _).mp h2y_eqv).1 hsq_le
    have hlo_2y_le : hLo (2 * y - y * y) ≤ hLo (unionProb2 x y) := by
      have hs1 := (RatQ.eqv_iff_le_and_le _ _).mp (hLo_symm (2 * y - y * y))
      have hs2 := (RatQ.eqv_iff_le_and_le _ _).mp (hLo_symm (unionProb2 x y))
      exact RatQ.le_trans hs1.2 (RatQ.le_trans (hLo_mono h1_2y_le h1u_le_half) hs2.1)
    exact RatQ.lt_of_le_of_lt havg_le_y
      (RatQ.lt_of_lt_of_le (frankl_1d_rational_381 y hy0 hy1) hlo_2y_le)

/-- **Theorem `frankl_2d_rational_381`**: For ALL rational pairs `(x, y) ∈ [1/1000, 381/1000]²`,
    `(hHi x + hHi y) / 2 < hLo (x + y - x * y)`. -/
theorem frankl_2d_rational_381 :
    ∀ x y : RatQ,
      eps1000 ≤ x → x ≤ theta381 →
      eps1000 ≤ y → y ≤ theta381 →
      (hHi x + hHi y).divNat 2 (by decide) < hLo (x + y - x * y) := by
  intro x y hx0 hx1 hy0 hy1
  rcases RatQ.le_total x y with hxy | hyx
  · exact frankl_2d_ordered hx0 hxy hy1
  · have h := frankl_2d_ordered hy0 hyx hx1
    have hsum : RatQ.eqv ((hHi x + hHi y).divNat 2 (by decide))
                         ((hHi y + hHi x).divNat 2 (by decide)) := by
      have hc := (RatQ.eqv_iff_le_and_le _ _).mp (RatQ.add_comm_eqv (hHi x) (hHi y))
      rw [RatQ.eqv_iff_le_and_le]
      exact ⟨RatQ.divNat_le_divNat (by decide) hc.1, RatQ.divNat_le_divNat (by decide) hc.2⟩
    have hu : RatQ.eqv (hLo (unionProb2 y x)) (hLo (unionProb2 x y)) :=
      hLo_congr (unionProb2_comm_eqv y x)
    exact RatQ.lt_of_le_of_lt ((RatQ.eqv_iff_le_and_le _ _).mp hsum).1
      (RatQ.lt_of_lt_of_le h ((RatQ.eqv_iff_le_and_le _ _).mp hu).1)

/-- Near-origin exact rational dominance: for `0 < p ≤ 1/1000`, `p < 2p - p² ≤ 1/2`. -/
theorem near_zero_2way_dom :
    ∀ p : RatQ, (0 : RatQ) < p → p ≤ eps1000 →
      p < unionProbK 2 p ∧ unionProbK 2 p ≤ RatQ.half := by
  intro p hp0 hp1
  have hp_lt1 : p < 1 := RatQ.lt_of_le_of_lt hp1 (by decide : eps1000 < 1)
  have hgt : p < unionProbK 2 p := unionProbK_gt_self (by decide) hp0 hp_lt1
  have hmono : unionProbK 2 p ≤ unionProbK 2 eps1000 :=
    unionProbK_mono hp1 (by decide : eps1000 ≤ 1)
  have hhalf : unionProbK 2 eps1000 ≤ RatQ.half := by decide
  exact ⟨hgt, RatQ.le_trans hmono hhalf⟩

/-- **Theorem `frankl_2way_rational_core`**: Combined rational certification of the 2-way
    threshold at `381/1000`:
    1. Near-origin dominance on `(0, 1/1000]`: `p < 1 - (1 - p)² ≤ 1/2`;
    2. 1D piecewise-linear envelope strict gap on `[1/1000, 381/1000]`;
    3. 2D piecewise-linear envelope strict gap on `[1/1000, 381/1000]²`. -/
theorem frankl_2way_rational_core :
    (∀ p : RatQ, (0 : RatQ) < p → p ≤ eps1000 →
      p < unionProbK 2 p ∧ unionProbK 2 p ≤ RatQ.half) ∧
    (∀ p : RatQ, eps1000 ≤ p → p ≤ theta381 →
      hHi p < hLo (2 * p - p * p)) ∧
    (∀ x y : RatQ, eps1000 ≤ x → x ≤ theta381 → eps1000 ≤ y → y ≤ theta381 →
      (hHi x + hHi y).divNat 2 (by decide) < hLo (x + y - x * y)) :=
  ⟨near_zero_2way_dom, frankl_1d_rational_381, frankl_2d_rational_381⟩

/-! ## Section 5: Finite Chain-Rule Reduction (`EntropyAxioms`) -/

/-- Analytic interface isolating real binary entropy and Shannon entropy properties as a pure
    Lean structure parameter (no global postulates).

    Every field is satisfied by classical real Shannon entropy (`Val = ℝ`, `h(p) = -p log₂ p -
    (1-p) log₂(1-p)`, `H_single F = log₂ |F|`, `H_union k F = H(A₁ ∪ ... ∪ Aₖ)` for i.i.d.
    uniform `A₁, ..., Aₖ ~ Unif(F)`). In particular, `chain_rule_union` holds for every `k ≥ 2`
    by Boppana's concavity theorem (`f(u) = h(e⁻ᵘ)/e⁻ᵘ` strictly concave on `(0, ∞)`) combined
    with the exact coincidence of the unique minimizer `a*ᵏ = 1 - a*` with the 1D threshold
    `h(1 - (1 - θ)ᵏ) > h(θ)`. -/
structure EntropyAxioms where
  Val : Type
  le : Val → Val → Prop
  lt : Val → Val → Prop
  ofRatQ : RatQ → Val
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  not_lt_of_le : ∀ {a b}, le b a → ¬ lt a b
  ofRatQ_lt : ∀ {p q : RatQ}, p < q → lt (ofRatQ p) (ofRatQ q)
  h : RatQ → Val
  h_congr : ∀ {p q : RatQ}, RatQ.eqv p q → h p = h q
  h_envelope : ∀ p : RatQ, (0 : RatQ) ≤ p → p ≤ 1 →
    le (ofRatQ (hLo p)) (h p) ∧ le (h p) (ofRatQ (hHi p))
  h_strictMono_half : ∀ {p q : RatQ}, (0 : RatQ) ≤ p → p < q → q ≤ RatQ.half → lt (h p) (h q)
  h_symm : ∀ p : RatQ, (0 : RatQ) ≤ p → p ≤ 1 → h (1 - p) = h p
  H_single : ∀ {n : Nat}, UnionClosedFamily n → Val
  H_union : Nat → ∀ {n : Nat}, UnionClosedFamily n → Val
  max_entropy_bound : ∀ (k : Nat) {n : Nat} (F : UnionClosedFamily n),
    2 ≤ k → le (H_union k F) (H_single F)
  chain_rule_union : ∀ (k : Nat) (θ : RatQ) {n : Nat} (F : UnionClosedFamily n),
    2 ≤ k → (0 : RatQ) < θ → θ < RatQ.half →
    2 ≤ F.sets.length →
    maxFreqLe F θ →
    (∀ p : RatQ, (0 : RatQ) < p → p ≤ θ → lt (h p) (h (unionProbK k p))) →
    lt (H_single F) (H_union k F)

/-- Constructive finite search: if not every element of `Fin n` satisfies a decidable predicate,
    then some element fails it. (Avoids needing `Classical.choice`.) -/
private theorem exists_not_of_not_forall_fin :
    ∀ {n : Nat} (P : Fin n → Prop) [DecidablePred P],
      (¬ ∀ i : Fin n, P i) → ∃ i : Fin n, ¬ P i
  | 0, P, _, hnot => absurd (fun i => Fin.elim0 i) hnot
  | n + 1, P, _, hnot => by
      by_cases h0 : P ⟨0, Nat.zero_lt_succ n⟩
      · have hrest : ¬ ∀ j : Fin n, P j.succ := by
          intro hall
          apply hnot
          intro i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact hall j
        obtain ⟨j, hj⟩ := exists_not_of_not_forall_fin (fun j : Fin n => P j.succ) hrest
        exact ⟨j.succ, hj⟩
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

/-- Lift a strict rational envelope gap `hHi p < hLo q` to `E.lt (E.h p) (E.h q)`. -/
theorem frankl_h_gt_of_envelopes (E : EntropyAxioms) {p q : RatQ}
    (hp0 : (0 : RatQ) ≤ p) (hp1 : p ≤ 1)
    (hq0 : (0 : RatQ) ≤ q) (hq1 : q ≤ 1)
    (hgap : hHi p < hLo q) :
    E.lt (E.h p) (E.h q) := by
  have hep := (E.h_envelope p hp0 hp1).2
  have heq := (E.h_envelope q hq0 hq1).1
  exact E.lt_of_le_of_lt hep (E.lt_of_lt_of_le (E.ofRatQ_lt hgap) heq)

/-- **Theorem `frankl_chain_rule_reduction`**:
    For ANY `E : EntropyAxioms`, coupling arity `k ≥ 2`, and rational threshold `0 < θ < 1/2`,
    if `∀ p ∈ (0, θ], h(p) < h(1 - (1 - p)^k)`, then EVERY finite union-closed family `F`
    has an element of frequency strictly greater than `θ`. -/
theorem frankl_chain_rule_reduction (E : EntropyAxioms) (k : Nat) (θ : RatQ)
    (hk : 2 ≤ k) (hθ0 : (0 : RatQ) < θ) (hθhalf : θ < RatQ.half)
    (hexp : ∀ p : RatQ, (0 : RatQ) < p → p ≤ θ → E.lt (E.h p) (E.h (unionProbK k p)))
    {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, θ < elemFreq F i := by
  have hθ1 : θ < 1 := RatQ.lt_trans hθhalf (by decide : RatQ.half < 1)
  have hlen_pos : 0 < F.sets.length := F.length_pos
  by_cases hlen1 : F.sets.length = 1
  · obtain ⟨i, hi⟩ := singleton_family_has_freq_one F hlen1
    exact ⟨i, RatQ.lt_of_lt_of_le hθ1 ((RatQ.eqv_iff_le_and_le _ _).mp hi).2⟩
  · have hlen2 : 2 ≤ F.sets.length := by omega
    have hnot : ¬ maxFreqLe F θ := by
      intro hmax
      have hgt := E.chain_rule_union k θ F hk hθ0 hθhalf hlen2 hmax hexp
      have hle := E.max_entropy_bound k F hk
      exact E.not_lt_of_le hle hgt
    obtain ⟨i, hi⟩ := exists_not_of_not_forall_fin (fun i : Fin n => elemFreq F i ≤ θ) hnot
    exact ⟨i, match RatQ.lt_or_ge θ (elemFreq F i) with
              | Or.inl h => h
              | Or.inr h => absurd h hi⟩

/-- **Theorem `frankl_2way_h_381`**: For any `E : EntropyAxioms` and every rational
    `p ∈ (0, 381/1000]`, `E.h p < E.h (1 - (1 - p)²)`. -/
theorem frankl_2way_h_381 (E : EntropyAxioms) :
    ∀ p : RatQ, (0 : RatQ) < p → p ≤ theta381 → E.lt (E.h p) (E.h (unionProbK 2 p)) := by
  intro p hp0 hp1
  rcases RatQ.le_total p eps1000 with hsmall | hbig
  · obtain ⟨hgt, hhalf⟩ := near_zero_2way_dom p hp0 hsmall
    exact E.h_strictMono_half (RatQ.le_of_lt hp0) hgt hhalf
  · have hp_le1 : p ≤ 1 := RatQ.le_trans hp1 (by decide : theta381 ≤ 1)
    have hu_unit := unionProbK_in_unit (k := 2) (RatQ.le_of_lt hp0) hp_le1
    have hgap1 := frankl_1d_rational_381 p hbig hp1
    have hcongr := (RatQ.eqv_iff_le_and_le _ _).mp (hLo_congr (unionProbK_two_eqv p))
    have hgap : hHi p < hLo (unionProbK 2 p) := RatQ.lt_of_lt_of_le hgap1 hcongr.2
    exact frankl_h_gt_of_envelopes E (RatQ.le_of_lt hp0) hp_le1 hu_unit.1 hu_unit.2 hgap

/-- **Theorem `frankl_2way_h_3819`**: For any `E : EntropyAxioms` and every rational
    `p ∈ (0, 3819/10000]`, `E.h p < E.h (1 - (1 - p)²)`. -/
theorem frankl_2way_h_3819 (E : EntropyAxioms) :
    ∀ p : RatQ, (0 : RatQ) < p → p ≤ theta3819 → E.lt (E.h p) (E.h (unionProbK 2 p)) := by
  intro p hp0 hp1
  rcases RatQ.le_total p eps1000 with hsmall | hbig
  · obtain ⟨hgt, hhalf⟩ := near_zero_2way_dom p hp0 hsmall
    exact E.h_strictMono_half (RatQ.le_of_lt hp0) hgt hhalf
  · have hp_le1 : p ≤ 1 := RatQ.le_trans hp1 (by decide : theta3819 ≤ 1)
    have hu_unit := unionProbK_in_unit (k := 2) (RatQ.le_of_lt hp0) hp_le1
    have hgap1 := frankl_1d_rational_3819 p hbig hp1
    have hcongr := (RatQ.eqv_iff_le_and_le _ _).mp (hLo_congr (unionProbK_two_eqv p))
    have hgap : hHi p < hLo (unionProbK 2 p) := RatQ.lt_of_lt_of_le hgap1 hcongr.2
    exact frankl_h_gt_of_envelopes E (RatQ.le_of_lt hp0) hp_le1 hu_unit.1 hu_unit.2 hgap

/-- **Theorem `frankl_381_of_entropy_axioms`**: Given `EntropyAxioms`, EVERY finite
    union-closed family `F` has an element of frequency strictly greater than `381/1000`. -/
theorem frankl_381_of_entropy_axioms (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, theta381 < elemFreq F i :=
  frankl_chain_rule_reduction E 2 theta381 (by decide) (by decide) (by decide)
    (frankl_2way_h_381 E) F

/-- **Theorem `frankl_3819_of_entropy_axioms`**: Given `EntropyAxioms`, EVERY finite
    union-closed family `F` has an element of frequency strictly greater than `3819/10000`. -/
theorem frankl_3819_of_entropy_axioms (E : EntropyAxioms) {n : Nat} (F : UnionClosedFamily n) :
    ∃ i : Fin n, theta3819 < elemFreq F i :=
  frankl_chain_rule_reduction E 2 theta3819 (by decide) (by decide) (by decide)
    (frankl_2way_h_3819 E) F

end SunshotFrankl
