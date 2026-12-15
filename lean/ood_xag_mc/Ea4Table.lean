import Xag
import Ea4Exact

/-!
# Certified EA(4) Witness-Table Checker for All 65,536 4-Variable Boolean Functions (`Ea4Table`)

Pure Lean 4 (`Init` only, zero Mathlib, zero unproven placeholders, zero compiler-trust reduction, zero custom axioms).

Formalizes:
1. General Möbius inversion over `F_2^n` (`anfCoeff_involutive`) and monomial indicator evaluation
   (`anfCoeff_monomInd`), yielding the exact decomposition of every 4-variable Boolean function
   `f : BoolFun 4` into its 11-bit canonical nonlinear part `canonNonlin (nonlinIdx f)` (`2^11 = 2048`
   functions) plus an affine shift `dot (affineC f) x ⊕ affineD f` (`2^5 = 32` shifts, giving
   `2048 * 32 = 65,536` total functions, witnessed by an explicit bijection with `Fin 65536`).
2. Executable certificate checker `checkEa4Table (entries : Array Ea4Entry) : Bool` checking all
   `2,048` canonical nonlinear entries `(classId < 8, A, Ainv, b, c, d)` for `A * Ainv = I`,
   `Ainv * A = I`, and `applyEA (A, b, c, d) (canonRep classId) = canonNonlin i`.
3. Kernel-proved soundness (`checkEa4Table_sound`, `all_65536_mc_of_checked_table`) lifting the 8
   kernel-certified canonical classes in `Ea4Exact` via `mc_ea_invariant` to exact multiplicative
   complexity (`max MC = 3`) for all `65,536` 4-variable Boolean functions.
4. Kernel negative tests (`rfl`) rejecting perturbed affine witnesses, invalid inverse matrices,
   out-of-range class IDs, and wrong table sizes.
-/

namespace Xag

/-! ## Section 1: Möbius Inversion and Monomial Indicator Evaluation -/

def vecEq : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => true
  | _ + 1, u, v => (u 0 == v 0) && vecEq (fun i => u i.succ) (fun i => v i.succ)

def evalMonom : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => true
  | _ + 1, S, x => (!S 0 || x 0) && evalMonom (fun i => S i.succ) (fun i => x i.succ)

theorem anfCoeff_involutive : ∀ {n : Nat} (f : BoolFun n) (x : Vec n),
    anfCoeff (anfCoeff f) x = f x
  | 0, _, x => by
    have hx : x = Fin.elim0 := by funext i; exact i.elim0
    rw [hx]; rfl
  | _ + 1, f, x => by
    have hx : x = vecCons (x 0) (fun i => x i.succ) := (vecCons_eta x).symm
    rw [hx]
    cases x 0 with
    | false =>
      change anfCoeff (fun S => anfCoeff f (vecCons false S)) (fun i => x i.succ) =
             f (vecCons false (fun i => x i.succ))
      exact anfCoeff_involutive (fun y => f (vecCons false y)) (fun i => x i.succ)
    | true =>
      change xor (anfCoeff (fun S => anfCoeff f (vecCons false S)) (fun i => x i.succ))
                 (anfCoeff (fun S => anfCoeff f (vecCons true S)) (fun i => x i.succ)) =
             f (vecCons true (fun i => x i.succ))
      have h0 : (fun S => anfCoeff f (vecCons false S)) =
                anfCoeff (fun y => f (vecCons false y)) := rfl
      have h1 : (fun S => anfCoeff f (vecCons true S)) =
                fun S => xor (anfCoeff (fun y => f (vecCons false y)) S)
                             (anfCoeff (fun y => f (vecCons true y)) S) := rfl
      rw [h0, h1, anfCoeff_xor]
      rw [anfCoeff_involutive (fun y => f (vecCons false y)) (fun i => x i.succ)]
      rw [anfCoeff_involutive (fun y => f (vecCons true y)) (fun i => x i.succ)]
      cases f (vecCons false (fun i => x i.succ)) <;>
        cases f (vecCons true (fun i => x i.succ)) <;> rfl

theorem anfCoeff_monomInd : ∀ {n : Nat} (S : Vec n) (b : Bool) (x : Vec n),
    anfCoeff (fun T => if vecEq T S then b else false) x = (b && evalMonom S x)
  | 0, _, b, _ => by
    simp [anfCoeff, vecEq, evalMonom]
  | _ + 1, S, b, x => by
    simp only [anfCoeff, evalMonom]
    cases hS0 : S 0 with
    | false =>
      have hT0 : (fun T' => if vecEq (vecCons false T') S then b else false) =
                 (fun T' => if vecEq T' (fun i => S i.succ) then b else false) := by
        funext T'
        simp [vecEq, vecCons_zero, vecCons_succ, hS0]
      have hT1 : (fun T' => if vecEq (vecCons true T') S then b else false) =
                 (fun _ => false) := by
        funext T'
        simp [vecEq, vecCons_zero, hS0]
      cases x 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.true_and]
        rw [hT0]
        exact anfCoeff_monomInd (fun i => S i.succ) b (fun i => x i.succ)
      | true =>
        simp only [↓reduceIte, Bool.not_false, Bool.true_or, Bool.true_and]
        rw [hT0, hT1, anfCoeff_false, Bool.xor_false]
        exact anfCoeff_monomInd (fun i => S i.succ) b (fun i => x i.succ)
    | true =>
      have hT0 : (fun T' => if vecEq (vecCons false T') S then b else false) =
                 (fun _ => false) := by
        funext T'
        simp [vecEq, vecCons_zero, hS0]
      have hT1 : (fun T' => if vecEq (vecCons true T') S then b else false) =
                 (fun T' => if vecEq T' (fun i => S i.succ) then b else false) := by
        funext T'
        simp [vecEq, vecCons_zero, vecCons_succ, hS0]
      cases x 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.false_and,
                   Bool.and_false]
        rw [hT0]
        exact anfCoeff_false _
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.true_and]
        rw [hT0, hT1, anfCoeff_false, Bool.false_xor]
        exact anfCoeff_monomInd (fun i => S i.succ) b (fun i => x i.succ)

/-! ## Section 2: Bit-Packing Utilities and Exact 65,536 Bijection -/

def bitOf (v : Nat) (k : Nat) : Bool :=
  ((v >>> k) &&& 1) == 1

def natToVec4 (v : Nat) : Vec 4 :=
  fun i => bitOf v i.val

def vec4ToNat (x : Vec 4) : Nat :=
  (if x 0 then 1 else 0) +
  (if x 1 then 2 else 0) +
  (if x 2 then 4 else 0) +
  (if x 3 then 8 else 0)

def natToMat4 (v : Nat) : Mat 4 :=
  fun i j => bitOf v (4 * i.val + j.val)

def natToBool (v : Nat) : Bool :=
  (v &&& 1) == 1

theorem natToVec4_vec4ToNat (x : Vec 4) : natToVec4 (vec4ToNat x) = x := by
  revert x
  apply forall_vec4
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    (funext ⟨i, hi⟩; match i, hi with
      | 0, _ => simp [natToVec4, vec4ToNat, vec4, bitOf]
      | 1, _ => simp [natToVec4, vec4ToNat, vec4, bitOf]
      | 2, _ => simp [natToVec4, vec4ToNat, vec4, bitOf]
      | 3, _ => simp [natToVec4, vec4ToNat, vec4, bitOf])

theorem vec4ToNat_lt (x : Vec 4) : vec4ToNat x < 16 := by
  unfold vec4ToNat
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

theorem vec4ToNat_natToVec4 (m : Nat) (hm : m < 16) : vec4ToNat (natToVec4 m) = m := by
  match m, hm with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, hm => omega

/-- Decode a 16-bit truth table index (`Fin 65536`) into a 4-variable Boolean function. -/
def truthTableToFun4 (tt : Fin 65536) : BoolFun 4 :=
  fun x => bitOf tt.val (vec4ToNat x)

private def packBitsAux (f : BoolFun 4) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let bit := if f (natToVec4 k) then 1 <<< k else 0
    bit + packBitsAux f k

private theorem packBitsAux_lt (f : BoolFun 4) : ∀ k, packBitsAux f k < 2 ^ k
  | 0 => by simp [packBitsAux]
  | k + 1 => by
    simp only [packBitsAux]
    have ih := packBitsAux_lt f k
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow]
    cases f (natToVec4 k) <;> simp [Nat.pow_succ] <;> omega

/-- Encode any 4-variable Boolean function as its 16-bit truth table index (`Fin 65536`). -/
def fun4ToTruthTable (f : BoolFun 4) : Fin 65536 :=
  ⟨packBitsAux f 16, packBitsAux_lt f 16⟩

private theorem bitOf_packBitsAux (f : BoolFun 4) :
    ∀ k j, j < k → bitOf (packBitsAux f k) j = f (natToVec4 j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    simp only [packBitsAux]
    have ihlt := packBitsAux_lt f k
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt =>
      have hdiv : ((if f (natToVec4 k) then 2 ^ k else 0) + packBitsAux f k) / 2 ^ j =
                  (if f (natToVec4 k) then 2 ^ (k - j) else 0) + packBitsAux f k / 2 ^ j := by
        cases f (natToVec4 k) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hkj : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          rw [hkj, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
      have hmod : (((if f (natToVec4 k) then 2 ^ (k - j) else 0) + packBitsAux f k / 2 ^ j) % 2) =
                  ((packBitsAux f k / 2 ^ j) % 2) := by
        cases f (natToVec4 k) with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have heven : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
            have hkj' : k - j = (k - j - 1) + 1 := by omega
            exact (congrArg (2 ^ ·) hkj').trans (by rw [Nat.pow_succ, Nat.mul_comm])
          rw [heven, Nat.mul_add_mod]
      have hbit : bitOf ((if f (natToVec4 k) then 2 ^ k else 0) + packBitsAux f k) j =
                  bitOf (packBitsAux f k) j := by
        unfold bitOf
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
            Nat.and_one_is_mod, hdiv, hmod]
      rw [hbit]
      exact bitOf_packBitsAux f k j hlt
    | inr heq =>
      subst heq
      have hq : packBitsAux f j / 2 ^ j = 0 := Nat.div_eq_of_lt ihlt
      unfold bitOf
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      cases hf : f (natToVec4 j) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hq]
        rfl
      | true =>
        simp only [↓reduceIte]
        have hdiv : (2 ^ j + packBitsAux f j) / 2 ^ j = 1 + packBitsAux f j / 2 ^ j := by
          have := @Nat.mul_add_div (2 ^ j) (Nat.pow_pos (n := j) (by decide : 0 < 2)) 1 (packBitsAux f j)
          simpa using this
        rw [hdiv, hq]
        rfl

theorem truthTableToFun4_fun4ToTruthTable (f : BoolFun 4) :
    truthTableToFun4 (fun4ToTruthTable f) = f := by
  funext x
  unfold truthTableToFun4 fun4ToTruthTable
  rw [bitOf_packBitsAux f 16 (vec4ToNat x) (vec4ToNat_lt x), natToVec4_vec4ToNat]

private theorem packBitsAux_bitOf (v : Nat) :
    ∀ k, k ≤ 16 → packBitsAux (fun x => bitOf v (vec4ToNat x)) k = v % 2 ^ k
  | 0, _ => by simp [packBitsAux, Nat.pow_zero, Nat.mod_one]
  | k + 1, hk => by
    simp only [packBitsAux]
    have ih := packBitsAux_bitOf v k (Nat.le_of_succ_le hk)
    have hvk := vec4ToNat_natToVec4 k (Nat.lt_of_succ_le hk)
    rw [ih]
    simp only [hvk]
    have hpow : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow]
    unfold bitOf
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.pow_succ]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hmod_step : v % (2 ^ k * 2) = v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2) := by
      have h1 := Nat.div_add_mod v (2 ^ k)
      have h2 := Nat.div_add_mod (v / 2 ^ k) 2
      have hlt1 : v % 2 ^ k < 2 ^ k := Nat.mod_lt v hpos
      have hlt2 : v / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt3 : v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2) < 2 ^ k * 2 := by
        cases hq : v / 2 ^ k % 2 with
        | zero => omega
        | succ m =>
          have hm : m = 0 := by omega
          subst hm; omega
      have hdecomp : v = (2 ^ k * 2) * (v / 2 ^ k / 2) + (v % 2 ^ k + 2 ^ k * (v / 2 ^ k % 2)) := by
        have hmul : 2 ^ k * (2 * (v / 2 ^ k / 2) + v / 2 ^ k % 2) =
                    (2 ^ k * 2) * (v / 2 ^ k / 2) + 2 ^ k * (v / 2 ^ k % 2) := by
          rw [Nat.mul_add, Nat.mul_assoc]
        rw [← h2, hmul] at h1
        omega
      exact (congrArg (· % (2 ^ k * 2)) hdecomp).trans (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3])
    rw [hmod_step]
    have hmod2 : v / 2 ^ k % 2 = 0 ∨ v / 2 ^ k % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1, Nat.add_comm]

theorem fun4ToTruthTable_truthTableToFun4 (tt : Fin 65536) :
    fun4ToTruthTable (truthTableToFun4 tt) = tt := by
  apply Fin.ext
  unfold fun4ToTruthTable truthTableToFun4
  dsimp only
  rw [packBitsAux_bitOf tt.val 16 (Nat.le_refl 16)]
  exact Nat.mod_eq_of_lt tt.isLt

/-! ## Section 3: Canonical 11-Bit Nonlinear Decomposition (2,048 Classes × 32 Shifts) -/

/-- The 11 nonlinear monomial masks of degree ≥ 2 in 4 variables, indexed `0..10`. -/
def nonlinMask (k : Fin 11) : Vec 4 :=
  match k with
  | ⟨0, _⟩  => vec4 true true false false   -- x0*x1
  | ⟨1, _⟩  => vec4 true false true false   -- x0*x2
  | ⟨2, _⟩  => vec4 false true true false   -- x1*x2
  | ⟨3, _⟩  => vec4 true true true false    -- x0*x1*x2
  | ⟨4, _⟩  => vec4 true false false true   -- x0*x3
  | ⟨5, _⟩  => vec4 false true false true   -- x1*x3
  | ⟨6, _⟩  => vec4 true true false true    -- x0*x1*x3
  | ⟨7, _⟩  => vec4 false false true true   -- x2*x3
  | ⟨8, _⟩  => vec4 true false true true    -- x0*x2*x3
  | ⟨9, _⟩  => vec4 false true true true    -- x1*x2*x3
  | ⟨10, _⟩ => vec4 true true true true     -- x0*x1*x2*x3

/-- Evaluate the canonical nonlinear 4-variable Boolean function indexed by `idx : Fin 2048`. -/
def canonNonlin (idx : Fin 2048) : BoolFun 4 := fun x =>
  xor (bitOf idx.val 0 && evalMonom (nonlinMask 0) x)
  (xor (bitOf idx.val 1 && evalMonom (nonlinMask 1) x)
  (xor (bitOf idx.val 2 && evalMonom (nonlinMask 2) x)
  (xor (bitOf idx.val 3 && evalMonom (nonlinMask 3) x)
  (xor (bitOf idx.val 4 && evalMonom (nonlinMask 4) x)
  (xor (bitOf idx.val 5 && evalMonom (nonlinMask 5) x)
  (xor (bitOf idx.val 6 && evalMonom (nonlinMask 6) x)
  (xor (bitOf idx.val 7 && evalMonom (nonlinMask 7) x)
  (xor (bitOf idx.val 8 && evalMonom (nonlinMask 8) x)
  (xor (bitOf idx.val 9 && evalMonom (nonlinMask 9) x)
       (bitOf idx.val 10 && evalMonom (nonlinMask 10) x))))))))))

def nonlinIdxVal (f : BoolFun 4) : Nat :=
  (if anfCoeff f (nonlinMask 0)  then 1    else 0) +
  (if anfCoeff f (nonlinMask 1)  then 2    else 0) +
  (if anfCoeff f (nonlinMask 2)  then 4    else 0) +
  (if anfCoeff f (nonlinMask 3)  then 8    else 0) +
  (if anfCoeff f (nonlinMask 4)  then 16   else 0) +
  (if anfCoeff f (nonlinMask 5)  then 32   else 0) +
  (if anfCoeff f (nonlinMask 6)  then 64   else 0) +
  (if anfCoeff f (nonlinMask 7)  then 128  else 0) +
  (if anfCoeff f (nonlinMask 8)  then 256  else 0) +
  (if anfCoeff f (nonlinMask 9)  then 512  else 0) +
  (if anfCoeff f (nonlinMask 10) then 1024 else 0)

theorem nonlinIdxVal_lt (f : BoolFun 4) : nonlinIdxVal f < 2048 := by
  unfold nonlinIdxVal
  have hle : ∀ (b : Bool) (w : Nat), (if b then w else 0) ≤ w := fun b w => by
    cases b <;> simp
  have h0 := hle (anfCoeff f (nonlinMask 0)) 1
  have h1 := hle (anfCoeff f (nonlinMask 1)) 2
  have h2 := hle (anfCoeff f (nonlinMask 2)) 4
  have h3 := hle (anfCoeff f (nonlinMask 3)) 8
  have h4 := hle (anfCoeff f (nonlinMask 4)) 16
  have h5 := hle (anfCoeff f (nonlinMask 5)) 32
  have h6 := hle (anfCoeff f (nonlinMask 6)) 64
  have h7 := hle (anfCoeff f (nonlinMask 7)) 128
  have h8 := hle (anfCoeff f (nonlinMask 8)) 256
  have h9 := hle (anfCoeff f (nonlinMask 9)) 512
  have h10 := hle (anfCoeff f (nonlinMask 10)) 1024
  omega

def nonlinIdx (f : BoolFun 4) : Fin 2048 :=
  ⟨nonlinIdxVal f, nonlinIdxVal_lt f⟩

def affineC (f : BoolFun 4) : Vec 4 :=
  vec4 (anfCoeff f (vec4 true false false false))
       (anfCoeff f (vec4 false true false false))
       (anfCoeff f (vec4 false false true false))
       (anfCoeff f (vec4 false false false true))

def affineD (f : BoolFun 4) : Bool :=
  anfCoeff f (vec4 false false false false)

private theorem bitOf_nonlin_sum (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) :
    let v :=
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
      (if b9 then 512 else 0) + (if b10 then 1024 else 0)
    bitOf v 0 = b0 ∧ bitOf v 1 = b1 ∧ bitOf v 2 = b2 ∧ bitOf v 3 = b3 ∧
    bitOf v 4 = b4 ∧ bitOf v 5 = b5 ∧ bitOf v 6 = b6 ∧ bitOf v 7 = b7 ∧
    bitOf v 8 = b8 ∧ bitOf v 9 = b9 ∧ bitOf v 10 = b10 := by
  intro v
  have hbit : ∀ (lo hi : Nat) (b : Bool) (k : Nat),
      lo < 2 ^ k → bitOf (lo + (if b then 2 ^ k else 0) + hi * 2 ^ (k + 1)) k = b := by
    intro lo hi b k hlo
    unfold bitOf
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    rw [hpow]
    have hre : lo + (if b then 2 ^ k else 0) + hi * (2 ^ k * 2) =
               lo + 2 ^ k * ((if b then 1 else 0) + hi * 2) := by
      cases b <;> simp [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
    rw [hre, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
    cases b <;> simp [Nat.add_mul_mod_self_right]
  have hite : ∀ (b : Bool) (w : Nat), (if b then w else 0) = b.toNat * w := fun b w => by
    cases b <;> simp
  have hle : ∀ (b : Bool) (w : Nat), (if b then w else 0) ≤ w := fun b w => by
    cases b <;> simp
  have h0 := hle b0 1; have h1 := hle b1 2; have h2 := hle b2 4; have h3 := hle b3 8
  have h4 := hle b4 16; have h5 := hle b5 32; have h6 := hle b6 64; have h7 := hle b7 128
  have h8 := hle b8 256; have h9 := hle b9 512; have h10 := hle b10 1024
  have huse : ∀ (lo hi : Nat) (b : Bool) (k : Nat),
      lo < 2 ^ k → v = lo + (if b then 2 ^ k else 0) + hi * 2 ^ (k + 1) → bitOf v k = b := by
    intro lo hi b k hlo heq
    rw [heq]
    exact hbit lo hi b k hlo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huse 0 ((if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0) +
      (if b4 then 8 else 0) + (if b5 then 16 else 0) + (if b6 then 32 else 0) +
      (if b7 then 64 else 0) + (if b8 then 128 else 0) + (if b9 then 256 else 0) +
      (if b10 then 512 else 0)) b0 0 (by decide) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse (if b0 then 1 else 0)
      ((if b2 then 1 else 0) + (if b3 then 2 else 0) + (if b4 then 4 else 0) +
       (if b5 then 8 else 0) + (if b6 then 16 else 0) + (if b7 then 32 else 0) +
       (if b8 then 64 else 0) + (if b9 then 128 else 0) + (if b10 then 256 else 0))
      b1 1 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0))
      ((if b3 then 1 else 0) + (if b4 then 2 else 0) + (if b5 then 4 else 0) +
       (if b6 then 8 else 0) + (if b7 then 16 else 0) + (if b8 then 32 else 0) +
       (if b9 then 64 else 0) + (if b10 then 128 else 0))
      b2 2 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0))
      ((if b4 then 1 else 0) + (if b5 then 2 else 0) + (if b6 then 4 else 0) +
       (if b7 then 8 else 0) + (if b8 then 16 else 0) + (if b9 then 32 else 0) +
       (if b10 then 64 else 0))
      b3 3 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0))
      ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
       (if b8 then 8 else 0) + (if b9 then 16 else 0) + (if b10 then 32 else 0))
      b4 4 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0))
      ((if b6 then 1 else 0) + (if b7 then 2 else 0) + (if b8 then 4 else 0) +
       (if b9 then 8 else 0) + (if b10 then 16 else 0))
      b5 5 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))
      ((if b7 then 1 else 0) + (if b8 then 2 else 0) + (if b9 then 4 else 0) +
       (if b10 then 8 else 0))
      b6 6 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0))
      ((if b8 then 1 else 0) + (if b9 then 2 else 0) + (if b10 then 4 else 0))
      b7 7 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0))
      ((if b9 then 1 else 0) + (if b10 then 2 else 0))
      b8 8 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0))
      (if b10 then 1 else 0)
      b9 9 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)
  · exact huse ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0) +
      (if b9 then 512 else 0))
      0 b10 10 (by simp only [Nat.pow_succ, Nat.pow_zero]; omega) (by simp only [v, hite, Nat.pow_succ, Nat.pow_zero]; omega)

/-- Pointwise decomposition of any `c : Vec 4 → Bool` into its 16 indicator functions. -/
private theorem fun4_ind_decomp (c : Vec 4 → Bool) (T : Vec 4) :
    c T =
    xor (xor (if vecEq T (nonlinMask 0)  then c (nonlinMask 0)  else false)
        (xor (if vecEq T (nonlinMask 1)  then c (nonlinMask 1)  else false)
        (xor (if vecEq T (nonlinMask 2)  then c (nonlinMask 2)  else false)
        (xor (if vecEq T (nonlinMask 3)  then c (nonlinMask 3)  else false)
        (xor (if vecEq T (nonlinMask 4)  then c (nonlinMask 4)  else false)
        (xor (if vecEq T (nonlinMask 5)  then c (nonlinMask 5)  else false)
        (xor (if vecEq T (nonlinMask 6)  then c (nonlinMask 6)  else false)
        (xor (if vecEq T (nonlinMask 7)  then c (nonlinMask 7)  else false)
        (xor (if vecEq T (nonlinMask 8)  then c (nonlinMask 8)  else false)
        (xor (if vecEq T (nonlinMask 9)  then c (nonlinMask 9)  else false)
             (if vecEq T (nonlinMask 10) then c (nonlinMask 10) else false)))))))))))
        (xor (xor (if vecEq T (vec4 true false false false) then c (vec4 true false false false) else false)
             (xor (if vecEq T (vec4 false true false false) then c (vec4 false true false false) else false)
             (xor (if vecEq T (vec4 false false true false) then c (vec4 false false true false) else false)
                  (if vecEq T (vec4 false false false true) then c (vec4 false false false true) else false))))
             (if vecEq T (vec4 false false false false) then c (vec4 false false false false) else false)) := by
  revert T
  apply forall_vec4
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [nonlinMask, vecEq, vec4]

private theorem evalMonom_e0 : ∀ x : Vec 4, evalMonom (vec4 true false false false) x = x 0 :=
  forall_vec4 (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

private theorem evalMonom_e1 : ∀ x : Vec 4, evalMonom (vec4 false true false false) x = x 1 :=
  forall_vec4 (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

private theorem evalMonom_e2 : ∀ x : Vec 4, evalMonom (vec4 false false true false) x = x 2 :=
  forall_vec4 (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

private theorem evalMonom_e3 : ∀ x : Vec 4, evalMonom (vec4 false false false true) x = x 3 :=
  forall_vec4 (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

private theorem evalMonom_zero : ∀ x : Vec 4, evalMonom (vec4 false false false false) x = true :=
  forall_vec4 (fun b0 b1 b2 b3 => by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl)

theorem boolFun4_decomp (f : BoolFun 4) (x : Vec 4) :
    f x = xor (canonNonlin (nonlinIdx f) x) (xor (dot (affineC f) x) (affineD f)) := by
  have hinv := (anfCoeff_involutive f x).symm
  rw [hinv]
  rw [anfCoeff_congr (fun4_ind_decomp (anfCoeff f)) x]
  simp only [anfCoeff_xor, anfCoeff_monomInd]
  have hb := bitOf_nonlin_sum
    (anfCoeff f (nonlinMask 0)) (anfCoeff f (nonlinMask 1)) (anfCoeff f (nonlinMask 2))
    (anfCoeff f (nonlinMask 3)) (anfCoeff f (nonlinMask 4)) (anfCoeff f (nonlinMask 5))
    (anfCoeff f (nonlinMask 6)) (anfCoeff f (nonlinMask 7)) (anfCoeff f (nonlinMask 8))
    (anfCoeff f (nonlinMask 9)) (anfCoeff f (nonlinMask 10))
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  unfold canonNonlin nonlinIdx nonlinIdxVal
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hdot :
      dot (affineC f) x =
      xor (anfCoeff f (vec4 true false false false) && evalMonom (vec4 true false false false) x)
      (xor (anfCoeff f (vec4 false true false false) && evalMonom (vec4 false true false false) x)
      (xor (anfCoeff f (vec4 false false true false) && evalMonom (vec4 false false true false) x)
           (anfCoeff f (vec4 false false false true) && evalMonom (vec4 false false false true) x))) := by
    rw [evalMonom_e0, evalMonom_e1, evalMonom_e2, evalMonom_e3]
    change xor (anfCoeff f (vec4 true false false false) && x 0)
           (xor (anfCoeff f (vec4 false true false false) && x 1)
           (xor (anfCoeff f (vec4 false false true false) && x 2)
           (xor (anfCoeff f (vec4 false false false true) && x 3) false))) = _
    rw [Bool.xor_false]
  have hd :
      affineD f = (anfCoeff f (vec4 false false false false) && evalMonom (vec4 false false false false) x) := by
    rw [evalMonom_zero]
    unfold affineD
    exact (Bool.and_true _).symm
  rw [hdot, hd]

theorem matMul_id_id {n : Nat} : matMul (matId (n := n)) matId = matId := by
  funext i j
  unfold matMul matId
  have h : (fun k => (i == k) && (k == j)) = (fun k => if i == k then (k == j) else false) := by
    funext k; cases (i == k) <;> rfl
  rw [h]
  exact xorFold_ite_eq_rev i (fun k => k == j)

/-- Pure affine shift EA transform `x ↦ x`, output `⊕ (c · x ⊕ d)`. -/
def affineShiftEA {n : Nat} (c : Vec n) (d : Bool) : EATransform n where
  A := matId
  Ainv := matId
  hAAinv := matMul_id_id
  hAinvA := matMul_id_id
  b := fun _ => false
  c := c
  d := d

theorem applyEA_affineShift {n : Nat} (c : Vec n) (d : Bool) (g : BoolFun n) (x : Vec n) :
    applyEA (affineShiftEA c d) g x = xor (g x) (xor (dot c x) d) := by
  unfold applyEA affineShiftEA affMap
  simp only [matVecMul_id, vecXor_false_right]

theorem mcExact_iff_canonNonlin (f : BoolFun 4) (k : Nat) :
    McExact f k ↔ McExact (canonNonlin (nonlinIdx f)) k := by
  have heq : ∀ x, f x = applyEA (affineShiftEA (affineC f) (affineD f)) (canonNonlin (nonlinIdx f)) x := by
    intro x
    rw [applyEA_affineShift]
    exact boolFun4_decomp f x
  exact (mcExact_congr heq).trans (mcExact_ea_invariant _ _ _)

/-! ## Section 4: Executable EA(4) Witness Table Checker and Kernel Soundness -/

structure Ea4Entry where
  classId : Nat
  matA : Nat
  matAinv : Nat
  biasB : Nat
  linC : Nat
  constD : Nat
  deriving Repr, DecidableEq

def allFin4 (P : Fin 4 → Bool) : Bool :=
  P 0 && P 1 && P 2 && P 3

theorem allFin4_spec {P : Fin 4 → Bool} (h : allFin4 P = true) (i : Fin 4) : P i = true := by
  unfold allFin4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

def allVec4 (P : Vec 4 → Bool) : Bool :=
  P (vec4 false false false false) && P (vec4 true  false false false) &&
  P (vec4 false true  false false) && P (vec4 true  true  false false) &&
  P (vec4 false false true  false) && P (vec4 true  false true  false) &&
  P (vec4 false true  true  false) && P (vec4 true  true  true  false) &&
  P (vec4 false false false true)  && P (vec4 true  false false true)  &&
  P (vec4 false true  false true)  && P (vec4 true  true  false true)  &&
  P (vec4 false false true  true)  && P (vec4 true  false true  true)  &&
  P (vec4 false true  true  true)  && P (vec4 true  true  true  true)

theorem allVec4_spec {P : Vec 4 → Bool} (h : allVec4 P = true) : ∀ x : Vec 4, P x = true := by
  unfold allVec4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  apply forall_vec4
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · exact h0
  · exact h8
  · exact h4
  · exact h12
  · exact h2
  · exact h10
  · exact h6
  · exact h14
  · exact h1
  · exact h9
  · exact h5
  · exact h13
  · exact h3
  · exact h11
  · exact h7
  · exact h15

def checkMatMulId (A B : Mat 4) : Bool :=
  allFin4 (fun i => allFin4 (fun j => matMul A B i j == matId i j))

theorem checkMatMulId_sound {A B : Mat 4} (h : checkMatMulId A B = true) :
    matMul A B = matId := by
  funext i j
  have hi := allFin4_spec h i
  have hij := allFin4_spec hi j
  exact beq_iff_eq.mp hij

def applyEARaw (A : Mat 4) (b c : Vec 4) (d : Bool) (f : BoolFun 4) : BoolFun 4 :=
  fun x => xor (f (affMap A b x)) (xor (dot c x) d)

def checkEa4Entry (idx : Nat) (e : Ea4Entry) : Bool :=
  if hidx : idx < 2048 then
    if hc : e.classId < 8 then
      if e.matA < 65536 && e.matAinv < 65536 && e.biasB < 16 && e.linC < 16 && e.constD < 2 then
        let A := natToMat4 e.matA
        let Ainv := natToMat4 e.matAinv
        let b := natToVec4 e.biasB
        let c := natToVec4 e.linC
        let d := natToBool e.constD
        checkMatMulId A Ainv &&
        checkMatMulId Ainv A &&
        allVec4 (fun x =>
          applyEARaw A b c d (canonRep ⟨e.classId, hc⟩) x == canonNonlin ⟨idx, hidx⟩ x)
      else false
    else false
  else false

def checkEa4Loop (entries : Array Ea4Entry) : Nat → Bool
  | 0 => true
  | k + 1 =>
    match entries[k]? with
    | none => false
    | some e =>
      if checkEa4Entry k e then checkEa4Loop entries k else false

def checkEa4Table (entries : Array Ea4Entry) : Bool :=
  entries.size == 2048 && checkEa4Loop entries 2048

theorem checkEa4Entry_sound {idx : Fin 2048} {e : Ea4Entry}
    (h : checkEa4Entry idx.val e = true) :
    ∃ hc : e.classId < 8, McExact (canonNonlin idx) (canonMc ⟨e.classId, hc⟩) := by
  unfold checkEa4Entry at h
  simp only [idx.isLt, ↓reduceDIte] at h
  split at h
  · rename_i hc
    split at h
    · simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨hAA, hAAi⟩, hEq⟩
      let T : EATransform 4 :=
        { A := natToMat4 e.matA
          Ainv := natToMat4 e.matAinv
          hAAinv := checkMatMulId_sound hAA
          hAinvA := checkMatMulId_sound hAAi
          b := natToVec4 e.biasB
          c := natToVec4 e.linC
          d := natToBool e.constD }
      have hpoint : ∀ x : Vec 4, applyEA T (canonRep ⟨e.classId, hc⟩) x = canonNonlin idx x := by
        intro x
        exact beq_iff_eq.mp (allVec4_spec hEq x)
      have hcanon := ea4_canon_exact ⟨e.classId, hc⟩
      have hea := (mcExact_ea_invariant T (canonRep ⟨e.classId, hc⟩) (canonMc ⟨e.classId, hc⟩)).mpr hcanon
      exact ⟨hc, (mcExact_congr hpoint).mp hea⟩
    · cases h
  · cases h

theorem checkEa4Loop_sound (entries : Array Ea4Entry) :
    ∀ k : Nat, checkEa4Loop entries k = true →
    ∀ i : Nat, i < k → ∃ e, entries[i]? = some e ∧ checkEa4Entry i e = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    unfold checkEa4Loop at h
    cases he : entries[k]? with
    | none => simp [he] at h
    | some e =>
      simp only [he] at h
      cases hc : checkEa4Entry k e with
      | false => simp [hc] at h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact checkEa4Loop_sound entries k h i hlt
        | inr heq => subst heq; exact ⟨e, he, hc⟩

theorem checkEa4Table_sound (entries : Array Ea4Entry)
    (h : checkEa4Table entries = true) (idx : Fin 2048) :
    ∃ (e : Ea4Entry) (hc : e.classId < 8),
      entries[idx.val]? = some e ∧
      McExact (canonNonlin idx) (canonMc ⟨e.classId, hc⟩) := by
  unfold checkEa4Table at h
  simp only [Bool.and_eq_true] at h
  rcases checkEa4Loop_sound entries 2048 h.2 idx.val idx.isLt with ⟨e, he, hchk⟩
  rcases checkEa4Entry_sound (idx := idx) hchk with ⟨hc, hexact⟩
  exact ⟨e, hc, he, hexact⟩

/-- Master lifting theorem: a checked 2,048-entry EA(4) witness table certifies exact
multiplicative complexity (`≤ 3`) for EVERY 4-variable Boolean function `f : BoolFun 4`. -/
theorem all_65536_mc_of_checked_table (entries : Array Ea4Entry)
    (h : checkEa4Table entries = true) (f : BoolFun 4) :
    ∃ (cid : Fin 8),
      (∃ e, entries[(nonlinIdx f).val]? = some e ∧ e.classId = cid.val) ∧
      McExact f (canonMc cid) ∧ canonMc cid ≤ 3 := by
  rcases checkEa4Table_sound entries h (nonlinIdx f) with ⟨e, hc, he, hnl⟩
  refine ⟨⟨e.classId, hc⟩, ⟨e, he, rfl⟩, ?_, canonMc_le_three ⟨e.classId, hc⟩⟩
  exact (mcExact_iff_canonNonlin f (canonMc ⟨e.classId, hc⟩)).mpr hnl

/-- Explicit truth-table corollary over all `65,536` functions `tt : Fin 65536`. -/
theorem all_65536_tt_mc_of_checked_table (entries : Array Ea4Entry)
    (h : checkEa4Table entries = true) (tt : Fin 65536) :
    ∃ (cid : Fin 8), McExact (truthTableToFun4 tt) (canonMc cid) ∧ canonMc cid ≤ 3 := by
  rcases all_65536_mc_of_checked_table entries h (truthTableToFun4 tt) with ⟨cid, _, hexact, hle⟩
  exact ⟨cid, hexact, hle⟩

/-! ## Section 5: Kernel-Verified Positive Sanity & Negative Rejection Tests (`rfl`) -/

/-- Identity 4×4 matrix bit-encoding: bits 0, 5, 10, 15 = `1 + 32 + 1024 + 32768 = 33825`. -/
def mat4IdBits : Nat := 33825

/-- Valid witness for `canonNonlin 1 = x0*x1` from Class 1 (`x0*x1`) via the identity EA map. -/
def validEntryIdx1 : Ea4Entry :=
  { classId := 1, matA := mat4IdBits, matAinv := mat4IdBits, biasB := 0, linC := 0, constD := 0 }

/-- Perturbed witness with valid invertible matrix `I` but perturbed input bias `b = (1,0,0,0)`. -/
def perturbedAffineEntry : Ea4Entry :=
  { classId := 1, matA := mat4IdBits, matAinv := mat4IdBits, biasB := 1, linC := 0, constD := 0 }

/-- Perturbed witness with singular matrix `A` (bit 0 cleared: `33824`) failing `A * Ainv = I`. -/
def perturbedMatrixEntry : Ea4Entry :=
  { classId := 1, matA := 33824, matAinv := mat4IdBits, biasB := 0, linC := 0, constD := 0 }

/-- Perturbed witness with wrong linear offset `c = (1,0,0,0)`. -/
def perturbedLinearOffsetEntry : Ea4Entry :=
  { classId := 1, matA := mat4IdBits, matAinv := mat4IdBits, biasB := 0, linC := 1, constD := 0 }

/-- Invalid witness with out-of-range `classId = 8`. -/
def badClassEntry : Ea4Entry :=
  { classId := 8, matA := mat4IdBits, matAinv := mat4IdBits, biasB := 0, linC := 0, constD := 0 }

theorem checkEa4Entry_valid_idx1_true : checkEa4Entry 1 validEntryIdx1 = true := rfl

theorem checkEa4Entry_perturbed_affine_false :
    checkEa4Entry 1 perturbedAffineEntry = false := rfl

theorem checkEa4Entry_perturbed_matrix_false :
    checkEa4Entry 1 perturbedMatrixEntry = false := rfl

theorem checkEa4Entry_perturbed_linear_offset_false :
    checkEa4Entry 1 perturbedLinearOffsetEntry = false := rfl

theorem checkEa4Entry_bad_class_false :
    checkEa4Entry 1 badClassEntry = false := rfl

theorem checkEa4Table_empty_false : checkEa4Table #[] = false := rfl

theorem checkEa4Table_wrong_size_false : checkEa4Table #[validEntryIdx1] = false := rfl

end Xag
