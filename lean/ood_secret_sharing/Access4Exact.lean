import MonDuality
import BenalohLeichter

/-!
# Exact Monotone Formula Complexity of All 166 Non-Constant 4-Party Access Structures

Standalone Lean 4 formalization (`Init`/`Std` only, zero Mathlib, pure kernel `rfl`, zero custom axioms):
- Encodes 4-variable Boolean functions as 16-bit truth-table masks (`BitMask16 := Nat`).
- Proves exact Dedekind completeness: every non-constant 4-variable monotone Boolean function
  decomposes as `lo + 256 * hi` with `lo, hi ∈ mon3List` (`|mon3List| = 20`) and `lo &&& hi = lo`
  (covering all `166 = M(4) - 2` non-constant monotone 4-party access structures).
- Implements a bottom-up tree-formula layer-closure checker `checkMonFormula4Table` over a
  depth-8 balanced witness tree (`MaskTree`) and 6 exact layer lists (`l1..l6`, max length 52),
  and proves `checkMonFormula4Table_sound`:
  verifying witness formulas + Dedekind completeness + bottom-up layer closure proves exact
  `MonFormulaExact f d` (both lower bound and upper bound!) for ALL 166 functions.
- Certifies the complete 166-entry exact table `table166` in the pure Lean 4 kernel by `rfl`:
  - `all_166_monotone4_exact`
  - `c4_access_exact_4` (`C_4 = 4` shares: `(x0|x2)&(x1|x3)`)
  - `p4_access_exact_5` (`P_4 = 5` shares: `(x1&(x0|x2))|(x2&x3)`)
  - `diamond_access_exact_6` (`Diamond = 6` shares: `(x0&x2)|((x0|x2)&(x1|x3))`)
  - `k4_access_exact_8` (`K_4 = 8` shares: `((x0&x1)|(x2&x3))|((x0|x1)&(x2&x3))`)
  - Explicit invalid-formula & corrupted-table rejection theorems proved by `rfl`.
-/

/-- 16-bit truth table encoding of a 4-variable Boolean function (bit `x` = `f(x)` for `x < 16`). -/
abbrev BitMask16 := Nat

/-! ## 4-Variable Truth-Table Encoding & Formula Evaluation -/

/-- Encode a 4-party coalition `x : Fin 4 → Bool` as an integer in `0 .. 15`. -/
def encode4 (x : Fin 4 → Bool) : Nat :=
  (if x ⟨0, by omega⟩ then 1 else 0) +
  (if x ⟨1, by omega⟩ then 2 else 0) +
  (if x ⟨2, by omega⟩ then 4 else 0) +
  (if x ⟨3, by omega⟩ then 8 else 0)

theorem encode4_lt (x : Fin 4 → Bool) : encode4 x < 16 := by
  simp only [encode4]
  cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
    cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> decide

/-- Decode an integer `idx` into a 4-party coalition `Fin 4 → Bool`. -/
def decode4 (idx : Nat) : Fin 4 → Bool :=
  fun i => idx.testBit i.val

theorem decode4_encode4 (x : Fin 4 → Bool) : decode4 (encode4 x) = x := by
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [decode4, encode4]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
      cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl
  | _ + 4, h => omega

theorem encode4_decode4 {idx : Nat} (h : idx < 16) : encode4 (decode4 idx) = idx := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

/-- Decode a 16-bit mask into a 4-variable Boolean function. -/
def ofMask4 (m : BitMask16) (x : Fin 4 → Bool) : Bool :=
  m.testBit (encode4 x)

/-- Single-bit mask helper. -/
def maskBit (b : Bool) (pos : Nat) : Nat :=
  if b then 1 <<< pos else 0

theorem maskBit_lt {pos : Nat} (b : Bool) (h : pos < 16) : maskBit b pos < 65536 := by
  cases b
  · simp [maskBit]
  · simp only [maskBit, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ pos < 2 ^ 16 := Nat.pow_lt_pow_right (by omega) h
    simpa using hpow

theorem testBit_maskBit (b : Bool) (pos k : Nat) :
    (maskBit b pos).testBit k = (b && decide (pos = k)) := by
  cases b
  · simp [maskBit]
  · simp [maskBit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

/-- Encode any 4-variable Boolean function as a 16-bit truth-table mask. -/
def toMask4 (f : (Fin 4 → Bool) → Bool) : BitMask16 :=
  maskBit (f (decode4 0)) 0 ||| maskBit (f (decode4 1)) 1 |||
  maskBit (f (decode4 2)) 2 ||| maskBit (f (decode4 3)) 3 |||
  maskBit (f (decode4 4)) 4 ||| maskBit (f (decode4 5)) 5 |||
  maskBit (f (decode4 6)) 6 ||| maskBit (f (decode4 7)) 7 |||
  maskBit (f (decode4 8)) 8 ||| maskBit (f (decode4 9)) 9 |||
  maskBit (f (decode4 10)) 10 ||| maskBit (f (decode4 11)) 11 |||
  maskBit (f (decode4 12)) 12 ||| maskBit (f (decode4 13)) 13 |||
  maskBit (f (decode4 14)) 14 ||| maskBit (f (decode4 15)) 15

theorem toMask4_lt (f : (Fin 4 → Bool) → Bool) : toMask4 f < 65536 := by
  have hpow : (65536 : Nat) = 2 ^ 16 := rfl
  rw [hpow]
  simp only [toMask4]
  repeat' apply Nat.or_lt_two_pow
  all_goals exact maskBit_lt _ (by omega)

theorem testBit_toMask4 (f : (Fin 4 → Bool) → Bool) {k : Nat} (hk : k < 16) :
    (toMask4 f).testBit k = f (decode4 k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp only [toMask4, Nat.testBit_or, testBit_maskBit]
    simp
  | _ + 16, h => omega

theorem ofMask4_toMask4 (f : (Fin 4 → Bool) → Bool) (x : Fin 4 → Bool) :
    ofMask4 (toMask4 f) x = f x := by
  rw [ofMask4, testBit_toMask4 f (encode4_lt x), decode4_encode4]

theorem eq_of_testBit_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ k < w, a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · exact h k hk
  · have hle : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hle),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)]

/-- Truth-table masks of the 4 single variables `x0, x1, x2, x3`. -/
def varMask4 : Fin 4 → BitMask16
  | ⟨0, _⟩ => 0xaaaa
  | ⟨1, _⟩ => 0xcccc
  | ⟨2, _⟩ => 0xf0f0
  | ⟨3, _⟩ => 0xff00

/-- Evaluate a 4-variable monotone formula directly into its 16-bit truth-table mask. -/
def evalFormula4Mask : MonFormula 4 → BitMask16
  | .var i => varMask4 i
  | .and l r => evalFormula4Mask l &&& evalFormula4Mask r
  | .or l r => evalFormula4Mask l ||| evalFormula4Mask r

theorem evalFormula4Mask_lt : (F : MonFormula 4) → evalFormula4Mask F < 65536
  | .var ⟨0, _⟩ => by simp [evalFormula4Mask, varMask4]
  | .var ⟨1, _⟩ => by simp [evalFormula4Mask, varMask4]
  | .var ⟨2, _⟩ => by simp [evalFormula4Mask, varMask4]
  | .var ⟨3, _⟩ => by simp [evalFormula4Mask, varMask4]
  | .and l r => Nat.and_lt_two_pow (n := 16) _ (evalFormula4Mask_lt r)
  | .or l r => Nat.or_lt_two_pow (n := 16) (evalFormula4Mask_lt l) (evalFormula4Mask_lt r)

theorem evalFormula4Mask_sound :
    (F : MonFormula 4) → (x : Fin 4 → Bool) →
    ofMask4 (evalFormula4Mask F) x = evalMonFormula F x
  | .var ⟨0, _⟩, x => by
    simp only [evalFormula4Mask, varMask4, ofMask4, encode4, evalMonFormula]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
      cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl
  | .var ⟨1, _⟩, x => by
    simp only [evalFormula4Mask, varMask4, ofMask4, encode4, evalMonFormula]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
      cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl
  | .var ⟨2, _⟩, x => by
    simp only [evalFormula4Mask, varMask4, ofMask4, encode4, evalMonFormula]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
      cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl
  | .var ⟨3, _⟩, x => by
    simp only [evalFormula4Mask, varMask4, ofMask4, encode4, evalMonFormula]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
      cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> rfl
  | .and l r, x => by
    simp only [evalFormula4Mask, ofMask4, Nat.testBit_and, evalMonFormula]
    rw [← ofMask4, ← ofMask4, evalFormula4Mask_sound l x, evalFormula4Mask_sound r x]
  | .or l r, x => by
    simp only [evalFormula4Mask, ofMask4, Nat.testBit_or, evalMonFormula]
    rw [← ofMask4, ← ofMask4, evalFormula4Mask_sound l x, evalFormula4Mask_sound r x]

theorem evalFormula4Mask_eq_toMask4_iff (F : MonFormula 4) (f : (Fin 4 → Bool) → Bool) :
    evalFormula4Mask F = toMask4 f ↔ ComputesMonFormula F f := by
  constructor
  · intro h x
    rw [← evalFormula4Mask_sound F x, h, ofMask4_toMask4]
  · intro h
    apply eq_of_testBit_lt (w := 16) (evalFormula4Mask_lt F) (toMask4_lt f)
    intro k hk
    rw [testBit_toMask4 f hk, ← h (decode4 k), ← evalFormula4Mask_sound F (decode4 k),
        ofMask4, encode4_decode4 hk]

/-! ## Monotonicity & Exact Dedekind Decomposition of All 166 Non-Constant 4-Var Functions -/

/-- Semantic monotonicity predicate for a 4-party access structure. -/
def isMonotone4 (f : (Fin 4 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 4 → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- Non-constant monotone 4-party access structure (`0 < f < 1`). -/
def isNonConstMon4 (f : (Fin 4 → Bool) → Bool) : Prop :=
  isMonotone4 f ∧ (∃ x, f x = false) ∧ (∃ x, f x = true)

private def isMon2Mask (u : Nat) : Prop :=
  ∀ x < 4, ∀ i < 2, u.testBit x = true → u.testBit (x ||| (1 <<< i)) = true

private def isMon3Mask (v : Nat) : Prop :=
  ∀ x < 8, ∀ i < 3, v.testBit x = true → v.testBit (x ||| (1 <<< i)) = true

private def isMon4Mask (m : Nat) : Prop :=
  ∀ x < 16, ∀ i < 4, m.testBit x = true → m.testBit (x ||| (1 <<< i)) = true

/-- The 6 monotone 2-variable Boolean truth tables (`M(2) = 6`). -/
def mon2List : List Nat := [0, 8, 10, 12, 14, 15]

/-- The 20 monotone 3-variable Boolean truth tables (`M(3) = 20`) via Dedekind recursion. -/
def mon3List : List Nat :=
  [0, 128, 160, 192, 224, 240, 136, 168, 200, 232, 248, 170, 234, 250, 204, 236, 252, 238, 254, 255]

theorem mon3List_eq_dedekind :
    mon3List =
      mon2List.flatMap (fun a =>
        (mon2List.filter fun b => (a &&& b) == a).map fun b => a + 16 * b) := rfl

theorem mon3List_length : mon3List.length = 20 := rfl

private def countValidHi (lo : Nat) : List Nat → Nat
  | [] => 0
  | hi :: rest =>
    let add :=
      if Nat.beq (lo &&& hi) lo then
        let m := lo + 256 * hi
        if Nat.beq m 0 || Nat.beq m 65535 then 0 else 1
      else 0
    add + countValidHi lo rest

private def countMon4Aux : List Nat → Nat
  | [] => 0
  | lo :: rest => countValidHi lo mon3List + countMon4Aux rest

/-- Exact Dedekind count of non-constant 4-variable monotone Boolean functions (`M(4) - 2 = 166`). -/
def countMon4NonConst : Nat := countMon4Aux mon3List

theorem countMon4NonConst_eq_166 : countMon4NonConst = 166 := rfl

private theorem mem_mon2List {u : Nat} (hu : u < 16) (hMon : isMon2Mask u) : u ∈ mon2List := by
  match u, hu with
  | 0, _ | 8, _ | 10, _ | 12, _ | 14, _ | 15, _ => simp [mon2List]
  | 1, _ => exact absurd (hMon 0 (by omega) 0 (by omega) rfl) (by decide)
  | 2, _ => exact absurd (hMon 1 (by omega) 1 (by omega) rfl) (by decide)
  | 3, _ => exact absurd (hMon 0 (by omega) 1 (by omega) rfl) (by decide)
  | 4, _ => exact absurd (hMon 2 (by omega) 0 (by omega) rfl) (by decide)
  | 5, _ => exact absurd (hMon 0 (by omega) 0 (by omega) rfl) (by decide)
  | 6, _ => exact absurd (hMon 1 (by omega) 1 (by omega) rfl) (by decide)
  | 7, _ => exact absurd (hMon 1 (by omega) 1 (by omega) rfl) (by decide)
  | 9, _ => exact absurd (hMon 0 (by omega) 0 (by omega) rfl) (by decide)
  | 11, _ => exact absurd (hMon 0 (by omega) 1 (by omega) rfl) (by decide)
  | 13, _ => exact absurd (hMon 0 (by omega) 0 (by omega) rfl) (by decide)
  | _ + 16, h => omega

private theorem land_eq_left_of_imp {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ k < w, a.testBit k = true → b.testBit k = true) : (a &&& b) = a := by
  apply eq_of_testBit_lt (w := w) (Nat.and_lt_two_pow _ hb) ha
  intro k hk
  rw [Nat.testBit_and]
  cases hak : a.testBit k
  · rfl
  · simp [h k hk hak]

private theorem lor_bit_lt4 {x i : Nat} (hx : x < 4) (hi : i < 2) : x ||| (1 <<< i) < 4 := by
  match x, hx, i, hi with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _ => decide
  | _ + 4, h, _, _ => omega
  | _, _, _ + 2, h => omega

private theorem lor_four_eq_add {x : Nat} (hx : x < 4) : x ||| (1 <<< 2) = x + 4 := by
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, h => omega

private theorem lor_bit_lt8 {x i : Nat} (hx : x < 8) (hi : i < 3) : x ||| (1 <<< i) < 8 := by
  match x, hx, i, hi with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ => decide
  | _ + 8, h, _, _ => omega
  | _, _, _ + 3, h => omega

private theorem lor_eight_eq_add {x : Nat} (hx : x < 8) : x ||| (1 <<< 3) = x + 8 := by
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, h => omega

private theorem lor_shift_add4 {x i : Nat} (hx : x < 4) (hi : i < 2) :
    (x + 4) ||| (1 <<< i) = (x ||| (1 <<< i)) + 4 := by
  match x, hx, i, hi with
  | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _ => rfl
  | _ + 4, h, _, _ => omega
  | _, _, _ + 2, h => omega

private theorem lor_shift_add8 {x i : Nat} (hx : x < 8) (hi : i < 3) :
    (x + 8) ||| (1 <<< i) = (x ||| (1 <<< i)) + 8 := by
  match x, hx, i, hi with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ => rfl
  | _ + 8, h, _, _ => omega
  | _, _, _ + 3, h => omega

private theorem testBit_mod16 {v k : Nat} (hk : k < 4) : (v % 16).testBit k = v.testBit k := by
  have h := Nat.testBit_mod_two_pow v 4 k
  simpa [hk] using h

private theorem testBit_div16 (v k : Nat) : (v / 16).testBit k = v.testBit (k + 4) := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem testBit_mod256 {m k : Nat} (hk : k < 8) : (m % 256).testBit k = m.testBit k := by
  have h := Nat.testBit_mod_two_pow m 8 k
  simpa [hk] using h

private theorem testBit_div256 (m k : Nat) : (m / 256).testBit k = m.testBit (k + 8) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem mem_mon3List {v : Nat} (hv : v < 256) (hMon : isMon3Mask v) : v ∈ mon3List := by
  let a := v % 16
  let b := v / 16
  have ha_lt : a < 16 := Nat.mod_lt v (by omega)
  have hb_lt : b < 16 := by omega
  have ha_mon : isMon2Mask a := by
    intro x hx i hi hbit
    rw [testBit_mod16 hx] at hbit
    rw [testBit_mod16 (lor_bit_lt4 hx hi)]
    exact hMon x (by omega) i (by omega) hbit
  have hb_mon : isMon2Mask b := by
    intro x hx i hi hbit
    rw [testBit_div16] at hbit
    rw [testBit_div16, ← lor_shift_add4 hx hi]
    exact hMon (x + 4) (by omega) i (by omega) hbit
  have ha_mem : a ∈ mon2List := mem_mon2List ha_lt ha_mon
  have hb_mem : b ∈ mon2List := mem_mon2List hb_lt hb_mon
  have hab : (a &&& b) = a := by
    apply land_eq_left_of_imp (w := 4) ha_lt hb_lt
    intro k hk hbit
    rw [testBit_mod16 hk] at hbit
    rw [testBit_div16, ← lor_four_eq_add hk]
    exact hMon k (by omega) 2 (by omega) hbit
  have hv_eq : a + 16 * b = v := by omega
  rw [← hv_eq, mon3List_eq_dedekind, List.mem_flatMap]
  refine ⟨a, ha_mem, ?_⟩
  rw [List.mem_map]
  refine ⟨b, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨hb_mem, by simp [hab]⟩

private theorem lor_bit_lt16 {x i : Nat} (hx : x < 16) (hi : i < 4) : x ||| (1 <<< i) < 16 := by
  have h1 : 1 <<< i < 2 ^ 4 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) hi
  exact Nat.or_lt_two_pow (n := 4) hx h1

private theorem isMon4Mask_of_isMonotone4 {f : (Fin 4 → Bool) → Bool} (hMon : isMonotone4 f) :
    isMon4Mask (toMask4 f) := by
  intro x hx i hi hbit
  rw [testBit_toMask4 f hx] at hbit
  rw [testBit_toMask4 f (lor_bit_lt16 hx hi)]
  apply hMon (decode4 x) (decode4 (x ||| (1 <<< i))) _ hbit
  intro j hj
  simp only [decode4, Nat.testBit_or] at hj ⊢
  simp [hj]

/-- Exact Dedekind decomposition theorem: every non-constant 4-variable monotone Boolean function
decomposes into `lo + 256 * hi` with `lo, hi ∈ mon3List`, `lo &&& hi = lo`, `m ≠ 0`, `m ≠ 65535`. -/
theorem toMask4_dedekind_decomp {f : (Fin 4 → Bool) → Bool} (hNC : isNonConstMon4 f) :
    ∃ lo ∈ mon3List, ∃ hi ∈ mon3List,
      (lo &&& hi) = lo ∧
      toMask4 f = lo + 256 * hi ∧
      toMask4 f ≠ 0 ∧
      toMask4 f ≠ 65535 := by
  rcases hNC with ⟨hMon, ⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
  have hm_lt : toMask4 f < 65536 := toMask4_lt f
  have hMonM : isMon4Mask (toMask4 f) := isMon4Mask_of_isMonotone4 hMon
  have hNe0 : toMask4 f ≠ 0 := by
    intro hZero
    have h1 := ofMask4_toMask4 f x1
    rw [hZero, ofMask4] at h1
    simp [hx1] at h1
  have hNe1 : toMask4 f ≠ 65535 := by
    intro hAll
    have h0 := ofMask4_toMask4 f x0
    rw [hAll, ofMask4] at h0
    have hlt := encode4_lt x0
    have hBit : (65535 : Nat).testBit (encode4 x0) = true := by
      generalize encode4 x0 = k at hlt
      match k, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
      | _ + 16, h => omega
    rw [hBit] at h0
    simp [hx0] at h0
  let lo := toMask4 f % 256
  let hi := toMask4 f / 256
  have hlo_lt : lo < 256 := Nat.mod_lt _ (by omega)
  have hhi_lt : hi < 256 := Nat.div_lt_of_lt_mul hm_lt
  have hlo_mon : isMon3Mask lo := by
    intro x hx i hi_lt hbit
    rw [testBit_mod256 hx] at hbit
    rw [testBit_mod256 (lor_bit_lt8 hx hi_lt)]
    exact hMonM x (by omega) i (by omega) hbit
  have hhi_mon : isMon3Mask hi := by
    intro x hx i hi_lt hbit
    rw [testBit_div256] at hbit
    rw [testBit_div256, ← lor_shift_add8 hx hi_lt]
    exact hMonM (x + 8) (by omega) i (by omega) hbit
  have hlohi : (lo &&& hi) = lo := by
    apply land_eq_left_of_imp (w := 8) hlo_lt hhi_lt
    intro k hk hbit
    rw [testBit_mod256 hk] at hbit
    rw [testBit_div256, ← lor_eight_eq_add hk]
    exact hMonM k (by omega) 3 (by omega) hbit
  refine ⟨lo, mem_mon3List hlo_lt hlo_mon, hi, mem_mon3List hhi_lt hhi_mon, hlohi, ?_, hNe0, hNe1⟩
  exact (Nat.mod_add_div' (toMask4 f) 256).symm.trans (by rw [Nat.mul_comm])

private theorem evalMonFormula_allFalse {n : Nat} :
    (F : MonFormula n) → evalMonFormula F (fun _ => false) = false
  | .var _ => rfl
  | .and l r => by simp [evalMonFormula, evalMonFormula_allFalse l, evalMonFormula_allFalse r]
  | .or l r => by simp [evalMonFormula, evalMonFormula_allFalse l, evalMonFormula_allFalse r]

private theorem evalMonFormula_allTrue {n : Nat} :
    (F : MonFormula n) → evalMonFormula F (fun _ => true) = true
  | .var _ => rfl
  | .and l r => by simp [evalMonFormula, evalMonFormula_allTrue l, evalMonFormula_allTrue r]
  | .or l r => by simp [evalMonFormula, evalMonFormula_allTrue l, evalMonFormula_allTrue r]

theorem evalMonFormula_isNonConstMon4 (F : MonFormula 4) : isNonConstMon4 (evalMonFormula F) :=
  ⟨fun _ _ hxy hx => evalMonFormula_monotone F hxy hx,
   ⟨fun _ => false, evalMonFormula_allFalse F⟩,
   ⟨fun _ => true, evalMonFormula_allTrue F⟩⟩

/-! ## Depth-8 Balanced Witness Tree (`MaskTree`) & Bottom-Up Layer-Closure Checker -/

/-- Balanced binary search tree storing `(mask, exactLeafCount, optimalFormula)` triples.
Depth ≤ 8 for all 166 entries, keeping pure-kernel `rfl` reduction fast and shallow. -/
inductive MaskTree where
  | leaf
  | node (mask depth : Nat) (formula : MonFormula 4) (left right : MaskTree)
  deriving Repr

namespace MaskTree

/-- Number of entries stored in a `MaskTree`. -/
def size : MaskTree → Nat
  | .leaf => 0
  | .node _ _ _ l r => 1 + l.size + r.size

/-- Kernel-friendly lookup returning the assigned leaf count `d` (`0` if absent). -/
def lookup : MaskTree → BitMask16 → Nat
  | .leaf, _ => 0
  | .node k v _ l r, x =>
    match Nat.beq x k with
    | true => v
    | false =>
      match Nat.ble (x + 1) k with
      | true => lookup l x
      | false => lookup r x

/-- Membership of a `(mask, depth, formula)` entry anywhere in a `MaskTree`. -/
def Mem (m d : Nat) (F : MonFormula 4) : MaskTree → Prop
  | .leaf => False
  | .node m' d' F' l r => (m = m' ∧ d = d' ∧ F = F') ∨ Mem m d F l ∨ Mem m d F r

theorem lookup_mem : (M : MaskTree) → (x : BitMask16) → M.lookup x ≠ 0 →
    ∃ F : MonFormula 4, M.Mem x (M.lookup x) F
  | .leaf, _, h => absurd rfl h
  | .node k v F l r, x, h => by
    simp only [lookup] at h ⊢
    cases hEq : Nat.beq x k
    · simp only [hEq] at h ⊢
      cases hLt : Nat.ble (x + 1) k
      · simp only [hLt] at h ⊢
        rcases lookup_mem r x h with ⟨Fr, hFr⟩
        exact ⟨Fr, Or.inr (Or.inr hFr)⟩
      · simp only [hLt] at h ⊢
        rcases lookup_mem l x h with ⟨Fl, hFl⟩
        exact ⟨Fl, Or.inr (Or.inl hFl)⟩
    · simp only [hEq] at h ⊢
      exact ⟨F, Or.inl ⟨Nat.eq_of_beq_eq_true hEq, rfl, rfl⟩⟩

/-- Verify every node `(m, d, F)` in `M` has `1 ≤ d ≤ 8`, `F.leafCount = d`, and `evalFormula4Mask F = m`. -/
def checkWitnesses : MaskTree → Bool
  | .leaf => true
  | .node m d F l r =>
    Nat.ble 1 d && Nat.ble d 8 && Nat.beq F.leafCount d && Nat.beq (evalFormula4Mask F) m &&
    checkWitnesses l && checkWitnesses r

theorem checkWitnesses_mem :
    (M : MaskTree) → M.checkWitnesses = true →
    ∀ {m d F}, M.Mem m d F → 1 ≤ d ∧ d ≤ 8 ∧ F.leafCount = d ∧ evalFormula4Mask F = m
  | .leaf, _, _, _, _, h => False.elim h
  | .node m' d' F' l r, hChk, m, d, F, hMem => by
    simp only [checkWitnesses, Bool.and_eq_true, Nat.ble_eq] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨h1, h8⟩, hLeaf⟩, hEval⟩, hL⟩, hR⟩
    rcases hMem with ⟨hm, hd, hF⟩ | hMemL | hMemR
    · subst hm; subst hd; subst hF
      exact ⟨h1, h8, Nat.eq_of_beq_eq_true hLeaf, Nat.eq_of_beq_eq_true hEval⟩
    · exact checkWitnesses_mem l hL hMemL
    · exact checkWitnesses_mem r hR hMemR

end MaskTree

/-- Raw kernel-friendly `Nat` membership test in a short list (`max length 52`). -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

theorem memNat_sound {x : Nat} : {xs : List Nat} → memNat x xs = true → x ∈ xs
  | [], h => absurd h (by simp [memNat])
  | y :: ys, h => by
    simp only [memNat, Bool.or_eq_true] at h
    cases h with
    | inl hEq =>
      have hxy : x = y := Nat.eq_of_beq_eq_true hEq
      subst hxy
      exact List.Mem.head ys
    | inr hTl =>
      exact List.Mem.tail y (memNat_sound hTl)

/-- Certificate bundle for all 166 non-constant 4-party monotone access structures:
a depth-8 balanced witness tree plus exact layer lists `l1..l6` for bottom-up closure checking. -/
structure MonFormula4Table where
  tree : MaskTree
  l1 : List BitMask16
  l2 : List BitMask16
  l3 : List BitMask16
  l4 : List BitMask16
  l5 : List BitMask16
  l6 : List BitMask16

/-- Layer lookup helper for `1 ≤ d ≤ 6`. -/
def MonFormula4Table.layer (T : MonFormula4Table) : Nat → List BitMask16
  | 1 => T.l1
  | 2 => T.l2
  | 3 => T.l3
  | 4 => T.l4
  | 5 => T.l5
  | 6 => T.l6
  | _ => []

/-- Check that every node `(m, d, _)` with `1 ≤ d ≤ 6` in `M` is listed in `T.layer d`. -/
def checkLayersCoverAux (l1 l2 l3 l4 l5 l6 : List BitMask16) : MaskTree → Bool
  | .leaf => true
  | .node m d _ l r =>
    let ok :=
      match d with
      | 1 => memNat m l1
      | 2 => memNat m l2
      | 3 => memNat m l3
      | 4 => memNat m l4
      | 5 => memNat m l5
      | 6 => memNat m l6
      | _ => true
    ok && checkLayersCoverAux l1 l2 l3 l4 l5 l6 l && checkLayersCoverAux l1 l2 l3 l4 l5 l6 r

theorem checkLayersCoverAux_sound {T : MonFormula4Table} :
    (M : MaskTree) →
    checkLayersCoverAux T.l1 T.l2 T.l3 T.l4 T.l5 T.l6 M = true →
    ∀ {m d F}, M.Mem m d F → 1 ≤ d → d ≤ 6 → m ∈ T.layer d
  | .leaf, _, _, _, _, hMem, _, _ => False.elim hMem
  | .node m' d' F' l r, hChk, m, d, F, hMem, hd1, hd6 => by
    simp only [checkLayersCoverAux, Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨hOk, hL⟩, hR⟩
    rcases hMem with ⟨hm, hd, _⟩ | hMemL | hMemR
    · subst hm; subst hd
      match d, hd1, hd6, hOk with
      | 1, _, _, h => exact memNat_sound h
      | 2, _, _, h => exact memNat_sound h
      | 3, _, _, h => exact memNat_sound h
      | 4, _, _, h => exact memNat_sound h
      | 5, _, _, h => exact memNat_sound h
      | 6, _, _, h => exact memNat_sound h
      | 0, h, _, _ => omega
      | _ + 7, _, h, _ => omega
    · exact checkLayersCoverAux_sound l hL hMemL hd1 hd6
    · exact checkLayersCoverAux_sound r hR hMemR hd1 hd6

/-- Reachability predicate `m ∈ R[k]`: mask `m` is assigned exact leaf count `1 ≤ d ≤ k`. -/
def inReach (M : MaskTree) (k : Nat) (m : BitMask16) : Bool :=
  let d := M.lookup m
  Nat.ble 1 d && Nat.ble d k

theorem inReach_iff (M : MaskTree) (k : Nat) (m : BitMask16) :
    inReach M k m = true ↔ (1 ≤ M.lookup m ∧ M.lookup m ≤ k) := by
  simp only [inReach, Bool.and_eq_true, Nat.ble_eq]

/-- Check that every `AND` and `OR` combination of `(m1, m2) ∈ lsA × lsB` lands in `R[L]`. -/
def checkPairLayer (M : MaskTree) (L : Nat) (lsA lsB : List BitMask16) : Bool :=
  lsA.all fun m1 =>
    lsB.all fun m2 =>
      inReach M L (m1 &&& m2) && inReach M L (m1 ||| m2)

theorem checkPairLayer_sound {M : MaskTree} {L : Nat} {lsA lsB : List BitMask16}
    (h : checkPairLayer M L lsA lsB = true)
    {m1 m2 : BitMask16} (h1 : m1 ∈ lsA) (h2 : m2 ∈ lsB) :
    M.lookup (m1 &&& m2) ≤ L ∧ M.lookup (m1 ||| m2) ≤ L := by
  simp only [checkPairLayer, List.all_eq_true] at h
  have hPair := h m1 h1 m2 h2
  simp only [Bool.and_eq_true, inReach_iff] at hPair
  exact ⟨hPair.1.2, hPair.2.2⟩

/-- Bottom-up layer-closure check from layer `L = 1` (`{x0, x1, x2, x3}`) through layer `L = 7`. -/
def checkLayerClosure (T : MonFormula4Table) : Bool :=
  let M := T.tree
  inReach M 1 (varMask4 ⟨0, by omega⟩) &&
  inReach M 1 (varMask4 ⟨1, by omega⟩) &&
  inReach M 1 (varMask4 ⟨2, by omega⟩) &&
  inReach M 1 (varMask4 ⟨3, by omega⟩) &&
  checkPairLayer M 2 T.l1 T.l1 &&
  checkPairLayer M 3 T.l1 T.l2 &&
  checkPairLayer M 4 T.l1 T.l3 &&
  checkPairLayer M 4 T.l2 T.l2 &&
  checkPairLayer M 5 T.l1 T.l4 &&
  checkPairLayer M 5 T.l2 T.l3 &&
  checkPairLayer M 6 T.l1 T.l5 &&
  checkPairLayer M 6 T.l2 T.l4 &&
  checkPairLayer M 6 T.l3 T.l3 &&
  checkPairLayer M 7 T.l1 T.l6 &&
  checkPairLayer M 7 T.l2 T.l5 &&
  checkPairLayer M 7 T.l3 T.l4

/-- Verify all 166 non-constant 4-variable monotone Boolean functions lie in `R[8]` via Dedekind pairs. -/
def checkComplete166 (M : MaskTree) : Bool :=
  mon3List.all fun lo =>
    mon3List.all fun hi =>
      if Nat.beq (lo &&& hi) lo then
        let m := lo + 256 * hi
        if Nat.beq m 0 || Nat.beq m 65535 then true
        else inReach M 8 m
      else true

theorem checkComplete166_sound {M : MaskTree} (hComp : checkComplete166 M = true)
    {f : (Fin 4 → Bool) → Bool} (hNC : isNonConstMon4 f) :
    1 ≤ M.lookup (toMask4 f) ∧ M.lookup (toMask4 f) ≤ 8 := by
  rcases toMask4_dedekind_decomp hNC with ⟨lo, hlo, hi, hhi, hlohi, hEq, hNe0, hNe1⟩
  simp only [checkComplete166, List.all_eq_true] at hComp
  have hPair := hComp lo hlo hi hhi
  have hBeqAnd : Nat.beq (lo &&& hi) lo = true := by simp [hlohi]
  have hBeq0 : Nat.beq (lo + 256 * hi) 0 = false := by
    cases h : Nat.beq (lo + 256 * hi) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) (by rwa [← hEq])
  have hBeq1 : Nat.beq (lo + 256 * hi) 65535 = false := by
    cases h : Nat.beq (lo + 256 * hi) 65535
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) (by rwa [← hEq])
  simp only [hBeqAnd, hBeq0, hBeq1, Bool.or_false, ↓reduceIte, Bool.false_eq_true] at hPair
  rw [hEq]
  exact (inReach_iff M 8 (lo + 256 * hi)).mp hPair

/-- Complete bottom-up exact 4-party monotone formula certificate checker. -/
def checkMonFormula4Table (T : MonFormula4Table) : Bool :=
  T.tree.checkWitnesses &&
  checkComplete166 T.tree &&
  checkLayersCoverAux T.l1 T.l2 T.l3 T.l4 T.l5 T.l6 T.tree &&
  checkLayerClosure T

private theorem checkLayerClosure_pair_le {T : MonFormula4Table}
    (hClos : checkLayerClosure T = true)
    {d1 d2 : Nat} {m1 m2 : BitMask16}
    (h1 : m1 ∈ T.layer d1) (h2 : m2 ∈ T.layer d2)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hle : d1 ≤ d2) (hSum : d1 + d2 ≤ 7) :
    T.tree.lookup (m1 &&& m2) ≤ d1 + d2 ∧ T.tree.lookup (m1 ||| m2) ≤ d1 + d2 := by
  simp only [checkLayerClosure, Bool.and_eq_true] at hClos
  rcases hClos with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h11⟩, h12⟩, h13⟩, h22⟩, h14⟩, h23⟩, h15⟩, h24⟩, h33⟩, h16⟩, h25⟩, h34⟩
  match d1, d2, hd1, hd2, hle, hSum with
  | 1, 1, _, _, _, _ => exact checkPairLayer_sound h11 h1 h2
  | 1, 2, _, _, _, _ => exact checkPairLayer_sound h12 h1 h2
  | 1, 3, _, _, _, _ => exact checkPairLayer_sound h13 h1 h2
  | 2, 2, _, _, _, _ => exact checkPairLayer_sound h22 h1 h2
  | 1, 4, _, _, _, _ => exact checkPairLayer_sound h14 h1 h2
  | 2, 3, _, _, _, _ => exact checkPairLayer_sound h23 h1 h2
  | 1, 5, _, _, _, _ => exact checkPairLayer_sound h15 h1 h2
  | 2, 4, _, _, _, _ => exact checkPairLayer_sound h24 h1 h2
  | 3, 3, _, _, _, _ => exact checkPairLayer_sound h33 h1 h2
  | 1, 6, _, _, _, _ => exact checkPairLayer_sound h16 h1 h2
  | 2, 5, _, _, _, _ => exact checkPairLayer_sound h25 h1 h2
  | 3, 4, _, _, _, _ => exact checkPairLayer_sound h34 h1 h2
  | 0, _, h, _, _, _ => omega
  | _, 0, _, h, _, _ => omega
  | 1, _ + 7, _, _, _, h => omega
  | 2, 1, _, _, h, _ => omega
  | 2, _ + 6, _, _, _, h => omega
  | 3, 1, _, _, h, _ => omega
  | 3, 2, _, _, h, _ => omega
  | 3, _ + 5, _, _, _, h => omega
  | _ + 4, _, _, _, h1, h2 => omega

private theorem checkLayerClosure_pair {T : MonFormula4Table}
    (hClos : checkLayerClosure T = true)
    {d1 d2 : Nat} {m1 m2 : BitMask16}
    (h1 : m1 ∈ T.layer d1) (h2 : m2 ∈ T.layer d2)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hSum : d1 + d2 ≤ 7) :
    T.tree.lookup (m1 &&& m2) ≤ d1 + d2 ∧ T.tree.lookup (m1 ||| m2) ≤ d1 + d2 := by
  by_cases hle : d1 ≤ d2
  · exact checkLayerClosure_pair_le hClos h1 h2 hd1 hd2 hle hSum
  · have hge : d2 ≤ d1 := by omega
    have hSwap := checkLayerClosure_pair_le hClos h2 h1 hd2 hd1 hge (by omega)
    rw [Nat.and_comm, Nat.or_comm, Nat.add_comm] at hSwap
    exact hSwap

private theorem evalFormula4Mask_reach {M : MaskTree} (hComp : checkComplete166 M = true)
    (F : MonFormula 4) : 1 ≤ M.lookup (evalFormula4Mask F) ∧ M.lookup (evalFormula4Mask F) ≤ 8 := by
  have hEq : evalFormula4Mask F = toMask4 (evalMonFormula F) :=
    (evalFormula4Mask_eq_toMask4_iff F (evalMonFormula F)).mpr (fun _ => rfl)
  rw [hEq]
  exact checkComplete166_sound hComp (evalMonFormula_isNonConstMon4 F)

private theorem lookup_le_leafCount_of_check {T : MonFormula4Table}
    (hComp : checkComplete166 T.tree = true)
    (hCov : checkLayersCoverAux T.l1 T.l2 T.l3 T.l4 T.l5 T.l6 T.tree = true)
    (hClos : checkLayerClosure T = true) :
    ∀ F : MonFormula 4, T.tree.lookup (evalFormula4Mask F) ≤ F.leafCount := by
  have hVars : ∀ i : Fin 4, T.tree.lookup (varMask4 i) ≤ 1 := by
    have hC := hClos
    simp only [checkLayerClosure, Bool.and_eq_true] at hC
    rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ((inReach_iff T.tree 1 _).mp hv0).2
    | 1, _ => exact ((inReach_iff T.tree 1 _).mp hv1).2
    | 2, _ => exact ((inReach_iff T.tree 1 _).mp hv2).2
    | 3, _ => exact ((inReach_iff T.tree 1 _).mp hv3).2
    | _ + 4, h => omega
  intro F
  induction F with
  | var i =>
    simpa [evalFormula4Mask, MonFormula.leafCount] using hVars i
  | and l r ihl ihr =>
    have h1 := evalFormula4Mask_reach hComp l
    have h2 := evalFormula4Mask_reach hComp r
    have hRes := evalFormula4Mask_reach hComp (.and l r)
    by_cases hSum : T.tree.lookup (evalFormula4Mask l) + T.tree.lookup (evalFormula4Mask r) ≤ 7
    · have hlLe6 : T.tree.lookup (evalFormula4Mask l) ≤ 6 := by omega
      have hrLe6 : T.tree.lookup (evalFormula4Mask r) ≤ 6 := by omega
      rcases MaskTree.lookup_mem T.tree (evalFormula4Mask l) (by omega) with ⟨Fl, hFl⟩
      rcases MaskTree.lookup_mem T.tree (evalFormula4Mask r) (by omega) with ⟨Fr, hFr⟩
      have hlMem : evalFormula4Mask l ∈ T.layer (T.tree.lookup (evalFormula4Mask l)) :=
        checkLayersCoverAux_sound T.tree hCov hFl h1.1 hlLe6
      have hrMem : evalFormula4Mask r ∈ T.layer (T.tree.lookup (evalFormula4Mask r)) :=
        checkLayersCoverAux_sound T.tree hCov hFr h2.1 hrLe6
      have hPair := checkLayerClosure_pair hClos hlMem hrMem h1.1 h2.1 hSum
      simp only [evalFormula4Mask, MonFormula.leafCount]
      exact Nat.le_trans hPair.1 (Nat.add_le_add ihl ihr)
    · simp only [MonFormula.leafCount]
      have h8 := hRes.2
      omega
  | or l r ihl ihr =>
    have h1 := evalFormula4Mask_reach hComp l
    have h2 := evalFormula4Mask_reach hComp r
    have hRes := evalFormula4Mask_reach hComp (.or l r)
    by_cases hSum : T.tree.lookup (evalFormula4Mask l) + T.tree.lookup (evalFormula4Mask r) ≤ 7
    · have hlLe6 : T.tree.lookup (evalFormula4Mask l) ≤ 6 := by omega
      have hrLe6 : T.tree.lookup (evalFormula4Mask r) ≤ 6 := by omega
      rcases MaskTree.lookup_mem T.tree (evalFormula4Mask l) (by omega) with ⟨Fl, hFl⟩
      rcases MaskTree.lookup_mem T.tree (evalFormula4Mask r) (by omega) with ⟨Fr, hFr⟩
      have hlMem : evalFormula4Mask l ∈ T.layer (T.tree.lookup (evalFormula4Mask l)) :=
        checkLayersCoverAux_sound T.tree hCov hFl h1.1 hlLe6
      have hrMem : evalFormula4Mask r ∈ T.layer (T.tree.lookup (evalFormula4Mask r)) :=
        checkLayersCoverAux_sound T.tree hCov hFr h2.1 hrLe6
      have hPair := checkLayerClosure_pair hClos hlMem hrMem h1.1 h2.1 hSum
      simp only [evalFormula4Mask, MonFormula.leafCount]
      exact Nat.le_trans hPair.2 (Nat.add_le_add ihl ihr)
    · simp only [MonFormula.leafCount]
      have h8 := hRes.2
      omega

/-- Soundness of the bottom-up exact 4-party monotone formula checker:
if `checkMonFormula4Table T = true`, then for EVERY non-constant monotone 4-variable function `f`,
`T.tree.lookup (toMask4 f)` is its EXACT minimal monotone formula leaf count (`MonFormulaExact`)! -/
theorem checkMonFormula4Table_sound {T : MonFormula4Table}
    (hCheck : checkMonFormula4Table T = true) :
    ∀ f : (Fin 4 → Bool) → Bool, isNonConstMon4 f →
      MonFormulaExact f (T.tree.lookup (toMask4 f)) := by
  simp only [checkMonFormula4Table, Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨hWit, hComp⟩, hCov⟩, hClos⟩
  intro f hNC
  have hReach := checkComplete166_sound hComp hNC
  constructor
  · -- Lower bound via bottom-up layer closure
    intro F hF
    have hMaskEq : evalFormula4Mask F = toMask4 f := (evalFormula4Mask_eq_toMask4_iff F f).mpr hF
    rw [← hMaskEq]
    exact lookup_le_leafCount_of_check hComp hCov hClos F
  · -- Upper bound via verified witness formula stored in `T.tree`
    rcases MaskTree.lookup_mem T.tree (toMask4 f) (by omega) with ⟨F, hMem⟩
    have hw := MaskTree.checkWitnesses_mem T.tree hWit hMem
    refine ⟨F, Nat.le_of_eq hw.2.2.1, ?_⟩
    exact (evalFormula4Mask_eq_toMask4_iff F f).mp hw.2.2.2

/-- Exact reachability corollary: `m ∈ R[d]`, `m ∉ R[d - 1]`, and `MonFormulaExact f d`. -/
theorem checkMonFormula4Table_reach_exact {T : MonFormula4Table}
    (hCheck : checkMonFormula4Table T = true)
    (f : (Fin 4 → Bool) → Bool) (hNC : isNonConstMon4 f) :
    let m := toMask4 f
    let d := T.tree.lookup m
    inReach T.tree d m = true ∧ inReach T.tree (d - 1) m = false ∧ MonFormulaExact f d := by
  have hExact := checkMonFormula4Table_sound hCheck f hNC
  simp only [checkMonFormula4Table, Bool.and_eq_true] at hCheck
  have hReach := checkComplete166_sound hCheck.1.1.2 hNC
  refine ⟨?_, ?_, hExact⟩
  · exact (inReach_iff T.tree _ _).mpr ⟨hReach.1, Nat.le_refl _⟩
  · simp only [inReach, Bool.and_eq_false_iff]
    right
    cases hBle : Nat.ble (T.tree.lookup (toMask4 f)) (T.tree.lookup (toMask4 f) - 1)
    · rfl
    · have hLe : T.tree.lookup (toMask4 f) ≤ T.tree.lookup (toMask4 f) - 1 := Nat.ble_eq.mp hBle
      omega

/-! ## Certified 166-Entry Exact Witness Tree & Layer Lists (`rfl`) -/

private def v0 : MonFormula 4 := .var ⟨0, by omega⟩
private def v1 : MonFormula 4 := .var ⟨1, by omega⟩
private def v2 : MonFormula 4 := .var ⟨2, by omega⟩
private def v3 : MonFormula 4 := .var ⟨3, by omega⟩

/-- Balanced depth-8 binary search tree of all 166 non-constant 4-party monotone access structures
(`L=1:4, L=2:12, L=3:32, L=4:52, L=5:16, L=6:44, L=7:4, L=8:2`). -/
def tree166 : MaskTree :=
  (.node 61440 2 (.and v2 v3)
    (.node 59552 6 (.or (.and v0 v2) (.and v1 (.and v3 (.or v0 v2))))
      (.node 49280 4 (.and v1 (.and v2 (.or v0 v3)))
        (.node 43144 4 (.and v0 (.or v1 (.and v2 v3)))
          (.node 40960 3 (.and v0 (.and v2 v3))
            (.node 34816 3 (.and v0 (.and v1 v3))
              (.node 32896 3 (.and v0 (.and v1 v2))
                (.node 32768 4 (.and v0 (.and v1 (.and v2 v3))) .leaf .leaf)
                .leaf)
              (.node 34952 2 (.and v0 v1)
                (.node 34944 4 (.and v0 (.and v1 (.or v2 v3))) .leaf .leaf)
                .leaf))
            (.node 43008 4 (.and v0 (.and v3 (.or v1 v2)))
              (.node 41120 2 (.and v0 v2)
                (.node 41088 4 (.and v0 (.and v2 (.or v1 v3))) .leaf .leaf)
                .leaf)
              (.node 43136 6 (.and v0 (.or (.and v1 v2) (.and v3 (.or v1 v2)))) .leaf .leaf)))
          (.node 43656 3 (.and v0 (.or v1 v3))
            (.node 43520 2 (.and v0 v3)
              (.node 43176 3 (.and v0 (.or v1 v2))
                (.node 43168 4 (.and v0 (.or v2 (.and v1 v3))) .leaf .leaf)
                .leaf)
              (.node 43648 4 (.and v0 (.or v3 (.and v1 v2))) .leaf .leaf))
            (.node 43690 1 v0
              (.node 43688 4 (.and v0 (.or v1 (.or v2 v3)))
                (.node 43680 3 (.and v0 (.or v2 v3)) .leaf .leaf)
                .leaf)
              (.node 49152 3 (.and v1 (.and v2 v3)) .leaf .leaf))))
        (.node 52424 4 (.and v1 (.or v0 (.or v2 v3)))
          (.node 51400 3 (.and v1 (.or v0 v2))
            (.node 51328 6 (.and v1 (.or (.and v0 v2) (.and v3 (.or v0 v2))))
              (.node 51200 4 (.and v1 (.and v3 (.or v0 v2)))
                (.node 49344 2 (.and v1 v2) .leaf .leaf)
                .leaf)
              (.node 51392 4 (.and v1 (.or v2 (.and v0 v3)))
                (.node 51336 4 (.and v1 (.or v0 (.and v2 v3))) .leaf .leaf)
                .leaf))
            (.node 52360 3 (.and v1 (.or v0 v3))
              (.node 52352 4 (.and v1 (.or v3 (.and v0 v2)))
                (.node 52224 2 (.and v1 v3) .leaf .leaf)
                .leaf)
              (.node 52416 3 (.and v1 (.or v2 v3)) .leaf .leaf)))
          (.node 57536 4 (.and v2 (.or v1 (.and v0 v3)))
            (.node 57472 6 (.and v2 (.or (.and v0 v1) (.and v3 (.or v0 v1))))
              (.node 57344 4 (.and v2 (.and v3 (.or v0 v1)))
                (.node 52428 1 v1 .leaf .leaf)
                .leaf)
              (.node 57504 4 (.and v2 (.or v0 (.and v1 v3))) .leaf .leaf))
            (.node 59520 8 (.and (.or v0 v1) (.or (.and v2 v3) (.and v0 (.and v1 (.or v2 v3)))))
              (.node 59392 6 (.and v3 (.or (.and v0 v1) (.and v2 (.or v0 v1))))
                (.node 57568 3 (.and v2 (.or v0 v1)) .leaf .leaf)
                .leaf)
              (.node 59528 6 (.or (.and v0 v1) (.and v2 (.and v3 (.or v0 v1)))) .leaf .leaf)))))
      (.node 60584 5 (.or (.and v0 v2) (.and v1 (.or v0 v3)))
        (.node 60074 4 (.or v0 (.and v1 (.and v2 v3)))
          (.node 59904 4 (.and v3 (.or v0 (.and v1 v2)))
            (.node 59592 6 (.or (.and v0 v1) (.and v2 (.or v1 (.and v0 v3))))
              (.node 59584 6 (.or (.and v1 v2) (.and v0 (.and v3 (.or v1 v2))))
                (.node 59560 6 (.or (.and v0 v1) (.and v2 (.or v0 (.and v1 v3)))) .leaf .leaf)
                .leaf)
              (.node 59624 5 (.or (.and v0 v1) (.and v2 (.or v0 v1)))
                (.node 59616 6 (.or (.and v0 v2) (.and v1 (.or v2 (.and v0 v3)))) .leaf .leaf)
                .leaf))
            (.node 60064 6 (.or (.and v0 v2) (.and v3 (.or v0 (.and v1 v2))))
              (.node 60040 6 (.or (.and v0 v1) (.and v3 (.or v0 (.and v1 v2))))
                (.node 60032 6 (.or (.and v0 v3) (.and v1 (.and v2 (.or v0 v3)))) .leaf .leaf)
                .leaf)
              (.node 60072 7 (.or (.and v0 (.or v1 v2)) (.and v3 (.or v0 (.and v1 v2)))) .leaf .leaf)))
          (.node 60138 3 (.or v0 (.and v1 v2))
            (.node 60128 5 (.or (.and v0 v3) (.and v2 (.or v0 v1)))
              (.node 60104 5 (.or (.and v0 v3) (.and v1 (.or v0 v2)))
                (.node 60096 4 (.or (.and v0 v3) (.and v1 v2)) .leaf .leaf)
                .leaf)
              (.node 60136 6 (.or (.and v1 v2) (.and v0 (.or v1 (.or v2 v3)))) .leaf .leaf))
            (.node 60552 6 (.or (.and v0 v1) (.and v3 (.or v1 (.and v0 v2))))
              (.node 60544 6 (.or (.and v1 v3) (.and v0 (.and v2 (.or v1 v3))))
                (.node 60416 4 (.and v3 (.or v1 (.and v0 v2))) .leaf .leaf)
                .leaf)
              (.node 60576 4 (.or (.and v0 v2) (.and v1 v3)) .leaf .leaf))))
        (.node 61096 6 (.or (.and v1 v3) (.and v0 (.or v1 (.or v2 v3))))
          (.node 60652 3 (.or v1 (.and v0 v2))
            (.node 60620 4 (.or v1 (.and v0 (.and v2 v3)))
              (.node 60616 7 (.or (.and v0 (.and v2 v3)) (.and v1 (.or v0 (.or v2 v3))))
                (.node 60608 6 (.or (.and v1 v2) (.and v3 (.or v1 (.and v0 v2)))) .leaf .leaf)
                .leaf)
              (.node 60648 6 (.or (.and v0 v2) (.and v1 (.or v0 (.or v2 v3))))
                (.node 60640 5 (.or (.and v0 v2) (.and v1 (.or v2 v3))) .leaf .leaf)
                .leaf))
            (.node 61064 5 (.or (.and v0 v1) (.and v3 (.or v0 v1)))
              (.node 61056 6 (.or (.and v0 v3) (.and v1 (.or v3 (.and v0 v2))))
                (.node 60928 3 (.and v3 (.or v0 v1)) .leaf .leaf)
                .leaf)
              (.node 61088 5 (.or (.and v0 v2) (.and v3 (.or v0 v1))) .leaf .leaf)))
          (.node 61152 4 (.and (.or v0 v1) (.or v2 v3))
            (.node 61128 6 (.or (.and v0 v3) (.and v1 (.or v0 (.or v2 v3))))
              (.node 61120 5 (.or (.and v0 v3) (.and v1 (.or v2 v3)))
                (.node 61098 3 (.or v0 (.and v1 v3)) .leaf .leaf)
                .leaf)
              (.node 61132 3 (.or v1 (.and v0 v3)) .leaf .leaf))
            (.node 61164 4 (.or v1 (.and v0 (.or v2 v3)))
              (.node 61162 4 (.or v0 (.and v1 (.or v2 v3)))
                (.node 61160 6 (.or (.and v0 v1) (.and (.or v0 v1) (.or v2 v3))) .leaf .leaf)
                .leaf)
              (.node 61166 2 (.or v0 v1) .leaf .leaf))))))
    (.node 64752 3 (.or v2 (.and v1 v3))
      (.node 64168 6 (.or (.and v2 v3) (.and v0 (.or v1 (.or v2 v3))))
        (.node 63680 6 (.or (.and v1 v2) (.and v3 (.or v2 (.and v0 v1))))
          (.node 63488 4 (.and v3 (.or v2 (.and v0 v1)))
            (.node 61632 3 (.and v2 (.or v1 v3))
              (.node 61600 3 (.and v2 (.or v0 v3))
                (.node 61568 4 (.and v2 (.or v3 (.and v0 v1))) .leaf .leaf)
                .leaf)
              (.node 61680 1 v2
                (.node 61664 4 (.and v2 (.or v0 (.or v1 v3))) .leaf .leaf)
                .leaf))
            (.node 63648 6 (.or (.and v0 v2) (.and v3 (.or v2 (.and v0 v1))))
              (.node 63624 4 (.or (.and v0 v1) (.and v2 v3))
                (.node 63616 6 (.or (.and v2 v3) (.and v0 (.and v1 (.or v2 v3)))) .leaf .leaf)
                .leaf)
              (.node 63656 5 (.or (.and v0 v1) (.and v2 (.or v0 v3))) .leaf .leaf)))
          (.node 63736 3 (.or v2 (.and v0 v1))
            (.node 63720 6 (.or (.and v0 v1) (.and v2 (.or v0 (.or v1 v3))))
              (.node 63712 7 (.or (.and v0 (.and v1 v3)) (.and v2 (.or v0 (.or v1 v3))))
                (.node 63688 5 (.or (.and v1 (.or v0 v2)) (.and v2 v3)) .leaf .leaf)
                .leaf)
              (.node 63728 4 (.or v2 (.and v0 (.and v1 v3))) .leaf .leaf))
            (.node 64136 5 (.or (.and v0 v1) (.and v3 (.or v0 v2)))
              (.node 64128 6 (.or (.and v0 v3) (.and v2 (.or v3 (.and v0 v1))))
                (.node 64000 3 (.and v3 (.or v0 v2)) .leaf .leaf)
                .leaf)
              (.node 64160 5 (.or (.and v0 v2) (.and v3 (.or v0 v2))) .leaf .leaf))))
        (.node 64640 6 (.or (.and v1 v3) (.and v2 (.or v3 (.and v0 v1))))
          (.node 64234 4 (.or v0 (.and v2 (.or v1 v3)))
            (.node 64200 4 (.and (.or v0 v2) (.or v1 v3))
              (.node 64192 5 (.or (.and v0 v3) (.and v2 (.or v1 v3)))
                (.node 64170 3 (.or v0 (.and v2 v3)) .leaf .leaf)
                .leaf)
              (.node 64232 6 (.or (.and v0 v2) (.and (.or v0 v2) (.or v1 v3)))
                (.node 64224 6 (.or (.and v0 v3) (.and v2 (.or v0 (.or v1 v3)))) .leaf .leaf)
                .leaf))
            (.node 64250 2 (.or v0 v2)
              (.node 64248 4 (.or v2 (.and v0 (.or v1 v3)))
                (.node 64240 3 (.or v2 (.and v0 v3)) .leaf .leaf)
                .leaf)
              (.node 64512 3 (.and v3 (.or v1 v2)) .leaf .leaf)))
          (.node 64712 6 (.or (.and v2 v3) (.and v1 (.or v0 (.or v2 v3))))
            (.node 64680 4 (.and (.or v1 v2) (.or v0 v3))
              (.node 64672 5 (.or (.and v0 v2) (.and v3 (.or v1 v2)))
                (.node 64648 5 (.or (.and v0 v1) (.and v3 (.or v1 v2))) .leaf .leaf)
                .leaf)
              (.node 64704 5 (.or (.and v1 v2) (.and v3 (.or v1 v2))) .leaf .leaf))
            (.node 64744 6 (.or (.and v1 v2) (.and (.or v1 v2) (.or v0 v3)))
              (.node 64736 6 (.or (.and v1 v3) (.and v2 (.or v0 (.or v1 v3))))
                (.node 64716 3 (.or v1 (.and v2 v3)) .leaf .leaf)
                .leaf)
              (.node 64748 4 (.or v1 (.and v2 (.or v0 v3))) .leaf .leaf)))))
      (.node 65278 3 (.or v0 (.or v1 v2))
        (.node 65228 4 (.or v1 (.and v3 (.or v0 v2)))
          (.node 65184 6 (.or (.and v0 v2) (.and v3 (.or v0 (.or v1 v2))))
            (.node 65024 4 (.and v3 (.or v0 (.or v1 v2)))
              (.node 64764 2 (.or v1 v2)
                (.node 64760 4 (.or v2 (.and v1 (.or v0 v3))) .leaf .leaf)
                .leaf)
              (.node 65160 6 (.or (.and v0 v1) (.and v3 (.or v0 (.or v1 v2))))
                (.node 65152 7 (.or (.and v0 (.and v1 v2)) (.and v3 (.or v0 (.or v1 v2)))) .leaf .leaf)
                .leaf))
            (.node 65216 6 (.or (.and v1 v2) (.and v3 (.or v0 (.or v1 v2))))
              (.node 65194 4 (.or v0 (.and v3 (.or v1 v2)))
                (.node 65192 6 (.or (.and v0 v3) (.and (.or v1 v2) (.or v0 v3))) .leaf .leaf)
                .leaf)
              (.node 65224 6 (.or (.and v1 v3) (.and (.or v0 v2) (.or v1 v3))) .leaf .leaf)))
          (.node 65262 4 (.or v0 (.or v1 (.and v2 v3)))
            (.node 65258 6 (.or v0 (.or (.and v1 v2) (.and v3 (.or v1 v2))))
              (.node 65256 8 (.or (.or (.and v0 v1) (.and v2 v3)) (.and (.or v0 v1) (.or v2 v3)))
                (.node 65248 6 (.or (.and v2 v3) (.and (.or v0 v1) (.or v2 v3))) .leaf .leaf)
                .leaf)
              (.node 65260 6 (.or v1 (.or (.and v0 v2) (.and v3 (.or v0 v2)))) .leaf .leaf))
            (.node 65274 4 (.or v0 (.or v2 (.and v1 v3)))
              (.node 65272 6 (.or v2 (.or (.and v0 v1) (.and v3 (.or v0 v1))))
                (.node 65264 4 (.or v2 (.and v3 (.or v0 v1))) .leaf .leaf)
                .leaf)
              (.node 65276 4 (.or v1 (.or v2 (.and v0 v3))) .leaf .leaf))))
        (.node 65504 4 (.or v3 (.and v2 (.or v0 v1)))
          (.node 65448 4 (.or v3 (.and v0 (.or v1 v2)))
            (.node 65416 3 (.or v3 (.and v0 v1))
              (.node 65408 4 (.or v3 (.and v0 (.and v1 v2)))
                (.node 65280 1 v3 .leaf .leaf)
                .leaf)
              (.node 65440 3 (.or v3 (.and v0 v2)) .leaf .leaf))
            (.node 65480 4 (.or v3 (.and v1 (.or v0 v2)))
              (.node 65472 3 (.or v3 (.and v1 v2))
                (.node 65450 2 (.or v0 v3) .leaf .leaf)
                .leaf)
              (.node 65484 2 (.or v1 v3) .leaf .leaf)))
          (.node 65520 2 (.or v2 v3)
            (.node 65516 4 (.or v1 (.or v3 (.and v0 v2)))
              (.node 65514 4 (.or v0 (.or v3 (.and v1 v2)))
                (.node 65512 6 (.or v3 (.or (.and v0 v1) (.and v2 (.or v0 v1)))) .leaf .leaf)
                .leaf)
              (.node 65518 3 (.or v0 (.or v1 v3)) .leaf .leaf))
            (.node 65532 3 (.or v1 (.or v2 v3))
              (.node 65530 3 (.or v0 (.or v2 v3))
                (.node 65528 4 (.or v2 (.or v3 (.and v0 v1))) .leaf .leaf)
                .leaf)
              (.node 65534 4 (.or v0 (.or v1 (.or v2 v3))) .leaf .leaf)))))))

theorem tree166_size : tree166.size = 166 := rfl

def layer1Masks : List BitMask16 := [43690, 52428, 61680, 65280]
def layer2Masks : List BitMask16 := [34952, 41120, 43520, 49344, 52224, 61166, 61440, 64250, 64764, 65450, 65484, 65520]
def layer3Masks : List BitMask16 := [32896, 34816, 40960, 43176, 43656, 43680, 49152, 51400, 52360, 52416, 57568, 60138, 60652, 60928, 61098, 61132, 61600, 61632, 63736, 64000, 64170, 64240, 64512, 64716, 64752, 65278, 65416, 65440, 65472, 65518, 65530, 65532]
def layer4Masks : List BitMask16 := [32768, 34944, 41088, 43008, 43144, 43168, 43648, 43688, 49280, 51200, 51336, 51392, 52352, 52424, 57344, 57504, 57536, 59904, 60074, 60096, 60416, 60576, 60620, 61152, 61162, 61164, 61568, 61664, 63488, 63624, 63728, 64200, 64234, 64248, 64680, 64748, 64760, 65024, 65194, 65228, 65262, 65264, 65274, 65276, 65408, 65448, 65480, 65504, 65514, 65516, 65528, 65534]
def layer5Masks : List BitMask16 := [59624, 60104, 60128, 60584, 60640, 61064, 61088, 61120, 63656, 63688, 64136, 64160, 64192, 64648, 64672, 64704]
def layer6Masks : List BitMask16 := [43136, 51328, 57472, 59392, 59528, 59552, 59560, 59584, 59592, 59616, 60032, 60040, 60064, 60136, 60544, 60552, 60608, 60648, 61056, 61096, 61128, 61160, 63616, 63648, 63680, 63720, 64128, 64168, 64224, 64232, 64640, 64712, 64736, 64744, 65160, 65184, 65192, 65216, 65224, 65248, 65258, 65260, 65272, 65512]

/-- Complete 166-entry exact 4-party monotone formula certificate table. -/
def table166 : MonFormula4Table :=
  { tree := tree166
    l1 := layer1Masks
    l2 := layer2Masks
    l3 := layer3Masks
    l4 := layer4Masks
    l5 := layer5Masks
    l6 := layer6Masks }

/-- Exact monotone formula leaf count (= Benaloh–Leichter minimum shares) for any 4-party access structure. -/
def exactLeaves4 (f : (Fin 4 → Bool) → Bool) : Nat :=
  table166.tree.lookup (toMask4 f)

/-- Pure Lean 4 kernel `rfl` certification of witnesses, Dedekind completeness, and bottom-up closure. -/
theorem table166_valid : checkMonFormula4Table table166 = true := rfl

/-- Headline Theorem: Exact monotone formula leaf complexity for ALL 166 non-constant
4-party monotone access structures! -/
theorem all_166_monotone4_exact :
    ∀ f : (Fin 4 → Bool) → Bool, isNonConstMon4 f → MonFormulaExact f (exactLeaves4 f) :=
  checkMonFormula4Table_sound table166_valid

/-! ## Canonical 4-Party Graph Access Structures (`C_4`, `P_4`, `Diamond`, `K_4`) -/

/-- `C_4` graph access structure: edges `{(0,1), (1,2), (2,3), (3,0)}`. -/
def c4Access (x : Fin 4 → Bool) : Bool :=
  (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) ||
  (x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
  (x ⟨2, by omega⟩ && x ⟨3, by omega⟩) ||
  (x ⟨3, by omega⟩ && x ⟨0, by omega⟩)

/-- `P_4` graph access structure: edges `{(0,1), (1,2), (2,3)}`. -/
def p4Access (x : Fin 4 → Bool) : Bool :=
  (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) ||
  (x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
  (x ⟨2, by omega⟩ && x ⟨3, by omega⟩)

/-- `Diamond` graph access structure: `C_4` plus diagonal `(0,2)`. -/
def diamondAccess (x : Fin 4 → Bool) : Bool :=
  (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) ||
  (x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
  (x ⟨2, by omega⟩ && x ⟨3, by omega⟩) ||
  (x ⟨3, by omega⟩ && x ⟨0, by omega⟩) ||
  (x ⟨0, by omega⟩ && x ⟨2, by omega⟩)

/-- `K_4` complete-graph (`2`-out-of-`4` threshold) access structure: all 6 pairs. -/
def k4Access (x : Fin 4 → Bool) : Bool :=
  (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) ||
  (x ⟨0, by omega⟩ && x ⟨2, by omega⟩) ||
  (x ⟨0, by omega⟩ && x ⟨3, by omega⟩) ||
  (x ⟨1, by omega⟩ && x ⟨2, by omega⟩) ||
  (x ⟨1, by omega⟩ && x ⟨3, by omega⟩) ||
  (x ⟨2, by omega⟩ && x ⟨3, by omega⟩)

/-- Explicit optimal monotone formulas for the 4 canonical graph access structures. -/
def c4Formula : MonFormula 4 := .and (.or v0 v2) (.or v1 v3)
def p4Formula : MonFormula 4 := .or (.and v1 (.or v0 v2)) (.and v2 v3)
def diamondFormula : MonFormula 4 := .or (.and v0 v2) (.and (.or v0 v2) (.or v1 v3))
def k4Formula : MonFormula 4 := .or (.or (.and v0 v1) (.and v2 v3)) (.and (.or v0 v1) (.or v2 v3))

private theorem isNonConstMon4_of_formula {f : (Fin 4 → Bool) → Bool} (F : MonFormula 4)
    (hMask : evalFormula4Mask F = toMask4 f) : isNonConstMon4 f := by
  have hComp : ComputesMonFormula F f := (evalFormula4Mask_eq_toMask4_iff F f).mp hMask
  refine ⟨?_, ⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
  · intro x y hxy hx
    rw [← hComp x] at hx
    rw [← hComp y]
    exact evalMonFormula_monotone F hxy hx
  · rw [← hComp]; exact evalMonFormula_allFalse F
  · rw [← hComp]; exact evalMonFormula_allTrue F

/-- Exact Benaloh–Leichter share complexity of `C_4` is `4` (`(x0|x2)&(x1|x3)`). -/
theorem c4_access_exact_4 : MonFormulaExact c4Access 4 := by
  have hMask : evalFormula4Mask c4Formula = toMask4 c4Access := rfl
  have hNC : isNonConstMon4 c4Access := isNonConstMon4_of_formula c4Formula hMask
  have hVal : exactLeaves4 c4Access = 4 := rfl
  have h := all_166_monotone4_exact c4Access hNC
  rw [hVal] at h
  exact h

/-- Exact Benaloh–Leichter share complexity of `P_4` is `5` (`(x1&(x0|x2))|(x2&x3)`). -/
theorem p4_access_exact_5 : MonFormulaExact p4Access 5 := by
  have hMask : evalFormula4Mask p4Formula = toMask4 p4Access := rfl
  have hNC : isNonConstMon4 p4Access := isNonConstMon4_of_formula p4Formula hMask
  have hVal : exactLeaves4 p4Access = 5 := rfl
  rw [← hVal]
  exact all_166_monotone4_exact p4Access hNC

/-- Exact Benaloh–Leichter share complexity of `Diamond` is `6` (`(x0&x2)|((x0|x2)&(x1|x3))`). -/
theorem diamond_access_exact_6 : MonFormulaExact diamondAccess 6 := by
  have hMask : evalFormula4Mask diamondFormula = toMask4 diamondAccess := rfl
  have hNC : isNonConstMon4 diamondAccess := isNonConstMon4_of_formula diamondFormula hMask
  have hVal : exactLeaves4 diamondAccess = 6 := rfl
  rw [← hVal]
  exact all_166_monotone4_exact diamondAccess hNC

/-- Exact Benaloh–Leichter share complexity of `K_4` is `8` (`((x0&x1)|(x2&x3))|((x0|x1)&(x2&x3))`). -/
theorem k4_access_exact_8 : MonFormulaExact k4Access 8 := by
  have hMask : evalFormula4Mask k4Formula = toMask4 k4Access := rfl
  have hNC : isNonConstMon4 k4Access := isNonConstMon4_of_formula k4Formula hMask
  have hVal : exactLeaves4 k4Access = 8 := rfl
  rw [← hVal]
  exact all_166_monotone4_exact k4Access hNC

/-! ## Invalid-Formula & Corrupted-Table Rejection Tests (`rfl`) -/

/-- Decidable single-formula upper-bound witness checker. -/
def checkFormula4Witness (mask : BitMask16) (maxLeaves : Nat) (F : MonFormula 4) : Bool :=
  Nat.ble F.leafCount maxLeaves && Nat.beq (evalFormula4Mask F) mask

theorem checkFormula4Witness_sound {f : (Fin 4 → Bool) → Bool} {maxLeaves : Nat} {F : MonFormula 4}
    (h : checkFormula4Witness (toMask4 f) maxLeaves F = true) :
    MonFormulaUB f maxLeaves := by
  simp only [checkFormula4Witness, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨F, h.1, (evalFormula4Mask_eq_toMask4_iff F f).mp (Nat.eq_of_beq_eq_true h.2)⟩

/-- Helper to mutate the claimed depth of a single mask inside a `MaskTree`. -/
def MaskTree.setDepth (target newDepth : Nat) : MaskTree → MaskTree
  | .leaf => .leaf
  | .node m d F l r =>
    if Nat.beq m target then .node m newDepth F l r
    else .node m d F (l.setDepth target newDepth) (r.setDepth target newDepth)

/-- Negative test 1: claiming `K_4`'s formula has at most `7` leaves is rejected by `rfl`. -/
theorem reject_k4_7_leaves :
    checkFormula4Witness (toMask4 k4Access) 7 k4Formula = false := rfl

/-- Negative test 2: submitting the wrong formula (`Diamond`) for `K_4` is rejected by `rfl`. -/
theorem reject_wrong_formula_for_k4 :
    checkFormula4Witness (toMask4 k4Access) 8 diamondFormula = false := rfl

/-- Negative test 3: `K_4` is NOT in layer reachability `R[7]` (`rfl`). -/
theorem reject_k4_not_in_reach_7 :
    inReach table166.tree 7 (toMask4 k4Access) = false := rfl

/-- Corrupted certificate claiming `K_4` (mask `65256`) has a 7-leaf formula. -/
def corruptedTableK4Depth7 : MonFormula4Table :=
  { table166 with tree := table166.tree.setDepth 65256 7 }

/-- Negative test 4: certificate checker rejects claiming `K_4` has depth `7` (`rfl`). -/
theorem reject_corrupted_table_k4_depth_7 :
    checkMonFormula4Table corruptedTableK4Depth7 = false := rfl

/-- Corrupted certificate inflating `C_4` (mask `64200`) from depth `4` to depth `5`
(violates bottom-up layer closure at `2 + 2 = 4`). -/
def corruptedTableC4Depth5 : MonFormula4Table :=
  { table166 with tree := table166.tree.setDepth 64200 5 }

/-- Negative test 5: bottom-up layer-closure checker rejects inflated depth claim for `C_4` (`rfl`). -/
theorem reject_corrupted_closure_c4_depth_5 :
    checkLayerClosure corruptedTableC4Depth5 = false := rfl
