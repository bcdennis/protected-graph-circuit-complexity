/-!
# Border-Rank Degenerations over $\mathbb{F}_2[\varepsilon]$

Pure `Init`/`Std` Lean 4.36.0 formalization of:
1. Polynomials over $\mathbb{F}_2[\varepsilon]$ encoded as `Nat` bitmasks, with
   complete ring identities (`polyAdd_*`, `polyCoeff_*`, `polyMul_*`).
2. 3-tensors over $\mathbb{F}_2$ (`TensorF2`), border degenerations (`BorderDegeneration`),
   semantic validity (`ValidDegeneration`), and border-rank upper bounds (`HasBorderRankLe`).
3. Fast zero-skipping computable degeneration checker (`checkDegeneration`) and its
   complete soundness theorem (`checkDegeneration_sound`).
4. Kernel-certified (`rfl`) border-rank degenerations:
   - Schönhage (1981) $\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle$ with border rank $\le 17$ (`h = 2`),
   - Strassen (1969) $\langle 2, 2, 2 \rangle$ with exact rank $\le 7$ (`h = 0`),
   - Small Schönhage $\langle 2, 1, 2 \rangle \oplus \langle 1, 1, 1 \rangle$ with border rank $\le 5$ (`h = 2`),
   - Corrupted-degeneration and corrupted-target rejection self-tests (`rfl`).
-/

namespace SunshotOmega

/-! ## 1. Boolean XOR Sums -/

/-- Finite XOR sum $\bigoplus_{i < n} f(i)$ over `Bool`. -/
def xorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorSum n f) (f n)

theorem xorSum_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) :
    xorSum n f = xorSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem xorSum_false {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = false) :
    xorSum n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

theorem xorSum_xor (n : Nat) (f g : Nat → Bool) :
    xorSum n (fun i => xor (f i) (g i)) = xor (xorSum n f) (xorSum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum n f <;> cases xorSum n g <;> cases f n <;> cases g n <;> rfl

theorem xorSum_succ_shift (n : Nat) (f : Nat → Bool) :
    xorSum (n + 1) f = xor (f 0) (xorSum n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [xorSum]
    cases f 0 <;> rfl
  | succ n ih =>
    simp only [xorSum] at ih ⊢
    rw [ih]
    cases f 0 <;> cases xorSum n (fun i => f (i + 1)) <;> cases f (n + 1) <;> rfl

theorem xorSum_reverse (n : Nat) (f : Nat → Bool) :
    xorSum (n + 1) (fun i => f (n - i)) = xorSum (n + 1) f := by
  induction n generalizing f with
  | zero =>
    simp [xorSum]
  | succ n ih =>
    rw [xorSum_succ_shift]
    have hshift :
        xorSum (n + 1) (fun i => f (n + 1 - (i + 1))) = xorSum (n + 1) (fun i => f (n - i)) := by
      apply xorSum_congr
      intro i _
      simp
    rw [hshift, ih f]
    simp only [xorSum, Nat.sub_zero]
    exact Bool.xor_comm _ _

theorem xorSum_eq_single {n k : Nat} (hk : k < n) (f : Nat → Bool)
    (h0 : ∀ i < n, i ≠ k → f i = false) : xorSum n f = f k := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [xorSum]
    by_cases hkn : k = n
    · subst hkn
      rw [xorSum_false (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
      exact Bool.false_xor (f k)
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [h0 n (Nat.lt_succ_self n) (Ne.symm hkn), Bool.xor_false]
      exact ih hklt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

/-! ## 2. Polynomials over $\mathbb{F}_2[\varepsilon]$ as `Nat` Bitmasks -/

/-- A polynomial $p(\varepsilon) = \sum_d c_d \varepsilon^d \in \mathbb{F}_2[\varepsilon]$,
    encoded as a `Nat` bitmask whose `d`-th bit is $c_d$. -/
abbrev PolyF2 := Nat

/-- Coefficient of $\varepsilon^d$ in `p`. -/
@[inline] def polyCoeff (p : PolyF2) (d : Nat) : Bool := p.testBit d

/-- Addition in $\mathbb{F}_2[\varepsilon]$ (bitwise XOR). -/
@[inline] def polyAdd (p q : PolyF2) : PolyF2 := p ^^^ q

/-- Structurally recursive carryless multiplication helper over $\mathbb{F}_2[\varepsilon]$.
    Short-circuits immediately when `p = 0`, giving $O(\deg p)$ kernel reduction with
    zero well-founded recursion overhead. -/
def polyMulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, q =>
    if p == 0 then 0
    else
      let rest := (polyMulAux fuel (p >>> 1) q) <<< 1
      if p &&& 1 == 1 then rest ^^^ q else rest

/-- Multiplication in $\mathbb{F}_2[\varepsilon]$ (carryless binary polynomial product). -/
def polyMul (p q : PolyF2) : PolyF2 := polyMulAux p p q

/-- Truncation of `p` modulo $\varepsilon^{h+1}$, keeping only degrees $0 \le d \le h$. -/
@[inline] def polyTrunc (h : Nat) (p : PolyF2) : PolyF2 := p % (2 ^ (h + 1))

theorem polyExt {p q : PolyF2} (h : ∀ d, polyCoeff p d = polyCoeff q d) : p = q :=
  Nat.eq_of_testBit_eq h

theorem polyCoeff_zero (d : Nat) : polyCoeff 0 d = false :=
  Nat.zero_testBit d

theorem polyCoeff_one (d : Nat) : polyCoeff 1 d = decide (d = 0) := by
  unfold polyCoeff
  cases d with
  | zero => rfl
  | succ d =>
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow]
    have hlt : 1 < 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
      omega
    rw [Nat.div_eq_of_lt hlt]
    rfl

theorem polyCoeff_monomial (k d : Nat) : polyCoeff (1 <<< k) d = decide (d = k) := by
  unfold polyCoeff
  rw [Nat.testBit_shiftLeft]
  by_cases hkd : k ≤ d
  · have hge : decide (k ≤ d) = true := decide_eq_true hkd
    rw [hge, Bool.true_and]
    have h1 : (1 : Nat).testBit (d - k) = decide (d - k = 0) := polyCoeff_one (d - k)
    rw [h1]
    by_cases hdk : d = k
    · subst hdk; simp
    · have hne : d - k ≠ 0 := by omega
      simp [hne, hdk]
  · have hge : decide (k ≤ d) = false := decide_eq_false hkd
    have hne : d ≠ k := by omega
    simp [hge, hne]

theorem polyCoeff_add (p q : PolyF2) (d : Nat) :
    polyCoeff (polyAdd p q) d = xor (polyCoeff p d) (polyCoeff q d) :=
  Nat.testBit_xor p q d

theorem polyAdd_comm (p q : PolyF2) : polyAdd p q = polyAdd q p :=
  Nat.xor_comm p q

theorem polyAdd_assoc (p q r : PolyF2) : polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) :=
  Nat.xor_assoc p q r

theorem polyAdd_self (p : PolyF2) : polyAdd p p = 0 :=
  Nat.xor_self p

theorem polyAdd_zero (p : PolyF2) : polyAdd p 0 = p :=
  Nat.xor_zero p

theorem zero_polyAdd (p : PolyF2) : polyAdd 0 p = p :=
  Nat.zero_xor p

private theorem testBit_zero_eq_land_one (p : Nat) :
    p.testBit 0 = (p &&& 1 == 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_zero, Nat.and_one_is_mod]
  have hmod : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private theorem polyMulAux_testBit (fuel p q d : Nat) (hfuel : p < 2 ^ fuel) :
    (polyMulAux fuel p q).testBit d = xorSum (d + 1) (fun i => p.testBit i && q.testBit (d - i)) := by
  induction fuel generalizing p d with
  | zero =>
    have hp0 : p = 0 := by
      simp only [Nat.pow_zero] at hfuel
      omega
    subst hp0
    simp only [polyMulAux, Nat.zero_testBit]
    symm
    exact xorSum_false (fun _ _ => by simp)
  | succ fuel ih =>
    unfold polyMulAux
    by_cases hp0 : p = 0
    · subst hp0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit]
      symm
      exact xorSum_false (fun _ _ => by simp)
    · have hbeq : (p == 0) = false := beq_false_of_ne hp0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hshift : p >>> 1 = p / 2 := Nat.shiftRight_eq_div_pow p 1
      have hlt : p >>> 1 < 2 ^ fuel := by
        rw [hshift]
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      have hbit0 : (p &&& 1 == 1) = p.testBit 0 := (testBit_zero_eq_land_one p).symm
      rw [hbit0]
      cases d with
      | zero =>
        simp only [xorSum, Nat.sub_zero, Bool.false_xor]
        cases hpbit : p.testBit 0
        · simp
        · simp
      | succ d =>
        rw [xorSum_succ_shift]
        have hrec := ih (p >>> 1) d hlt
        have hstep :
            xorSum (d + 1) (fun i => (p >>> 1).testBit i && q.testBit (d - i)) =
            xorSum (d + 1) (fun i => p.testBit (i + 1) && q.testBit (d + 1 - (i + 1))) := by
          apply xorSum_congr
          intro i _
          have ht : (p >>> 1).testBit i = p.testBit (i + 1) := by
            rw [Nat.testBit_shiftRight, Nat.add_comm]
          rw [ht]
          simp
        have hls : ((polyMulAux fuel (p >>> 1) q) <<< 1).testBit (d + 1) =
            (polyMulAux fuel (p >>> 1) q).testBit d := by
          rw [Nat.testBit_shiftLeft]
          simp
        cases hpbit : p.testBit 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
          rw [hls, hrec, hstep]
        · simp only [↓reduceIte, Bool.true_and, Nat.sub_zero]
          rw [Nat.testBit_xor, hls, hrec, hstep, Bool.xor_comm]

theorem polyCoeff_mul (p q : PolyF2) (d : Nat) :
    polyCoeff (polyMul p q) d = xorSum (d + 1) (fun i => polyCoeff p i && polyCoeff q (d - i)) :=
  polyMulAux_testBit p p q d (Nat.lt_two_pow_self)

theorem polyMul_comm (p q : PolyF2) : polyMul p q = polyMul q p := by
  apply polyExt
  intro d
  rw [polyCoeff_mul, polyCoeff_mul, ← xorSum_reverse d]
  apply xorSum_congr
  intro i hi
  have hsub : d - (d - i) = i := by omega
  rw [hsub, Bool.and_comm]

theorem polyMul_zero_left (q : PolyF2) : polyMul 0 q = 0 := rfl

theorem polyMul_zero_right (p : PolyF2) : polyMul p 0 = 0 := by
  rw [polyMul_comm]; rfl

theorem polyMul_one_left (q : PolyF2) : polyMul 1 q = q := by
  apply polyExt
  intro d
  rw [polyCoeff_mul]
  have hsingle : xorSum (d + 1) (fun i => polyCoeff 1 i && polyCoeff q (d - i)) =
      (polyCoeff 1 0 && polyCoeff q (d - 0)) := by
    apply xorSum_eq_single (Nat.zero_lt_succ d)
    intro i _ hne
    rw [polyCoeff_one]
    simp [hne]
  rw [hsingle, polyCoeff_one]
  simp

theorem polyMul_one_right (p : PolyF2) : polyMul p 1 = p := by
  rw [polyMul_comm]; exact polyMul_one_left p

theorem polyMul_add_left (p q r : PolyF2) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  apply polyExt
  intro d
  rw [polyCoeff_add, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, ← xorSum_xor]
  apply xorSum_congr
  intro i _
  rw [polyCoeff_add]
  cases polyCoeff p i <;> cases polyCoeff q (d - i) <;> cases polyCoeff r (d - i) <;> rfl

theorem polyMul_add (p q r : PolyF2) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) :=
  polyMul_add_left p q r

theorem polyMul_add_right (p q r : PolyF2) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  rw [polyMul_comm, polyMul_add_left, polyMul_comm r p, polyMul_comm r q]

private theorem xorSum_shiftLeft_mul (p q : PolyF2) (k m : Nat) :
    xorSum (k + m + 1) (fun i => polyCoeff (p <<< k) i && polyCoeff q (k + m - i)) =
    xorSum (m + 1) (fun j => polyCoeff p j && polyCoeff q (m - j)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add]
    apply xorSum_congr
    intro i _
    simp [polyCoeff]
  | succ k' ihk =>
    have heq : k' + 1 + m + 1 = (k' + m + 1) + 1 := by omega
    rw [heq, xorSum_succ_shift]
    have hzero : polyCoeff (p <<< (k' + 1)) 0 = false := by
      unfold polyCoeff
      rw [Nat.testBit_shiftLeft]
      simp
    rw [hzero, Bool.false_and, Bool.false_xor]
    have hcongr :
        xorSum (k' + m + 1)
          (fun i => polyCoeff (p <<< (k' + 1)) (i + 1) && polyCoeff q (k' + 1 + m - (i + 1))) =
        xorSum (k' + m + 1)
          (fun i => polyCoeff (p <<< k') i && polyCoeff q (k' + m - i)) := by
      apply xorSum_congr
      intro i _
      have h1 : polyCoeff (p <<< (k' + 1)) (i + 1) = polyCoeff (p <<< k') i := by
        unfold polyCoeff
        rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
        by_cases hle : k' ≤ i
        · have hle' : k' + 1 ≤ i + 1 := by omega
          have hsub : i + 1 - (k' + 1) = i - k' := by omega
          simp [hle, hle', hsub]
        · have hle' : ¬ (k' + 1 ≤ i + 1) := by omega
          simp [hle, hle']
      have h2 : k' + 1 + m - (i + 1) = k' + m - i := by omega
      rw [h1, h2]
    rw [hcongr, ihk]

theorem polyMul_shiftLeft_left (p q : PolyF2) (k : Nat) :
    polyMul (p <<< k) q = (polyMul p q) <<< k := by
  apply polyExt
  intro d
  unfold polyCoeff
  rw [Nat.testBit_shiftLeft]
  change polyCoeff (polyMul (p <<< k) q) d = _
  rw [polyCoeff_mul]
  by_cases hkd : k ≤ d
  · have hge : decide (d ≥ k) = true := decide_eq_true hkd
    rw [hge, Bool.true_and]
    change _ = polyCoeff (polyMul p q) (d - k)
    rw [polyCoeff_mul]
    have hdm : d = k + (d - k) := by omega
    conv => lhs; rw [hdm]
    exact xorSum_shiftLeft_mul p q k (d - k)
  · have hge : decide (d ≥ k) = false := decide_eq_false hkd
    rw [hge, Bool.false_and]
    apply xorSum_false
    intro i hi
    have hik : ¬ (k ≤ i) := by omega
    unfold polyCoeff
    rw [Nat.testBit_shiftLeft]
    have hige : decide (i ≥ k) = false := decide_eq_false hik
    simp [hige]

theorem polyMul_shiftLeft_right (p q : PolyF2) (k : Nat) :
    polyMul p (q <<< k) = (polyMul p q) <<< k := by
  rw [polyMul_comm, polyMul_shiftLeft_left, polyMul_comm]

theorem polyMul_eq_div2 (p q : PolyF2) :
    polyMul p q = polyAdd ((polyMul (p / 2) q) <<< 1) (if polyCoeff p 0 then q else 0) := by
  apply polyExt
  intro d
  rw [polyCoeff_mul, polyCoeff_add]
  cases d with
  | zero =>
    have h0 : polyCoeff ((polyMul (p / 2) q) <<< 1) 0 = false := by
      unfold polyCoeff; rw [Nat.testBit_shiftLeft]; simp
    rw [h0, Bool.false_xor]
    simp only [xorSum, Nat.sub_zero, Bool.false_xor]
    cases polyCoeff p 0 <;> simp [polyCoeff_zero]
  | succ d =>
    rw [xorSum_succ_shift]
    have hls : polyCoeff ((polyMul (p / 2) q) <<< 1) (d + 1) = polyCoeff (polyMul (p / 2) q) d := by
      unfold polyCoeff; rw [Nat.testBit_shiftLeft]; simp
    rw [hls, polyCoeff_mul]
    have hcongr :
        xorSum (d + 1) (fun i => polyCoeff (p / 2) i && polyCoeff q (d - i)) =
        xorSum (d + 1) (fun i => polyCoeff p (i + 1) && polyCoeff q (d + 1 - (i + 1))) := by
      apply xorSum_congr
      intro i _
      have ht : polyCoeff (p / 2) i = polyCoeff p (i + 1) := by
        unfold polyCoeff
        have : p / 2 = p >>> 1 := (Nat.shiftRight_eq_div_pow p 1).symm
        rw [this, Nat.testBit_shiftRight, Nat.add_comm]
      rw [ht]
      simp
    rw [hcongr]
    cases polyCoeff p 0 <;> simp [polyCoeff_zero, Bool.xor_comm]

theorem polyMul_assoc (p q r : PolyF2) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp0 : p = 0
    · subst hp0
      simp [polyMul_zero_left]
    · have hlt : p / 2 < p := Nat.div_lt_self (Nat.pos_of_ne_zero hp0) (by decide)
      rw [polyMul_eq_div2 p q, polyMul_add_right, polyMul_shiftLeft_left, ih (p / 2) hlt]
      conv => rhs; rw [polyMul_eq_div2 p (polyMul q r)]
      cases polyCoeff p 0 <;> simp [polyMul_zero_left]

/-! ### Truncation Properties Modulo $\varepsilon^{h+1}$ -/

theorem polyCoeff_trunc (h : Nat) (p : PolyF2) (d : Nat) :
    polyCoeff (polyTrunc h p) d = (decide (d ≤ h) && polyCoeff p d) := by
  unfold polyCoeff polyTrunc
  rw [Nat.testBit_mod_two_pow]
  have hiff : decide (d < h + 1) = decide (d ≤ h) := by
    by_cases hd : d ≤ h
    · have hd' : d < h + 1 := by omega
      simp [hd, hd']
    · have hd' : ¬ (d < h + 1) := by omega
      simp [hd, hd']
  rw [hiff]

theorem polyTrunc_zero (h : Nat) : polyTrunc h 0 = 0 := by
  unfold polyTrunc; exact Nat.zero_mod _

theorem polyTrunc_idemp (h : Nat) (p : PolyF2) :
    polyTrunc h (polyTrunc h p) = polyTrunc h p := by
  apply polyExt
  intro d
  rw [polyCoeff_trunc, polyCoeff_trunc]
  cases decide (d ≤ h) <;> rfl

theorem polyTrunc_add (h : Nat) (p q : PolyF2) :
    polyTrunc h (polyAdd p q) = polyAdd (polyTrunc h p) (polyTrunc h q) := by
  apply polyExt
  intro d
  rw [polyCoeff_trunc, polyCoeff_add, polyCoeff_add, polyCoeff_trunc, polyCoeff_trunc]
  cases decide (d ≤ h) <;> cases polyCoeff p d <;> cases polyCoeff q d <;> rfl

theorem polyTrunc_mul (h : Nat) (p q : PolyF2) :
    polyTrunc h (polyMul p q) = polyTrunc h (polyMul (polyTrunc h p) (polyTrunc h q)) := by
  apply polyExt
  intro d
  rw [polyCoeff_trunc, polyCoeff_trunc]
  by_cases hd : d ≤ h
  · simp only [hd, decide_true, Bool.true_and]
    rw [polyCoeff_mul, polyCoeff_mul]
    apply xorSum_congr
    intro i hi
    have hi_le : i ≤ h := by omega
    have hdi_le : d - i ≤ h := by omega
    rw [polyCoeff_trunc, polyCoeff_trunc]
    simp [hi_le, hdi_le]
  · simp [hd]

theorem polyTrunc_mul_left (h : Nat) (p q : PolyF2) :
    polyTrunc h (polyMul (polyTrunc h p) q) = polyTrunc h (polyMul p q) := by
  rw [polyTrunc_mul h (polyTrunc h p) q, polyTrunc_idemp, ← polyTrunc_mul]

theorem polyTrunc_mul_right (h : Nat) (p q : PolyF2) :
    polyTrunc h (polyMul p (polyTrunc h q)) = polyTrunc h (polyMul p q) := by
  rw [polyTrunc_mul h p (polyTrunc h q), polyTrunc_idemp, ← polyTrunc_mul]

theorem polyTrunc_eq_target_iff (h : Nat) (p : PolyF2) (b : Bool) :
    polyTrunc h p = (if b then 1 <<< h else 0) ↔
    ((∀ d < h, polyCoeff p d = false) ∧ polyCoeff p h = b) := by
  constructor
  · intro heq
    constructor
    · intro d hd
      have hc := congrArg (fun x => polyCoeff x d) heq
      rw [polyCoeff_trunc] at hc
      have hle : d ≤ h := Nat.le_of_lt hd
      simp only [hle, decide_true, Bool.true_and] at hc
      rw [hc]
      cases b
      · exact polyCoeff_zero d
      · simp only [↓reduceIte]
        rw [polyCoeff_monomial]
        have hne : d ≠ h := Nat.ne_of_lt hd
        simp [hne]
    · have hc := congrArg (fun x => polyCoeff x h) heq
      rw [polyCoeff_trunc] at hc
      simp only [Nat.le_refl, decide_true, Bool.true_and] at hc
      rw [hc]
      cases b
      · exact polyCoeff_zero h
      · simp only [↓reduceIte]
        rw [polyCoeff_monomial]; simp
  · rintro ⟨hlow, htop⟩
    apply polyExt
    intro d
    rw [polyCoeff_trunc]
    by_cases hlt : d < h
    · have hle : d ≤ h := Nat.le_of_lt hlt
      simp only [hle, decide_true, Bool.true_and, hlow d hlt]
      cases b
      · exact (polyCoeff_zero d).symm
      · simp only [↓reduceIte]
        rw [polyCoeff_monomial]
        have hne : d ≠ h := Nat.ne_of_lt hlt
        simp [hne]
    · by_cases heq : d = h
      · subst heq
        simp only [Nat.le_refl, decide_true, Bool.true_and, htop]
        cases b
        · exact (polyCoeff_zero d).symm
        · simp only [↓reduceIte]
          rw [polyCoeff_monomial]; simp
      · have hgt : ¬ (d ≤ h) := by omega
        simp only [hgt, decide_false, Bool.false_and]
        cases b
        · exact (polyCoeff_zero d).symm
        · simp only [↓reduceIte]
          rw [polyCoeff_monomial]
          simp [heq]

/-! ## 3. 3-Tensors over $\mathbb{F}_2$ and Border Degenerations -/

/-- A 3-tensor over $\mathbb{F}_2$ of shape `na × nb × nc`. -/
abbrev TensorF2 (na nb nc : Nat) := Fin na → Fin nb → Fin nc → Bool

/-- A border-rank degeneration of rank `r` and error degree `h` over $\mathbb{F}_2[\varepsilon]$.
    Represents $\sum_{t < r} u_t(\varepsilon) \otimes v_t(\varepsilon) \otimes w_t(\varepsilon)$. -/
structure BorderDegeneration (na nb nc r h : Nat) where
  u : Fin r → Fin na → PolyF2
  v : Fin r → Fin nb → PolyF2
  w : Fin r → Fin nc → PolyF2

/-- Sum of `n` polynomials indexed by `Fin n`. -/
def polySum : (n : Nat) → (Fin n → PolyF2) → PolyF2
  | 0, _ => 0
  | n + 1, f => polyAdd (polySum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem polySum_congr {n : Nat} {f g : Fin n → PolyF2} (h : ∀ i, f i = g i) :
    polySum n f = polySum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [polySum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem polySum_zero (n : Nat) : polySum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [polySum, ih, polyAdd_zero]

theorem polySum_add (n : Nat) (f g : Fin n → PolyF2) :
    polySum n (fun i => polyAdd (f i) (g i)) = polyAdd (polySum n f) (polySum n g) := by
  induction n with
  | zero => simp [polySum, polyAdd_zero]
  | succ n ih =>
    simp only [polySum, ih]
    rw [polyAdd_assoc, ← polyAdd_assoc (polySum n (fun i => g i.castSucc)),
        polyAdd_comm (polySum n (fun i => g i.castSucc)),
        polyAdd_assoc, polyAdd_assoc]

theorem polySum_mul_left (n : Nat) (c : PolyF2) (f : Fin n → PolyF2) :
    polySum n (fun i => polyMul c (f i)) = polyMul c (polySum n f) := by
  induction n with
  | zero => simp [polySum, polyMul_zero_right]
  | succ n ih =>
    simp only [polySum, ih, polyMul_add_left]

theorem polySum_mul_right (n : Nat) (f : Fin n → PolyF2) (c : PolyF2) :
    polySum n (fun i => polyMul (f i) c) = polyMul (polySum n f) c := by
  induction n with
  | zero => simp [polySum, polyMul_zero_left]
  | succ n ih =>
    simp only [polySum, ih, polyMul_add_right]

theorem polySum_shiftLeft (n k : Nat) (f : Fin n → PolyF2) :
    polySum n (fun i => (f i) <<< k) = (polySum n f) <<< k := by
  induction n with
  | zero =>
    simp [polySum]
  | succ n ih =>
    simp only [polySum, ih]
    apply polyExt
    intro d
    rw [polyCoeff_add]
    unfold polyCoeff polyAdd
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_xor]
    cases decide (d ≥ k) <;> rfl

/-- The `(i, j, k)` entry polynomial $\sum_{t < r} u_t(i) v_t(j) w_t(k) \in \mathbb{F}_2[\varepsilon]$. -/
def degEntryPoly (D : BorderDegeneration na nb nc r h)
    (i : Fin na) (j : Fin nb) (k : Fin nc) : PolyF2 :=
  polySum r (fun t => polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k))

/-- Semantic validity of a border degeneration `D` for a 3-tensor `T`:
    for every `(i, j, k)`, every coefficient of degree `d < h` vanishes,
    and the coefficient of degree `h` equals `T i j k`. -/
def ValidDegeneration (T : TensorF2 na nb nc) (D : BorderDegeneration na nb nc r h) : Prop :=
  ∀ (i : Fin na) (j : Fin nb) (k : Fin nc),
    (∀ d < h, polyCoeff (degEntryPoly D i j k) d = false) ∧
    polyCoeff (degEntryPoly D i j k) h = T i j k

/-- `T` has border rank at most `r` over $\mathbb{F}_2[\varepsilon]$. -/
def HasBorderRankLe (T : TensorF2 na nb nc) (r : Nat) : Prop :=
  ∃ (h : Nat) (D : BorderDegeneration na nb nc r h), ValidDegeneration T D

/-! ## 4. Fast Zero-Skipping Computable Checker & Soundness Proof -/

/-- Decidable universal quantifier over `Fin n` with short-circuiting. -/
def allFinAux (n : Nat) (P : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    if P ⟨k, hk⟩ then allFinAux n P k (Nat.le_of_lt hk) else false

/-- Check `P i = true` for all `i : Fin n`. -/
def allFin (n : Nat) (P : Fin n → Bool) : Bool :=
  allFinAux n P n (Nat.le_refl n)

theorem allFinAux_sound {n : Nat} {P : Fin n → Bool} :
    ∀ (k : Nat) (hk : k ≤ n), allFinAux n P k hk = true →
    ∀ (i : Fin n), i.val < k → P i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, hall, i, hi => by
    unfold allFinAux at hall
    split at hall
    · rename_i hPk
      by_cases hik : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext hik
        rw [this]; exact hPk
      · exact allFinAux_sound k (Nat.le_of_lt hk) hall i (by omega)
    · exact absurd hall Bool.false_ne_true

theorem allFin_sound {n : Nat} {P : Fin n → Bool} (h : allFin n P = true) :
    ∀ i : Fin n, P i = true :=
  fun i => allFinAux_sound n (Nat.le_refl n) h i i.isLt

/-- List of all elements of `Fin n` (descending). -/
def finListAux (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finListAux n k (Nat.le_of_lt hk)

/-- All indices `0 .. n-1` as `List (Fin n)`. -/
def finList (n : Nat) : List (Fin n) :=
  finListAux n n (Nat.le_refl n)

/-- Collect active terms `(t, polyTrunc h (D.u t i))` with nonzero truncated `u`-entry. -/
def uActiveAux (D : BorderDegeneration na nb nc r h) (ts : List (Fin r)) (i : Fin na) :
    List (Fin r × PolyF2) :=
  match ts with
  | [] => []
  | t :: rest =>
    let ui := polyTrunc h (D.u t i)
    if ui == 0 then uActiveAux D rest i
    else (t, ui) :: uActiveAux D rest i

/-- Collect active terms `(t, polyTrunc h (ui * D.v t j))` with nonzero truncated product. -/
def uvActive (D : BorderDegeneration na nb nc r h) (ua : List (Fin r × PolyF2)) (j : Fin nb) :
    List (Fin r × PolyF2) :=
  match ua with
  | [] => []
  | (t, ui) :: rest =>
    let vj := polyTrunc h (D.v t j)
    if vj == 0 then uvActive D rest j
    else
      let uv := polyTrunc h (polyMul ui vj)
      if uv == 0 then uvActive D rest j
      else (t, uv) :: uvActive D rest j

/-- Sum truncated `uv * D.w t k` over active `(t, uv)` pairs, skipping zero `w`-entries. -/
def evalActive (D : BorderDegeneration na nb nc r h)
    (uva : List (Fin r × PolyF2)) (k : Fin nc) : PolyF2 :=
  uva.foldl (fun acc p =>
    let wk := polyTrunc h (D.w p.1 k)
    if wk == 0 then acc
    else polyAdd acc (polyTrunc h (polyMul p.2 wk))) 0

/-- Fast zero-skipping computable checker for `ValidDegeneration T D`. -/
def checkDegeneration (T : TensorF2 na nb nc) (D : BorderDegeneration na nb nc r h) : Bool :=
  let allT := finList r
  let targetTrue := 1 <<< h
  allFin na fun i =>
    let ua := uActiveAux D allT i
    allFin nb fun j =>
      let uva := uvActive D ua j
      allFin nc fun k =>
        evalActive D uva k == (if T i j k then targetTrue else 0)

private theorem foldl_polyAdd_init {α : Type} (l : List α) (f : α → PolyF2) (init : PolyF2) :
    l.foldl (fun acc x => polyAdd acc (f x)) init =
    polyAdd init (l.foldl (fun acc x => polyAdd acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp [polyAdd_zero]
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (polyAdd init (f x)), ih (polyAdd 0 (f x)), zero_polyAdd, polyAdd_assoc]

private theorem evalActive_foldl_eq (D : BorderDegeneration na nb nc r h)
    (uva : List (Fin r × PolyF2)) (k : Fin nc) (init : PolyF2) :
    uva.foldl (fun acc p =>
      let wk := polyTrunc h (D.w p.1 k)
      if wk == 0 then acc
      else polyAdd acc (polyTrunc h (polyMul p.2 wk))) init =
    polyAdd init (uva.foldl (fun acc p =>
      let wk := polyTrunc h (D.w p.1 k)
      if wk == 0 then acc
      else polyAdd acc (polyTrunc h (polyMul p.2 wk))) 0) := by
  induction uva generalizing init with
  | nil => simp [polyAdd_zero]
  | cons p ps ih =>
    simp only [List.foldl]
    cases hw : (polyTrunc h (D.w p.1 k) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (polyAdd init _), ih (polyAdd 0 _), zero_polyAdd, polyAdd_assoc]
    · simp only [↓reduceIte]
      exact ih init

private theorem evalActive_eq_trunc_sum (D : BorderDegeneration na nb nc r h)
    (uva : List (Fin r × PolyF2)) (k : Fin nc) :
    evalActive D uva k =
    polyTrunc h (uva.foldl (fun acc p => polyAdd acc (polyMul p.2 (D.w p.1 k))) 0) := by
  induction uva with
  | nil =>
    simp [evalActive, polyTrunc_zero]
  | cons p ps ih =>
    unfold evalActive
    simp only [List.foldl]
    rw [foldl_polyAdd_init ps, zero_polyAdd, polyTrunc_add]
    have hrest :
        ps.foldl (fun acc q =>
          let wk := polyTrunc h (D.w q.1 k)
          if wk == 0 then acc
          else polyAdd acc (polyTrunc h (polyMul q.2 wk))) 0 =
        evalActive D ps k := rfl
    cases hw : (polyTrunc h (D.w p.1 k) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalActive_foldl_eq, zero_polyAdd, hrest, ih, polyTrunc_mul_right]
    · have hw0 : polyTrunc h (D.w p.1 k) = 0 := beq_iff_eq.mp hw
      simp only [↓reduceIte]
      rw [hrest, ih]
      have hterm0 : polyTrunc h (polyMul p.2 (D.w p.1 k)) = 0 := by
        rw [← polyTrunc_mul_right, hw0, polyMul_zero_right, polyTrunc_zero]
      rw [zero_polyAdd, hterm0, zero_polyAdd]

private theorem uvActive_trunc_sum (D : BorderDegeneration na nb nc r h)
    (ua : List (Fin r × PolyF2)) (j : Fin nb) (k : Fin nc) :
    polyTrunc h ((uvActive D ua j).foldl (fun acc p => polyAdd acc (polyMul p.2 (D.w p.1 k))) 0) =
    polyTrunc h (ua.foldl (fun acc p => polyAdd acc (polyMul (polyMul p.2 (D.v p.1 j)) (D.w p.1 k))) 0) := by
  induction ua with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨t, ui⟩
    unfold uvActive
    simp only [List.foldl]
    rw [foldl_polyAdd_init ps, zero_polyAdd, polyTrunc_add]
    cases hv : (polyTrunc h (D.v t j) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases huv : (polyTrunc h (polyMul ui (polyTrunc h (D.v t j))) == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl]
        rw [foldl_polyAdd_init, zero_polyAdd, polyTrunc_add, ih]
        congr 1
        rw [polyTrunc_mul_left, ← polyTrunc_mul_left h (polyMul ui (D.v t j)),
            ← polyTrunc_mul_right h ui (D.v t j), polyTrunc_mul_left]
      · have huv0 : polyTrunc h (polyMul ui (polyTrunc h (D.v t j))) = 0 := beq_iff_eq.mp huv
        simp only [↓reduceIte]
        rw [ih]
        have hterm0 : polyTrunc h (polyMul (polyMul ui (D.v t j)) (D.w t k)) = 0 := by
          rw [← polyTrunc_mul_left, ← polyTrunc_mul_right h ui (D.v t j),
              huv0, polyMul_zero_left, polyTrunc_zero]
        rw [hterm0, zero_polyAdd]
    · have hv0 : polyTrunc h (D.v t j) = 0 := beq_iff_eq.mp hv
      simp only [↓reduceIte]
      rw [ih]
      have hterm0 : polyTrunc h (polyMul (polyMul ui (D.v t j)) (D.w t k)) = 0 := by
        rw [← polyTrunc_mul_left, ← polyTrunc_mul_right h ui (D.v t j),
            hv0, polyMul_zero_right, polyTrunc_zero, polyMul_zero_left, polyTrunc_zero]
      rw [hterm0, zero_polyAdd]

private theorem uActiveAux_trunc_sum (D : BorderDegeneration na nb nc r h)
    (ts : List (Fin r)) (i : Fin na) (j : Fin nb) (k : Fin nc) :
    polyTrunc h ((uActiveAux D ts i).foldl (fun acc p =>
      polyAdd acc (polyMul (polyMul p.2 (D.v p.1 j)) (D.w p.1 k))) 0) =
    polyTrunc h (ts.foldl (fun acc t =>
      polyAdd acc (polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k))) 0) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold uActiveAux
    simp only [List.foldl]
    rw [foldl_polyAdd_init rest, zero_polyAdd, polyTrunc_add]
    cases hu : (polyTrunc h (D.u t i) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl]
      rw [foldl_polyAdd_init, zero_polyAdd, polyTrunc_add, ih]
      congr 1
      rw [← polyTrunc_mul_left h (polyMul (polyTrunc h (D.u t i)) (D.v t j)),
          polyTrunc_mul_left h (D.u t i) (D.v t j), polyTrunc_mul_left]
    · have hu0 : polyTrunc h (D.u t i) = 0 := beq_iff_eq.mp hu
      simp only [↓reduceIte]
      rw [ih]
      have hterm0 : polyTrunc h (polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k)) = 0 := by
        rw [← polyTrunc_mul_left, ← polyTrunc_mul_left h (D.u t i) (D.v t j),
            hu0, polyMul_zero_left, polyTrunc_zero, polyMul_zero_left, polyTrunc_zero]
      rw [hterm0, zero_polyAdd]

private theorem finListAux_foldl_eq_polySum {n : Nat} (f : Fin n → PolyF2) :
    ∀ (k : Nat) (hk : k ≤ n),
      (finListAux n k hk).foldl (fun acc t => polyAdd acc (f t)) 0 =
      polySum k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finListAux, List.foldl, polySum]
    rw [foldl_polyAdd_init, zero_polyAdd,
        finListAux_foldl_eq_polySum f k (Nat.le_of_lt hk), polyAdd_comm]
    rfl

private theorem finList_foldl_eq_polySum {n : Nat} (f : Fin n → PolyF2) :
    (finList n).foldl (fun acc t => polyAdd acc (f t)) 0 = polySum n f :=
  finListAux_foldl_eq_polySum f n (Nat.le_refl n)

/-- Soundness of `checkDegeneration`: passing the computable checker guarantees
    semantic validity `ValidDegeneration T D`. -/
theorem checkDegeneration_sound {na nb nc r h : Nat}
    {T : TensorF2 na nb nc} {D : BorderDegeneration na nb nc r h}
    (hc : checkDegeneration T D = true) : ValidDegeneration T D := by
  intro i j k
  unfold checkDegeneration at hc
  have hi := allFin_sound hc i
  have hj := allFin_sound hi j
  have hk := allFin_sound hj k
  have heval : evalActive D (uvActive D (uActiveAux D (finList r) i) j) k =
      (if T i j k then 1 <<< h else 0) := beq_iff_eq.mp hk
  rw [evalActive_eq_trunc_sum, uvActive_trunc_sum, uActiveAux_trunc_sum,
      finList_foldl_eq_polySum] at heval
  exact (polyTrunc_eq_target_iff h (degEntryPoly D i j k) (T i j k)).mp heval

/-- Corollary: passing `checkDegeneration` certifies `HasBorderRankLe T r`. -/
theorem hasBorderRankLe_of_check {na nb nc r h : Nat}
    {T : TensorF2 na nb nc} (D : BorderDegeneration na nb nc r h)
    (hc : checkDegeneration T D = true) : HasBorderRankLe T r :=
  ⟨h, D, checkDegeneration_sound hc⟩

/-! ## 5. Matrix Multiplication Tensors & Direct Sums -/

/-- The $\langle m, n, p \rangle$ matrix multiplication tensor over $\mathbb{F}_2$,
    encoding $C_{i,k} = \sum_{j < n} A_{i,j} B_{j,k}$ with row-major flattened indices. -/
def matmulTensor (m n p : Nat) : TensorF2 (m * n) (n * p) (m * p) :=
  fun a b c =>
    (a.val / n == c.val / p) &&
    (a.val % n == b.val / p) &&
    (b.val % p == c.val % p)

/-- Direct sum $T_1 \oplus T_2$ of two 3-tensors over $\mathbb{F}_2$. -/
def directSum (T1 : TensorF2 na1 nb1 nc1) (T2 : TensorF2 na2 nb2 nc2) :
    TensorF2 (na1 + na2) (nb1 + nb2) (nc1 + nc2) :=
  fun i j k =>
    if hi : i.val < na1 then
      if hj : j.val < nb1 then
        if hk : k.val < nc1 then
          T1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else false
      else false
    else
      if hj : j.val < nb1 then false
      else if hk : k.val < nc1 then false
      else
        T2 ⟨i.val - na1, by omega⟩ ⟨j.val - nb1, by omega⟩ ⟨k.val - nc1, by omega⟩

/-! ## 6. Schönhage's $\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle$ Border-Rank-17 Certification -/

/-- Schönhage's (1981) target direct-sum tensor $\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle$
    of shape `13 × 13 × 17`. -/
def schonhageTarget : TensorF2 13 13 17 :=
  directSum (matmulTensor 4 1 4) (matmulTensor 1 9 1)

/-- Schönhage's exact 17-term degree-`h = 2` degeneration over $\mathbb{F}_2[\varepsilon]$:
    - Terms `0..15` (`t = 4*i + j`): $(a_i + \varepsilon X_{i,j}) \otimes (b_j + \varepsilon Y_{i,j}) \otimes (D + \varepsilon^2 C_{i,j})$
    - Term `16`: $(\bigoplus_{i=0}^3 a_i) \otimes (\bigoplus_{j=0}^3 b_j) \otimes D$. -/
def schonhageDeg17 : BorderDegeneration 13 13 17 17 2 where
  u t i :=
    if t.val < 16 then
      let ti := t.val / 4
      let tj := t.val % 4
      if i.val == ti then 1
      else if i.val < 4 then 0
      else if tj == 3 then 0
      else
        let p := (i.val - 4) / 3
        let q := (i.val - 4) % 3
        if ti < 3 then
          if p == ti && q == tj then 2 else 0
        else
          if q == tj then 2 else 0
    else
      if i.val < 4 then 1 else 0
  v t j :=
    if t.val < 16 then
      let ti := t.val / 4
      let tj := t.val % 4
      if j.val == tj then 1
      else if j.val < 4 then 0
      else if ti == 3 then 0
      else
        let p := (j.val - 4) / 3
        let q := (j.val - 4) % 3
        if tj < 3 then
          if p == ti && q == tj then 2 else 0
        else
          if p == ti then 2 else 0
    else
      if j.val < 4 then 1 else 0
  w t k :=
    if t.val < 16 then
      if k.val == 16 then 1
      else if k.val == t.val then 4
      else 0
    else
      if k.val == 16 then 1 else 0

/-- Pure kernel `rfl` verification of Schönhage's 17-term degeneration. -/
theorem schonhage_414_191_checked :
    checkDegeneration schonhageTarget schonhageDeg17 = true := rfl

/-- Schönhage (1981): $\underline{R}_{\mathbb{F}_2}(\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle) \le 17$. -/
theorem schonhage_414_191_border_rank_17 :
    HasBorderRankLe schonhageTarget 17 :=
  hasBorderRankLe_of_check schonhageDeg17 schonhage_414_191_checked

/-! ## 7. Strassen $\langle 2, 2, 2 \rangle$ (Rank 7) & Small Schönhage $\langle 2, 1, 2 \rangle \oplus \langle 1, 1, 1 \rangle$ (Border Rank 5) -/

/-- Strassen's (1969) exact 7-term (`h = 0`) decomposition of $\langle 2, 2, 2 \rangle$ over $\mathbb{F}_2$. -/
def strassenDeg7 : BorderDegeneration 4 4 4 7 0 where
  u t i :=
    match t.val, i.val with
    | 0, 0 | 0, 3 => 1   -- A00 + A11
    | 1, 2 | 1, 3 => 1   -- A10 + A11
    | 2, 0        => 1   -- A00
    | 3, 3        => 1   -- A11
    | 4, 0 | 4, 1 => 1   -- A00 + A01
    | 5, 0 | 5, 2 => 1   -- A00 + A10
    | 6, 1 | 6, 3 => 1   -- A01 + A11
    | _, _        => 0
  v t j :=
    match t.val, j.val with
    | 0, 0 | 0, 3 => 1   -- B00 + B11
    | 1, 0        => 1   -- B00
    | 2, 1 | 2, 3 => 1   -- B01 + B11
    | 3, 0 | 3, 2 => 1   -- B00 + B10
    | 4, 3        => 1   -- B11
    | 5, 0 | 5, 1 => 1   -- B00 + B01
    | 6, 2 | 6, 3 => 1   -- B10 + B11
    | _, _        => 0
  w t k :=
    match t.val, k.val with
    | 0, 0 | 0, 3 => 1   -- C00, C11
    | 1, 2 | 1, 3 => 1   -- C10, C11
    | 2, 1 | 2, 3 => 1   -- C01, C11
    | 3, 0 | 3, 2 => 1   -- C00, C10
    | 4, 0 | 4, 1 => 1   -- C00, C01
    | 5, 3        => 1   -- C11
    | 6, 0        => 1   -- C00
    | _, _        => 0

/-- Pure kernel `rfl` verification of Strassen's 7-term decomposition of $\langle 2, 2, 2 \rangle$. -/
theorem strassen_222_checked :
    checkDegeneration (matmulTensor 2 2 2) strassenDeg7 = true := rfl

/-- Strassen (1969): $\underline{R}_{\mathbb{F}_2}(\langle 2, 2, 2 \rangle) \le 7$. -/
theorem strassen_222_border_rank_7 :
    HasBorderRankLe (matmulTensor 2 2 2) 7 :=
  hasBorderRankLe_of_check strassenDeg7 strassen_222_checked

/-- Small Schönhage target tensor $\langle 2, 1, 2 \rangle \oplus \langle 1, 1, 1 \rangle$
    of shape `3 × 3 × 5`. -/
def smallSchonhageTarget : TensorF2 3 3 5 :=
  directSum (matmulTensor 2 1 2) (matmulTensor 1 1 1)

/-- Small Schönhage 5-term degree-`h = 2` degeneration over $\mathbb{F}_2[\varepsilon]$. -/
def smallSchonhageDeg5 : BorderDegeneration 3 3 5 5 2 where
  u t i :=
    if t.val < 4 then
      let ti := t.val / 2
      let tj := t.val % 2
      if i.val == ti then 1
      else if i.val == 2 && tj == 0 then 2
      else 0
    else
      if i.val < 2 then 1 else 0
  v t j :=
    if t.val < 4 then
      let ti := t.val / 2
      let tj := t.val % 2
      if j.val == tj then 1
      else if j.val == 2 && ti == 0 then 2
      else 0
    else
      if j.val < 2 then 1 else 0
  w t k :=
    if t.val < 4 then
      if k.val == 4 then 1
      else if k.val == t.val then 4
      else 0
    else
      if k.val == 4 then 1 else 0

/-- Pure kernel `rfl` verification of $\langle 2, 1, 2 \rangle \oplus \langle 1, 1, 1 \rangle$
    border-rank-5 degeneration. -/
theorem small_schonhage_212_111_checked :
    checkDegeneration smallSchonhageTarget smallSchonhageDeg5 = true := rfl

/-- $\underline{R}_{\mathbb{F}_2}(\langle 2, 1, 2 \rangle \oplus \langle 1, 1, 1 \rangle) \le 5$. -/
theorem small_schonhage_212_111_border_rank_5 :
    HasBorderRankLe smallSchonhageTarget 5 :=
  hasBorderRankLe_of_check smallSchonhageDeg5 small_schonhage_212_111_checked

/-! ## 8. Negative Corrupted-Degeneration & Corrupted-Target Rejection Self-Tests -/

/-- Corrupted `schonhageDeg17` where $C_{0,0}$ in term 0 is shifted from $\varepsilon^2$ to $\varepsilon^1$. -/
def schonhageDeg17ShiftEps : BorderDegeneration 13 13 17 17 2 where
  u := schonhageDeg17.u
  v := schonhageDeg17.v
  w t k :=
    if t.val == 0 && k.val == 0 then 2
    else schonhageDeg17.w t k

/-- Corrupted `schonhageDeg17` where term #17 is dropped (leaving a nonzero $\varepsilon^0$ term). -/
def schonhageDeg17DropTerm17 : BorderDegeneration 13 13 17 17 2 where
  u t i := if t.val == 16 then 0 else schonhageDeg17.u t i
  v := schonhageDeg17.v
  w := schonhageDeg17.w

/-- Corrupted `schonhageTarget` with a single entry `(0, 0, 0)` flipped. -/
def schonhageTargetFlipped : TensorF2 13 13 17 :=
  fun i j k =>
    if i.val == 0 && j.val == 0 && k.val == 0 then !schonhageTarget i j k
    else schonhageTarget i j k

/-- Negative self-test: shifting $C_{0,0}$ from $\varepsilon^2$ to $\varepsilon^1$ is rejected by `rfl`. -/
theorem corrupted_eps_deg_rejected :
    checkDegeneration schonhageTarget schonhageDeg17ShiftEps = false := rfl

/-- Negative self-test: dropping term #17 (so $\varepsilon^0 \ne 0$) is rejected by `rfl`. -/
theorem corrupted_drop_term_rejected :
    checkDegeneration schonhageTarget schonhageDeg17DropTerm17 = false := rfl

/-- Negative self-test: flipping 1 entry of `schonhageTarget` is rejected by `rfl`. -/
theorem corrupted_target_entry_rejected :
    checkDegeneration schonhageTargetFlipped schonhageDeg17 = false := rfl

end SunshotOmega
