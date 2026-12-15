/-!
# Multi-Output XAG Circuits, Extended-Affine Invariance, and Nonlinear-Dimension Lower Bound

Pure Lean 4 (`Init` only, zero Mathlib) formalization of:
1. Multi-output XOR-AND-NOT (XAG) circuits (`MultiXagCircuit n m`) with counted 2-input AND
   gates and free F_2-affine linear combinations, plus a fast SWAR bitmask evaluator proved
   equivalent to the semantic evaluator.
2. Extended-Affine (EA) invariance of multiplicative complexity (`mc_multi_ea_le`,
   `mc_multi_ea_invariant`).
3. Nonlinear output-span dimension lower bound (`mc_ge_nonlin_dim`) via the F_2 quotient
   space `B_n / Aff_n`, together with a sound pure-kernel second-derivative checker
   (`mcLB_of_checkNonlinIndep`).
-/

namespace MoonshotAesMc

/-! ## Section 1: Boolean & F_2-XOR Range Utilities -/

theorem bool_and_xor_left (a b c : Bool) : (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_and_xor_right (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_cancel_left (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem bool_xor_cancel_right (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_four (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- XOR of `f 0 ^^ f 1 ^^ ... ^^ f (k - 1)`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xorRange k f ^^ f k

/-- XOR over `Fin n`. -/
def xorFin (n : Nat) (f : Fin n → Bool) : Bool :=
  xorRange n (fun i => if h : i < n then f ⟨i, h⟩ else false)

theorem xorRange_congr {k : Nat} {f g : Nat → Bool}
    (h : ∀ i, i < k → f i = g i) : xorRange k f = xorRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem xorRange_false (k : Nat) : xorRange k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

theorem xorRange_eq_false {k : Nat} {f : Nat → Bool}
    (h : ∀ i, i < k → f i = false) : xorRange k f = false := by
  rw [xorRange_congr h, xorRange_false]

theorem xorRange_xor (k : Nat) (f g : Nat → Bool) :
    xorRange k (fun i => f i ^^ g i) = (xorRange k f ^^ xorRange k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    exact bool_xor_four _ _ _ _

theorem xorRange_and_left (k : Nat) (c : Bool) (f : Nat → Bool) :
    xorRange k (fun i => c && f i) = (c && xorRange k f) := by
  induction k with
  | zero => cases c <;> rfl
  | succ k ih =>
    simp only [xorRange, ih, bool_and_xor_left]

theorem xorRange_and_right (k : Nat) (f : Nat → Bool) (c : Bool) :
    xorRange k (fun i => f i && c) = (xorRange k f && c) := by
  induction k with
  | zero => cases c <;> rfl
  | succ k ih =>
    simp only [xorRange, ih, bool_and_xor_right]

theorem xorRange_add (a b : Nat) (f : Nat → Bool) :
    xorRange (a + b) f = (xorRange a f ^^ xorRange b (fun i => f (a + i))) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [xorRange, ih, Bool.xor_assoc]

theorem xorRange_swap (a b : Nat) (f : Nat → Nat → Bool) :
    xorRange a (fun i => xorRange b (fun j => f i j)) =
    xorRange b (fun j => xorRange a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [xorRange]
    symm
    exact xorRange_false b
  | succ a ih =>
    simp only [xorRange, ih]
    rw [← xorRange_xor]

theorem xorRange_extend {a b : Nat} (hab : a ≤ b) {f : Nat → Bool}
    (hzero : ∀ i, a ≤ i → i < b → f i = false) :
    xorRange b f = xorRange a f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [xorRange_add]
  have hz : xorRange d (fun i => f (a + i)) = false :=
    xorRange_eq_false (fun i hi => hzero (a + i) (Nat.le_add_right a i) (Nat.add_lt_add_left hi a))
  rw [hz, Bool.xor_false]

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool}
    (h : ∀ i, f i = g i) : xorFin n f = xorFin n g :=
  xorRange_congr (fun i hi => by simp [hi, h])

theorem xorFin_xor (n : Nat) (f g : Fin n → Bool) :
    xorFin n (fun i => f i ^^ g i) = (xorFin n f ^^ xorFin n g) := by
  unfold xorFin
  rw [← xorRange_xor]
  exact xorRange_congr (fun i hi => by simp [hi])

theorem xorFin_and_left (n : Nat) (c : Bool) (f : Fin n → Bool) :
    xorFin n (fun i => c && f i) = (c && xorFin n f) := by
  unfold xorFin
  rw [← xorRange_and_left]
  exact xorRange_congr (fun i hi => by simp [hi])

theorem xorFin_and_right (n : Nat) (f : Fin n → Bool) (c : Bool) :
    xorFin n (fun i => f i && c) = (xorFin n f && c) := by
  unfold xorFin
  rw [← xorRange_and_right]
  exact xorRange_congr (fun i hi => by simp [hi])

theorem xorFin_eq_false {n : Nat} {f : Fin n → Bool}
    (h : ∀ i, f i = false) : xorFin n f = false :=
  xorRange_eq_false (fun i hi => by simp [hi, h])

theorem xorFin_swap (a b : Nat) (f : Fin a → Fin b → Bool) :
    xorFin a (fun i => xorFin b (fun j => f i j)) =
    xorFin b (fun j => xorFin a (fun i => f i j)) := by
  unfold xorFin
  let F : Nat → Nat → Bool := fun i j =>
    if hi : i < a then if hj : j < b then f ⟨i, hi⟩ ⟨j, hj⟩ else false else false
  have hL : (xorRange a fun i => if hi : i < a then xorRange b fun j => if hj : j < b then f ⟨i, hi⟩ ⟨j, hj⟩ else false else false) =
      xorRange a (fun i => xorRange b (fun j => F i j)) := by
    apply xorRange_congr
    intro i hi
    simp only [hi, dite_true, F]
  have hR : (xorRange b fun j => if hj : j < b then xorRange a fun i => if hi : i < a then f ⟨i, hi⟩ ⟨j, hj⟩ else false else false) =
      xorRange b (fun j => xorRange a (fun i => F i j)) := by
    apply xorRange_congr
    intro j hj
    simp only [hj, dite_true, F]
  rw [hL, hR, xorRange_swap]

/-! ## Section 2: Bit-Packing & Fast SWAR Parity -/

/-- Pack `v 0 .. v (k - 1)` into a `Nat` bitmask `< 2^k`. -/
def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, v =>
    let rest := packBits k v
    if v k then rest ||| (1 <<< k) else rest

/-- Pack `v : Fin n → Bool` into a `Nat` bitmask `< 2^n`. -/
def packFin (n : Nat) (v : Fin n → Bool) : Nat :=
  packBits n (fun i => if h : i < n then v ⟨i, h⟩ else false)

/-- Unpack the low `n` bits of a `Nat` into `Fin n → Bool`. -/
def unpackFin (n : Nat) (m : Nat) : Fin n → Bool :=
  fun i => m.testBit i.val

theorem testBit_shiftLeft_one (k i : Nat) :
    (1 <<< k).testBit i = (i == k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h; simp
  · have h' : i ≠ k := fun heq => h heq.symm
    simp [h, h']

theorem testBit_packBits (k : Nat) (v : Nat → Bool) (i : Nat) :
    (packBits k v).testBit i = (if i < k then v i else false) := by
  induction k with
  | zero => simp [packBits]
  | succ k ih =>
    simp only [packBits]
    by_cases hvk : v k = true
    · simp only [hvk, ite_true, Nat.testBit_or, ih, testBit_shiftLeft_one]
      by_cases hi : i < k
      · have hne : (i == k) = false := beq_false_of_ne (Nat.ne_of_lt hi)
        have his : i < k + 1 := Nat.lt_succ_of_lt hi
        simp [hi, hne, his]
      · by_cases heq : i = k
        · subst heq; simp [hvk]
        · have hne : (i == k) = false := beq_false_of_ne heq
          have hnot : ¬ (i < k + 1) := by omega
          simp [hi, hne, hnot]
    · have hvkf : v k = false := Bool.eq_false_iff.mpr hvk
      simp only [hvkf, Bool.false_eq_true, ite_false, ih]
      by_cases hi : i < k
      · have his : i < k + 1 := Nat.lt_succ_of_lt hi
        simp [hi, his]
      · by_cases heq : i = k
        · subst heq; simp [hvkf]
        · have hnot : ¬ (i < k + 1) := by omega
          simp [hi, hnot]

theorem testBit_packFin (n : Nat) (v : Fin n → Bool) (i : Nat) :
    (packFin n v).testBit i = (if h : i < n then v ⟨i, h⟩ else false) := by
  unfold packFin
  rw [testBit_packBits]
  by_cases h : i < n <;> simp [h]

theorem packBits_lt (k : Nat) (v : Nat → Bool) : packBits k v < 2 ^ k := by
  induction k with
  | zero => simp [packBits]
  | succ k ih =>
    simp only [packBits]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    by_cases hvk : v k = true
    · simp only [hvk, ite_true]
      have h1 : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [h1]
      exact Nat.or_lt_two_pow (Nat.lt_trans ih (by omega)) (by rw [Nat.pow_succ]; omega)
    · have hvkf : v k = false := Bool.eq_false_iff.mpr hvk
      simp only [hvkf, Bool.false_eq_true, ite_false]
      omega

theorem packFin_lt (n : Nat) (v : Fin n → Bool) : packFin n v < 2 ^ n :=
  packBits_lt n _

theorem testBit_eq_false_of_lt_two_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.testBit_lt_two_pow hlt

theorem unpackFin_packFin (n : Nat) (v : Fin n → Bool) :
    unpackFin n (packFin n v) = v := by
  funext i
  unfold unpackFin
  rw [testBit_packFin]
  simp [i.isLt]

theorem packFin_unpackFin {n m : Nat} (hm : m < 2 ^ n) :
    packFin n (unpackFin n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packFin]
  by_cases hi : i < n
  · simp [hi, unpackFin]
  · simp only [hi, dite_false]
    symm
    exact testBit_eq_false_of_lt_two_pow hm (Nat.le_of_not_lt hi)

theorem packFin_eq_zero_iff (n : Nat) (v : Fin n → Bool) :
    packFin n v = 0 ↔ ∀ i, v i = false := by
  constructor
  · intro h i
    have ht := congrArg (fun m => m.testBit i.val) h
    rw [testBit_packFin] at ht
    simpa [i.isLt] using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_packFin, Nat.zero_testBit]
    by_cases hi : i < n
    · simp [hi, h ⟨i, hi⟩]
    · simp [hi]

/-- Fast SWAR XOR-folding parity of the low `2^d` bits of `x` (uses `d` XOR-shifts). -/
def parityPow2 : Nat → Nat → Bool
  | 0, x => (x &&& 1) == 1
  | d + 1, x => parityPow2 d (x ^^^ (x >>> (1 <<< d)))

theorem parityPow2_eq_xorRange (d x : Nat) :
    parityPow2 d x = xorRange (2 ^ d) (fun i => x.testBit i) := by
  induction d generalizing x with
  | zero =>
    simp only [parityPow2, Nat.pow_zero, xorRange, Bool.false_xor]
    rw [Nat.and_one_is_mod]
    simp only [Nat.testBit, Nat.shiftRight_zero]
    cases Nat.mod_two_eq_zero_or_one x with
    | inl hm0 => simp [hm0]
    | inr hm1 => simp [hm1]
  | succ d ih =>
    simp only [parityPow2]
    rw [ih]
    have hshift : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow, xorRange_add]
    rw [← xorRange_xor]
    apply xorRange_congr
    intro i _
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm]

/-! ## Section 3: Multi-Output XAG Circuit Model & Fast Evaluator -/

/-- An F_2-affine form over wire indices: `bias ⊕ ⨁_{i < w} (mask.testBit i ∧ v i)`. -/
structure AffForm where
  mask : Nat
  bias : Bool
deriving Repr, DecidableEq

/-- A 2-input AND gate whose left and right inputs are F_2-affine forms of prior wires. -/
structure XagGate where
  left : AffForm
  right : AffForm
deriving Repr, DecidableEq

/-- A multi-output XAG circuit with `n` Boolean inputs, `m` Boolean outputs, and
    `andCount = gates.length` counted 2-input AND gates.
    Gate `g` (`0 ≤ g < gates.length`) evaluates `left && right` over wires `0 .. n+g-1`
    (primary inputs `0..n-1` and strictly earlier AND gates `0..g-1`).
    Output `j : Fin m` is an F_2-affine combination of primary inputs and all AND gates. -/
structure MultiXagCircuit (n m : Nat) where
  gates : List XagGate
  outputs : Fin m → AffForm

/-- Number of counted 2-input AND gates in a multi-output XAG circuit. -/
def MultiXagCircuit.andCount {n m : Nat} (C : MultiXagCircuit n m) : Nat :=
  C.gates.length

/-- Evaluate an affine form over wires `0 .. w-1`. -/
def evalAff (w : Nat) (a : AffForm) (v : Nat → Bool) : Bool :=
  xorRange w (fun i => a.mask.testBit i && v i) ^^ a.bias

/-- Write wire `w` with Boolean value `b`. -/
def setWire (v : Nat → Bool) (w : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i == w then b else v i

/-- Sequentially evaluate a list of AND gates starting at wire index `w`. -/
def evalGates : Nat → (Nat → Bool) → List XagGate → Nat → Bool
  | _, v, [] => v
  | w, v, g :: gs =>
    let gv := evalAff w g.left v && evalAff w g.right v
    evalGates (w + 1) (setWire v w gv) gs

/-- Initial wire state from primary input `x : Fin n → Bool`. -/
def initWires {n : Nat} (x : Fin n → Bool) : Nat → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

/-- Semantic evaluation of a multi-output XAG circuit. -/
def evalMultiXag {n m : Nat} (C : MultiXagCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  let wires := evalGates n (initWires x) C.gates
  fun j => evalAff (n + C.gates.length) (C.outputs j) wires

/-- Multiplicative complexity upper bound: `f` is computed by a `MultiXagCircuit` with `≤ k` ANDs. -/
def McUB {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) (k : Nat) : Prop :=
  ∃ C : MultiXagCircuit n m, C.andCount ≤ k ∧ evalMultiXag C = f

/-- Multiplicative complexity lower bound: every `MultiXagCircuit` computing `f` has `≥ k` ANDs. -/
def McLB {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) (k : Nat) : Prop :=
  ∀ C : MultiXagCircuit n m, evalMultiXag C = f → k ≤ C.andCount

/-- Exact multiplicative complexity `MC(f) = k`. -/
def McEq {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) (k : Nat) : Prop :=
  McUB f k ∧ McLB f k

theorem evalGates_lt {w : Nat} {v : Nat → Bool} {gs : List XagGate} {i : Nat}
    (hi : i < w) : evalGates w v gs i = v i := by
  induction gs generalizing w v with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates]
    rw [ih (Nat.lt_succ_of_lt hi)]
    unfold setWire
    have hne : (i == w) = false := beq_false_of_ne (Nat.ne_of_lt hi)
    simp [hne]

theorem evalGates_ge_false {w : Nat} {v : Nat → Bool} {gs : List XagGate}
    (hv : ∀ i, w ≤ i → v i = false) :
    ∀ i, w + gs.length ≤ i → evalGates w v gs i = false := by
  induction gs generalizing w v with
  | nil =>
    intro i hi
    exact hv i (by simpa using hi)
  | cons g gs ih =>
    intro i hi
    simp only [evalGates]
    apply ih
    · intro j hj
      unfold setWire
      have hne : (j == w) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ite_false]
      exact hv j (by omega)
    · simp only [List.length_cons] at hi
      omega

/-! ### Fast Bitmask Evaluator & Equivalence Proof -/

/-- Fast bitmask evaluation of an affine form using SWAR parity of width `2^d`. -/
def evalAffMask (d : Nat) (a : AffForm) (state : Nat) : Bool :=
  parityPow2 d (state &&& a.mask) ^^ a.bias

/-- Fast bitmask evaluation of a gate list starting at wire index `w`.
    Matching on the gate output forces eager evaluation in Lean's call-by-name kernel,
    preventing exponential thunk growth across sequential gates. -/
def evalGatesMask (d : Nat) : Nat → Nat → List XagGate → Nat
  | _, state, [] => state
  | w, state, g :: gs =>
    match evalAffMask d g.left state && evalAffMask d g.right state with
    | true  => evalGatesMask d (w + 1) (state ||| (1 <<< w)) gs
    | false => evalGatesMask d (w + 1) state gs

/-- Pack outputs `0 .. m-1` of a `MultiXagCircuit` into an `m`-bit `Nat` from final wire mask. -/
def evalOutputsMaskAux {n m : Nat} (d : Nat) (C : MultiXagCircuit n m) (state : Nat) :
    (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := evalOutputsMaskAux d C state k (Nat.le_of_succ_le hk)
    if evalAffMask d (C.outputs ⟨k, hk⟩) state then rest ||| (1 <<< k) else rest

/-- Fast bitmask evaluation of `C` on packed `n`-bit input `xMask`, returning packed `m`-bit output. -/
def evalMultiXagMask {n m : Nat} (d : Nat) (C : MultiXagCircuit n m) (xMask : Nat) : Nat :=
  let finalState := evalGatesMask d n xMask C.gates
  evalOutputsMaskAux d C finalState m (Nat.le_refl m)

/-- Convert a table function `tbl : Nat → Nat` into a Boolean vector function `(Fin n → Bool) → (Fin m → Bool)`. -/
def evalTableFn (n m : Nat) (tbl : Nat → Nat) : (Fin n → Bool) → (Fin m → Bool) :=
  fun x => unpackFin m (tbl (packFin n x))

/-- Balanced binary-tree checker: verifies `p x = true` for all `x ∈ [lo, lo + 2^depth)`
    in recursion depth `depth` (so `2^8 = 256` uses kernel depth 8). -/
def checkRangePow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => checkRangePow2 p d lo && checkRangePow2 p d (lo + (1 <<< d))

theorem checkRangePow2_spec {p : Nat → Bool} {d lo : Nat}
    (h : checkRangePow2 p d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → p x = true := by
  induction d generalizing lo with
  | zero =>
    intro x hlo hhi
    simp only [Nat.pow_zero] at hhi
    have heq : x = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    simp only [checkRangePow2, Bool.and_eq_true] at h
    have hshift : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hshift] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    intro x hlo hhi
    rw [hpow] at hhi
    by_cases hmid : x < lo + 2 ^ d
    · exact ih h.1 x hlo hmid
    · exact ih h.2 x (by omega) (by omega)

/-- Pure-kernel `rfl` checker: `evalMultiXagMask d C x` matches `tbl x` (low `m` bits) on all `2^n` inputs. -/
def checkMultiXagEq {n m : Nat} (d : Nat) (C : MultiXagCircuit n m) (tbl : Nat → Nat) : Bool :=
  checkRangePow2 (fun x => evalMultiXagMask d C x == (tbl x &&& ((1 <<< m) - 1))) n 0

private def StateMatches (w : Nat) (state : Nat) (v : Nat → Bool) : Prop :=
  (∀ i, state.testBit i = v i) ∧ (∀ i, w ≤ i → v i = false)

private theorem evalAffMask_eq_evalAff {d w : Nat} (hw : w ≤ 2 ^ d) {state : Nat}
    {v : Nat → Bool} (hm : StateMatches w state v) (a : AffForm) :
    evalAffMask d a state = evalAff w a v := by
  unfold evalAffMask evalAff
  rw [parityPow2_eq_xorRange]
  congr 1
  rw [xorRange_extend hw]
  · apply xorRange_congr
    intro i _
    rw [Nat.testBit_and, hm.1 i, Bool.and_comm]
  · intro i hi _
    rw [Nat.testBit_and, hm.1 i, hm.2 i hi, Bool.false_and]

private theorem stateMatches_setWire {w : Nat} {state : Nat} {v : Nat → Bool}
    (hm : StateMatches w state v) (b : Bool) :
    StateMatches (w + 1) (if b then state ||| (1 <<< w) else state) (setWire v w b) := by
  constructor
  · intro i
    unfold setWire
    by_cases hb : b = true
    · simp only [hb, ite_true, Nat.testBit_or, hm.1 i, testBit_shiftLeft_one]
      by_cases hiw : i = w
      · subst hiw; simp
      · have hne : (i == w) = false := beq_false_of_ne hiw
        simp [hne]
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ite_false, hm.1 i]
      by_cases hiw : i = w
      · subst hiw; simp [hm.2 i (Nat.le_refl i)]
      · have hne : (i == w) = false := beq_false_of_ne hiw
        simp [hne]
  · intro i hi
    unfold setWire
    have hne : (i == w) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ite_false]
    exact hm.2 i (by omega)

private theorem evalGatesMask_matches {d w : Nat} {state : Nat} {v : Nat → Bool}
    {gs : List XagGate} (hd : w + gs.length ≤ 2 ^ d) (hm : StateMatches w state v) :
    StateMatches (w + gs.length) (evalGatesMask d w state gs) (evalGates w v gs) := by
  induction gs generalizing w state v with
  | nil => simpa [evalGatesMask, evalGates] using hm
  | cons g gs ih =>
    simp only [evalGatesMask, evalGates]
    have hw : w ≤ 2 ^ d := by simp only [List.length_cons] at hd; omega
    rw [evalAffMask_eq_evalAff hw hm g.left, evalAffMask_eq_evalAff hw hm g.right]
    have hd' : (w + 1) + gs.length ≤ 2 ^ d := by simp only [List.length_cons] at hd; omega
    cases hgv : (evalAff w g.left v && evalAff w g.right v)
    · have hstep := stateMatches_setWire hm false
      simp only [Bool.false_eq_true, ite_false] at hstep
      have hres := ih hd' hstep
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · have hstep := stateMatches_setWire hm true
      simp only [ite_true] at hstep
      have hres := ih hd' hstep
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem testBit_evalOutputsMaskAux {n m : Nat} (d : Nat) (C : MultiXagCircuit n m)
    (state : Nat) (k : Nat) (hk : k ≤ m) (j : Nat) :
    (evalOutputsMaskAux d C state k hk).testBit j =
    (if hj : j < k then evalAffMask d (C.outputs ⟨j, Nat.lt_of_lt_of_le hj hk⟩) state else false) := by
  induction k with
  | zero => simp [evalOutputsMaskAux]
  | succ k ih =>
    simp only [evalOutputsMaskAux]
    by_cases hval : evalAffMask d (C.outputs ⟨k, hk⟩) state = true
    · simp only [hval, ite_true, Nat.testBit_or, ih (Nat.le_of_succ_le hk), testBit_shiftLeft_one]
      by_cases hj : j < k
      · have hne : (j == k) = false := beq_false_of_ne (Nat.ne_of_lt hj)
        have hjs : j < k + 1 := Nat.lt_succ_of_lt hj
        simp [hj, hne, hjs]
      · by_cases heq : j = k
        · subst heq; simp [hval]
        · have hne : (j == k) = false := beq_false_of_ne heq
          have hnot : ¬ (j < k + 1) := by omega
          simp [hj, hne, hnot]
    · have hvalf : evalAffMask d (C.outputs ⟨k, hk⟩) state = false := Bool.eq_false_iff.mpr hval
      simp only [hvalf, Bool.false_eq_true, ite_false, ih (Nat.le_of_succ_le hk)]
      by_cases hj : j < k
      · have hjs : j < k + 1 := Nat.lt_succ_of_lt hj
        simp [hj, hjs]
      · by_cases heq : j = k
        · subst heq; simp [hvalf]
        · have hnot : ¬ (j < k + 1) := by omega
          simp [hj, hnot]

theorem testBit_evalMultiXagMask {n m d : Nat} (C : MultiXagCircuit n m)
    (hd : n + C.andCount ≤ 2 ^ d) {xMask : Nat} (hx : xMask < 2 ^ n) (j : Fin m) :
    (evalMultiXagMask d C xMask).testBit j.val = evalMultiXag C (unpackFin n xMask) j := by
  have hinit : StateMatches n xMask (initWires (unpackFin n xMask)) := by
    constructor
    · intro i
      unfold initWires unpackFin
      by_cases hi : i < n
      · simp [hi]
      · simp only [hi, dite_false]
        exact testBit_eq_false_of_lt_two_pow hx (Nat.le_of_not_lt hi)
    · intro i hi
      unfold initWires
      have hnot : ¬ (i < n) := by omega
      simp [hnot]
  have hfinal := evalGatesMask_matches (d := d) (gs := C.gates) hd hinit
  unfold evalMultiXagMask evalMultiXag
  rw [testBit_evalOutputsMaskAux]
  simp only [j.isLt, dite_true]
  exact evalAffMask_eq_evalAff hd hfinal (C.outputs j)

private theorem testBit_and_mask_low (v m j : Nat) (hj : j < m) :
    (v &&& ((1 <<< m) - 1)).testBit j = v.testBit j := by
  rw [Nat.testBit_and]
  have h1 : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1]
  have hmask : (2 ^ m - 1).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  rw [hmask, Bool.and_true]

/-- Soundness of the pure-kernel `rfl` circuit equivalence checker `checkMultiXagEq`. -/
theorem evalMultiXag_eq_of_checkMultiXagEq {n m d : Nat} (C : MultiXagCircuit n m)
    (tbl : Nat → Nat) (hd : n + C.andCount ≤ 2 ^ d)
    (hcheck : checkMultiXagEq d C tbl = true) :
    evalMultiXag C = evalTableFn n m tbl := by
  have hall := checkRangePow2_spec hcheck
  funext x j
  have hx : packFin n x < 2 ^ n := packFin_lt n x
  have hspec := beq_iff_eq.mp (hall (packFin n x) (Nat.zero_le _) (by simpa using hx))
  have hbit := testBit_evalMultiXagMask C hd hx j
  rw [unpackFin_packFin] at hbit
  rw [← hbit, hspec, testBit_and_mask_low _ _ _ j.isLt]
  rfl

/-- Direct `McUB` certification from `checkMultiXagEq = true`. -/
theorem mcUB_of_checkMultiXagEq {n m d k : Nat} (C : MultiXagCircuit n m)
    (tbl : Nat → Nat) (hk : C.andCount ≤ k) (hd : n + C.andCount ≤ 2 ^ d)
    (hcheck : checkMultiXagEq d C tbl = true) :
    McUB (evalTableFn n m tbl) k :=
  ⟨C, hk, evalMultiXag_eq_of_checkMultiXagEq C tbl hd hcheck⟩

/-! ## Section 4: Extended-Affine (EA) Invariance -/

/-- F_2 matrix-vector multiplication `A * x`. -/
def matVecMul {p q : Nat} (A : Fin p → Fin q → Bool) (x : Fin q → Bool) : Fin p → Bool :=
  fun i => xorFin q (fun j => A i j && x j)

theorem matVecMul_xor {p q : Nat} (A : Fin p → Fin q → Bool) (x y : Fin q → Bool) :
    matVecMul A (fun j => x j ^^ y j) = fun i => matVecMul A x i ^^ matVecMul A y i := by
  funext i
  unfold matVecMul
  rw [← xorFin_xor]
  exact xorFin_congr (fun j => bool_and_xor_left _ _ _)

/-- F_2 matrix-matrix multiplication `A * B`. -/
def matMul {p q r : Nat} (A : Fin p → Fin q → Bool) (B : Fin q → Fin r → Bool) :
    Fin p → Fin r → Bool :=
  fun i k => xorFin q (fun j => A i j && B j k)

theorem matVecMul_matMul {p q r : Nat} (A : Fin p → Fin q → Bool)
    (B : Fin q → Fin r → Bool) (x : Fin r → Bool) :
    matVecMul (matMul A B) x = matVecMul A (matVecMul B x) := by
  funext i
  unfold matVecMul matMul
  calc
    xorFin r (fun k => xorFin q (fun j => A i j && B j k) && x k)
      = xorFin r (fun k => xorFin q (fun j => (A i j && B j k) && x k)) :=
          xorFin_congr (fun k => (xorFin_and_right q _ (x k)).symm)
    _ = xorFin q (fun j => xorFin r (fun k => (A i j && B j k) && x k)) :=
          (xorFin_swap q r _).symm
    _ = xorFin q (fun j => xorFin r (fun k => A i j && (B j k && x k))) :=
          xorFin_congr (fun j => xorFin_congr (fun k => Bool.and_assoc _ _ _))
    _ = xorFin q (fun j => A i j && xorFin r (fun k => B j k && x k)) :=
          xorFin_congr (fun j => xorFin_and_left r _ _)

/-- Extended-Affine (EA) transformation parameters `(A_in, b_in, A_out, b_out, L_lin)`:
    `f(x) ↦ A_out * f(A_in * x ⊕ b_in) ⊕ L_lin * x ⊕ b_out`. -/
structure EATransform (n m : Nat) where
  aIn  : Fin n → Fin n → Bool
  bIn  : Fin n → Bool
  aOut : Fin m → Fin m → Bool
  bOut : Fin m → Bool
  lLin : Fin m → Fin n → Bool

/-- Apply an Extended-Affine transformation to a multi-output Boolean function `f`. -/
def applyEA {n m : Nat} (T : EATransform n m)
    (f : (Fin n → Bool) → (Fin m → Bool)) : (Fin n → Bool) → (Fin m → Bool) :=
  fun x =>
    let x' := fun i => matVecMul T.aIn x i ^^ T.bIn i
    let y  := f x'
    fun j => matVecMul T.aOut y j ^^ matVecMul T.lLin x j ^^ T.bOut j

/-- Witness that an `EATransform` has F_2-invertible `aIn` and `aOut`. -/
structure EAInvertible {n m : Nat} (T : EATransform n m) where
  aInInv  : Fin n → Fin n → Bool
  aOutInv : Fin m → Fin m → Bool
  aIn_left_inv  : ∀ x, matVecMul aInInv (matVecMul T.aIn x) = x
  aIn_right_inv : ∀ x, matVecMul T.aIn (matVecMul aInInv x) = x
  aOut_left_inv  : ∀ y, matVecMul aOutInv (matVecMul T.aOut y) = y
  aOut_right_inv : ∀ y, matVecMul T.aOut (matVecMul aOutInv y) = y

/-- Explicit inverse Extended-Affine transformation. -/
def EATransform.invert {n m : Nat} (T : EATransform n m) (inv : EAInvertible T) :
    EATransform n m where
  aIn  := inv.aInInv
  bIn  := matVecMul inv.aInInv T.bIn
  aOut := inv.aOutInv
  bOut := matVecMul inv.aOutInv (fun j => matVecMul T.lLin (matVecMul inv.aInInv T.bIn) j ^^ T.bOut j)
  lLin := matMul inv.aOutInv (matMul T.lLin inv.aInInv)

theorem applyEA_invert {n m : Nat} (T : EATransform n m) (inv : EAInvertible T)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    applyEA (T.invert inv) (applyEA T f) = f := by
  funext u j
  unfold applyEA EATransform.invert
  dsimp only
  let x : Fin n → Bool := fun i => matVecMul inv.aInInv u i ^^ matVecMul inv.aInInv T.bIn i
  have hx' : (fun i => matVecMul T.aIn x i ^^ T.bIn i) = u := by
    funext i
    have hmul : matVecMul T.aIn x i = (u i ^^ T.bIn i) := by
      have h1 := congrFun (matVecMul_xor T.aIn (matVecMul inv.aInInv u) (matVecMul inv.aInInv T.bIn)) i
      rw [inv.aIn_right_inv, inv.aIn_right_inv] at h1
      exact h1
    rw [hmul, bool_xor_cancel_right]
  change ((matVecMul inv.aOutInv
            (fun k => (matVecMul T.aOut (f (fun i => matVecMul T.aIn x i ^^ T.bIn i)) k ^^
                       matVecMul T.lLin x k) ^^ T.bOut k) j ^^
          matVecMul (matMul inv.aOutInv (matMul T.lLin inv.aInInv)) u j) ^^
         matVecMul inv.aOutInv (fun k => matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k ^^ T.bOut k) j) =
         f u j
  rw [hx']
  have h_lLin_x : matVecMul T.lLin x =
      fun k => matVecMul T.lLin (matVecMul inv.aInInv u) k ^^ matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k :=
    matVecMul_xor T.lLin (matVecMul inv.aInInv u) (matVecMul inv.aInInv T.bIn)
  have h_arg : (fun k => (matVecMul T.aOut (f u) k ^^ matVecMul T.lLin x k) ^^ T.bOut k) =
      fun k => matVecMul T.aOut (f u) k ^^
        (matVecMul T.lLin (matVecMul inv.aInInv u) k ^^
         (matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k ^^ T.bOut k)) := by
    funext k
    rw [h_lLin_x]
    dsimp only
    rw [Bool.xor_assoc, Bool.xor_assoc]
  rw [h_arg]
  have h_out1 := congrFun (matVecMul_xor inv.aOutInv (matVecMul T.aOut (f u))
    (fun k => matVecMul T.lLin (matVecMul inv.aInInv u) k ^^
              (matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k ^^ T.bOut k))) j
  rw [inv.aOut_left_inv] at h_out1
  have h_out2 := congrFun (matVecMul_xor inv.aOutInv
    (matVecMul T.lLin (matVecMul inv.aInInv u))
    (fun k => matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k ^^ T.bOut k)) j
  rw [h_out1, h_out2]
  have h_comp : matVecMul (matMul inv.aOutInv (matMul T.lLin inv.aInInv)) u j =
      matVecMul inv.aOutInv (matVecMul T.lLin (matVecMul inv.aInInv u)) j := by
    rw [matVecMul_matMul, matVecMul_matMul]
  rw [h_comp]
  generalize f u j = A
  generalize matVecMul inv.aOutInv (matVecMul T.lLin (matVecMul inv.aInInv u)) j = B
  generalize matVecMul inv.aOutInv (fun k => matVecMul T.lLin (matVecMul inv.aInInv T.bIn) k ^^ T.bOut k) j = C
  cases A <;> cases B <;> cases C <;> rfl

/-- Pull back an `AffForm` along input affine map `x ↦ A_in * x ⊕ b_in` on primary wires `0..n-1`,
    leaving gate wires `≥ n` unchanged. -/
def pullbackAff {n : Nat} (aIn : Fin n → Fin n → Bool) (bIn : Fin n → Bool)
    (a : AffForm) : AffForm :=
  let lowCoeffs : Fin n → Bool := fun r =>
    xorFin n (fun i => a.mask.testBit i.val && aIn i r)
  let lowMask := packFin n lowCoeffs
  let highMask := (a.mask >>> n) <<< n
  let biasShift := xorFin n (fun i => a.mask.testBit i.val && bIn i)
  ⟨lowMask ||| highMask, a.bias ^^ biasShift⟩

private theorem testBit_pullbackAff_lt {n : Nat} (aIn : Fin n → Fin n → Bool)
    (bIn : Fin n → Bool) (a : AffForm) {r : Nat} (hr : r < n) :
    (pullbackAff aIn bIn a).mask.testBit r =
    xorFin n (fun i => a.mask.testBit i.val && aIn i ⟨r, hr⟩) := by
  unfold pullbackAff
  simp only [Nat.testBit_or, testBit_packFin, hr, dite_true, Nat.testBit_shiftLeft]
  have hnot : ¬ (n ≤ r) := by omega
  simp [hnot]

private theorem testBit_pullbackAff_ge {n : Nat} (aIn : Fin n → Fin n → Bool)
    (bIn : Fin n → Bool) (a : AffForm) {t : Nat} (ht : n ≤ t) :
    (pullbackAff aIn bIn a).mask.testBit t = a.mask.testBit t := by
  unfold pullbackAff
  simp only [Nat.testBit_or, testBit_packFin]
  have hnot : ¬ (t < n) := by omega
  simp only [hnot, dite_false, Bool.false_or, Nat.testBit_shiftLeft, ht, decide_true,
    Bool.true_and, Nat.testBit_shiftRight]
  congr 1
  omega

private theorem evalAff_pullback {n g : Nat} (aIn : Fin n → Fin n → Bool)
    (bIn : Fin n → Bool) (x : Fin n → Bool) (vOld vNew : Nat → Bool)
    (hInOld : ∀ i : Fin n, vOld i.val = (matVecMul aIn x i ^^ bIn i))
    (hInNew : ∀ i : Fin n, vNew i.val = x i)
    (hGates : ∀ t, t < g → vNew (n + t) = vOld (n + t))
    (a : AffForm) :
    evalAff (n + g) (pullbackAff aIn bIn a) vNew = evalAff (n + g) a vOld := by
  unfold evalAff
  rw [xorRange_add, xorRange_add]
  have hGateEq :
      xorRange g (fun t => (pullbackAff aIn bIn a).mask.testBit (n + t) && vNew (n + t)) =
      xorRange g (fun t => a.mask.testBit (n + t) && vOld (n + t)) := by
    apply xorRange_congr
    intro t ht
    rw [testBit_pullbackAff_ge aIn bIn a (Nat.le_add_right n t), hGates t ht]
  rw [hGateEq]
  have hLowEq :
      (xorRange n (fun r => (pullbackAff aIn bIn a).mask.testBit r && vNew r) ^^
        xorFin n (fun i => a.mask.testBit i.val && bIn i)) =
      xorRange n (fun i => a.mask.testBit i && vOld i) := by
    have h1 :
        xorRange n (fun r => (pullbackAff aIn bIn a).mask.testBit r && vNew r) =
        xorFin n (fun i => a.mask.testBit i.val && matVecMul aIn x i) := by
      have hstep :
          xorRange n (fun r => (pullbackAff aIn bIn a).mask.testBit r && vNew r) =
          xorFin n (fun r => xorFin n (fun i => (a.mask.testBit i.val && aIn i r) && x r)) := by
        unfold xorFin
        apply xorRange_congr
        intro r hr
        simp only [hr, dite_true]
        rw [testBit_pullbackAff_lt aIn bIn a hr, hInNew ⟨r, hr⟩, ← xorFin_and_right]
        rfl
      rw [hstep, xorFin_swap]
      apply xorFin_congr
      intro i
      unfold matVecMul
      rw [← xorFin_and_left]
      exact xorFin_congr (fun r => Bool.and_assoc _ _ _)
    rw [h1, ← xorFin_xor]
    unfold xorFin
    apply xorRange_congr
    intro i hi
    simp only [hi, dite_true]
    rw [← bool_and_xor_left, hInOld ⟨i, hi⟩]
  have hBias : (pullbackAff aIn bIn a).bias =
      (a.bias ^^ xorFin n (fun i => a.mask.testBit i.val && bIn i)) := rfl
  rw [hBias, ← hLowEq]
  generalize xorRange n (fun r => (pullbackAff aIn bIn a).mask.testBit r && vNew r) = Lnew
  generalize xorRange g (fun t => a.mask.testBit (n + t) && vOld (n + t)) = G
  generalize a.bias = B
  generalize xorFin n (fun i => a.mask.testBit i.val && bIn i) = S
  cases Lnew <;> cases G <;> cases B <;> cases S <;> rfl

/-- XOR two `AffForm`s. -/
def AffForm.xor (a b : AffForm) : AffForm :=
  ⟨a.mask ^^^ b.mask, a.bias ^^ b.bias⟩

theorem evalAff_xor (w : Nat) (a b : AffForm) (v : Nat → Bool) :
    evalAff w (AffForm.xor a b) v = (evalAff w a v ^^ evalAff w b v) := by
  unfold evalAff AffForm.xor
  have h1 : xorRange w (fun i => (a.mask ^^^ b.mask).testBit i && v i) =
      (xorRange w (fun i => a.mask.testBit i && v i) ^^
       xorRange w (fun i => b.mask.testBit i && v i)) := by
    rw [← xorRange_xor]
    apply xorRange_congr
    intro i _
    rw [Nat.testBit_xor, bool_and_xor_right]
  rw [h1]
  exact bool_xor_four _ _ _ _

/-- XOR a conditionally selected family of `AffForm`s over `0..k-1`. -/
def xorAffRange : Nat → (Nat → Bool) → (Nat → AffForm) → AffForm
  | 0, _, _ => ⟨0, false⟩
  | k + 1, sel, forms =>
    let rest := xorAffRange k sel forms
    if sel k then AffForm.xor rest (forms k) else rest

theorem evalAff_xorAffRange (w k : Nat) (sel : Nat → Bool) (forms : Nat → AffForm) (v : Nat → Bool) :
    evalAff w (xorAffRange k sel forms) v =
    xorRange k (fun i => sel i && evalAff w (forms i) v) := by
  induction k with
  | zero =>
    simp only [xorAffRange, evalAff, xorRange, Nat.zero_testBit, Bool.false_and, Bool.xor_false]
    exact xorRange_false w
  | succ k ih =>
    simp only [xorAffRange, xorRange]
    cases h : sel k
    · simp [ih]
    · simp [evalAff_xor, ih]

/-- Construct the EA-transformed `MultiXagCircuit` with identical `andCount`. -/
def transformCircuit {n m : Nat} (T : EATransform n m) (C : MultiXagCircuit n m) :
    MultiXagCircuit n m where
  gates := C.gates.map fun g =>
    ⟨pullbackAff T.aIn T.bIn g.left, pullbackAff T.aIn T.bIn g.right⟩
  outputs := fun j =>
    let postOut := xorAffRange m
      (fun i => if hi : i < m then T.aOut j ⟨i, hi⟩ else false)
      (fun i => if hi : i < m then pullbackAff T.aIn T.bIn (C.outputs ⟨i, hi⟩) else ⟨0, false⟩)
    let linAdd : AffForm := ⟨packFin n (T.lLin j), T.bOut j⟩
    AffForm.xor postOut linAdd

private theorem evalGates_transform {n : Nat} (aIn : Fin n → Fin n → Bool) (bIn : Fin n → Bool)
    (x : Fin n → Bool) (gs : List XagGate) :
    ∀ g vOld vNew,
      (∀ i : Fin n, vOld i.val = (matVecMul aIn x i ^^ bIn i)) →
      (∀ i : Fin n, vNew i.val = x i) →
      (∀ t, t < g → vNew (n + t) = vOld (n + t)) →
      (∀ t, t < g + gs.length →
        evalGates (n + g) vNew
          (gs.map fun gt => ⟨pullbackAff aIn bIn gt.left, pullbackAff aIn bIn gt.right⟩) (n + t) =
        evalGates (n + g) vOld gs (n + t)) := by
  induction gs with
  | nil =>
    intro g vOld vNew _ _ hGates t ht
    simpa [evalGates] using hGates t (by simpa using ht)
  | cons gt gs ih =>
    intro g vOld vNew hInOld hInNew hGates t ht
    simp only [List.map_cons, evalGates]
    have hL := evalAff_pullback aIn bIn x vOld vNew hInOld hInNew hGates gt.left
    have hR := evalAff_pullback aIn bIn x vOld vNew hInOld hInNew hGates gt.right
    rw [hL, hR]
    let gv := evalAff (n + g) gt.left vOld && evalAff (n + g) gt.right vOld
    have hInOld' : ∀ i : Fin n, setWire vOld (n + g) gv i.val = (matVecMul aIn x i ^^ bIn i) := by
      intro i; unfold setWire
      have hne : (i.val == n + g) = false := beq_false_of_ne (by omega)
      simp [hne, hInOld i]
    have hInNew' : ∀ i : Fin n, setWire vNew (n + g) gv i.val = x i := by
      intro i; unfold setWire
      have hne : (i.val == n + g) = false := beq_false_of_ne (by omega)
      simp [hne, hInNew i]
    have hGates' : ∀ s, s < g + 1 →
        setWire vNew (n + g) gv (n + s) = setWire vOld (n + g) gv (n + s) := by
      intro s hs
      unfold setWire
      by_cases hsg : s = g
      · subst hsg; simp
      · have hne : (n + s == n + g) = false := beq_false_of_ne (by omega)
        simp [hne, hGates s (by omega)]
    have hstep := ih (g + 1) (setWire vOld (n + g) gv) (setWire vNew (n + g) gv)
      hInOld' hInNew' hGates' t (by simp only [List.length_cons] at ht; omega)
    simpa [Nat.add_assoc, gv] using hstep

theorem evalMultiXag_transformCircuit {n m : Nat} (T : EATransform n m)
    (C : MultiXagCircuit n m) :
    evalMultiXag (transformCircuit T C) = applyEA T (evalMultiXag C) := by
  funext x j
  let x' : Fin n → Bool := fun i => matVecMul T.aIn x i ^^ T.bIn i
  let wOld := evalGates n (initWires x') C.gates
  let wNew := evalGates n (initWires x) (transformCircuit T C).gates
  have hInOld : ∀ i : Fin n, wOld i.val = x' i := by
    intro i
    have h := evalGates_lt (w := n) (v := initWires x') (gs := C.gates) i.isLt
    simp only [wOld, h, initWires, i.isLt, dite_true]
  have hInNew : ∀ i : Fin n, wNew i.val = x i := by
    intro i
    have h := evalGates_lt (w := n) (v := initWires x) (gs := (transformCircuit T C).gates) i.isLt
    simp only [wNew, h, initWires, i.isLt, dite_true]
  have hGates : ∀ t, t < C.gates.length → wNew (n + t) = wOld (n + t) := by
    intro t ht
    have h := evalGates_transform T.aIn T.bIn x C.gates 0 (initWires x') (initWires x)
      (fun i => by simp [initWires, i.isLt, x'])
      (fun i => by simp [initWires, i.isLt])
      (fun _ h0 => by omega)
      t (by simpa using ht)
    simpa [wNew, wOld, transformCircuit] using h
  unfold evalMultiXag applyEA
  dsimp only
  change evalAff (n + (transformCircuit T C).gates.length) ((transformCircuit T C).outputs j) wNew =
    ((matVecMul T.aOut (fun i => evalAff (n + C.gates.length) (C.outputs i) wOld) j ^^
      matVecMul T.lLin x j) ^^ T.bOut j)
  have hlen : (transformCircuit T C).gates.length = C.gates.length := List.length_map ..
  rw [hlen]
  unfold transformCircuit
  dsimp only
  rw [evalAff_xor, evalAff_xorAffRange]
  -- Evaluate the linear+bias addition term
  have hLin : evalAff (n + C.gates.length) ⟨packFin n (T.lLin j), T.bOut j⟩ wNew =
      (matVecMul T.lLin x j ^^ T.bOut j) := by
    unfold evalAff matVecMul xorFin
    congr 1
    rw [xorRange_extend (Nat.le_add_right n C.gates.length)]
    · apply xorRange_congr
      intro r hr
      rw [testBit_packFin]
      simp [hr, hInNew ⟨r, hr⟩]
    · intro i hi _
      rw [testBit_packFin]
      have hnot : ¬ (i < n) := by omega
      simp [hnot]
  rw [hLin]
  -- Evaluate the postOut term
  have hPost :
      xorRange m
        (fun i => (if hi : i < m then T.aOut j ⟨i, hi⟩ else false) &&
          evalAff (n + C.gates.length)
            (if hi : i < m then pullbackAff T.aIn T.bIn (C.outputs ⟨i, hi⟩) else ⟨0, false⟩) wNew) =
      matVecMul T.aOut (fun i => evalAff (n + C.gates.length) (C.outputs i) wOld) j := by
    unfold matVecMul xorFin
    apply xorRange_congr
    intro i hi
    simp only [hi, dite_true]
    rw [evalAff_pullback T.aIn T.bIn x wOld wNew hInOld hInNew hGates (C.outputs ⟨i, hi⟩)]
  rw [hPost, Bool.xor_assoc]

/-- Extended-Affine monotonicity: ANY EA transform (even non-invertible) never increases MC. -/
theorem mc_multi_ea_le {n m k : Nat} (T : EATransform n m)
    {f : (Fin n → Bool) → (Fin m → Bool)} (h : McUB f k) :
    McUB (applyEA T f) k := by
  obtain ⟨C, hcnt, heval⟩ := h
  refine ⟨transformCircuit T C, ?_, ?_⟩
  · simpa [MultiXagCircuit.andCount, transformCircuit] using hcnt
  · rw [evalMultiXag_transformCircuit, heval]

/-- Extended-Affine invariance of `McUB` under invertible EA transforms. -/
theorem mc_multi_ea_ub_iff {n m k : Nat} (T : EATransform n m) (inv : EAInvertible T)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    McUB (applyEA T f) k ↔ McUB f k := by
  constructor
  · intro h
    have h' := mc_multi_ea_le (T.invert inv) h
    rwa [applyEA_invert T inv f] at h'
  · exact mc_multi_ea_le T

/-- Extended-Affine invariance of `McLB` under invertible EA transforms. -/
theorem mc_multi_ea_lb_iff {n m k : Nat} (T : EATransform n m) (inv : EAInvertible T)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    McLB (applyEA T f) k ↔ McLB f k := by
  constructor
  · intro hlb C hC
    have hC' : evalMultiXag (transformCircuit T C) = applyEA T f := by
      rw [evalMultiXag_transformCircuit, hC]
    have hge := hlb (transformCircuit T C) hC'
    simpa [MultiXagCircuit.andCount, transformCircuit] using hge
  · intro hlb C hC
    have hC' : evalMultiXag (transformCircuit (T.invert inv) C) = f := by
      rw [evalMultiXag_transformCircuit, hC, applyEA_invert T inv f]
    have hge := hlb (transformCircuit (T.invert inv) C) hC'
    simpa [MultiXagCircuit.andCount, transformCircuit] using hge

/-- Extended-Affine invariance of `McUB` and `McLB` simultaneously. -/
theorem mc_multi_ea_invariant {n m k : Nat} (T : EATransform n m) (inv : EAInvertible T)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    (McUB (applyEA T f) k ↔ McUB f k) ∧ (McLB (applyEA T f) k ↔ McLB f k) :=
  ⟨mc_multi_ea_ub_iff T inv f, mc_multi_ea_lb_iff T inv f⟩

/-- Extended-Affine invariance of exact `McEq`. -/
theorem mc_multi_ea_eq_iff {n m k : Nat} (T : EATransform n m) (inv : EAInvertible T)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    McEq (applyEA T f) k ↔ McEq f k := by
  unfold McEq
  rw [mc_multi_ea_ub_iff T inv f, mc_multi_ea_lb_iff T inv f]

/-! ## Section 5: Nonlinear Output-Span Dimension Lower Bound (`mc_ge_nonlin_dim`) -/

/-- A Boolean function `g : (Fin n → Bool) → Bool` is F_2-affine. -/
def IsAffine {n : Nat} (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ (w : Fin n → Bool) (c : Bool), ∀ x, g x = (xorFin n (fun i => w i && x i) ^^ c)

/-- Pointwise XOR of two Boolean vectors. -/
def xorVec {n : Nat} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => a i ^^ b i

/-- Second-order discrete derivative `g(x) ⊕ g(x ⊕ a) ⊕ g(x ⊕ b) ⊕ g(x ⊕ a ⊕ b)`. -/
def secondDeriv {n : Nat} (g : (Fin n → Bool) → Bool) (x a b : Fin n → Bool) : Bool :=
  g x ^^ g (xorVec x a) ^^ g (xorVec x b) ^^ g (xorVec (xorVec x a) b)

/-- Every affine Boolean function has identically vanishing second derivative. -/
theorem secondDeriv_eq_false_of_isAffine {n : Nat} {g : (Fin n → Bool) → Bool}
    (hg : IsAffine g) (x a b : Fin n → Bool) :
    secondDeriv g x a b = false := by
  obtain ⟨w, c, hwc⟩ := hg
  unfold secondDeriv
  rw [hwc x, hwc (xorVec x a), hwc (xorVec x b), hwc (xorVec (xorVec x a) b)]
  have hlin : ∀ u v : Fin n → Bool,
      xorFin n (fun i => w i && xorVec u v i) =
      (xorFin n (fun i => w i && u i) ^^ xorFin n (fun i => w i && v i)) := by
    intro u v
    rw [← xorFin_xor]
    exact xorFin_congr (fun i => bool_and_xor_left (w i) (u i) (v i))
  rw [hlin x a, hlin x b, hlin (xorVec x a) b, hlin x a]
  generalize xorFin n (fun i => w i && x i) = px
  generalize xorFin n (fun i => w i && a i) = pa
  generalize xorFin n (fun i => w i && b i) = pb
  cases px <;> cases pa <;> cases pb <;> cases c <;> rfl

/-- A single nonzero second-derivative witness proves a Boolean function is non-affine. -/
theorem not_isAffine_of_secondDeriv {n : Nat} {g : (Fin n → Bool) → Bool}
    {x a b : Fin n → Bool} (h : secondDeriv g x a b = true) :
    ¬ IsAffine g := by
  intro haff
  have h0 := secondDeriv_eq_false_of_isAffine haff x a b
  rw [h] at h0
  cases h0

/-- A family of `d` Boolean functions is nonlinearly independent (linearly independent in
    `B_n / Aff_n`) if no non-zero F_2-linear combination is an affine function. -/
def NonlinIndepFamily {n d : Nat} (h : Fin d → (Fin n → Bool) → Bool) : Prop :=
  ∀ u : Fin d → Bool, (∃ r, u r = true) → ¬ IsAffine (fun x => xorFin d (fun r => u r && h r x))

/-- All `m` outputs of `f` are nonlinearly independent in `B_n / Aff_n`. -/
def NonlinIndep {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  NonlinIndepFamily (fun j x => f x j)

/-! ### Pure-`Init` Pigeonhole Principle and F_2 Kernel Lemma -/

private theorem pigeonhole_fin : ∀ {a b : Nat}, b < a → (f : Fin a → Fin b) →
    ∃ i j : Fin a, i ≠ j ∧ f i = f j := by
  intro a b
  induction b generalizing a with
  | zero =>
    intro hba f
    exact absurd (f ⟨0, hba⟩).isLt (Nat.not_lt_zero _)
  | succ b ih =>
    intro hba f
    have ha0 : 0 < a := Nat.lt_trans (Nat.zero_lt_succ b) hba
    let lastIdx : Fin a := ⟨a - 1, Nat.sub_lt ha0 (by omega)⟩
    let lastVal : Fin (b + 1) := f lastIdx
    by_cases hhit : ∃ i : Fin (a - 1), f ⟨i.val, by omega⟩ = lastVal
    · obtain ⟨i, hi⟩ := hhit
      refine ⟨⟨i.val, by omega⟩, lastIdx, ?_, hi⟩
      intro heq
      have hval : i.val = a - 1 := congrArg Fin.val heq
      omega
    · have hno : ∀ i : Fin (a - 1), f ⟨i.val, by omega⟩ ≠ lastVal := by
        intro i hi
        exact hhit ⟨i, hi⟩
      -- Map `Fin (a - 1) → Fin b` by removing `lastVal` from `Fin (b + 1)`
      let g : Fin (a - 1) → Fin b := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hlt : y.val < lastVal.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ lastVal.val := fun heq => hno i (Fin.ext heq)
            omega⟩
      have hlt_ab : b < a - 1 := by omega
      obtain ⟨i, j, hij, hfg⟩ := ih hlt_ab g
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, ?_⟩
      · intro heq
        have hval : i.val = j.val := congrArg (@Fin.val a) heq
        exact hij (Fin.ext hval)
      · have hval : (g i).val = (g j).val := congrArg Fin.val hfg
        simp only [g] at hval
        have hnei : (f ⟨i.val, by omega⟩).val ≠ lastVal.val := fun heq => hno i (Fin.ext heq)
        have hnej : (f ⟨j.val, by omega⟩).val ≠ lastVal.val := fun heq => hno j (Fin.ext heq)
        by_cases h1 : (f ⟨i.val, by omega⟩).val < lastVal.val <;>
        by_cases h2 : (f ⟨j.val, by omega⟩).val < lastVal.val
        · simp only [h1, h2, dite_true] at hval
          exact Fin.ext hval
        · simp only [h1, h2, dite_true, dite_false] at hval
          omega
        · simp only [h1, h2, dite_true, dite_false] at hval
          omega
        · simp only [h1, h2, dite_false] at hval
          exact Fin.ext (by omega)

/-- Any `d × k` F_2 matrix with `k < d` has a non-zero left kernel vector `u : Fin d → Bool`. -/
theorem f2_kernel_nonempty {d k : Nat} (hkd : k < d) (Q : Fin d → Fin k → Bool) :
    ∃ u : Fin d → Bool, (∃ r, u r = true) ∧
      ∀ t : Fin k, xorFin d (fun r => u r && Q r t) = false := by
  have hpow : 2 ^ k < 2 ^ d := Nat.pow_lt_pow_right (by omega) hkd
  let phi : Fin (2 ^ d) → Fin (2 ^ k) := fun m =>
    let v := unpackFin d m.val
    let img : Fin k → Bool := fun t => xorFin d (fun r => v r && Q r t)
    ⟨packFin k img, packFin_lt k img⟩
  obtain ⟨m1, m2, hne, heq⟩ := pigeonhole_fin hpow phi
  let u1 := unpackFin d m1.val
  let u2 := unpackFin d m2.val
  let u : Fin d → Bool := fun r => u1 r ^^ u2 r
  refine ⟨u, ?_, ?_⟩
  · -- `u` is non-zero because `m1 ≠ m2`
    by_cases hex : ∃ r, u r = true
    · exact hex
    · exfalso
      have hall : ∀ r, u1 r = u2 r := by
        intro r
        have hrf : (u1 r ^^ u2 r) = false := by
          cases hval : (u1 r ^^ u2 r)
          · rfl
          · exact absurd ⟨r, hval⟩ hex
        cases h1 : u1 r <;> cases h2 : u2 r <;> simp_all
      have hpack1 : packFin d u1 = m1.val := packFin_unpackFin m1.isLt
      have hpack2 : packFin d u2 = m2.val := packFin_unpackFin m2.isLt
      have hu12 : u1 = u2 := funext hall
      rw [hu12] at hpack1
      exact hne (Fin.ext (hpack1.symm.trans hpack2))
  · -- `u^T * Q = 0` by linearity of `phi`
    intro t
    have hval : packFin k (fun s => xorFin d (fun r => u1 r && Q r s)) =
                packFin k (fun s => xorFin d (fun r => u2 r && Q r s)) :=
      congrArg Fin.val heq
    have hbit := congrArg (fun z => z.testBit t.val) hval
    rw [testBit_packFin, testBit_packFin] at hbit
    simp only [t.isLt, dite_true] at hbit
    have hlin : xorFin d (fun r => (u1 r ^^ u2 r) && Q r t) =
        (xorFin d (fun r => u1 r && Q r t) ^^ xorFin d (fun r => u2 r && Q r t)) := by
      rw [← xorFin_xor]
      exact xorFin_congr (fun r => bool_and_xor_right _ _ _)
    rw [hlin, hbit, Bool.xor_self]

/-- **Nonlinear Output-Span Dimension Lower Bound (`mc_ge_nonlin_dim`):**
    If `d` F_2-linear combinations of the outputs of `f` (specified by `P : Fin d → Fin m → Bool`)
    are linearly independent modulo affine functions (`B_n / Aff_n`), then EVERY
    `MultiXagCircuit n m` computing `f` requires at least `d` AND gates (`McLB f d`). -/
theorem mc_ge_nonlin_dim {n m d : Nat} (f : (Fin n → Bool) → (Fin m → Bool))
    (P : Fin d → Fin m → Bool)
    (hindep : NonlinIndepFamily (fun r x => xorFin m (fun j => P r j && f x j))) :
    McLB f d := by
  intro C hC
  by_cases hle : d ≤ C.andCount
  · exact hle
  · exfalso
    have hlt : C.andCount < d := Nat.lt_of_not_ge hle
    let k := C.andCount
    -- Gate coefficient matrix `Q : Fin d → Fin k → Bool`
    let Q : Fin d → Fin k → Bool := fun r t =>
      xorFin m (fun j => P r j && (C.outputs j).mask.testBit (n + t.val))
    obtain ⟨u, hu_nz, hu_ker⟩ := f2_kernel_nonempty hlt Q
    -- Show `x ↦ ⨁_r u_r ∧ (⨁_j P_{r,j} ∧ f_j(x))` is affine, contradicting `hindep`
    apply hindep u hu_nz
    -- Linear weights and bias from the affine part of `C.outputs`
    let w : Fin n → Bool := fun i =>
      xorFin d (fun r => u r && xorFin m (fun j => P r j && (C.outputs j).mask.testBit i.val))
    let c : Bool :=
      xorFin d (fun r => u r && xorFin m (fun j => P r j && (C.outputs j).bias))
    refine ⟨w, c, fun x => ?_⟩
    dsimp only
    let wires := evalGates n (initWires x) C.gates
    have hIn : ∀ (i : Nat) (hi : i < n), wires i = x ⟨i, hi⟩ := by
      intro i hi
      have h := evalGates_lt (w := n) (v := initWires x) (gs := C.gates) hi
      simp only [wires, h, initWires, hi, dite_true]
    -- Decompose each output `f x j` into primary-input affine part + AND-gate part
    have hf_decomp : ∀ j : Fin m,
        f x j = ((xorFin n (fun i => (C.outputs j).mask.testBit i.val && x i) ^^
                  xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val))) ^^
                 (C.outputs j).bias) := by
      intro j
      have hj := congrFun (congrFun hC x) j
      rw [← hj]
      unfold evalMultiXag evalAff
      congr 1
      change xorRange (n + k) (fun idx => (C.outputs j).mask.testBit idx && wires idx) = _
      rw [xorRange_add]
      congr 1
      · unfold xorFin
        apply xorRange_congr
        intro i hi
        simp [hi, hIn i hi]
      · unfold xorFin
        apply xorRange_congr
        intro t ht
        simp [ht]
    -- Substitute decomposition into `⨁_r u r && (⨁_j P r j && f x j)`
    have hstep1 : ∀ r : Fin d,
        xorFin m (fun j => P r j && f x j) =
        ((xorFin m (fun j => P r j && xorFin n (fun i => (C.outputs j).mask.testBit i.val && x i)) ^^
          xorFin m (fun j => P r j && xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val)))) ^^
         xorFin m (fun j => P r j && (C.outputs j).bias)) := by
      intro r
      rw [← xorFin_xor, ← xorFin_xor]
      apply xorFin_congr
      intro j
      rw [hf_decomp j, bool_and_xor_left, bool_and_xor_left]
    have hstep2 :
        xorFin d (fun r => u r && xorFin m (fun j => P r j && f x j)) =
        ((xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin n (fun i => (C.outputs j).mask.testBit i.val && x i))) ^^
          xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val))))) ^^
         c) := by
      dsimp only [c]
      rw [← xorFin_xor, ← xorFin_xor]
      apply xorFin_congr
      intro r
      rw [hstep1 r, bool_and_xor_left, bool_and_xor_left]
    rw [hstep2]
    -- Show the AND-gate part vanishes identically because `u` is in the left kernel of `Q`
    have hGateZero :
        xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val)))) =
        false := by
      have hre :
          xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val)))) =
          xorFin k (fun t => xorFin d (fun r => u r && Q r t) && wires (n + t.val)) := by
        calc
          xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin k (fun t => (C.outputs j).mask.testBit (n + t.val) && wires (n + t.val))))
            = xorFin d (fun r => u r && xorFin m (fun j => xorFin k (fun t => (P r j && (C.outputs j).mask.testBit (n + t.val)) && wires (n + t.val)))) := by
                apply xorFin_congr; intro r; congr 1
                apply xorFin_congr; intro j
                rw [← xorFin_and_left]
                exact xorFin_congr (fun t => (Bool.and_assoc _ _ _).symm)
          _ = xorFin d (fun r => u r && xorFin k (fun t => Q r t && wires (n + t.val))) := by
                apply xorFin_congr; intro r; congr 1
                rw [xorFin_swap]
                exact xorFin_congr (fun t => xorFin_and_right m _ (wires (n + t.val)))
          _ = xorFin d (fun r => xorFin k (fun t => (u r && Q r t) && wires (n + t.val))) := by
                apply xorFin_congr; intro r
                rw [← xorFin_and_left]
                exact xorFin_congr (fun t => (Bool.and_assoc _ _ _).symm)
          _ = xorFin k (fun t => xorFin d (fun r => (u r && Q r t) && wires (n + t.val))) :=
                xorFin_swap d k _
          _ = xorFin k (fun t => xorFin d (fun r => u r && Q r t) && wires (n + t.val)) :=
                xorFin_congr (fun t => xorFin_and_right d _ (wires (n + t.val)))
      rw [hre]
      exact xorFin_eq_false (fun t => by rw [hu_ker t, Bool.false_and])
    -- Show the primary-input part equals `xorFin n (fun i => w i && x i)`
    have hLinPart :
        xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin n (fun i => (C.outputs j).mask.testBit i.val && x i))) =
        xorFin n (fun i => w i && x i) := by
      calc
        xorFin d (fun r => u r && xorFin m (fun j => P r j && xorFin n (fun i => (C.outputs j).mask.testBit i.val && x i)))
          = xorFin d (fun r => u r && xorFin m (fun j => xorFin n (fun i => (P r j && (C.outputs j).mask.testBit i.val) && x i))) := by
              apply xorFin_congr; intro r; congr 1
              apply xorFin_congr; intro j
              rw [← xorFin_and_left]
              exact xorFin_congr (fun i => (Bool.and_assoc _ _ _).symm)
        _ = xorFin d (fun r => u r && xorFin n (fun i => xorFin m (fun j => P r j && (C.outputs j).mask.testBit i.val) && x i)) := by
              apply xorFin_congr; intro r; congr 1
              rw [xorFin_swap]
              exact xorFin_congr (fun i => xorFin_and_right m _ (x i))
        _ = xorFin d (fun r => xorFin n (fun i => (u r && xorFin m (fun j => P r j && (C.outputs j).mask.testBit i.val)) && x i)) := by
              apply xorFin_congr; intro r
              rw [← xorFin_and_left]
              exact xorFin_congr (fun i => (Bool.and_assoc _ _ _).symm)
        _ = xorFin n (fun i => xorFin d (fun r => (u r && xorFin m (fun j => P r j && (C.outputs j).mask.testBit i.val)) && x i)) :=
              xorFin_swap d n _
        _ = xorFin n (fun i => w i && x i) :=
              xorFin_congr (fun i => xorFin_and_right d _ (x i))
    rw [hGateZero, Bool.xor_false, hLinPart]

private theorem xorRange_indicator (m r : Nat) (hr : r < m) (f : Nat → Bool) :
    xorRange m (fun i => if i == r then f i else false) = f r := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [xorRange]
    by_cases hrm : r < m
    · have hne : (m == r) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ite_false, Bool.xor_false]
      exact ih hrm
    · have heq : r = m := by omega
      subst heq
      have hzero : xorRange r (fun i => if i == r then f i else false) = false :=
        xorRange_eq_false (fun i hi => by
          have hne : (i == r) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ite_false])
      rw [hzero, Bool.false_xor]
      simp only [beq_self_eq_true, ite_true]

/-- Direct corollary: if all `m` outputs of `f` are nonlinearly independent, `McLB f m`. -/
theorem mc_ge_of_nonlinIndep {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool))
    (hindep : NonlinIndep f) : McLB f m := by
  let P : Fin m → Fin m → Bool := fun r j => decide (r = j)
  have hP : ∀ (r : Fin m) (x : Fin n → Bool), xorFin m (fun j => P r j && f x j) = f x r := by
    intro r x
    unfold xorFin
    have hcongr :
        xorRange m (fun i => if h : i < m then P r ⟨i, h⟩ && f x ⟨i, h⟩ else false) =
        xorRange m (fun i => if i == r.val then (if h : i < m then f x ⟨i, h⟩ else false) else false) := by
      apply xorRange_congr
      intro i hi
      by_cases heq : i = r.val
      · subst heq
        have hfin : (⟨r.val, hi⟩ : Fin m) = r := Fin.eta r hi
        simp only [hi, dite_true, beq_self_eq_true, ite_true, P, hfin, decide_true, Bool.true_and]
      · have hne_b : (i == r.val) = false := beq_false_of_ne heq
        have hne_f : r ≠ ⟨i, hi⟩ := fun h => heq (congrArg Fin.val h).symm
        simp only [hi, dite_true, hne_b, Bool.false_eq_true, ite_false, P,
          decide_eq_false_iff_not.mpr hne_f, Bool.false_and]
    rw [hcongr, xorRange_indicator m r.val r.isLt]
    simp only [r.isLt, dite_true]
  apply mc_ge_nonlin_dim f P
  intro u hu haff
  apply hindep u hu
  obtain ⟨w, c, hwc⟩ := haff
  refine ⟨w, c, fun x => ?_⟩
  have hwx := hwc x
  dsimp only at hwx ⊢
  rw [← hwx]
  exact xorFin_congr (fun r => by rw [hP r x])

/-! ### Pure-Kernel `rfl` Second-Derivative Checker for `NonlinIndep` -/

/-- Test whether `(x = 0, a, b)` gives a nonzero second derivative for mask `mask` on `tbl`. -/
def testSecondDerivZero (dm : Nat) (tbl : Nat → Nat) (mask a b : Nat) : Bool :=
  let g0  := parityPow2 dm (tbl 0 &&& mask)
  let ga  := parityPow2 dm (tbl a &&& mask)
  let gb  := parityPow2 dm (tbl b &&& mask)
  let gab := parityPow2 dm (tbl (a ^^^ b) &&& mask)
  g0 ^^ ga ^^ gb ^^ gab

/-- Search `b ∈ 1 .. bLim` for a nonzero second-derivative witness at `(0, a, b)`. -/
def findB (dm : Nat) (tbl : Nat → Nat) (mask a : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => testSecondDerivZero dm tbl mask a (b + 1) || findB dm tbl mask a b

/-- Search `a ∈ 1 .. aLim`, `b ∈ 1 .. bLim` for a nonzero second-derivative witness for `mask`. -/
def findAB (dm : Nat) (tbl : Nat → Nat) (mask maxB : Nat) : Nat → Bool
  | 0 => false
  | a + 1 => findB dm tbl mask (a + 1) maxB || findAB dm tbl mask maxB a

/-- Pure-kernel `rfl` checker: all `2^m - 1` non-empty output combinations of `tbl` are non-affine,
    verified in O(m) balanced-tree recursion depth. -/
def checkNonlinIndep (m dm maxA maxB : Nat) (tbl : Nat → Nat) : Bool :=
  checkRangePow2 (fun mask => if mask == 0 then true else findAB dm tbl mask maxB maxA) m 0

private theorem findB_spec {dm : Nat} {tbl : Nat → Nat} {mask a bLim : Nat}
    (h : findB dm tbl mask a bLim = true) :
    ∃ b, b ≤ bLim ∧ testSecondDerivZero dm tbl mask a b = true := by
  induction bLim with
  | zero => cases h
  | succ b ih =>
    simp only [findB, Bool.or_eq_true] at h
    rcases h with hnow | hrest
    · exact ⟨b + 1, Nat.le_refl _, hnow⟩
    · obtain ⟨b', hb', hok⟩ := ih hrest
      exact ⟨b', Nat.le_succ_of_le hb', hok⟩

private theorem findAB_spec {dm : Nat} {tbl : Nat → Nat} {mask maxB aLim : Nat}
    (h : findAB dm tbl mask maxB aLim = true) :
    ∃ a b, a ≤ aLim ∧ b ≤ maxB ∧ testSecondDerivZero dm tbl mask a b = true := by
  induction aLim with
  | zero => cases h
  | succ a ih =>
    simp only [findAB, Bool.or_eq_true] at h
    rcases h with hnow | hrest
    · obtain ⟨b, hb, hok⟩ := findB_spec hnow
      exact ⟨a + 1, b, Nat.le_refl _, hb, hok⟩
    · obtain ⟨a', b', ha', hb', hok⟩ := ih hrest
      exact ⟨a', b', Nat.le_succ_of_le ha', hb', hok⟩

private theorem checkNonlinIndep_spec {m dm maxA maxB : Nat} {tbl : Nat → Nat}
    (h : checkNonlinIndep m dm maxA maxB tbl = true) :
    ∀ mask, 1 ≤ mask → mask < 2 ^ m →
      ∃ a b, a ≤ maxA ∧ b ≤ maxB ∧ testSecondDerivZero dm tbl mask a b = true := by
  have hall := checkRangePow2_spec h
  intro mask h1 h2
  have hm := hall mask (Nat.zero_le _) (by simpa using h2)
  have hnz : (mask == 0) = false := beq_false_of_ne (by omega)
  simp only [hnz, Bool.false_eq_true, ite_false] at hm
  exact findAB_spec hm

private theorem parityPow2_and_packFin {m dm : Nat} (hdm : m ≤ 2 ^ dm)
    (v : Nat) (u : Fin m → Bool) :
    parityPow2 dm (v &&& packFin m u) = xorFin m (fun j => u j && v.testBit j.val) := by
  rw [parityPow2_eq_xorRange, xorRange_extend hdm]
  · unfold xorFin
    apply xorRange_congr
    intro j hj
    rw [Nat.testBit_and, testBit_packFin]
    simp [hj, Bool.and_comm]
  · intro j hj _
    rw [Nat.testBit_and, testBit_packFin]
    have hnot : ¬ (j < m) := by omega
    simp [hnot]

private theorem xorVec_unpackFin (n a b : Nat) :
    xorVec (unpackFin n a) (unpackFin n b) = unpackFin n (a ^^^ b) := by
  funext i
  simp [xorVec, unpackFin, Nat.testBit_xor]

private theorem xorVec_zero_left {n : Nat} (v : Fin n → Bool) :
    xorVec (unpackFin n 0) v = v := by
  funext i
  simp [xorVec, unpackFin]

/-- Soundness of `checkNonlinIndep`: certifies `NonlinIndep` and hence `McLB (evalTableFn n m tbl) m`. -/
theorem nonlinIndep_of_checkNonlinIndep {n m dm maxA maxB : Nat} (tbl : Nat → Nat)
    (hdm : m ≤ 2 ^ dm) (ha : maxA < 2 ^ n) (hb : maxB < 2 ^ n)
    (hcheck : checkNonlinIndep m dm maxA maxB tbl = true) :
    NonlinIndep (evalTableFn n m tbl) := by
  have hall := checkNonlinIndep_spec hcheck
  intro u hu
  let mask := packFin m u
  have hmask_lt : mask < 2 ^ m := packFin_lt m u
  have hmask_pos : 1 ≤ mask := by
    by_cases hz : mask = 0
    · obtain ⟨r, hr⟩ := hu
      have h0 := (packFin_eq_zero_iff m u).mp hz r
      rw [hr] at h0
      cases h0
    · omega
  obtain ⟨a, b, ha_le, hb_le, hwit⟩ := hall mask hmask_pos hmask_lt
  have ha_lt : a < 2 ^ n := Nat.lt_of_le_of_lt ha_le ha
  have hb_lt : b < 2 ^ n := Nat.lt_of_le_of_lt hb_le hb
  have hab_lt : a ^^^ b < 2 ^ n := Nat.xor_lt_two_pow ha_lt hb_lt
  have h0_lt : 0 < 2 ^ n := Nat.two_pow_pos n
  -- Connect `testSecondDerivZero` to `secondDeriv` on `g(x) = ⨁_j u_j ∧ (evalTableFn n m tbl x j)`
  let g : (Fin n → Bool) → Bool := fun x => xorFin m (fun j => u j && evalTableFn n m tbl x j)
  have hg_eval : ∀ z, z < 2 ^ n → g (unpackFin n z) = parityPow2 dm (tbl z &&& mask) := by
    intro z hz
    dsimp only [g, evalTableFn, unpackFin]
    rw [packFin_unpackFin hz]
    exact (parityPow2_and_packFin hdm (tbl z) u).symm
  apply not_isAffine_of_secondDeriv (x := unpackFin n 0) (a := unpackFin n a) (b := unpackFin n b)
  unfold secondDeriv
  rw [xorVec_zero_left, xorVec_zero_left, xorVec_unpackFin]
  change ((g (unpackFin n 0) ^^ g (unpackFin n a)) ^^ g (unpackFin n b)) ^^ g (unpackFin n (a ^^^ b)) = true
  rw [hg_eval 0 h0_lt, hg_eval a ha_lt, hg_eval b hb_lt, hg_eval (a ^^^ b) hab_lt]
  exact hwit

/-- Direct `McLB` certification from `checkNonlinIndep = true`. -/
theorem mcLB_of_checkNonlinIndep {n m dm maxA maxB : Nat} (tbl : Nat → Nat)
    (hdm : m ≤ 2 ^ dm) (ha : maxA < 2 ^ n) (hb : maxB < 2 ^ n)
    (hcheck : checkNonlinIndep m dm maxA maxB tbl = true) :
    McLB (evalTableFn n m tbl) m :=
  mc_ge_of_nonlinIndep _ (nonlinIndep_of_checkNonlinIndep tbl hdm ha hb hcheck)

end MoonshotAesMc
