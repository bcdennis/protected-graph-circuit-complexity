/-
  Aig4.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO Mathlib, 0 sorry, 0 admit, 0 native_decide, 0 axiom).

  Formalizes:
  1. 4-input Boolean truth tables (`TruthTable4 := Fin 16 → Bool`) and 16-bit packed `Nat`
     representation (`ofMask16`, `toMask16`).
  2. Straight-line AIG DAG circuits (`AigGate`, `AigOutput`, `AigCircuit`, `evalAig`,
     `evalAigMask16`, `AigUB`, `AigLB`, `AigExact`) with free wire/output negation and
     arbitrary shared internal DAG fanout (NO monotone-only restrictions).
  3. Full 4-input NPN transformation group (`Npn4`: `S_4` input permutations × 16 input
     negations × 2 output polarities = 768 elements; 384 NP-4 input transforms × 2 output
     polarities) and exact NPN invariance:
       `aig_npn_invariant : (AigUB (applyNpn4 T f) s ↔ AigUB f s) ∧ (AigLB (applyNpn4 T f) s ↔ AigLB f s)`
  4. Verified NPN-4 canonicalization `canonNpn4 : Nat → Nat` mapping all 65,536 4-input
     Boolean functions onto the exact 222 canonical NPN-4 representatives, proved via a
     pure-kernel Orbit-Stabilizer theorem (`canonNpn4_equiv`, `canonNpn4_count_222`).
  5. Explicit minimal AIG DAG witnesses (`AigUB` certified by pure kernel `rfl`) for ALL 222
     NPN-4 equivalence classes, including 4-input parity `0x6996` (`parity4_aig_ub_9`), plus
     a negative pure-kernel `rfl` rejection test (`wrong_aig_witness_rejected`).
-/

namespace OodAigNpn4

/-! ============================================================================
    SECTION 1: 4-Input Boolean Truth Tables & 16-Bit Packed Representation
    ============================================================================ -/

/-- A 4-input Boolean function represented by its 16-row truth table. -/
abbrev TruthTable4 := Fin 16 → Bool

/-- Primary input bit `k ∈ {0,1,2,3}` of input assignment `x ∈ {0..15}`. -/
@[inline] def inputBit (x : Fin 16) (k : Fin 4) : Bool :=
  x.val.testBit k.val

/-- Unpack a 16-bit natural number mask into a `TruthTable4`. -/
@[inline] def ofMask16 (m : Nat) : TruthTable4 :=
  fun x => m.testBit x.val

/-- Pack `n` boolean bits `b 0, ..., b (n-1)` into a natural number `< 2 ^ n`. -/
def packBits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if b 0 then 1 else 0) + 2 * packBits (fun i => b (i + 1)) n

/-- Pack a `TruthTable4` into a 16-bit natural number `< 65536`. -/
def toMask16 (f : TruthTable4) : Nat :=
  packBits (fun i => if h : i < 16 then f ⟨i, h⟩ else false) 16

theorem testBit_eq_div_mod (m k : Nat) :
    m.testBit k = ((m / 2 ^ k) % 2 == 1) := by
  induction k generalizing m with
  | zero =>
    simp [Nat.testBit_zero]
    cases h : m % 2 with
    | zero => rfl
    | succ r =>
      have : m % 2 < 2 := Nat.mod_lt m (by omega)
      have hr : r = 0 := by omega
      subst hr; rfl
  | succ k ih =>
    rw [Nat.testBit_succ, ih (m / 2), Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem testBit_packBits (b : Nat → Bool) :
    ∀ (n k : Nat), (packBits b n).testBit k = (decide (k < n) && b k)
  | 0, k => by simp [packBits]
  | n + 1, 0 => by
    simp only [packBits, Nat.testBit_zero]
    cases b 0 <;> simp
  | n + 1, k + 1 => by
    simp only [packBits, Nat.testBit_succ]
    have hdiv : ((if b 0 then 1 else 0) + 2 * packBits (fun i => b (i + 1)) n) / 2 =
        packBits (fun i => b (i + 1)) n := by
      cases b 0 <;> simp <;> omega
    rw [hdiv, testBit_packBits (fun i => b (i + 1)) n k]
    by_cases h : k < n
    · have h' : k + 1 < n + 1 := by omega
      simp [h, h']
    · have h' : ¬ (k + 1 < n + 1) := by omega
      simp [h, h']

theorem packBits_lt (b : Nat → Bool) : ∀ n : Nat, packBits b n < 2 ^ n
  | 0 => by simp [packBits]
  | n + 1 => by
    have ih := packBits_lt (fun i => b (i + 1)) n
    simp only [packBits, Nat.pow_succ]
    cases b 0 <;> simp <;> omega

theorem packBits_testBit (m : Nat) : ∀ n : Nat, packBits m.testBit n = m % 2 ^ n
  | 0 => by simp [packBits, Nat.mod_one]
  | n + 1 => by
    have ih := packBits_testBit (m / 2) n
    have hfun : (fun i => m.testBit (i + 1)) = (m / 2).testBit := by
      funext i; exact Nat.testBit_succ m i
    simp only [packBits, hfun, ih, Nat.testBit_zero, Nat.pow_succ']
    have hmod : m % (2 * 2 ^ n) = m % 2 + 2 * ((m / 2) % 2 ^ n) := by
      have h1 : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have h2 : m / 2 = 2 ^ n * ((m / 2) / 2 ^ n) + (m / 2) % 2 ^ n :=
        (Nat.div_add_mod (m / 2) (2 ^ n)).symm
      have hlt : m % 2 + 2 * ((m / 2) % 2 ^ n) < 2 * 2 ^ n := by
        have ha : m % 2 < 2 := Nat.mod_lt m (by omega)
        have hb : (m / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (m / 2) (Nat.two_pow_pos n)
        omega
      have hm2 : 2 * (m / 2) = 2 * 2 ^ n * ((m / 2) / 2 ^ n) + 2 * ((m / 2) % 2 ^ n) := by
        calc 2 * (m / 2) = 2 * (2 ^ n * ((m / 2) / 2 ^ n) + (m / 2) % 2 ^ n) := by rw [← h2]
          _ = 2 * (2 ^ n * ((m / 2) / 2 ^ n)) + 2 * ((m / 2) % 2 ^ n) := Nat.mul_add _ _ _
          _ = 2 * 2 ^ n * ((m / 2) / 2 ^ n) + 2 * ((m / 2) % 2 ^ n) := by rw [Nat.mul_assoc]
      have hdecomp : m = 2 * 2 ^ n * ((m / 2) / 2 ^ n) + (m % 2 + 2 * ((m / 2) % 2 ^ n)) := by
        omega
      calc m % (2 * 2 ^ n)
          = (2 * 2 ^ n * ((m / 2) / 2 ^ n) + (m % 2 + 2 * ((m / 2) % 2 ^ n))) % (2 * 2 ^ n) := by
            rw [← hdecomp]
        _ = (m % 2 + 2 * ((m / 2) % 2 ^ n)) % (2 * 2 ^ n) := Nat.mul_add_mod _ _ _
        _ = m % 2 + 2 * ((m / 2) % 2 ^ n) := Nat.mod_eq_of_lt hlt
    rw [hmod]
    cases h : m % 2 with
    | zero => simp
    | succ r =>
      have : m % 2 < 2 := Nat.mod_lt m (by omega)
      have hr : r = 0 := by omega
      subst hr; simp

theorem toMask16_lt (f : TruthTable4) : toMask16 f < 65536 :=
  packBits_lt _ 16

theorem ofMask16_toMask16 (f : TruthTable4) : ofMask16 (toMask16 f) = f := by
  funext x
  unfold ofMask16 toMask16
  rw [testBit_packBits]
  simp [x.isLt]

theorem toMask16_ofMask16 (m : Nat) (hm : m < 65536) : toMask16 (ofMask16 m) = m := by
  unfold toMask16 ofMask16
  have heq : packBits (fun i => if h : i < 16 then m.testBit i else false) 16 =
      packBits m.testBit 16 := by
    have hgen : ∀ (k : Nat) (f g : Nat → Bool),
        (∀ i < k, f i = g i) → packBits f k = packBits g k := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro f g hfg
        simp only [packBits, hfg 0 (by omega)]
        rw [ih _ _ (fun i hi => hfg (i + 1) (by omega))]
    exact hgen 16 _ _ (fun i hi => by simp [hi])
  rw [heq, packBits_testBit]
  exact Nat.mod_eq_of_lt hm

theorem nat_eq_of_testBit_lt {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k < n, a.testBit k = b.testBit k) : a = b := by
  have h1 : packBits a.testBit n = a := by rw [packBits_testBit]; exact Nat.mod_eq_of_lt ha
  have h2 : packBits b.testBit n = b := by rw [packBits_testBit]; exact Nat.mod_eq_of_lt hb
  rw [← h1, ← h2]
  have hgen : ∀ (k : Nat) (f g : Nat → Bool),
      (∀ i < k, f i = g i) → packBits f k = packBits g k := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro f g hfg
      simp only [packBits, hfg 0 (by omega)]
      rw [ih _ _ (fun i hi => hfg (i + 1) (by omega))]
  exact hgen n _ _ h

theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) : ∀ k : Fin 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hk⟩ => absurd hk (by omega)

theorem fin16_cases {P : Fin 16 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩)
    (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩)
    (h8 : P ⟨8, by omega⟩) (h9 : P ⟨9, by omega⟩) (h10 : P ⟨10, by omega⟩) (h11 : P ⟨11, by omega⟩)
    (h12 : P ⟨12, by omega⟩) (h13 : P ⟨13, by omega⟩) (h14 : P ⟨14, by omega⟩) (h15 : P ⟨15, by omega⟩) :
    ∀ x : Fin 16, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9 | ⟨10, _⟩ => h10 | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12 | ⟨13, _⟩ => h13 | ⟨14, _⟩ => h14 | ⟨15, _⟩ => h15
  | ⟨n + 16, hx⟩ => absurd hx (by omega)

/-! ============================================================================
    SECTION 2: Straight-Line AIG DAG Circuits & Complexity Predicates
    ============================================================================ -/

/-- One 2-input AND-Inverter gate reading prior wires `left` and `right` with
    free input inversions `negLeft`, `negRight`, computing
    `(wire[left] ⊕ negLeft) ∧ (wire[right] ⊕ negRight)`. -/
structure AigGate where
  left : Nat
  right : Nat
  negLeft : Bool
  negRight : Bool
deriving DecidableEq, Repr, Inhabited

/-- Output specification of an AIG circuit: either a constant Boolean or an optionally
    inverted wire index (primary input `0..3` or internal gate `4 .. 4 + s - 1`). -/
inductive AigOutput where
  | const (val : Bool)
  | wire (idx : Nat) (neg : Bool)
deriving DecidableEq, Repr, Inhabited

/-- A straight-line AIG DAG circuit over 4 primary inputs (`x_0, x_1, x_2, x_3`)
    preserving arbitrary internal DAG fanout and free wire/output negation. -/
structure AigCircuit where
  gates : List AigGate
  out : AigOutput
deriving DecidableEq, Repr, Inhabited

/-- Structural well-formedness of a gate list starting from `nWires` available wires. -/
def gatesWellFormed (nWires : Nat) : List AigGate → Prop
  | [] => True
  | g :: rest => g.left < nWires ∧ g.right < nWires ∧ gatesWellFormed (nWires + 1) rest

/-- Well-formedness of the output specification relative to total wire count `nWires`. -/
def outWellFormed (nWires : Nat) : AigOutput → Prop
  | .const _ => True
  | .wire idx _ => idx < nWires

/-- A straight-line AIG circuit is well-formed if every gate only references strictly
    earlier wires and the output references an existing wire (or constant). -/
def AigCircuit.WellFormed (c : AigCircuit) : Prop :=
  gatesWellFormed 4 c.gates ∧ outWellFormed (4 + c.gates.length) c.out

/-- Computable boolean well-formedness checker. -/
def gatesIsWellFormed (nWires : Nat) : List AigGate → Bool
  | [] => true
  | g :: rest => Nat.blt g.left nWires && Nat.blt g.right nWires && gatesIsWellFormed (nWires + 1) rest

def outIsWellFormed (nWires : Nat) : AigOutput → Bool
  | .const _ => true
  | .wire idx _ => Nat.blt idx nWires

def AigCircuit.isWellFormed (c : AigCircuit) : Bool :=
  gatesIsWellFormed 4 c.gates && outIsWellFormed (4 + c.gates.length) c.out

theorem gatesIsWellFormed_iff (n : Nat) :
    ∀ gs : List AigGate, gatesIsWellFormed n gs = true ↔ gatesWellFormed n gs
  | [] => by simp [gatesIsWellFormed, gatesWellFormed]
  | g :: rest => by
    simp only [gatesIsWellFormed, gatesWellFormed, Bool.and_eq_true, Nat.blt_eq,
               gatesIsWellFormed_iff (n + 1) rest]
    exact and_assoc

theorem outIsWellFormed_iff (n : Nat) (o : AigOutput) :
    outIsWellFormed n o = true ↔ outWellFormed n o := by
  cases o <;> simp [outIsWellFormed, outWellFormed, Nat.blt_eq]

theorem AigCircuit.isWellFormed_iff (c : AigCircuit) :
    c.isWellFormed = true ↔ c.WellFormed := by
  simp [AigCircuit.isWellFormed, AigCircuit.WellFormed, gatesIsWellFormed_iff, outIsWellFormed_iff]

/-- Bounds-checked wire lookup. -/
@[inline] def getWire (w : Array Bool) (idx : Nat) : Bool :=
  if h : idx < w.size then w[idx] else false

/-- Evaluate a straight-line list of AIG gates sequentially, pushing each gate output. -/
def evalGates (w : Array Bool) : List AigGate → Array Bool
  | [] => w
  | g :: rest =>
    let lv := xor (getWire w g.left) g.negLeft
    let rv := xor (getWire w g.right) g.negRight
    evalGates (w.push (lv && rv)) rest

/-- Initial wire array for 4 primary inputs `(x_0, x_1, x_2, x_3)` at assignment `x : Fin 16`. -/
def initWires (x : Fin 16) : Array Bool :=
  #[x.val.testBit 0, x.val.testBit 1, x.val.testBit 2, x.val.testBit 3]

/-- Evaluate an `AigCircuit` to its `TruthTable4`. -/
def evalAig (c : AigCircuit) : TruthTable4 :=
  fun x =>
    let wires := evalGates (initWires x) c.gates
    match c.out with
    | .const b => b
    | .wire idx neg => xor (getWire wires idx) neg

theorem evalGates_size (w : Array Bool) :
    ∀ gs : List AigGate, (evalGates w gs).size = w.size + gs.length
  | [] => by simp [evalGates]
  | g :: rest => by
    simp only [evalGates, evalGates_size _ rest, Array.size_push, List.length_cons]
    omega

theorem getWire_push (w : Array Bool) (v : Bool) (i : Nat) :
    getWire (w.push v) i = if i < w.size then getWire w i else if i = w.size then v else false := by
  unfold getWire
  simp only [Array.size_push]
  by_cases hi : i < w.size
  · have hlt : i < w.size + 1 := by omega
    simp [hi, hlt, Array.getElem_push_lt hi]
  · by_cases heq : i = w.size
    · subst heq
      simp [Array.getElem_push_eq]
    · have hge : ¬ (i < w.size + 1) := by omega
      simp [hi, heq, hge]

theorem evalGates_getWire_prefix (w : Array Bool) (gs : List AigGate) (i : Nat) (hi : i < w.size) :
    getWire (evalGates w gs) i = getWire w i := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalGates]
    rw [ih (w.push _) (by simp [Array.size_push]; omega)]
    rw [getWire_push]
    simp [hi]

/-- Fast 16-bit bitwise parallel AIG evaluator for kernel `rfl` witness certification. -/
@[inline] def getWireMask (w : Array Nat) (idx : Nat) : Nat :=
  if h : idx < w.size then w[idx] else 0

def evalGatesMask16 (w : Array Nat) : List AigGate → Array Nat
  | [] => w
  | g :: rest =>
    let lm := getWireMask w g.left
    let rm := getWireMask w g.right
    let lv := if g.negLeft then 0xFFFF - lm else lm
    let rv := if g.negRight then 0xFFFF - rm else rm
    evalGatesMask16 (w.push (lv &&& rv)) rest

def initWiresMask16 : Array Nat :=
  #[0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]

def evalAigMask16 (c : AigCircuit) : Nat :=
  let wires := evalGatesMask16 initWiresMask16 c.gates
  match c.out with
  | .const false => 0x0000
  | .const true => 0xFFFF
  | .wire idx neg =>
    let m := getWireMask wires idx
    if neg then 0xFFFF - m else m

private theorem sub_65535_testBit {m k : Nat} (hm : m < 65536) (hk : k < 16) :
    (0xFFFF - m).testBit k = !(m.testBit k) := by
  have hdiv : ∀ d : Nat, d > 0 → (0xFFFF - m) / d % 2 = 1 - m / d % 2 →
      ((0xFFFF - m) / d % 2 == 1) = !(m / d % 2 == 1) := by
    intro d _ heq
    rw [heq]
    have hlt : m / d % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : m / d % 2 with
    | zero => rfl
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; rfl
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
              k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [testBit_eq_div_mod, testBit_eq_div_mod]; apply hdiv _ (by omega); omega)

private theorem land_lt_65536 {a b : Nat} (ha : a < 65536) : a &&& b < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

private theorem getWireMask_push (w : Array Nat) (v : Nat) (i : Nat) :
    getWireMask (w.push v) i = if i < w.size then getWireMask w i else if i = w.size then v else 0 := by
  unfold getWireMask
  simp only [Array.size_push]
  by_cases hi : i < w.size
  · have hlt : i < w.size + 1 := by omega
    simp [hi, hlt, Array.getElem_push_lt hi]
  · by_cases heq : i = w.size
    · subst heq
      simp [Array.getElem_push_eq]
    · have hge : ¬ (i < w.size + 1) := by omega
      simp [hi, heq, hge]

private theorem evalGatesMask16_sync (x : Fin 16) :
    ∀ (gs : List AigGate) (wm : Array Nat) (wb : Array Bool),
      wm.size = wb.size →
      (∀ i, getWireMask wm i < 65536) →
      (∀ i, (getWireMask wm i).testBit x.val = getWire wb i) →
      (∀ i, getWireMask (evalGatesMask16 wm gs) i < 65536) ∧
      (∀ i, (getWireMask (evalGatesMask16 wm gs) i).testBit x.val = getWire (evalGates wb gs) i)
  | [], wm, wb, _, hlt, hsync => ⟨hlt, hsync⟩
  | g :: rest, wm, wb, hsz, hlt, hsync => by
    simp only [evalGatesMask16, evalGates]
    apply evalGatesMask16_sync x rest
    · simp [Array.size_push, hsz]
    · intro i
      rw [getWireMask_push]
      split
      · exact hlt i
      · split
        · apply land_lt_65536
          cases g.negLeft
          · exact hlt g.left
          · have := hlt g.left; simp; omega
        · omega
    · intro i
      rw [getWireMask_push, getWire_push, hsz]
      by_cases hi : i < wb.size
      · simp [hi, hsync i]
      · by_cases heq : i = wb.size
        · subst heq
          simp only [hi, ite_false, ite_true]
          rw [Nat.testBit_and]
          have hl : (if g.negLeft then 0xFFFF - getWireMask wm g.left else getWireMask wm g.left).testBit x.val =
              xor (getWire wb g.left) g.negLeft := by
            cases g.negLeft
            · simp [hsync g.left]
            · simp [sub_65535_testBit (hlt g.left) x.isLt, hsync g.left]
          have hr : (if g.negRight then 0xFFFF - getWireMask wm g.right else getWireMask wm g.right).testBit x.val =
              xor (getWire wb g.right) g.negRight := by
            cases g.negRight
            · simp [hsync g.right]
            · simp [sub_65535_testBit (hlt g.right) x.isLt, hsync g.right]
          rw [hl, hr]
        · simp [hi, heq]

theorem evalAigMask16_sound (c : AigCircuit) :
    ofMask16 (evalAigMask16 c) = evalAig c := by
  funext x
  unfold ofMask16 evalAigMask16 evalAig
  have hinit_sz : initWiresMask16.size = (initWires x).size := rfl
  have hinit_lt : ∀ i, getWireMask initWiresMask16 i < 65536 := by
    intro i
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      unfold getWireMask initWiresMask16
      have hge : ¬ (k + 4 < 4) := by omega
      simp [hge]
  have hinit_sync : ∀ i, (getWireMask initWiresMask16 i).testBit x.val = getWire (initWires x) i := by
    intro i
    match i with
    | 0 =>
      change (0xAAAA : Nat).testBit x.val = x.val.testBit 0
      exact fin16_cases (P := fun y => (0xAAAA : Nat).testBit y.val = y.val.testBit 0)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl x
    | 1 =>
      change (0xCCCC : Nat).testBit x.val = x.val.testBit 1
      exact fin16_cases (P := fun y => (0xCCCC : Nat).testBit y.val = y.val.testBit 1)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl x
    | 2 =>
      change (0xF0F0 : Nat).testBit x.val = x.val.testBit 2
      exact fin16_cases (P := fun y => (0xF0F0 : Nat).testBit y.val = y.val.testBit 2)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl x
    | 3 =>
      change (0xFF00 : Nat).testBit x.val = x.val.testBit 3
      exact fin16_cases (P := fun y => (0xFF00 : Nat).testBit y.val = y.val.testBit 3)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl x
    | k + 4 =>
      unfold getWireMask getWire initWiresMask16 initWires
      have hge : ¬ (k + 4 < 4) := by omega
      simp [hge]
  have ⟨hlt, hsync⟩ := evalGatesMask16_sync x c.gates initWiresMask16 (initWires x)
    hinit_sz hinit_lt hinit_sync
  cases c.out with
  | const b =>
    cases b
    · simp
    · exact fin16_cases (P := fun y => (0xFFFF : Nat).testBit y.val = true)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl x
  | wire idx neg =>
    cases neg
    · simp [hsync idx]
    · simp [sub_65535_testBit (hlt idx) x.isLt, hsync idx]

/-- Upper bound: `f` is computed by a well-formed AIG DAG of at most `s` AND gates. -/
def AigUB (f : TruthTable4) (s : Nat) : Prop :=
  ∃ c : AigCircuit, c.WellFormed ∧ c.gates.length ≤ s ∧ evalAig c = f

/-- Lower bound: every well-formed AIG DAG computing `f` has at least `s` AND gates. -/
def AigLB (f : TruthTable4) (s : Nat) : Prop :=
  ∀ c : AigCircuit, c.WellFormed → evalAig c = f → s ≤ c.gates.length

/-- Exact minimum AIG DAG gate count of `f` is `s`. -/
def AigExact (f : TruthTable4) (s : Nat) : Prop :=
  AigUB f s ∧ AigLB f s

theorem aigLB_zero (f : TruthTable4) : AigLB f 0 :=
  fun _ _ _ => Nat.zero_le _

theorem aigLB_succ_iff_not_aigUB (f : TruthTable4) (s : Nat) :
    AigLB f (s + 1) ↔ ¬ AigUB f s := by
  constructor
  · rintro hlb ⟨c, hwf, hlen, hev⟩
    have := hlb c hwf hev
    omega
  · intro hnot c hwf hev
    rcases Nat.lt_or_ge c.gates.length (s + 1) with hlt | hge
    · exact (hnot ⟨c, hwf, by omega, hev⟩).elim
    · exact hge

/-! ============================================================================
    SECTION 3: Full 4-Input NPN Group (`Npn4`) & Exact Invariance Theorem
    ============================================================================ -/

/-- A permutation in `S_4`, represented explicitly by its images on `0,1,2,3`. -/
structure Perm4 where
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
  nodup : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3
deriving DecidableEq

/-- Evaluate a permutation on `k : Fin 4`. -/
@[inline] def Perm4.apply (p : Perm4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3
  | ⟨n + 4, hk⟩ => absurd hk (by omega)

theorem Perm4.ext_apply {a b : Perm4} (h : ∀ k : Fin 4, a.apply k = b.apply k) : a = b := by
  cases a; cases b
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [Perm4.apply] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

theorem Perm4.apply_injective (p : Perm4) {i j : Fin 4} (h : p.apply i = p.apply j) : i = j := by
  rcases p with ⟨p0, p1, p2, p3, h01, h02, h03, h12, h13, h23⟩
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => exact (h01 h).elim
  | 0, _, 2, _ => exact (h02 h).elim
  | 0, _, 3, _ => exact (h03 h).elim
  | 1, _, 0, _ => exact (h01 h.symm).elim
  | 1, _, 1, _ => rfl
  | 1, _, 2, _ => exact (h12 h).elim
  | 1, _, 3, _ => exact (h13 h).elim
  | 2, _, 0, _ => exact (h02 h.symm).elim
  | 2, _, 1, _ => exact (h12 h.symm).elim
  | 2, _, 2, _ => rfl
  | 2, _, 3, _ => exact (h23 h).elim
  | 3, _, 0, _ => exact (h03 h.symm).elim
  | 3, _, 1, _ => exact (h13 h.symm).elim
  | 3, _, 2, _ => exact (h23 h.symm).elim
  | 3, _, 3, _ => rfl
  | n + 4, hi, _, _ => exact absurd hi (by omega)
  | _, _, n + 4, hj => exact absurd hj (by omega)

def Perm4.id : Perm4 :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, by decide⟩

theorem Perm4.apply_id (k : Fin 4) : Perm4.id.apply k = k := by
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, hk => exact absurd hk (by omega)

def Perm4.comp (a b : Perm4) : Perm4 :=
  ⟨a.apply b.p0, a.apply b.p1, a.apply b.p2, a.apply b.p3, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have hinj := a.apply_injective h
    · exact b.nodup.1 hinj
    · exact b.nodup.2.1 hinj
    · exact b.nodup.2.2.1 hinj
    · exact b.nodup.2.2.2.1 hinj
    · exact b.nodup.2.2.2.2.1 hinj
    · exact b.nodup.2.2.2.2.2 hinj⟩

theorem Perm4.apply_comp (a b : Perm4) (k : Fin 4) :
    (a.comp b).apply k = a.apply (b.apply k) := by
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, hk => exact absurd hk (by omega)

/-- Find the preimage of `y : Fin 4` under `p : Perm4`. -/
def Perm4.invApply (p : Perm4) (y : Fin 4) : Fin 4 :=
  if p.p0 == y then ⟨0, by omega⟩
  else if p.p1 == y then ⟨1, by omega⟩
  else if p.p2 == y then ⟨2, by omega⟩
  else ⟨3, by omega⟩

theorem Perm4.apply_surjective (p : Perm4) (y : Fin 4) :
    p.p0 = y ∨ p.p1 = y ∨ p.p2 = y ∨ p.p3 = y := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hnd⟩
  rcases y with ⟨yv, hy⟩
  simp only [Fin.mk.injEq, ne_eq] at hnd ⊢
  omega

theorem Perm4.apply_invApply (p : Perm4) (y : Fin 4) :
    p.apply (p.invApply y) = y := by
  unfold Perm4.invApply
  by_cases h0 : p.p0 = y
  · simp [h0, Perm4.apply]
  · by_cases h1 : p.p1 = y
    · simp [h0, h1, Perm4.apply]
    · by_cases h2 : p.p2 = y
      · simp [h0, h1, h2, Perm4.apply]
      · have h3 : p.p3 = y := by
          rcases p.apply_surjective y with rfl | rfl | rfl | h3
          · exact (h0 rfl).elim
          · exact (h1 rfl).elim
          · exact (h2 rfl).elim
          · exact h3
        simp [h0, h1, h2, h3, Perm4.apply]

theorem Perm4.invApply_apply (p : Perm4) (k : Fin 4) :
    p.invApply (p.apply k) = k :=
  p.apply_injective (p.apply_invApply (p.apply k))

def Perm4.inv (p : Perm4) : Perm4 :=
  ⟨p.invApply ⟨0, by omega⟩, p.invApply ⟨1, by omega⟩,
   p.invApply ⟨2, by omega⟩, p.invApply ⟨3, by omega⟩, by
    have hinj : ∀ {x y : Fin 4}, p.invApply x = p.invApply y → x = y := by
      intro x y h
      have := congrArg p.apply h
      rw [p.apply_invApply, p.apply_invApply] at this
      exact this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := hinj h <;> cases this⟩

theorem Perm4.apply_inv (p : Perm4) (k : Fin 4) :
    p.inv.apply k = p.invApply k := by
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, hk => exact absurd hk (by omega)

theorem Perm4.comp_inv_right (p : Perm4) : p.comp p.inv = Perm4.id := by
  apply Perm4.ext_apply; intro k
  rw [Perm4.apply_comp, Perm4.apply_inv, Perm4.apply_invApply, Perm4.apply_id]

theorem Perm4.comp_inv_left (p : Perm4) : p.inv.comp p = Perm4.id := by
  apply Perm4.ext_apply; intro k
  rw [Perm4.apply_comp, Perm4.apply_inv, Perm4.invApply_apply, Perm4.apply_id]

theorem Perm4.comp_id_left (p : Perm4) : Perm4.id.comp p = p := by
  apply Perm4.ext_apply; intro k
  rw [Perm4.apply_comp, Perm4.apply_id]

theorem Perm4.comp_id_right (p : Perm4) : p.comp Perm4.id = p := by
  apply Perm4.ext_apply; intro k
  rw [Perm4.apply_comp, Perm4.apply_id]

/-- A 4-input NPN transformation: input permutation (`24`), 4-bit input negation mask (`16`),
    and 1-bit output negation (`2`), forming the 768-element NPN-4 group (`384` NP-4 × `2`). -/
structure Npn4 where
  perm : Perm4
  inNeg : Fin 16
  outNeg : Bool
deriving DecidableEq

@[inline] def Npn4.inNegBit (T : Npn4) (k : Fin 4) : Bool :=
  T.inNeg.val.testBit k.val

def Npn4.id : Npn4 := ⟨Perm4.id, ⟨0, by omega⟩, false⟩

def Npn4.comp (A B : Npn4) : Npn4 :=
  let negMask := packBits (fun i =>
    if h : i < 4 then xor (A.inNegBit (B.perm.apply ⟨i, h⟩)) (B.inNegBit ⟨i, h⟩) else false) 4
  ⟨A.perm.comp B.perm, ⟨negMask, packBits_lt _ 4⟩, xor A.outNeg B.outNeg⟩

def Npn4.inv (T : Npn4) : Npn4 :=
  let negMask := packBits (fun i =>
    if h : i < 4 then T.inNegBit (T.perm.inv.apply ⟨i, h⟩) else false) 4
  ⟨T.perm.inv, ⟨negMask, packBits_lt _ 4⟩, T.outNeg⟩

theorem Npn4.perm_comp (A B : Npn4) : (A.comp B).perm = A.perm.comp B.perm := rfl
theorem Npn4.outNeg_comp (A B : Npn4) : (A.comp B).outNeg = xor A.outNeg B.outNeg := rfl

theorem Npn4.inNegBit_comp (A B : Npn4) (k : Fin 4) :
    (A.comp B).inNegBit k = xor (A.inNegBit (B.perm.apply k)) (B.inNegBit k) := by
  change (packBits (fun i =>
    if h : i < 4 then xor (A.inNegBit (B.perm.apply ⟨i, h⟩)) (B.inNegBit ⟨i, h⟩) else false) 4).testBit k.val = _
  rw [testBit_packBits]
  simp [k.isLt]

theorem Npn4.inNegBit_inv (T : Npn4) (k : Fin 4) :
    T.inv.inNegBit k = T.inNegBit (T.perm.inv.apply k) := by
  change (packBits (fun i =>
    if h : i < 4 then T.inNegBit (T.perm.inv.apply ⟨i, h⟩) else false) 4).testBit k.val = _
  rw [testBit_packBits]
  simp [k.isLt]

theorem Npn4.ext_fields {A B : Npn4}
    (hp : ∀ k, A.perm.apply k = B.perm.apply k)
    (hn : ∀ k, A.inNegBit k = B.inNegBit k)
    (ho : A.outNeg = B.outNeg) : A = B := by
  cases A with | mk p1 n1 o1 =>
  cases B with | mk p2 n2 o2 =>
  have hpeq : p1 = p2 := Perm4.ext_apply hp
  have hneq : n1 = n2 := by
    apply Fin.ext
    exact nat_eq_of_testBit_lt (n := 4) n1.isLt n2.isLt (fun k hk => hn ⟨k, hk⟩)
  subst hpeq; subst hneq; subst ho; rfl

theorem Npn4.comp_assoc (A B C : Npn4) : (A.comp B).comp C = A.comp (B.comp C) := by
  apply Npn4.ext_fields
  · intro k; simp [Npn4.perm_comp, Perm4.apply_comp]
  · intro k
    rw [Npn4.inNegBit_comp, Npn4.inNegBit_comp, Npn4.inNegBit_comp, Npn4.inNegBit_comp]
    rw [Npn4.perm_comp, Perm4.apply_comp]
    cases A.inNegBit (B.perm.apply (C.perm.apply k)) <;>
    cases B.inNegBit (C.perm.apply k) <;>
    cases C.inNegBit k <;> rfl
  · simp only [Npn4.outNeg_comp]
    cases A.outNeg <;> cases B.outNeg <;> cases C.outNeg <;> rfl

theorem Npn4.comp_id_left (T : Npn4) : Npn4.id.comp T = T := by
  apply Npn4.ext_fields
  · intro k; rw [Npn4.perm_comp, Perm4.apply_comp]; exact Perm4.apply_id _
  · intro k; rw [Npn4.inNegBit_comp]; simp [Npn4.id, Npn4.inNegBit]
  · simp [Npn4.outNeg_comp, Npn4.id]

theorem Npn4.comp_id_right (T : Npn4) : T.comp Npn4.id = T := by
  apply Npn4.ext_fields
  · intro k; rw [Npn4.perm_comp, Perm4.apply_comp]; simp [Npn4.id, Perm4.apply_id]
  · intro k; rw [Npn4.inNegBit_comp]; simp [Npn4.id, Perm4.apply_id, Npn4.inNegBit]
  · simp [Npn4.outNeg_comp, Npn4.id]

theorem Npn4.comp_inv_left (T : Npn4) : T.inv.comp T = Npn4.id := by
  apply Npn4.ext_fields
  · intro k
    rw [Npn4.perm_comp, Perm4.apply_comp]
    change T.perm.inv.apply (T.perm.apply k) = Perm4.id.apply k
    rw [Perm4.apply_inv, Perm4.invApply_apply, Perm4.apply_id]
  · intro k
    rw [Npn4.inNegBit_comp, Npn4.inNegBit_inv, Perm4.apply_inv, Perm4.invApply_apply]
    change xor (T.inNegBit k) (T.inNegBit k) = (0 : Nat).testBit k.val
    rw [Nat.zero_testBit]
    cases T.inNegBit k <;> rfl
  · simp only [Npn4.outNeg_comp, Npn4.id]
    change xor T.outNeg T.outNeg = false
    cases T.outNeg <;> rfl

theorem Npn4.comp_inv_right (T : Npn4) : T.comp T.inv = Npn4.id := by
  apply Npn4.ext_fields
  · intro k
    rw [Npn4.perm_comp, Perm4.apply_comp]
    change T.perm.apply (T.perm.inv.apply k) = Perm4.id.apply k
    rw [Perm4.apply_inv, Perm4.apply_invApply, Perm4.apply_id]
  · intro k
    rw [Npn4.inNegBit_comp, Npn4.inNegBit_inv]
    change xor (T.inNegBit (T.perm.inv.apply k)) (T.inNegBit (T.perm.inv.apply k)) = (0 : Nat).testBit k.val
    rw [Nat.zero_testBit]
    cases T.inNegBit (T.perm.inv.apply k) <;> rfl
  · simp only [Npn4.outNeg_comp, Npn4.id]
    change xor T.outNeg T.outNeg = false
    cases T.outNeg <;> rfl

/-- Remap a 4-bit input vector `x : Fin 16` under `T : Npn4`:
    bit `k` of `remapInput T x` is `x[T.perm.apply k] ⊕ T.inNegBit k`. -/
def remapInput (T : Npn4) (x : Fin 16) : Fin 16 :=
  ⟨packBits (fun i =>
    if h : i < 4 then xor (x.val.testBit (T.perm.apply ⟨i, h⟩).val) (T.inNegBit ⟨i, h⟩)
    else false) 4, packBits_lt _ 4⟩

theorem testBit_remapInput (T : Npn4) (x : Fin 16) (k : Fin 4) :
    (remapInput T x).val.testBit k.val =
      xor (x.val.testBit (T.perm.apply k).val) (T.inNegBit k) := by
  unfold remapInput
  dsimp only
  rw [testBit_packBits]
  simp [k.isLt]

theorem remapInput_id (x : Fin 16) : remapInput Npn4.id x = x := by
  apply Fin.ext
  apply nat_eq_of_testBit_lt (n := 4) (remapInput Npn4.id x).isLt x.isLt
  intro k hk
  rw [testBit_remapInput Npn4.id x ⟨k, hk⟩]
  simp [Npn4.id, Npn4.inNegBit, Perm4.apply_id]

theorem remapInput_comp (A B : Npn4) (x : Fin 16) :
    remapInput B (remapInput A x) = remapInput (A.comp B) x := by
  apply Fin.ext
  apply nat_eq_of_testBit_lt (n := 4) (remapInput B (remapInput A x)).isLt (remapInput (A.comp B) x).isLt
  intro k hk
  rw [testBit_remapInput B (remapInput A x) ⟨k, hk⟩,
      testBit_remapInput A x (B.perm.apply ⟨k, hk⟩),
      testBit_remapInput (A.comp B) x ⟨k, hk⟩,
      Npn4.inNegBit_comp, Npn4.perm_comp, Perm4.apply_comp]
  cases x.val.testBit (A.perm.apply (B.perm.apply ⟨k, hk⟩)).val <;>
  cases A.inNegBit (B.perm.apply ⟨k, hk⟩) <;>
  cases B.inNegBit ⟨k, hk⟩ <;> rfl

/-- Apply an NPN-4 transformation `T` to a 4-input truth table `f`. -/
def applyNpn4 (T : Npn4) (f : TruthTable4) : TruthTable4 :=
  fun x => xor (f (remapInput T x)) T.outNeg

theorem applyNpn4_id (f : TruthTable4) : applyNpn4 Npn4.id f = f := by
  funext x
  unfold applyNpn4
  rw [remapInput_id]
  simp [Npn4.id]

theorem applyNpn4_comp (A B : Npn4) (f : TruthTable4) :
    applyNpn4 (A.comp B) f = applyNpn4 A (applyNpn4 B f) := by
  funext x
  unfold applyNpn4
  rw [← remapInput_comp A B x, Npn4.outNeg_comp]
  cases f (remapInput B (remapInput A x)) <;> cases A.outNeg <;> cases B.outNeg <;> rfl

theorem applyNpn4_inv_left (T : Npn4) (f : TruthTable4) :
    applyNpn4 T.inv (applyNpn4 T f) = f := by
  rw [← applyNpn4_comp, Npn4.comp_inv_left, applyNpn4_id]

theorem applyNpn4_inv_right (T : Npn4) (f : TruthTable4) :
    applyNpn4 T (applyNpn4 T.inv f) = f := by
  rw [← applyNpn4_comp, Npn4.comp_inv_right, applyNpn4_id]

/-- Transform a straight-line AIG circuit by an NPN-4 element `T` without adding a single gate. -/
def transformGate (T : Npn4) (g : AigGate) : AigGate :=
  let (l', nl') :=
    if h : g.left < 4 then ((T.perm.apply ⟨g.left, h⟩).val, xor g.negLeft (T.inNegBit ⟨g.left, h⟩))
    else (g.left, g.negLeft)
  let (r', nr') :=
    if h : g.right < 4 then ((T.perm.apply ⟨g.right, h⟩).val, xor g.negRight (T.inNegBit ⟨g.right, h⟩))
    else (g.right, g.negRight)
  ⟨l', r', nl', nr'⟩

def transformOut (T : Npn4) : AigOutput → AigOutput
  | .const b => .const (xor b T.outNeg)
  | .wire idx neg =>
    if h : idx < 4 then
      .wire (T.perm.apply ⟨idx, h⟩).val (xor (xor neg (T.inNegBit ⟨idx, h⟩)) T.outNeg)
    else
      .wire idx (xor neg T.outNeg)

def transformAig (T : Npn4) (c : AigCircuit) : AigCircuit :=
  { gates := c.gates.map (transformGate T), out := transformOut T c.out }

theorem transformAig_length (T : Npn4) (c : AigCircuit) :
    (transformAig T c).gates.length = c.gates.length :=
  List.length_map _

private theorem gatesWellFormed_transform (T : Npn4) :
    ∀ (n : Nat) (gs : List AigGate),
      4 ≤ n → gatesWellFormed n gs → gatesWellFormed n (gs.map (transformGate T))
  | _, [], _, _ => trivial
  | n, g :: rest, hn, ⟨hl, hr, hrest⟩ => by
    simp only [List.map, gatesWellFormed, transformGate]
    refine ⟨?_, ?_, gatesWellFormed_transform T (n + 1) rest (by omega) hrest⟩
    · split <;> dsimp only
      · exact Nat.lt_of_lt_of_le (T.perm.apply _).isLt hn
      · exact hl
    · split <;> dsimp only
      · exact Nat.lt_of_lt_of_le (T.perm.apply _).isLt hn
      · exact hr

theorem transformAig_wellFormed (T : Npn4) {c : AigCircuit} (hwf : c.WellFormed) :
    (transformAig T c).WellFormed := by
  refine ⟨gatesWellFormed_transform T 4 c.gates (Nat.le_refl 4) hwf.1, ?_⟩
  rw [transformAig_length]
  rcases c with ⟨gs, out⟩
  cases out with
  | const b => simp [transformAig, transformOut, outWellFormed]
  | wire idx neg =>
    have hidx : idx < 4 + gs.length := hwf.2
    simp only [transformAig, transformOut]
    by_cases h : idx < 4
    · simp only [h, dite_true, outWellFormed]
      have := (T.perm.apply ⟨idx, h⟩).isLt
      omega
    · simp only [h, dite_false, outWellFormed]
      exact hidx

private theorem evalGates_transform_sync (T : Npn4) (x : Fin 16) :
    ∀ (gs : List AigGate) (w1 w2 : Array Bool),
      w1.size = w2.size →
      4 ≤ w1.size →
      (∀ k : Fin 4, getWire w1 k.val = xor (getWire w2 (T.perm.apply k).val) (T.inNegBit k)) →
      (∀ i, 4 ≤ i → getWire w1 i = getWire w2 i) →
      (∀ k : Fin 4, getWire (evalGates w1 gs) k.val =
          xor (getWire (evalGates w2 (gs.map (transformGate T))) (T.perm.apply k).val) (T.inNegBit k)) ∧
      (∀ i, 4 ≤ i → getWire (evalGates w1 gs) i = getWire (evalGates w2 (gs.map (transformGate T))) i)
  | [], w1, w2, _, _, hlt4, hge4 => ⟨hlt4, hge4⟩
  | g :: rest, w1, w2, hsz, h4, hlt4, hge4 => by
    simp only [List.map, evalGates]
    have hvalL :
        xor (getWire w1 g.left) g.negLeft =
        xor (getWire w2 (transformGate T g).left) (transformGate T g).negLeft := by
      unfold transformGate
      by_cases hl : g.left < 4
      · simp only [hl, dite_true]
        rw [hlt4 ⟨g.left, hl⟩]
        cases getWire w2 (T.perm.apply ⟨g.left, hl⟩).val <;> cases g.negLeft <;>
        cases T.inNegBit ⟨g.left, hl⟩ <;> rfl
      · simp only [hl, dite_false]
        rw [hge4 g.left (by omega)]
    have hvalR :
        xor (getWire w1 g.right) g.negRight =
        xor (getWire w2 (transformGate T g).right) (transformGate T g).negRight := by
      unfold transformGate
      by_cases hr : g.right < 4
      · simp only [hr, dite_true]
        rw [hlt4 ⟨g.right, hr⟩]
        cases getWire w2 (T.perm.apply ⟨g.right, hr⟩).val <;> cases g.negRight <;>
        cases T.inNegBit ⟨g.right, hr⟩ <;> rfl
      · simp only [hr, dite_false]
        rw [hge4 g.right (by omega)]
    apply evalGates_transform_sync T x rest
    · simp [Array.size_push, hsz]
    · simp [Array.size_push]; omega
    · intro k
      rw [getWire_push, getWire_push]
      have hk1 : k.val < w1.size := Nat.lt_of_lt_of_le k.isLt h4
      have hk2 : (T.perm.apply k).val < w2.size := by
        rw [← hsz]; exact Nat.lt_of_lt_of_le (T.perm.apply k).isLt h4
      simp [hk1, hk2, hlt4 k]
    · intro i hi
      rw [getWire_push, getWire_push, hsz]
      by_cases hlt : i < w2.size
      · simp [hlt, hge4 i hi]
      · by_cases heq : i = w2.size
        · subst heq
          simp only [hlt, ite_false, ite_true]
          rw [hvalL, hvalR]
        · simp [hlt, heq]

theorem evalAig_transformAig (T : Npn4) (c : AigCircuit) :
    evalAig (transformAig T c) = applyNpn4 T (evalAig c) := by
  funext x
  unfold evalAig transformAig applyNpn4
  dsimp only
  have hinit_lt4 : ∀ k : Fin 4,
      getWire (initWires (remapInput T x)) k.val =
      xor (getWire (initWires x) (T.perm.apply k).val) (T.inNegBit k) := by
    intro k
    have hgw : ∀ (y : Fin 16) (j : Fin 4), getWire (initWires y) j.val = y.val.testBit j.val := by
      intro y j
      rcases j with ⟨jv, hj⟩
      match jv, hj with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | n + 4, hj => exact absurd hj (by omega)
    rw [hgw (remapInput T x) k, hgw x (T.perm.apply k), testBit_remapInput]
  have hinit_ge4 : ∀ i, 4 ≤ i → getWire (initWires (remapInput T x)) i = getWire (initWires x) i := by
    intro i hi
    unfold getWire initWires
    have hnot : ¬ (i < 4) := by omega
    simp [hnot]
  have ⟨hlt4, hge4⟩ := evalGates_transform_sync T x c.gates
    (initWires (remapInput T x)) (initWires x) rfl (Nat.le_refl 4) hinit_lt4 hinit_ge4
  cases c.out with
  | const b => simp [transformOut]
  | wire idx neg =>
    unfold transformOut
    by_cases h : idx < 4
    · simp only [h, dite_true]
      rw [hlt4 ⟨idx, h⟩]
      cases getWire (evalGates (initWires x) (c.gates.map (transformGate T))) (T.perm.apply ⟨idx, h⟩).val <;>
      cases neg <;> cases T.inNegBit ⟨idx, h⟩ <;> cases T.outNeg <;> rfl
    · simp only [h, dite_false]
      rw [hge4 idx (by omega)]
      cases getWire (evalGates (initWires x) (c.gates.map (transformGate T))) idx <;>
      cases neg <;> cases T.outNeg <;> rfl

/-- **Headline Theorem (`aig_npn_invariant`):**
    Exact 4-input AIG DAG gate complexity (both upper and lower bounds) is strictly
    invariant under the entire 768-element NPN-4 transformation group. -/
theorem aig_npn_invariant (T : Npn4) (f : TruthTable4) (s : Nat) :
    (AigUB (applyNpn4 T f) s ↔ AigUB f s) ∧ (AigLB (applyNpn4 T f) s ↔ AigLB f s) := by
  have hub_dir : ∀ (k : Nat) (U : Npn4) (g : TruthTable4), AigUB g k → AigUB (applyNpn4 U g) k := by
    rintro k U g ⟨c, hwf, hlen, hev⟩
    refine ⟨transformAig U c, transformAig_wellFormed U hwf, ?_, ?_⟩
    · rw [transformAig_length]; exact hlen
    · rw [evalAig_transformAig, hev]
  have hub : AigUB (applyNpn4 T f) s ↔ AigUB f s := by
    constructor
    · intro h
      have := hub_dir s T.inv (applyNpn4 T f) h
      rwa [applyNpn4_inv_left] at this
    · exact hub_dir s T f
  have hlb : AigLB (applyNpn4 T f) s ↔ AigLB f s := by
    cases s with
    | zero => exact ⟨fun _ => aigLB_zero f, fun _ => aigLB_zero _⟩
    | succ s' =>
      rw [aigLB_succ_iff_not_aigUB, aigLB_succ_iff_not_aigUB]
      constructor
      · intro h1 h2; exact h1 (hub_dir s' T f h2)
      · intro h1 h2
        have := hub_dir s' T.inv (applyNpn4 T f) h2
        rw [applyNpn4_inv_left] at this
        exact h1 this
  exact ⟨hub, hlb⟩

/-- NPN-4 equivalence relation on 4-input truth tables. -/
def NpnEquiv (f g : TruthTable4) : Prop :=
  ∃ T : Npn4, applyNpn4 T f = g

/-! ============================================================================
    SECTION 4: Pure-Kernel Orbit-Stabilizer Proof & Exact 222 NPN-4 Canonicalization
    ============================================================================ -/

/-- Explicit NPN-4 group action on packed 16-bit masks. -/
def actMask16 (T : Npn4) (m : Nat) : Nat :=
  toMask16 (applyNpn4 T (ofMask16 m))

theorem actMask16_lt (T : Npn4) (m : Nat) : actMask16 T m < 65536 :=
  toMask16_lt _

theorem actMask16_id {m : Nat} (hm : m < 65536) : actMask16 Npn4.id m = m := by
  unfold actMask16
  rw [applyNpn4_id, toMask16_ofMask16 m hm]

theorem actMask16_comp (A B : Npn4) (m : Nat) :
    actMask16 (A.comp B) m = actMask16 A (actMask16 B m) := by
  unfold actMask16
  rw [ofMask16_toMask16, applyNpn4_comp]

/-- Concrete NPN-4 generators matching our fast 4-nibble GMP operations. -/
def npnFlipOut : Npn4 := ⟨Perm4.id, ⟨0, by omega⟩, true⟩
def npnFlipIn0 : Npn4 := ⟨Perm4.id, ⟨1, by omega⟩, false⟩
def npnFlipIn1 : Npn4 := ⟨Perm4.id, ⟨2, by omega⟩, false⟩
def npnFlipIn2 : Npn4 := ⟨Perm4.id, ⟨4, by omega⟩, false⟩
def npnFlipIn3 : Npn4 := ⟨Perm4.id, ⟨8, by omega⟩, false⟩
def permSwap01 : Perm4 := ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, by decide⟩
def permSwap12 : Perm4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, by decide⟩
def permSwap23 : Perm4 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, by decide⟩
def npnSwap01 : Npn4 := ⟨permSwap01, ⟨0, by omega⟩, false⟩
def npnSwap12 : Npn4 := ⟨permSwap12, ⟨0, by omega⟩, false⟩
def npnSwap23 : Npn4 := ⟨permSwap23, ⟨0, by omega⟩, false⟩

/-- Generator tree enumerating all 768 elements of `Npn4` (24 perms × 16 negs × 2 outNeg). -/
def genOut2 (T : Npn4) : List Npn4 := [T, npnFlipOut.comp T]
def genNeg2 (T : Npn4) : List Npn4 := genOut2 T ++ genOut2 (npnFlipIn0.comp T)
def genNeg4 (T : Npn4) : List Npn4 := genNeg2 T ++ genNeg2 (npnFlipIn1.comp T)
def genNeg8 (T : Npn4) : List Npn4 := genNeg4 T ++ genNeg4 (npnFlipIn2.comp T)
def genNeg16 (T : Npn4) : List Npn4 := genNeg8 T ++ genNeg8 (npnFlipIn3.comp T)

def allPerm24 : List Perm4 :=
  let p2 (p : Perm4) := [p, permSwap01.comp p]
  let p6 (p : Perm4) := p2 p ++ p2 (permSwap12.comp p) ++ p2 (permSwap12.comp (permSwap01.comp p))
  p6 Perm4.id ++ p6 permSwap23 ++ p6 (permSwap23.comp permSwap12) ++
  p6 (permSwap23.comp (permSwap12.comp permSwap01))

def genPerm2 (T : Npn4) : List Npn4 := genNeg16 T ++ genNeg16 (npnSwap01.comp T)
def genPerm6 (T : Npn4) : List Npn4 :=
  genPerm2 T ++ genPerm2 (npnSwap12.comp T) ++ genPerm2 (npnSwap12.comp (npnSwap01.comp T))

def allNpn768 : List Npn4 :=
  genPerm6 Npn4.id ++
  genPerm6 npnSwap23 ++
  genPerm6 (npnSwap23.comp npnSwap12) ++
  genPerm6 (npnSwap23.comp (npnSwap12.comp npnSwap01))

theorem allNpn768_eq_flatMap :
    allNpn768 = allPerm24.flatMap (fun p => genNeg16 ⟨p, ⟨0, by omega⟩, false⟩) := by
  have h01 : ∀ p : Perm4, npnSwap01.comp ⟨p, ⟨0, by omega⟩, false⟩ = ⟨permSwap01.comp p, ⟨0, by omega⟩, false⟩ := by
    intro p; apply Npn4.ext_fields
    · intro k; rfl
    · intro k; rw [Npn4.inNegBit_comp]; simp [npnSwap01, Npn4.inNegBit]
    · rfl
  have h12 : ∀ p : Perm4, npnSwap12.comp ⟨p, ⟨0, by omega⟩, false⟩ = ⟨permSwap12.comp p, ⟨0, by omega⟩, false⟩ := by
    intro p; apply Npn4.ext_fields
    · intro k; rfl
    · intro k; rw [Npn4.inNegBit_comp]; simp [npnSwap12, Npn4.inNegBit]
    · rfl
  have h23 : ∀ p : Perm4, npnSwap23.comp ⟨p, ⟨0, by omega⟩, false⟩ = ⟨permSwap23.comp p, ⟨0, by omega⟩, false⟩ := by
    intro p; apply Npn4.ext_fields
    · intro k; rfl
    · intro k; rw [Npn4.inNegBit_comp]; simp [npnSwap23, Npn4.inNegBit]
    · rfl
  have hgp2 : ∀ p : Perm4, genPerm2 ⟨p, ⟨0, by omega⟩, false⟩ =
      [p, permSwap01.comp p].flatMap (fun q => genNeg16 ⟨q, ⟨0, by omega⟩, false⟩) := by
    intro p
    unfold genPerm2
    rw [h01 p]
    simp
  have hgp6 : ∀ p : Perm4, genPerm6 ⟨p, ⟨0, by omega⟩, false⟩ =
      ([p, permSwap01.comp p] ++ [permSwap12.comp p, permSwap01.comp (permSwap12.comp p)] ++
       [permSwap12.comp (permSwap01.comp p), permSwap01.comp (permSwap12.comp (permSwap01.comp p))]).flatMap
        (fun q => genNeg16 ⟨q, ⟨0, by omega⟩, false⟩) := by
    intro p
    unfold genPerm6
    rw [h01 p, h12 p, h12 (permSwap01.comp p), hgp2 p, hgp2 (permSwap12.comp p),
        hgp2 (permSwap12.comp (permSwap01.comp p))]
    simp
  have hsw23 : npnSwap23 = ⟨permSwap23, ⟨0, by omega⟩, false⟩ := rfl
  have hsw12 : npnSwap12 = ⟨permSwap12, ⟨0, by omega⟩, false⟩ := rfl
  have hsw01 : npnSwap01 = ⟨permSwap01, ⟨0, by omega⟩, false⟩ := rfl
  have hsw2312 : npnSwap23.comp npnSwap12 = ⟨permSwap23.comp permSwap12, ⟨0, by omega⟩, false⟩ := by
    rw [hsw12]; exact h23 permSwap12
  have hsw231201 : npnSwap23.comp (npnSwap12.comp npnSwap01) =
      ⟨permSwap23.comp (permSwap12.comp permSwap01), ⟨0, by omega⟩, false⟩ := by
    rw [hsw01, h12 permSwap01, h23]
  unfold allNpn768 allPerm24
  rw [hsw2312, hsw231201]
  change genPerm6 ⟨Perm4.id, ⟨0, by omega⟩, false⟩ ++
      genPerm6 ⟨permSwap23, ⟨0, by omega⟩, false⟩ ++
      genPerm6 ⟨permSwap23.comp permSwap12, ⟨0, by omega⟩, false⟩ ++
      genPerm6 ⟨permSwap23.comp (permSwap12.comp permSwap01), ⟨0, by omega⟩, false⟩ = _
  rw [hgp6 Perm4.id, hgp6 permSwap23, hgp6 (permSwap23.comp permSwap12),
      hgp6 (permSwap23.comp (permSwap12.comp permSwap01))]
  simp only [List.flatMap_append]

-- Pure algebraic characterization of `genNeg16` (0.01s, zero 768x768 brute force!)
private theorem perm_genOut2 {T U : Npn4} (h : U ∈ genOut2 T) : U.perm = T.perm := by
  simp only [genOut2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rfl
  · rw [Npn4.perm_comp]; exact Perm4.comp_id_left T.perm

private theorem perm_genNeg2 {T U : Npn4} (h : U ∈ genNeg2 T) : U.perm = T.perm := by
  rcases List.mem_append.mp h with h1 | h2
  · exact perm_genOut2 h1
  · rw [perm_genOut2 h2, Npn4.perm_comp]; exact Perm4.comp_id_left T.perm

private theorem perm_genNeg4 {T U : Npn4} (h : U ∈ genNeg4 T) : U.perm = T.perm := by
  rcases List.mem_append.mp h with h1 | h2
  · exact perm_genNeg2 h1
  · rw [perm_genNeg2 h2, Npn4.perm_comp]; exact Perm4.comp_id_left T.perm

private theorem perm_genNeg8 {T U : Npn4} (h : U ∈ genNeg8 T) : U.perm = T.perm := by
  rcases List.mem_append.mp h with h1 | h2
  · exact perm_genNeg4 h1
  · rw [perm_genNeg4 h2, Npn4.perm_comp]; exact Perm4.comp_id_left T.perm

private theorem perm_genNeg16 {T U : Npn4} (h : U ∈ genNeg16 T) : U.perm = T.perm := by
  rcases List.mem_append.mp h with h1 | h2
  · exact perm_genNeg8 h1
  · rw [perm_genNeg8 h2, Npn4.perm_comp]; exact Perm4.comp_id_left T.perm

private theorem negBit_genOut2 {T U : Npn4} (h : U ∈ genOut2 T) (k : Fin 4) :
    U.inNegBit k = T.inNegBit k := by
  simp only [genOut2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rfl
  · rw [Npn4.inNegBit_comp]; simp [npnFlipOut, Npn4.inNegBit]

private theorem negBit_flipIn {m : Fin 16} (T : Npn4) (k : Fin 4) :
    (Npn4.comp ⟨Perm4.id, m, false⟩ T).inNegBit k =
    xor (m.val.testBit (T.perm.apply k).val) (T.inNegBit k) := by
  rw [Npn4.inNegBit_comp]; rfl

private theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a as ih =>
    have ⟨hanot, hasnd⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih hasnd (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hanot h
    · exact hdisj a List.mem_cons_self h

private theorem genOut2_nodup (T : Npn4) : (genOut2 T).Nodup := by
  unfold genOut2
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  intro h
  simp only [List.mem_singleton] at h
  have ho := congrArg Npn4.outNeg h
  simp only [Npn4.outNeg_comp, npnFlipOut] at ho
  cases T.outNeg <;> simp at ho

private theorem inNegBit_flipIn0 : ∀ k : Fin 4, npnFlipIn0.inNegBit k = (k.val == 0) := by decide
private theorem inNegBit_flipIn1 : ∀ k : Fin 4, npnFlipIn1.inNegBit k = (k.val == 1) := by decide
private theorem inNegBit_flipIn2 : ∀ k : Fin 4, npnFlipIn2.inNegBit k = (k.val == 2) := by decide
private theorem inNegBit_flipIn3 : ∀ k : Fin 4, npnFlipIn3.inNegBit k = (k.val == 3) := by decide

private theorem negBit_at_inv_genNeg2 {T U : Npn4} (h : U ∈ genNeg2 T) {j : Fin 4} (hj : j.val ≠ 0) :
    U.inNegBit (T.perm.inv.apply j) = T.inNegBit (T.perm.inv.apply j) := by
  rcases List.mem_append.mp h with h1 | h2
  · exact negBit_genOut2 h1 _
  · rw [negBit_genOut2 h2, Npn4.inNegBit_comp]
    have hinv : T.perm.apply (T.perm.inv.apply j) = j := by rw [Perm4.apply_inv, Perm4.apply_invApply]
    rw [hinv, inNegBit_flipIn0]
    have hb : (j.val == 0) = false := beq_false_of_ne hj
    rw [hb]; simp

private theorem negBit_at_inv_genNeg4 {T U : Npn4} (h : U ∈ genNeg4 T) {j : Fin 4} (hj : j.val ≥ 2) :
    U.inNegBit (T.perm.inv.apply j) = T.inNegBit (T.perm.inv.apply j) := by
  rcases List.mem_append.mp h with h1 | h2
  · exact negBit_at_inv_genNeg2 h1 (by omega)
  · have hp : (npnFlipIn1.comp T).perm = T.perm := by rw [Npn4.perm_comp]; exact Perm4.comp_id_left _
    have h2' := negBit_at_inv_genNeg2 h2 (j := j) (by omega)
    rw [hp] at h2'
    rw [h2', Npn4.inNegBit_comp]
    have hinv : T.perm.apply (T.perm.inv.apply j) = j := by rw [Perm4.apply_inv, Perm4.apply_invApply]
    rw [hinv, inNegBit_flipIn1]
    have hb : (j.val == 1) = false := beq_false_of_ne (by omega)
    rw [hb]; simp

private theorem negBit_at_inv_genNeg8 {T U : Npn4} (h : U ∈ genNeg8 T) :
    U.inNegBit (T.perm.inv.apply ⟨3, by omega⟩) = T.inNegBit (T.perm.inv.apply ⟨3, by omega⟩) := by
  rcases List.mem_append.mp h with h1 | h2
  · exact negBit_at_inv_genNeg4 h1 (j := ⟨3, by omega⟩) (by decide)
  · have hp : (npnFlipIn2.comp T).perm = T.perm := by rw [Npn4.perm_comp]; exact Perm4.comp_id_left _
    have h2' := negBit_at_inv_genNeg4 h2 (j := ⟨3, by omega⟩) (by decide)
    rw [hp] at h2'
    rw [h2', Npn4.inNegBit_comp]
    have hinv : T.perm.apply (T.perm.inv.apply ⟨3, by omega⟩) = ⟨3, by omega⟩ := by
      rw [Perm4.apply_inv, Perm4.apply_invApply]
    rw [hinv, inNegBit_flipIn2]; simp

private theorem genNeg2_nodup (T : Npn4) : (genNeg2 T).Nodup := by
  apply nodup_append_disjoint (genOut2_nodup T) (genOut2_nodup _)
  intro U h1 h2
  have hb1 := negBit_genOut2 h1 (T.perm.inv.apply ⟨0, by omega⟩)
  have hb2 := negBit_genOut2 h2 (T.perm.inv.apply ⟨0, by omega⟩)
  rw [Npn4.inNegBit_comp] at hb2
  have hinv : T.perm.apply (T.perm.inv.apply ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
    rw [Perm4.apply_inv, Perm4.apply_invApply]
  rw [hinv, inNegBit_flipIn0] at hb2
  simp only [beq_self_eq_true, hb1] at hb2
  cases T.inNegBit (T.perm.inv.apply ⟨0, by omega⟩) <;> simp at hb2

private theorem genNeg4_nodup (T : Npn4) : (genNeg4 T).Nodup := by
  apply nodup_append_disjoint (genNeg2_nodup T) (genNeg2_nodup _)
  intro U h1 h2
  have hb1 := negBit_at_inv_genNeg2 h1 (j := ⟨1, by omega⟩) (by decide)
  have hp : (npnFlipIn1.comp T).perm = T.perm := by rw [Npn4.perm_comp]; exact Perm4.comp_id_left _
  have hb2 := negBit_at_inv_genNeg2 h2 (j := ⟨1, by omega⟩) (by decide)
  rw [hp, Npn4.inNegBit_comp] at hb2
  have hinv : T.perm.apply (T.perm.inv.apply ⟨1, by omega⟩) = ⟨1, by omega⟩ := by
    rw [Perm4.apply_inv, Perm4.apply_invApply]
  rw [hinv, inNegBit_flipIn1] at hb2
  simp only [beq_self_eq_true, hb1] at hb2
  cases T.inNegBit (T.perm.inv.apply ⟨1, by omega⟩) <;> simp at hb2

private theorem genNeg8_nodup (T : Npn4) : (genNeg8 T).Nodup := by
  apply nodup_append_disjoint (genNeg4_nodup T) (genNeg4_nodup _)
  intro U h1 h2
  have hb1 := negBit_at_inv_genNeg4 h1 (j := ⟨2, by omega⟩) (by decide)
  have hp : (npnFlipIn2.comp T).perm = T.perm := by rw [Npn4.perm_comp]; exact Perm4.comp_id_left _
  have hb2 := negBit_at_inv_genNeg4 h2 (j := ⟨2, by omega⟩) (by decide)
  rw [hp, Npn4.inNegBit_comp] at hb2
  have hinv : T.perm.apply (T.perm.inv.apply ⟨2, by omega⟩) = ⟨2, by omega⟩ := by
    rw [Perm4.apply_inv, Perm4.apply_invApply]
  rw [hinv, inNegBit_flipIn2] at hb2
  simp only [beq_self_eq_true, hb1] at hb2
  cases T.inNegBit (T.perm.inv.apply ⟨2, by omega⟩) <;> simp at hb2

private theorem genNeg16_nodup (T : Npn4) : (genNeg16 T).Nodup := by
  apply nodup_append_disjoint (genNeg8_nodup T) (genNeg8_nodup _)
  intro U h1 h2
  have hb1 := negBit_at_inv_genNeg8 h1
  have hp : (npnFlipIn3.comp T).perm = T.perm := by rw [Npn4.perm_comp]; exact Perm4.comp_id_left _
  have hb2 := negBit_at_inv_genNeg8 h2
  rw [hp, Npn4.inNegBit_comp] at hb2
  have hinv : T.perm.apply (T.perm.inv.apply ⟨3, by omega⟩) = ⟨3, by omega⟩ := by
    rw [Perm4.apply_inv, Perm4.apply_invApply]
  rw [hinv, inNegBit_flipIn3] at hb2
  simp only [beq_self_eq_true, hb1] at hb2
  cases T.inNegBit (T.perm.inv.apply ⟨3, by omega⟩) <;> simp at hb2

private theorem genNeg16_length (T : Npn4) : (genNeg16 T).length = 32 := by
  simp [genNeg16, genNeg8, genNeg4, genNeg2, genOut2]

def permCode (p : Perm4) : Nat :=
  p.p0.val + 4 * (p.p1.val + 4 * (p.p2.val + 4 * p.p3.val))

theorem permCode_injective {a b : Perm4} (h : permCode a = permCode b) : a = b := by
  unfold permCode at h
  have ha0 := a.p0.isLt; have ha1 := a.p1.isLt; have ha2 := a.p2.isLt; have ha3 := a.p3.isLt
  have hb0 := b.p0.isLt; have hb1 := b.p1.isLt; have hb2 := b.p2.isLt; have hb3 := b.p3.isLt
  apply Perm4.ext_apply
  intro k
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ => exact Fin.ext (show a.p0.val = b.p0.val by omega)
  | 1, _ => exact Fin.ext (show a.p1.val = b.p1.val by omega)
  | 2, _ => exact Fin.ext (show a.p2.val = b.p2.val by omega)
  | 3, _ => exact Fin.ext (show a.p3.val = b.p3.val by omega)
  | n + 4, hk => exact absurd hk (by omega)

private def isNodupNat : List Nat → Bool
  | [] => true
  | x :: rest => !(rest.any (fun y => Nat.beq x y)) && isNodupNat rest

private theorem isNodupNat_sound : ∀ xs : List Nat, isNodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    simp only [isNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, isNodupNat_sound rest h.2⟩
    intro hmem
    have : rest.any (fun y => Nat.beq x y) = true :=
      List.any_eq_true.mpr ⟨x, hmem, Nat.beq_refl x⟩
    rw [this] at h; cases h.1

private theorem allPerm24_check :
    let allValid := (List.range 4).flatMap fun a =>
      (List.range 4).flatMap fun b =>
      (List.range 4).flatMap fun c =>
      (List.range 4).flatMap fun d =>
        if a != b && a != c && a != d && b != c && b != d && c != d then
          [a + 4 * (b + 4 * (c + 4 * d))]
        else []
    let codes := allPerm24.map permCode
    isNodupNat codes && allValid.all (fun code => codes.any (fun c => Nat.beq c code)) = true := rfl

private theorem nodup_of_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ {x y}, f x = f y → x = y) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_map_inj f hinj h.2⟩
    intro hx
    exact h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem allPerm24_nodup : allPerm24.Nodup := by
  have h := allPerm24_check
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact nodup_of_map_inj permCode permCode_injective (isNodupNat_sound _ h.1)

theorem allPerm24_length : allPerm24.length = 24 := rfl

theorem mem_allPerm24 (p : Perm4) : p ∈ allPerm24 := by
  have h := allPerm24_check
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2
  have hmem_valid : permCode p ∈
      (List.range 4).flatMap fun a =>
      (List.range 4).flatMap fun b =>
      (List.range 4).flatMap fun c =>
      (List.range 4).flatMap fun d =>
        if a != b && a != c && a != d && b != c && b != d && c != d then
          [a + 4 * (b + 4 * (c + 4 * d))]
        else [] := by
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨p.p0.val, p.p0.isLt, p.p1.val, p.p1.isLt, p.p2.val, p.p2.isLt, p.p3.val, p.p3.isLt, ?_⟩
    have hnd := p.nodup
    have h01 : p.p0.val ≠ p.p1.val := fun e => hnd.1 (Fin.ext e)
    have h02 : p.p0.val ≠ p.p2.val := fun e => hnd.2.1 (Fin.ext e)
    have h03 : p.p0.val ≠ p.p3.val := fun e => hnd.2.2.1 (Fin.ext e)
    have h12 : p.p1.val ≠ p.p2.val := fun e => hnd.2.2.2.1 (Fin.ext e)
    have h13 : p.p1.val ≠ p.p3.val := fun e => hnd.2.2.2.2.1 (Fin.ext e)
    have h23 : p.p2.val ≠ p.p3.val := fun e => hnd.2.2.2.2.2 (Fin.ext e)
    simp [h01, h02, h03, h12, h13, h23, permCode]
  rcases List.any_eq_true.mp (hall _ hmem_valid) with ⟨c, hc, heq⟩
  have heq' : c = permCode p := Nat.eq_of_beq_eq_true heq
  rcases List.mem_map.mp (heq' ▸ hc) with ⟨q, hq, hqp⟩
  have := permCode_injective hqp
  rwa [← this]

theorem allNpn768_length : allNpn768.length = 768 := by
  rw [allNpn768_eq_flatMap]
  have hlen : ∀ ps : List Perm4,
      (ps.flatMap (fun p => genNeg16 ⟨p, ⟨0, by omega⟩, false⟩)).length = ps.length * 32 := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, genNeg16_length, ih]
      omega
  rw [hlen, allPerm24_length]

theorem allNpn768_nodup : allNpn768.Nodup := by
  rw [allNpn768_eq_flatMap]
  have hgen : ∀ ps : List Perm4, ps.Nodup →
      (ps.flatMap (fun p => genNeg16 ⟨p, ⟨0, by omega⟩, false⟩)).Nodup := by
    intro ps
    induction ps with
    | nil => intro _; exact List.nodup_nil
    | cons p rest ih =>
      intro hnd
      have ⟨hpnot, hrestnd⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply nodup_append_disjoint (genNeg16_nodup _) (ih hrestnd)
      intro U h1 h2
      have hUp : U.perm = p := perm_genNeg16 h1
      rcases List.mem_flatMap.mp h2 with ⟨q, hq, hUq⟩
      have hUq' : U.perm = q := perm_genNeg16 hUq
      rw [hUp] at hUq'
      exact hpnot (hUq' ▸ hq)
  exact hgen allPerm24 allPerm24_nodup

private theorem mem_genNeg16_of_perm (T : Npn4) :
    T ∈ genNeg16 ⟨T.perm, ⟨0, by omega⟩, false⟩ := by
  -- Construct the exact combination of flipIn3/2/1/0 and flipOut hitting T!
  let base : Npn4 := ⟨T.perm, ⟨0, by omega⟩, false⟩
  let b0 := T.inNegBit (T.perm.inv.apply ⟨0, by omega⟩)
  let b1 := T.inNegBit (T.perm.inv.apply ⟨1, by omega⟩)
  let b2 := T.inNegBit (T.perm.inv.apply ⟨2, by omega⟩)
  let b3 := T.inNegBit (T.perm.inv.apply ⟨3, by omega⟩)
  let t3 : Npn4 := if b3 then npnFlipIn3.comp base else base
  let t2 : Npn4 := if b2 then npnFlipIn2.comp t3 else t3
  let t1 : Npn4 := if b1 then npnFlipIn1.comp t2 else t2
  let t0 : Npn4 := if b0 then npnFlipIn0.comp t1 else t1
  let tOut : Npn4 := if T.outNeg then npnFlipOut.comp t0 else t0
  have hmem : tOut ∈ genNeg16 base := by
    have h0 : tOut ∈ genOut2 t0 := by
      unfold tOut genOut2; cases T.outNeg <;> simp
    have h1 : tOut ∈ genNeg2 t1 := by
      unfold genNeg2; cases hb0 : b0
      · simp [t0, hb0] at h0; exact List.mem_append_left _ h0
      · simp [t0, hb0] at h0; exact List.mem_append_right _ h0
    have h2 : tOut ∈ genNeg4 t2 := by
      unfold genNeg4; cases hb1 : b1
      · simp [t1, hb1] at h1; exact List.mem_append_left _ h1
      · simp [t1, hb1] at h1; exact List.mem_append_right _ h1
    have h3 : tOut ∈ genNeg8 t3 := by
      unfold genNeg8; cases hb2 : b2
      · simp [t2, hb2] at h2; exact List.mem_append_left _ h2
      · simp [t2, hb2] at h2; exact List.mem_append_right _ h2
    unfold genNeg16; cases hb3 : b3
    · simp [t3, hb3] at h3; exact List.mem_append_left _ h3
    · simp [t3, hb3] at h3; exact List.mem_append_right _ h3
  have heq : tOut = T := by
    have hp3 : t3.perm = T.perm := by
      unfold t3; cases b3 <;> simp [base, Npn4.perm_comp, npnFlipIn3, Perm4.comp_id_left]
    have hp2 : t2.perm = T.perm := by
      unfold t2; cases b2 <;> simp [hp3, Npn4.perm_comp, npnFlipIn2, Perm4.comp_id_left]
    have hp1 : t1.perm = T.perm := by
      unfold t1; cases b1 <;> simp [hp2, Npn4.perm_comp, npnFlipIn1, Perm4.comp_id_left]
    have hp0 : t0.perm = T.perm := by
      unfold t0; cases b0 <;> simp [hp1, Npn4.perm_comp, npnFlipIn0, Perm4.comp_id_left]
    apply Npn4.ext_fields
    · intro k
      have hpo : tOut.perm = T.perm := by
        unfold tOut; cases T.outNeg <;> simp [hp0, Npn4.perm_comp, npnFlipOut, Perm4.comp_id_left]
      rw [hpo]
    · intro k
      have hnb_out : tOut.inNegBit k = t0.inNegBit k := by
        unfold tOut; cases T.outNeg
        · rfl
        · simp only [ite_true]; rw [Npn4.inNegBit_comp]; simp [npnFlipOut, Npn4.inNegBit]
      have hnb0 : t0.inNegBit k = xor (b0 && npnFlipIn0.inNegBit (T.perm.apply k)) (t1.inNegBit k) := by
        unfold t0; cases b0
        · simp
        · simp only [ite_true, Bool.true_and]; rw [Npn4.inNegBit_comp, hp1]
      have hnb1 : t1.inNegBit k = xor (b1 && npnFlipIn1.inNegBit (T.perm.apply k)) (t2.inNegBit k) := by
        unfold t1; cases b1
        · simp
        · simp only [ite_true, Bool.true_and]; rw [Npn4.inNegBit_comp, hp2]
      have hnb2 : t2.inNegBit k = xor (b2 && npnFlipIn2.inNegBit (T.perm.apply k)) (t3.inNegBit k) := by
        unfold t2; cases b2
        · simp
        · simp only [ite_true, Bool.true_and]; rw [Npn4.inNegBit_comp, hp3]
      have hnb3 : t3.inNegBit k = (b3 && npnFlipIn3.inNegBit (T.perm.apply k)) := by
        unfold t3; cases b3
        · simp [base, Npn4.inNegBit]
        · simp only [ite_true, Bool.true_and]; rw [Npn4.inNegBit_comp]; simp [base, Npn4.inNegBit]
      rw [hnb_out, hnb0, hnb1, hnb2, hnb3]
      have hinv : T.perm.inv.apply (T.perm.apply k) = k := by
        rw [Perm4.apply_inv, Perm4.invApply_apply]
      rcases hpk : T.perm.apply k with ⟨pv, hpv⟩
      rw [inNegBit_flipIn0, inNegBit_flipIn1, inNegBit_flipIn2, inNegBit_flipIn3]
      match pv, hpv with
      | 0, _ =>
        have h0' : b0 = T.inNegBit k := by unfold b0; rw [← hpk, hinv]
        rw [h0']; simp
      | 1, _ =>
        have h1' : b1 = T.inNegBit k := by unfold b1; rw [← hpk, hinv]
        rw [h1']; simp
      | 2, _ =>
        have h2' : b2 = T.inNegBit k := by unfold b2; rw [← hpk, hinv]
        rw [h2']; simp
      | 3, _ =>
        have h3' : b3 = T.inNegBit k := by unfold b3; rw [← hpk, hinv]
        rw [h3']; simp
      | n + 4, hpv => exact absurd hpv (by omega)
    · have ho3 : t3.outNeg = false := by unfold t3; cases b3 <;> simp [base, Npn4.outNeg_comp, npnFlipIn3]
      have ho2 : t2.outNeg = false := by unfold t2; cases b2 <;> simp [ho3, Npn4.outNeg_comp, npnFlipIn2]
      have ho1 : t1.outNeg = false := by unfold t1; cases b1 <;> simp [ho2, Npn4.outNeg_comp, npnFlipIn1]
      have ho0 : t0.outNeg = false := by unfold t0; cases b0 <;> simp [ho1, Npn4.outNeg_comp, npnFlipIn0]
      unfold tOut; cases T.outNeg <;> simp [ho0, Npn4.outNeg_comp, npnFlipOut]
  rw [heq] at hmem
  exact hmem

theorem mem_allNpn768 (T : Npn4) : T ∈ allNpn768 := by
  rw [allNpn768_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨T.perm, mem_allPerm24 T.perm, mem_genNeg16_of_perm T⟩

/-! ### Fast 4-Nibble GMP Representation & Exact Generator Equivalence -/

structure Nib4 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat

def Nib4.ofNat (m : Nat) : Nib4 :=
  ⟨m % 16, (m / 16) % 16, (m / 256) % 16, (m / 4096) % 16⟩

def Nib4.toNat (x : Nib4) : Nat :=
  x.n0 + 16 * (x.n1 + 16 * (x.n2 + 16 * x.n3))

def Nib4.Valid (x : Nib4) : Prop :=
  x.n0 < 16 ∧ x.n1 < 16 ∧ x.n2 < 16 ∧ x.n3 < 16

theorem Nib4.ofNat_valid (m : Nat) : (Nib4.ofNat m).Valid :=
  ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
   Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

theorem Nib4.toNat_lt {x : Nib4} (hv : x.Valid) : x.toNat < 65536 := by
  rcases x with ⟨a, b, c, d⟩; rcases hv with ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.toNat] at *; omega

theorem Nib4.toNat_ofNat {m : Nat} (hm : m < 65536) : (Nib4.ofNat m).toNat = m := by
  dsimp only [Nib4.ofNat, Nib4.toNat]; omega

def nibFlip0 (n : Nat) : Nat :=
  (n % 2) * 2 + (n / 2) % 2 + ((n / 4) % 2) * 8 + (n / 8) * 4

def nibFlip1 (n : Nat) : Nat :=
  (n % 4) * 4 + (n / 4)

def nibSwap01 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) * 4 + ((n / 4) % 2) * 2 + (n / 8) * 8

def Nib4.flipIn0 : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨nibFlip0 a, nibFlip0 b, nibFlip0 c, nibFlip0 d⟩
def Nib4.flipIn1 : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨nibFlip1 a, nibFlip1 b, nibFlip1 c, nibFlip1 d⟩
def Nib4.flipIn2 : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨b, a, d, c⟩
def Nib4.flipIn3 : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨c, d, a, b⟩
def Nib4.swap01  : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨nibSwap01 a, nibSwap01 b, nibSwap01 c, nibSwap01 d⟩
def Nib4.swap12  : Nib4 → Nib4
  | ⟨a, b, c, d⟩ => ⟨a % 4 + (b % 4) * 4, a / 4 + (b / 4) * 4, c % 4 + (d % 4) * 4, c / 4 + (d / 4) * 4⟩
def Nib4.swap23  : Nib4 → Nib4 | ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩

theorem Nib4.valid_flipIn0 {x : Nib4} (h : x.Valid) : x.flipIn0.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.flipIn0, Nib4.Valid, nibFlip0] at h ⊢; omega
theorem Nib4.valid_flipIn1 {x : Nib4} (h : x.Valid) : x.flipIn1.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.flipIn1, Nib4.Valid, nibFlip1] at h ⊢; omega
theorem Nib4.valid_flipIn2 {x : Nib4} (h : x.Valid) : x.flipIn2.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.flipIn2, Nib4.Valid] at h ⊢; omega
theorem Nib4.valid_flipIn3 {x : Nib4} (h : x.Valid) : x.flipIn3.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.flipIn3, Nib4.Valid] at h ⊢; omega
theorem Nib4.valid_swap01 {x : Nib4} (h : x.Valid) : x.swap01.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.swap01, Nib4.Valid, nibSwap01] at h ⊢; omega
theorem Nib4.valid_swap12 {x : Nib4} (h : x.Valid) : x.swap12.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.swap12, Nib4.Valid] at h ⊢; omega
theorem Nib4.valid_swap23 {x : Nib4} (h : x.Valid) : x.swap23.Valid := by
  rcases x with ⟨a, b, c, d⟩; simp only [Nib4.swap23, Nib4.Valid] at h ⊢; omega

private theorem actMask16_eq_of_testBit {T : Npn4} {m y : Nat} (hy : y < 65536)
    (h : ∀ x : Fin 16, y.testBit x.val = applyNpn4 T (ofMask16 m) x) :
    y = actMask16 T m := by
  unfold actMask16
  rw [← toMask16_ofMask16 y hy]
  congr 1; funext x; exact h x

theorem actMask16_flipOut {m : Nat} (hm : m < 65536) :
    65535 - m = actMask16 npnFlipOut m := by
  apply actMask16_eq_of_testBit (by omega)
  intro x
  rw [sub_65535_testBit hm x.isLt]
  unfold applyNpn4 ofMask16 npnFlipOut
  have hrem : remapInput ⟨Perm4.id, ⟨0, by omega⟩, true⟩ x = x := by
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 4) (remapInput _ x).isLt x.isLt
    intro k hk
    have ht := testBit_remapInput ⟨Perm4.id, ⟨0, by omega⟩, true⟩ x ⟨k, hk⟩
    change (remapInput ⟨Perm4.id, ⟨0, by omega⟩, true⟩ x).val.testBit (⟨k, hk⟩ : Fin 4).val = _
    rw [ht]
    simp [Npn4.inNegBit, Perm4.apply_id]
  rw [hrem]
  cases m.testBit x.val <;> rfl

private theorem testBit_nib4 {a b c d : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) (_hd : d < 16)
    (k : Fin 16) :
    (Nib4.mk a b c d).toNat.testBit k.val =
      if k.val < 4 then a.testBit k.val
      else if k.val < 8 then b.testBit (k.val - 4)
      else if k.val < 12 then c.testBit (k.val - 8)
      else d.testBit (k.val - 12) := by
  rcases k with ⟨kv, hk⟩
  match kv, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp [Nib4.toNat, testBit_eq_div_mod]; congr 1; omega
  | n + 16, hk => exact absurd hk (by omega)

private theorem testBit_nibFlip0 {a : Nat} (ha : a < 16) (j : Fin 4) :
    (nibFlip0 a).testBit j.val = a.testBit (if j.val % 2 == 0 then j.val + 1 else j.val - 1) := by
  have h : ∀ x : Fin 16, ∀ k : Fin 4,
      (nibFlip0 x.val).testBit k.val = x.val.testBit (if k.val % 2 == 0 then k.val + 1 else k.val - 1) := by
    decide
  exact h ⟨a, ha⟩ j

private theorem testBit_nibFlip1 {a : Nat} (ha : a < 16) (j : Fin 4) :
    (nibFlip1 a).testBit j.val = a.testBit ((j.val + 2) % 4) := by
  have h : ∀ x : Fin 16, ∀ k : Fin 4,
      (nibFlip1 x.val).testBit k.val = x.val.testBit ((k.val + 2) % 4) := by
    decide
  exact h ⟨a, ha⟩ j

private theorem testBit_nibSwap01 {a : Nat} (ha : a < 16) (j : Fin 4) :
    (nibSwap01 a).testBit j.val = a.testBit (if j.val == 1 then 2 else if j.val == 2 then 1 else j.val) := by
  have h : ∀ x : Fin 16, ∀ k : Fin 4,
      (nibSwap01 x.val).testBit k.val =
        x.val.testBit (if k.val == 1 then 2 else if k.val == 2 then 1 else k.val) := by
    decide
  exact h ⟨a, ha⟩ j

private theorem testBit_mixLo {a b : Nat} (_ha : a < 16) (_hb : b < 16) (j : Fin 4) :
    (a % 4 + b % 4 * 4).testBit j.val = if j.val < 2 then a.testBit j.val else b.testBit (j.val - 2) := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [testBit_eq_div_mod]; congr 1; omega
  | n + 4, hj => exact absurd hj (by omega)

private theorem testBit_mixHi {a b : Nat} (ha : a < 16) (_hb : b < 16) (j : Fin 4) :
    (a / 4 + b / 4 * 4).testBit j.val = if j.val < 2 then a.testBit (j.val + 2) else b.testBit j.val := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [testBit_eq_div_mod]; congr 1; omega
  | n + 4, hj => exact absurd hj (by omega)

private theorem remap_flipIn0 : ∀ x : Fin 16,
    (remapInput npnFlipIn0 x).val = (x.val / 4) * 4 + (if (x.val % 4) % 2 == 0 then x.val % 4 + 1 else x.val % 4 - 1) := by
  decide

private theorem remap_flipIn1 : ∀ x : Fin 16,
    (remapInput npnFlipIn1 x).val = (x.val / 4) * 4 + ((x.val % 4 + 2) % 4) := by
  decide

private theorem remap_flipIn2 : ∀ x : Fin 16,
    (remapInput npnFlipIn2 x).val =
      (if x.val < 4 then x.val + 4
       else if x.val < 8 then x.val - 4
       else if x.val < 12 then x.val + 4
       else x.val - 4) := by
  decide

private theorem remap_flipIn3 : ∀ x : Fin 16,
    (remapInput npnFlipIn3 x).val = if x.val < 8 then x.val + 8 else x.val - 8 := by
  decide

private theorem remap_swap01 : ∀ x : Fin 16,
    (remapInput npnSwap01 x).val =
      (x.val / 4) * 4 + (if x.val % 4 == 1 then 2 else if x.val % 4 == 2 then 1 else x.val % 4) := by
  decide

private theorem remap_swap12 : ∀ x : Fin 16,
    (remapInput npnSwap12 x).val =
      (x.val % 2) + ((x.val / 4) % 2) * 2 + ((x.val / 2) % 2) * 4 + (x.val / 8) * 8 := by
  decide

private theorem remap_swap23 : ∀ x : Fin 16,
    (remapInput npnSwap23 x).val =
      (if x.val < 4 then x.val
       else if x.val < 8 then x.val + 4
       else if x.val < 12 then x.val - 4
       else x.val) := by
  decide

theorem Nib4.toNat_flipIn0 {x : Nib4} (hv : x.Valid) :
    x.flipIn0.toNat = actMask16 npnFlipIn0 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_flipIn0 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.flipIn0] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_flipIn0 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnFlipIn0.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.flipIn0]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnFlipIn0 idx), remap_flipIn0 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ => simpa using testBit_nibFlip0 ha ⟨0, by omega⟩
  | 1, _ => simpa using testBit_nibFlip0 ha ⟨1, by omega⟩
  | 2, _ => simpa using testBit_nibFlip0 ha ⟨2, by omega⟩
  | 3, _ => simpa using testBit_nibFlip0 ha ⟨3, by omega⟩
  | 4, _ => simpa using testBit_nibFlip0 hb ⟨0, by omega⟩
  | 5, _ => simpa using testBit_nibFlip0 hb ⟨1, by omega⟩
  | 6, _ => simpa using testBit_nibFlip0 hb ⟨2, by omega⟩
  | 7, _ => simpa using testBit_nibFlip0 hb ⟨3, by omega⟩
  | 8, _ => simpa using testBit_nibFlip0 hc ⟨0, by omega⟩
  | 9, _ => simpa using testBit_nibFlip0 hc ⟨1, by omega⟩
  | 10, _ => simpa using testBit_nibFlip0 hc ⟨2, by omega⟩
  | 11, _ => simpa using testBit_nibFlip0 hc ⟨3, by omega⟩
  | 12, _ => simpa using testBit_nibFlip0 hd ⟨0, by omega⟩
  | 13, _ => simpa using testBit_nibFlip0 hd ⟨1, by omega⟩
  | 14, _ => simpa using testBit_nibFlip0 hd ⟨2, by omega⟩
  | 15, _ => simpa using testBit_nibFlip0 hd ⟨3, by omega⟩
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_flipIn1 {x : Nib4} (hv : x.Valid) :
    x.flipIn1.toNat = actMask16 npnFlipIn1 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_flipIn1 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.flipIn1] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_flipIn1 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnFlipIn1.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.flipIn1]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnFlipIn1 idx), remap_flipIn1 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ => simpa using testBit_nibFlip1 ha ⟨0, by omega⟩
  | 1, _ => simpa using testBit_nibFlip1 ha ⟨1, by omega⟩
  | 2, _ => simpa using testBit_nibFlip1 ha ⟨2, by omega⟩
  | 3, _ => simpa using testBit_nibFlip1 ha ⟨3, by omega⟩
  | 4, _ => simpa using testBit_nibFlip1 hb ⟨0, by omega⟩
  | 5, _ => simpa using testBit_nibFlip1 hb ⟨1, by omega⟩
  | 6, _ => simpa using testBit_nibFlip1 hb ⟨2, by omega⟩
  | 7, _ => simpa using testBit_nibFlip1 hb ⟨3, by omega⟩
  | 8, _ => simpa using testBit_nibFlip1 hc ⟨0, by omega⟩
  | 9, _ => simpa using testBit_nibFlip1 hc ⟨1, by omega⟩
  | 10, _ => simpa using testBit_nibFlip1 hc ⟨2, by omega⟩
  | 11, _ => simpa using testBit_nibFlip1 hc ⟨3, by omega⟩
  | 12, _ => simpa using testBit_nibFlip1 hd ⟨0, by omega⟩
  | 13, _ => simpa using testBit_nibFlip1 hd ⟨1, by omega⟩
  | 14, _ => simpa using testBit_nibFlip1 hd ⟨2, by omega⟩
  | 15, _ => simpa using testBit_nibFlip1 hd ⟨3, by omega⟩
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_flipIn2 {x : Nib4} (hv : x.Valid) :
    x.flipIn2.toNat = actMask16 npnFlipIn2 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_flipIn2 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.flipIn2] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_flipIn2 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnFlipIn2.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.flipIn2]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnFlipIn2 idx), remap_flipIn2 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_flipIn3 {x : Nib4} (hv : x.Valid) :
    x.flipIn3.toNat = actMask16 npnFlipIn3 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_flipIn3 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.flipIn3] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_flipIn3 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnFlipIn3.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.flipIn3]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnFlipIn3 idx), remap_flipIn3 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_swap01 {x : Nib4} (hv : x.Valid) :
    x.swap01.toNat = actMask16 npnSwap01 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_swap01 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.swap01] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_swap01 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnSwap01.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.swap01]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnSwap01 idx), remap_swap01 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ => simpa using testBit_nibSwap01 ha ⟨0, by omega⟩
  | 1, _ => simpa using testBit_nibSwap01 ha ⟨1, by omega⟩
  | 2, _ => simpa using testBit_nibSwap01 ha ⟨2, by omega⟩
  | 3, _ => simpa using testBit_nibSwap01 ha ⟨3, by omega⟩
  | 4, _ => simpa using testBit_nibSwap01 hb ⟨0, by omega⟩
  | 5, _ => simpa using testBit_nibSwap01 hb ⟨1, by omega⟩
  | 6, _ => simpa using testBit_nibSwap01 hb ⟨2, by omega⟩
  | 7, _ => simpa using testBit_nibSwap01 hb ⟨3, by omega⟩
  | 8, _ => simpa using testBit_nibSwap01 hc ⟨0, by omega⟩
  | 9, _ => simpa using testBit_nibSwap01 hc ⟨1, by omega⟩
  | 10, _ => simpa using testBit_nibSwap01 hc ⟨2, by omega⟩
  | 11, _ => simpa using testBit_nibSwap01 hc ⟨3, by omega⟩
  | 12, _ => simpa using testBit_nibSwap01 hd ⟨0, by omega⟩
  | 13, _ => simpa using testBit_nibSwap01 hd ⟨1, by omega⟩
  | 14, _ => simpa using testBit_nibSwap01 hd ⟨2, by omega⟩
  | 15, _ => simpa using testBit_nibSwap01 hd ⟨3, by omega⟩
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_swap12 {x : Nib4} (hv : x.Valid) :
    x.swap12.toNat = actMask16 npnSwap12 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_swap12 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.swap12] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_swap12 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnSwap12.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.swap12]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnSwap12 idx), remap_swap12 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ => simpa using testBit_mixLo ha hb ⟨0, by omega⟩
  | 1, _ => simpa using testBit_mixLo ha hb ⟨1, by omega⟩
  | 2, _ => simpa using testBit_mixLo ha hb ⟨2, by omega⟩
  | 3, _ => simpa using testBit_mixLo ha hb ⟨3, by omega⟩
  | 4, _ => simpa using testBit_mixHi ha hb ⟨0, by omega⟩
  | 5, _ => simpa using testBit_mixHi ha hb ⟨1, by omega⟩
  | 6, _ => simpa using testBit_mixHi ha hb ⟨2, by omega⟩
  | 7, _ => simpa using testBit_mixHi ha hb ⟨3, by omega⟩
  | 8, _ => simpa using testBit_mixLo hc hd ⟨0, by omega⟩
  | 9, _ => simpa using testBit_mixLo hc hd ⟨1, by omega⟩
  | 10, _ => simpa using testBit_mixLo hc hd ⟨2, by omega⟩
  | 11, _ => simpa using testBit_mixLo hc hd ⟨3, by omega⟩
  | 12, _ => simpa using testBit_mixHi hc hd ⟨0, by omega⟩
  | 13, _ => simpa using testBit_mixHi hc hd ⟨1, by omega⟩
  | 14, _ => simpa using testBit_mixHi hc hd ⟨2, by omega⟩
  | 15, _ => simpa using testBit_mixHi hc hd ⟨3, by omega⟩
  | n + 16, hi => exact absurd hi (by omega)

theorem Nib4.toNat_swap23 {x : Nib4} (hv : x.Valid) :
    x.swap23.toNat = actMask16 npnSwap23 x.toNat := by
  rcases x with ⟨a, b, c, d⟩; dsimp only [Nib4.Valid] at hv; rcases hv with ⟨ha, hb, hc, hd⟩
  have hv' := Nib4.valid_swap23 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩
  dsimp only [Nib4.Valid, Nib4.swap23] at hv'
  apply actMask16_eq_of_testBit (Nib4.toNat_lt (Nib4.valid_swap23 (x := ⟨a, b, c, d⟩) ⟨ha, hb, hc, hd⟩))
  intro idx
  have ho : npnSwap23.outNeg = false := rfl
  simp only [applyNpn4, ofMask16, ho, Bool.xor_false, Nib4.swap23]
  rw [testBit_nib4 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2 idx,
      testBit_nib4 ha hb hc hd (remapInput npnSwap23 idx), remap_swap23 idx]
  rcases idx with ⟨iv, hi⟩
  match iv, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => simp
  | n + 16, hi => exact absurd hi (by omega)

/-- Pure-kernel Orbit-Stabilizer scoring function (matches `allNpn768` 1-to-1). -/
def scoreVal (r u : Nat) : Nat :=
  if Nat.ble r u then (if Nat.beq u r then 1 else 0) else 1000

def scoreOne (r : Nat) (nm : Nib4) : Nat :=
  let u := nm.toNat
  scoreVal r u + scoreVal r (65535 - u)

def scoreNeg2 (r : Nat) (m : Nib4) : Nat := scoreOne r m + scoreOne r m.flipIn0
def scoreNeg4 (r : Nat) (m : Nib4) : Nat := scoreNeg2 r m + scoreNeg2 r m.flipIn1
def scoreNeg8 (r : Nat) (m : Nib4) : Nat := scoreNeg4 r m + scoreNeg4 r m.flipIn2
def scoreNeg16 (r : Nat) (m : Nib4) : Nat := scoreNeg8 r m + scoreNeg8 r m.flipIn3
def scorePerm2 (r : Nat) (m : Nib4) : Nat := scoreNeg16 r m + scoreNeg16 r m.swap01
def scorePerm6 (r : Nat) (m : Nib4) : Nat :=
  scorePerm2 r m + scorePerm2 r m.swap12 + scorePerm2 r m.swap01.swap12
def scoreNpn768 (r : Nat) (m : Nib4) : Nat :=
  scorePerm6 r m + scorePerm6 r m.swap23 +
  scorePerm6 r m.swap12.swap23 + scorePerm6 r m.swap01.swap12.swap23

def checkRepOrbit (r : Nat) : Nat :=
  let s := scoreNpn768 r (Nib4.ofNat r)
  if Nat.ble 1 s then
    if Nat.ble s 768 then
      if Nat.beq (768 % s) 0 then 768 / s else 0
    else 0
  else 0

def sumOrbits : List Nat → Nat → Nat
  | [], acc => acc
  | r :: rs, acc =>
    let osz := checkRepOrbit r
    if Nat.beq osz 0 then 0 else sumOrbits rs (acc + osz)

/-- Canonical NPN-4 representative of a 16-bit mask `m`: exact minimum across `allNpn768`. -/
def minList (d : Nat) : List Nat → Nat
  | [] => d
  | x :: xs => minList (Nat.min d x) xs

def canonNpn4 (m : Nat) : Nat :=
  minList 65536 (allNpn768.map (fun T => actMask16 T m))

theorem minList_le_init (d : Nat) : ∀ xs : List Nat, minList d xs ≤ d
  | [] => Nat.le_refl d
  | x :: xs => Nat.le_trans (minList_le_init _ xs) (Nat.min_le_left d x)

theorem minList_le_mem (d : Nat) : ∀ (xs : List Nat) {y : Nat}, y ∈ xs → minList d xs ≤ y
  | [], _, h => by simp at h
  | x :: xs, y, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_trans (minList_le_init _ xs) (Nat.min_le_right d y)
    · exact minList_le_mem _ xs hmem

theorem minList_mem_or_init (d : Nat) : ∀ xs : List Nat, minList d xs = d ∨ minList d xs ∈ xs
  | [] => Or.inl rfl
  | x :: xs => by
    unfold minList
    rcases minList_mem_or_init (Nat.min d x) xs with h | h
    · rw [h]
      by_cases hle : d ≤ x
      · left; exact Nat.min_eq_left hle
      · right
        have hmx : Nat.min d x = x := Nat.min_eq_right (by omega)
        rw [hmx]
        exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem x h)

theorem canonNpn4_le (m : Nat) (T : Npn4) : canonNpn4 m ≤ actMask16 T m := by
  unfold canonNpn4
  exact minList_le_mem 65536 _ (List.mem_map.mpr ⟨T, mem_allNpn768 T, rfl⟩)

theorem canonNpn4_mem_orbit (m : Nat) : ∃ T : Npn4, actMask16 T m = canonNpn4 m := by
  unfold canonNpn4
  rcases minList_mem_or_init 65536 (allNpn768.map (fun T => actMask16 T m)) with h | h
  · exfalso
    have hle := minList_le_mem 65536 (allNpn768.map (fun T => actMask16 T m))
      (List.mem_map.mpr ⟨Npn4.id, mem_allNpn768 Npn4.id, rfl⟩)
    have hlt := actMask16_lt Npn4.id m
    omega
  · rcases List.mem_map.mp h with ⟨T, _, hT⟩
    exact ⟨T, hT⟩

/-- **Headline Theorem (`canonNpn4_equiv`):**
    Every 16-bit truth table `m` is NPN-4 equivalent to `canonNpn4 m`. -/
theorem canonNpn4_equiv (m : Nat) :
    NpnEquiv (ofMask16 m) (ofMask16 (canonNpn4 m)) := by
  rcases canonNpn4_mem_orbit m with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  rw [← hT, actMask16, ofMask16_toMask16]

theorem canonNpn4_invariant (T : Npn4) (m : Nat) :
    canonNpn4 (actMask16 T m) = canonNpn4 m := by
  apply Nat.le_antisymm
  · rcases canonNpn4_mem_orbit m with ⟨U, hU⟩
    have h1 := canonNpn4_le (actMask16 T m) (U.comp T.inv)
    rw [← actMask16_comp, Npn4.comp_assoc, Npn4.comp_inv_left, Npn4.comp_id_right, hU] at h1
    exact h1
  · rcases canonNpn4_mem_orbit (actMask16 T m) with ⟨U, hU⟩
    have h1 := canonNpn4_le m (U.comp T)
    rw [actMask16_comp, hU] at h1
    exact h1

-- Connect `scoreNpn768 r (Nib4.ofNat r)` directly to `List.sum` over `allNpn768`!
private def listScore (r : Nat) (ts : List Npn4) : Nat :=
  (ts.map (fun T => scoreVal r (actMask16 T r))).sum

private theorem listScore_append (r : Nat) (a b : List Npn4) :
    listScore r (a ++ b) = listScore r a + listScore r b := by
  simp [listScore, List.map_append, List.sum_append]

private theorem scoreOne_eq {r : Nat} {x : Nib4} {T : Npn4}
    (_hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scoreOne r x = listScore r (genOut2 T) := by
  unfold scoreOne genOut2 listScore
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hx, actMask16_flipOut (actMask16_lt T r), ← actMask16_comp]

private theorem scoreNeg2_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scoreNeg2 r x = listScore r (genNeg2 T) := by
  unfold scoreNeg2 genNeg2
  rw [listScore_append, scoreOne_eq hv hx,
      scoreOne_eq (Nib4.valid_flipIn0 hv) (by rw [Nib4.toNat_flipIn0 hv, hx, ← actMask16_comp])]

private theorem scoreNeg4_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scoreNeg4 r x = listScore r (genNeg4 T) := by
  unfold scoreNeg4 genNeg4
  rw [listScore_append, scoreNeg2_eq hv hx,
      scoreNeg2_eq (Nib4.valid_flipIn1 hv) (by rw [Nib4.toNat_flipIn1 hv, hx, ← actMask16_comp])]

private theorem scoreNeg8_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scoreNeg8 r x = listScore r (genNeg8 T) := by
  unfold scoreNeg8 genNeg8
  rw [listScore_append, scoreNeg4_eq hv hx,
      scoreNeg4_eq (Nib4.valid_flipIn2 hv) (by rw [Nib4.toNat_flipIn2 hv, hx, ← actMask16_comp])]

private theorem scoreNeg16_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scoreNeg16 r x = listScore r (genNeg16 T) := by
  unfold scoreNeg16 genNeg16
  rw [listScore_append, scoreNeg8_eq hv hx,
      scoreNeg8_eq (Nib4.valid_flipIn3 hv) (by rw [Nib4.toNat_flipIn3 hv, hx, ← actMask16_comp])]

private theorem scorePerm2_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scorePerm2 r x = listScore r (genPerm2 T) := by
  unfold scorePerm2 genPerm2
  rw [listScore_append, scoreNeg16_eq hv hx,
      scoreNeg16_eq (Nib4.valid_swap01 hv) (by rw [Nib4.toNat_swap01 hv, hx, ← actMask16_comp])]

private theorem scorePerm6_eq {r : Nat} {x : Nib4} {T : Npn4}
    (hv : x.Valid) (hx : x.toNat = actMask16 T r) :
    scorePerm6 r x = listScore r (genPerm6 T) := by
  unfold scorePerm6 genPerm6
  rw [listScore_append, listScore_append, scorePerm2_eq hv hx,
      scorePerm2_eq (Nib4.valid_swap12 hv) (by rw [Nib4.toNat_swap12 hv, hx, ← actMask16_comp]),
      scorePerm2_eq (Nib4.valid_swap12 (Nib4.valid_swap01 hv))
        (by rw [Nib4.toNat_swap12 (Nib4.valid_swap01 hv), Nib4.toNat_swap01 hv, hx,
                ← actMask16_comp, ← actMask16_comp, Npn4.comp_assoc])]

theorem scoreNpn768_eq_listScore {r : Nat} (hr : r < 65536) :
    scoreNpn768 r (Nib4.ofNat r) = listScore r allNpn768 := by
  have hv := Nib4.ofNat_valid r
  have hx : (Nib4.ofNat r).toNat = actMask16 Npn4.id r := by
    rw [Nib4.toNat_ofNat hr, actMask16_id hr]
  unfold scoreNpn768 allNpn768
  rw [listScore_append, listScore_append, listScore_append]
  have h1 := scorePerm6_eq (r := r) (T := Npn4.id) hv hx
  have h2 := scorePerm6_eq (r := r) (T := npnSwap23) (Nib4.valid_swap23 hv)
    (by rw [Nib4.toNat_swap23 hv, hx, ← actMask16_comp, Npn4.comp_id_right])
  have h3 := scorePerm6_eq (r := r) (T := npnSwap23.comp npnSwap12) (Nib4.valid_swap23 (Nib4.valid_swap12 hv))
    (by rw [Nib4.toNat_swap23 (Nib4.valid_swap12 hv), Nib4.toNat_swap12 hv, hx,
            ← actMask16_comp, ← actMask16_comp, Npn4.comp_id_right])
  have h4 := scorePerm6_eq (r := r) (T := npnSwap23.comp (npnSwap12.comp npnSwap01))
    (Nib4.valid_swap23 (Nib4.valid_swap12 (Nib4.valid_swap01 hv)))
    (by rw [Nib4.toNat_swap23 (Nib4.valid_swap12 (Nib4.valid_swap01 hv)),
            Nib4.toNat_swap12 (Nib4.valid_swap01 hv), Nib4.toNat_swap01 hv, hx,
            ← actMask16_comp, ← actMask16_comp, ← actMask16_comp, Npn4.comp_id_right, Npn4.comp_assoc])
  rw [h1, h2, h3, h4]

/-! ### Pure-Lean Finite Orbit-Stabilizer & Pigeonhole Lemmas -/

private theorem length_le_of_inj {α β : Type} [DecidableEq β]
    (f : α → β) : ∀ (l₁ : List α) (l₂ : List β),
      l₁.Nodup → (∀ x ∈ l₁, f x ∈ l₂) → (∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) →
      l₁.length ≤ l₂.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hmem, hinj => by
    have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
    have hfx : f x ∈ l₂ := hmem x List.mem_cons_self
    have hsub : ∀ z ∈ xs, f z ∈ l₂.erase (f x) := by
      intro z hz
      have hne : f z ≠ f x := fun h =>
        hxnot (by have := hinj z (List.mem_cons_of_mem x hz) x List.mem_cons_self h; rwa [← this])
      exact (List.mem_erase_of_ne hne).mpr (hmem z (List.mem_cons_of_mem x hz))
    have hle := length_le_of_inj f xs (l₂.erase (f x)) hxsnd hsub
      (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    have herase : (l₂.erase (f x)).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hfx]
      have : 0 < l₂.length := List.length_pos_of_mem hfx
      omega
    simp only [List.length_cons]
    omega

private theorem length_eq_of_bij {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (f g : α → α) (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hfg : ∀ x ∈ l₁, f x ∈ l₂ ∧ g (f x) = x)
    (hgf : ∀ y ∈ l₂, g y ∈ l₁ ∧ f (g y) = y) :
    l₁.length = l₂.length := by
  apply Nat.le_antisymm
  · exact length_le_of_inj f l₁ l₂ h1 (fun x hx => (hfg x hx).1)
      (fun x hx y hy h => by rw [← (hfg x hx).2, ← (hfg y hy).2, h])
  · exact length_le_of_inj g l₂ l₁ h2 (fun y hy => (hgf y hy).1)
      (fun x hx y hy h => by rw [← (hgf x hx).2, ← (hgf y hy).2, h])

private theorem nat_beq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h
  induction a with
  | zero => rfl
  | succ n ih => exact ih

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact (h (Nat.eq_of_beq_eq_true hb)).elim

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  have ht := nat_beq_true_of_eq heq
  rw [ht] at h; cases h

private theorem nat_ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hb; omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp h
    simp only [List.filter]
    cases p x
    · exact nodup_filter p hxsnd
    · exact List.nodup_cons.mpr ⟨fun hm => hxnot (List.mem_filter.mp hm).1, nodup_filter p hxsnd⟩

private def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let r := dedupNat xs
    if x ∈ r then r else x :: r

private theorem mem_dedupNat {x : Nat} : ∀ (l : List Nat), x ∈ dedupNat l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: as => by
    unfold dedupNat
    dsimp only
    by_cases h : a ∈ dedupNat as
    · simp only [h, ite_true, List.mem_cons, mem_dedupNat as]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact (mem_dedupNat as).mp h
        · exact hx
    · simp only [h, ite_false, List.mem_cons, mem_dedupNat as]

private theorem dedupNat_nodup : ∀ (l : List Nat), (dedupNat l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    unfold dedupNat
    dsimp only
    by_cases h : a ∈ dedupNat as
    · simp only [h, ite_true]; exact dedupNat_nodup as
    · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, dedupNat_nodup as⟩

def stabList (r : Nat) : List Npn4 :=
  allNpn768.filter (fun T => Nat.beq (actMask16 T r) r)

def fiberList (r u : Nat) : List Npn4 :=
  allNpn768.filter (fun T => Nat.beq (actMask16 T r) u)

def orbList (r : Nat) : List Nat :=
  dedupNat (allNpn768.map (fun T => actMask16 T r))

theorem fiberList_length_eq_stabList {r u : Nat} (hr : r < 65536) (hu : u ∈ orbList r) :
    (fiberList r u).length = (stabList r).length := by
  have hmem : u ∈ allNpn768.map (fun T => actMask16 T r) :=
    (mem_dedupNat _).mp hu
  rcases List.mem_map.mp hmem with ⟨T₀, _, hT₀⟩
  apply length_eq_of_bij (fun V => T₀.inv.comp V) (fun S => T₀.comp S)
    (nodup_filter _ allNpn768_nodup) (nodup_filter _ allNpn768_nodup)
  · intro V hV
    have hVe : actMask16 V r = u := Nat.eq_of_beq_eq_true (List.mem_filter.mp hV).2
    refine ⟨List.mem_filter.mpr ⟨mem_allNpn768 _, ?_⟩, ?_⟩
    · apply nat_beq_true_of_eq
      rw [actMask16_comp, hVe, ← hT₀, ← actMask16_comp, Npn4.comp_inv_left, actMask16_id hr]
    · rw [← Npn4.comp_assoc, Npn4.comp_inv_right, Npn4.comp_id_left]
  · intro S hS
    have hSe : actMask16 S r = r := Nat.eq_of_beq_eq_true (List.mem_filter.mp hS).2
    refine ⟨List.mem_filter.mpr ⟨mem_allNpn768 _, ?_⟩, ?_⟩
    · apply nat_beq_true_of_eq
      rw [actMask16_comp, hSe, hT₀]
    · rw [← Npn4.comp_assoc, Npn4.comp_inv_left, Npn4.comp_id_left]

private theorem sum_filter_partition {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) :
    ∀ (us : List β), us.Nodup → (∀ x ∈ xs, f x ∈ us) →
      (us.map (fun u => (xs.filter (fun x => decide (f x = u))).length)).sum = xs.length := by
  intro us
  induction us generalizing xs with
  | nil =>
    intro _ hall
    cases xs with
    | nil => rfl
    | cons x _ => exact (List.not_mem_nil (hall x List.mem_cons_self)).elim
  | cons u rest ih =>
    intro hnd hall
    have ⟨hunot, hrestnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ l : List α,
        (l.filter (fun x => decide (f x = u))).length +
        (l.filter (fun x => !decide (f x = u))).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ihl =>
        simp only [List.filter]
        by_cases h : f a = u <;> simp [h] <;> omega
    have hmap_eq : rest.map (fun v => (xs.filter (fun x => decide (f x = v))).length) =
        rest.map (fun v => ((xs.filter (fun x => !decide (f x = u))).filter (fun x => decide (f x = v))).length) := by
      apply List.map_congr_left
      intro v hv
      have hvu : v ≠ u := fun h => hunot (h ▸ hv)
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hxv : f x = v
      · simp [hxv, hvu]
      · simp [hxv]
    rw [hmap_eq, ih (xs.filter (fun x => !decide (f x = u))) hrestnd]
    · exact hsplit xs
    · intro x hx
      rcases List.mem_filter.mp hx with ⟨hxs, hne⟩
      rcases List.mem_cons.mp (hall x hxs) with hfu | hfr
      · simp [hfu] at hne
      · exact hfr

theorem orbit_stabilizer_768 {r : Nat} (hr : r < 65536) :
    (orbList r).length * (stabList r).length = 768 := by
  have hnd : (orbList r).Nodup := dedupNat_nodup _
  have hall : ∀ T ∈ allNpn768, actMask16 T r ∈ orbList r := by
    intro T hT
    exact (mem_dedupNat _).mpr (List.mem_map.mpr ⟨T, hT, rfl⟩)
  have hpart := sum_filter_partition (fun T => actMask16 T r) allNpn768 (orbList r) hnd hall
  have heq : (orbList r).map (fun u => (allNpn768.filter (fun T => decide (actMask16 T r = u))).length) =
      (orbList r).map (fun _ => (stabList r).length) := by
    apply List.map_congr_left
    intro u hu
    have hfl : allNpn768.filter (fun T => decide (actMask16 T r = u)) = fiberList r u := by
      unfold fiberList
      apply List.filter_congr
      intro T _
      by_cases h : actMask16 T r = u
      · simp [h]
      · simp [h, nat_beq_false_of_ne h]
    rw [hfl]
    exact fiberList_length_eq_stabList hr hu
  rw [heq] at hpart
  have hconst : ∀ (l : List Nat) (k : Nat), (l.map (fun _ => k)).sum = l.length * k := by
    intro l k
    induction l with
    | nil => simp
    | cons _ rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [hconst, allNpn768_length] at hpart
  exact hpart

private theorem le_sum_of_mem_nat {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by simp at h
  | a :: as, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := le_sum_of_mem_nat hm; omega

theorem checkRepOrbit_sound {r : Nat} (hr : r < 65536) (hpos : 0 < checkRepOrbit r) :
    canonNpn4 r = r ∧ (orbList r).length = checkRepOrbit r := by
  unfold checkRepOrbit at hpos ⊢
  dsimp only at hpos ⊢
  rw [scoreNpn768_eq_listScore hr] at hpos ⊢
  split at hpos
  · rename_i hs1
    split at hpos
    · rename_i hs768
      split at hpos
      · rename_i hdvd
        have hle1 : 1 ≤ listScore r allNpn768 := Nat.le_of_ble_eq_true hs1
        have hle768 : listScore r allNpn768 ≤ 768 := Nat.le_of_ble_eq_true hs768
        have hall_ge : ∀ T ∈ allNpn768, r ≤ actMask16 T r := by
          intro T hT
          rcases Nat.lt_or_ge (actMask16 T r) r with hlt | hge
          · exfalso
            have hsc : scoreVal r (actMask16 T r) = 1000 := by
              unfold scoreVal
              have hble : Nat.ble r (actMask16 T r) = false := nat_ble_false_of_gt hlt
              simp [hble]
            have hmem : 1000 ∈ allNpn768.map (fun U => scoreVal r (actMask16 U r)) :=
              List.mem_map.mpr ⟨T, hT, hsc⟩
            have hle_sum : 1000 ≤ (allNpn768.map (fun U => scoreVal r (actMask16 U r))).sum :=
              le_sum_of_mem_nat hmem
            unfold listScore at hle768
            omega
          · exact hge
        have hcanon : canonNpn4 r = r := by
          apply Nat.le_antisymm
          · have := canonNpn4_le r Npn4.id
            rwa [actMask16_id hr] at this
          · rcases canonNpn4_mem_orbit r with ⟨T, hT⟩
            rw [← hT]
            exact hall_ge T (mem_allNpn768 T)
        have hscore_eq_stab : listScore r allNpn768 = (stabList r).length := by
          unfold listScore stabList
          have hgen : ∀ (l : List Npn4), (∀ T ∈ l, r ≤ actMask16 T r) →
              (l.map (fun T => scoreVal r (actMask16 T r))).sum =
              (l.filter (fun T => Nat.beq (actMask16 T r) r)).length := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons T rest ih =>
              intro hge
              have hTge := hge T List.mem_cons_self
              have hble : Nat.ble r (actMask16 T r) = true := Nat.ble_eq.mpr hTge
              rw [List.map_cons, List.sum_cons, List.filter_cons,
                  ih (fun U hU => hge U (List.mem_cons_of_mem T hU))]
              unfold scoreVal
              rw [hble]
              simp only [ite_true]
              cases Nat.beq (actMask16 T r) r <;> simp <;> omega
          exact hgen allNpn768 hall_ge
        have hos := orbit_stabilizer_768 hr
        have hstab_pos : 0 < (stabList r).length := by omega
        have horb_eq : (orbList r).length = 768 / (stabList r).length := by
          have : (orbList r).length * (stabList r).length / (stabList r).length = 768 / (stabList r).length :=
            congrArg (· / (stabList r).length) hos
          rwa [Nat.mul_div_cancel _ hstab_pos] at this
        simp only [hs1, hs768, hdvd, ite_true]
        exact ⟨hcanon, by rw [hscore_eq_stab]; exact horb_eq⟩
      · simp at hpos
    · simp at hpos
  · simp at hpos

/-- Pigeonhole on `{0, ..., n - 1}`: a duplicate-free list of `n` naturals `< n` contains every `m < n`. -/
private theorem mem_of_nodup_lt_length {n : Nat} {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < n) (hlen : L.length = n) :
    ∀ m < n, m ∈ L := by
  intro m hm
  exact Classical.byContradiction fun hnot => by
    have hnd' : (m :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hmem : ∀ x ∈ (m :: L), x ∈ List.range n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact List.mem_range.mpr hm
      · exact List.mem_range.mpr (hlt x hxl)
    have hle := length_le_of_inj id (m :: L) (List.range n) hnd' hmem (fun _ _ _ _ h => h)
    simp only [List.length_cons, List.length_range, hlen] at hle
    omega

/-! ### Exact 222 NPN-4 Representatives & 28 Parallel Pure-Kernel Orbit-Stabilizer Chunks -/

private def npn4Chunk_0 : List Nat := [0x0000, 0x0001, 0x0003, 0x0006, 0x0007, 0x000f, 0x0016, 0x0017]
private theorem orb_chunk_0 : sumOrbits npn4Chunk_0 0 = 690 := rfl
private def npn4Chunk_8 : List Nat := [0x0018, 0x0019, 0x001b, 0x001e, 0x001f, 0x003c, 0x003d, 0x003f]
private theorem orb_chunk_8 : sumOrbits npn4Chunk_8 0 = 2272 := rfl
private def npn4Chunk_16 : List Nat := [0x0069, 0x006b, 0x006f, 0x007e, 0x007f, 0x00ff, 0x0116, 0x0117]
private theorem orb_chunk_16 : sumOrbits npn4Chunk_16 0 = 616 := rfl
private def npn4Chunk_24 : List Nat := [0x0118, 0x0119, 0x011a, 0x011b, 0x011e, 0x011f, 0x012c, 0x012d]
private theorem orb_chunk_24 : sumOrbits npn4Chunk_24 0 = 2688 := rfl
private def npn4Chunk_32 : List Nat := [0x012f, 0x013c, 0x013d, 0x013e, 0x013f, 0x0168, 0x0169, 0x016a]
private theorem orb_chunk_32 : sumOrbits npn4Chunk_32 0 = 2560 := rfl
private def npn4Chunk_40 : List Nat := [0x016b, 0x016e, 0x016f, 0x017e, 0x017f, 0x0180, 0x0181, 0x0182]
private theorem orb_chunk_40 : sumOrbits npn4Chunk_40 0 = 1584 := rfl
private def npn4Chunk_48 : List Nat := [0x0183, 0x0186, 0x0187, 0x0189, 0x018b, 0x018f, 0x0196, 0x0197]
private theorem orb_chunk_48 : sumOrbits npn4Chunk_48 0 = 1984 := rfl
private def npn4Chunk_56 : List Nat := [0x0198, 0x0199, 0x019a, 0x019b, 0x019e, 0x019f, 0x01a8, 0x01a9]
private theorem orb_chunk_56 : sumOrbits npn4Chunk_56 0 = 3648 := rfl
private def npn4Chunk_64 : List Nat := [0x01aa, 0x01ab, 0x01ac, 0x01ad, 0x01ae, 0x01af, 0x01bc, 0x01bd]
private theorem orb_chunk_64 : sumOrbits npn4Chunk_64 0 = 4416 := rfl
private def npn4Chunk_72 : List Nat := [0x01be, 0x01bf, 0x01e8, 0x01e9, 0x01ea, 0x01eb, 0x01ee, 0x01ef]
private theorem orb_chunk_72 : sumOrbits npn4Chunk_72 0 = 2176 := rfl
private def npn4Chunk_80 : List Nat := [0x01fe, 0x033c, 0x033d, 0x033f, 0x0356, 0x0357, 0x0358, 0x0359]
private theorem orb_chunk_80 : sumOrbits npn4Chunk_80 0 = 1248 := rfl
private def npn4Chunk_88 : List Nat := [0x035a, 0x035b, 0x035e, 0x035f, 0x0368, 0x0369, 0x036a, 0x036b]
private theorem orb_chunk_88 : sumOrbits npn4Chunk_88 0 = 3648 := rfl
private def npn4Chunk_96 : List Nat := [0x036c, 0x036d, 0x036e, 0x036f, 0x037c, 0x037d, 0x037e, 0x03c0]
private theorem orb_chunk_96 : sumOrbits npn4Chunk_96 0 = 3872 := rfl
private def npn4Chunk_104 : List Nat := [0x03c1, 0x03c3, 0x03c5, 0x03c6, 0x03c7, 0x03cf, 0x03d4, 0x03d5]
private theorem orb_chunk_104 : sumOrbits npn4Chunk_104 0 = 2976 := rfl
private def npn4Chunk_112 : List Nat := [0x03d6, 0x03d7, 0x03d8, 0x03d9, 0x03db, 0x03dc, 0x03dd, 0x03de]
private theorem orb_chunk_112 : sumOrbits npn4Chunk_112 0 = 4224 := rfl
private def npn4Chunk_120 : List Nat := [0x03fc, 0x0660, 0x0661, 0x0662, 0x0663, 0x0666, 0x0667, 0x0669]
private theorem orb_chunk_120 : sumOrbits npn4Chunk_120 0 = 1176 := rfl
private def npn4Chunk_128 : List Nat := [0x066b, 0x066f, 0x0672, 0x0673, 0x0676, 0x0678, 0x0679, 0x067a]
private theorem orb_chunk_128 : sumOrbits npn4Chunk_128 0 = 2928 := rfl
private def npn4Chunk_136 : List Nat := [0x067b, 0x067e, 0x0690, 0x0691, 0x0693, 0x0696, 0x0697, 0x069f]
private theorem orb_chunk_136 : sumOrbits npn4Chunk_136 0 = 2208 := rfl
private def npn4Chunk_144 : List Nat := [0x06b0, 0x06b1, 0x06b2, 0x06b3, 0x06b4, 0x06b5, 0x06b6, 0x06b7]
private theorem orb_chunk_144 : sumOrbits npn4Chunk_144 0 = 4032 := rfl
private def npn4Chunk_152 : List Nat := [0x06b9, 0x06bd, 0x06f0, 0x06f1, 0x06f2, 0x06f6, 0x06f9, 0x0776]
private theorem orb_chunk_152 : sumOrbits npn4Chunk_152 0 = 1920 := rfl
private def npn4Chunk_160 : List Nat := [0x0778, 0x0779, 0x077a, 0x077e, 0x07b0, 0x07b1, 0x07b4, 0x07b5]
private theorem orb_chunk_160 : sumOrbits npn4Chunk_160 0 = 3072 := rfl
private def npn4Chunk_168 : List Nat := [0x07b6, 0x07bc, 0x07e0, 0x07e1, 0x07e2, 0x07e3, 0x07e6, 0x07e9]
private theorem orb_chunk_168 : sumOrbits npn4Chunk_168 0 = 2784 := rfl
private def npn4Chunk_176 : List Nat := [0x07f0, 0x07f1, 0x07f2, 0x07f8, 0x0ff0, 0x1668, 0x1669, 0x166a]
private theorem orb_chunk_176 : sumOrbits npn4Chunk_176 0 = 1148 := rfl
private def npn4Chunk_184 : List Nat := [0x166b, 0x166e, 0x167e, 0x1681, 0x1683, 0x1686, 0x1687, 0x1689]
private theorem orb_chunk_184 : sumOrbits npn4Chunk_184 0 = 1312 := rfl
private def npn4Chunk_192 : List Nat := [0x168b, 0x168e, 0x1696, 0x1697, 0x1698, 0x1699, 0x169a, 0x169b]
private theorem orb_chunk_192 : sumOrbits npn4Chunk_192 0 = 2688 := rfl
private def npn4Chunk_200 : List Nat := [0x169e, 0x16a9, 0x16ac, 0x16ad, 0x16bc, 0x16e9, 0x177e, 0x178e]
private theorem orb_chunk_200 : sumOrbits npn4Chunk_200 0 = 1728 := rfl
private def npn4Chunk_208 : List Nat := [0x1796, 0x1798, 0x179a, 0x17ac, 0x17e8, 0x18e7, 0x19e1, 0x19e3]
private theorem orb_chunk_208 : sumOrbits npn4Chunk_208 0 = 1568 := rfl
private def npn4Chunk_216 : List Nat := [0x19e6, 0x1bd8, 0x1be4, 0x1ee1, 0x3cc3, 0x6996]
private theorem orb_chunk_216 : sumOrbits npn4Chunk_216 0 = 370 := rfl

/-- The 28 chunks partitioning all 222 canonical NPN-4 representatives. -/
private def npn4Chunks : List (List Nat) := [
  npn4Chunk_0, npn4Chunk_8, npn4Chunk_16, npn4Chunk_24, npn4Chunk_32,
  npn4Chunk_40, npn4Chunk_48, npn4Chunk_56, npn4Chunk_64, npn4Chunk_72,
  npn4Chunk_80, npn4Chunk_88, npn4Chunk_96, npn4Chunk_104, npn4Chunk_112,
  npn4Chunk_120, npn4Chunk_128, npn4Chunk_136, npn4Chunk_144, npn4Chunk_152,
  npn4Chunk_160, npn4Chunk_168, npn4Chunk_176, npn4Chunk_184, npn4Chunk_192,
  npn4Chunk_200, npn4Chunk_208, npn4Chunk_216
]

/-- The exact 222 canonical NPN-4 representatives (strictly increasing, `< 65536`). -/
def npn4Reps : List Nat := npn4Chunks.flatten

/-- Check that every element of a chunk satisfies `lo ≤ x < 65536` and is strictly increasing,
    returning `some (last + 1)` on success. -/
private def checkSortedChunk (lo : Nat) : List Nat → Option Nat
  | [] => some lo
  | x :: xs =>
    if Nat.ble lo x && Nat.blt x 65536 then checkSortedChunk (x + 1) xs else none

private def checkSortedChunks (lo : Nat) : List (List Nat) → Bool
  | [] => true
  | c :: cs =>
    match checkSortedChunk lo c with
    | none => false
    | some lo' => checkSortedChunks lo' cs

private theorem checkSortedChunk_sound :
    ∀ (xs : List Nat) (lo hi : Nat),
      checkSortedChunk lo xs = some hi →
      xs.Nodup ∧ (∀ x ∈ xs, lo ≤ x ∧ x < 65536) ∧ (∀ x ∈ xs, x < hi) ∧ lo ≤ hi
  | [], lo, hi, h => by
    simp only [checkSortedChunk, Option.some.injEq] at h
    subst h
    exact ⟨List.nodup_nil, fun _ hm => by simp at hm, fun _ hm => by simp at hm, Nat.le_refl lo⟩
  | x :: xs, lo, hi, h => by
    unfold checkSortedChunk at h
    cases hcond : (Nat.ble lo x && Nat.blt x 65536)
    · simp [hcond] at h
    · simp only [hcond, ite_true] at h
      have hparts := Bool.and_eq_true _ _ |>.mp hcond
      have hlo : lo ≤ x := Nat.le_of_ble_eq_true hparts.1
      have hlt : x < 65536 := Nat.blt_eq.mp hparts.2
      rcases checkSortedChunk_sound xs (x + 1) hi h with ⟨hnd, hbounds, hhi, hle⟩
      have hxnot : x ∉ xs := fun hm => by have := (hbounds x hm).1; omega
      refine ⟨List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_, ?_, by omega⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact ⟨hlo, hlt⟩
        · have hz' := hbounds z hzs; exact ⟨by omega, hz'.2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · omega
        · exact hhi z hzs

private theorem checkSortedChunks_sound :
    ∀ (cs : List (List Nat)) (lo : Nat),
      checkSortedChunks lo cs = true →
      cs.flatten.Nodup ∧ (∀ x ∈ cs.flatten, lo ≤ x ∧ x < 65536)
  | [], _, _ => ⟨List.nodup_nil, fun _ hm => by simp at hm⟩
  | c :: cs, lo, h => by
    unfold checkSortedChunks at h
    cases hc : checkSortedChunk lo c with
    | none => simp [hc] at h
    | some lo' =>
      simp only [hc] at h
      rcases checkSortedChunk_sound c lo lo' hc with ⟨hcnd, hcbounds, hchi, hle⟩
      rcases checkSortedChunks_sound cs lo' h with ⟨hcsnd, hcsbounds⟩
      simp only [List.flatten_cons]
      refine ⟨nodup_append_disjoint hcnd hcsnd ?_, ?_⟩
      · intro x hxc hxcs
        have h1 := hchi x hxc
        have h2 := (hcsbounds x hxcs).1
        omega
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hcbounds x h1
        · have hb := hcsbounds x h2; exact ⟨by omega, hb.2⟩

private theorem npn4Chunks_sorted_check : checkSortedChunks 0 npn4Chunks = true := rfl

theorem npn4Reps_length : npn4Reps.length = 222 := by
  unfold npn4Reps
  rw [List.length_flatten]
  rfl

theorem npn4Reps_nodup : npn4Reps.Nodup :=
  (checkSortedChunks_sound npn4Chunks 0 npn4Chunks_sorted_check).1

theorem npn4Reps_lt65536 : ∀ r ∈ npn4Reps, r < 65536 :=
  fun r hr => ((checkSortedChunks_sound npn4Chunks 0 npn4Chunks_sorted_check).2 r hr).2

private theorem sumOrbits_spec :
    ∀ (xs : List Nat) (acc : Nat),
      0 < sumOrbits xs acc →
      (∀ r ∈ xs, 0 < checkRepOrbit r) ∧
      sumOrbits xs acc = acc + (xs.map checkRepOrbit).sum
  | [], acc, _ => ⟨fun _ h => by simp at h, by simp [sumOrbits]⟩
  | r :: rs, acc, hpos => by
    unfold sumOrbits at hpos ⊢
    dsimp only at hpos ⊢
    cases hbeq : Nat.beq (checkRepOrbit r) 0
    · simp only [hbeq, Bool.false_eq_true, ite_false] at hpos ⊢
      have hrpos : 0 < checkRepOrbit r := by
        have hne : checkRepOrbit r ≠ 0 := nat_ne_of_beq_false hbeq
        omega
      rcases sumOrbits_spec rs (acc + checkRepOrbit r) hpos with ⟨hrest, hsum⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxr
        · exact hrpos
        · exact hrest x hxr
      · simp only [List.map_cons, List.sum_cons]
        omega
    · simp [hbeq] at hpos

private theorem chunk_spec {xs : List Nat} {s : Nat} (hs : 0 < s) (h : sumOrbits xs 0 = s) :
    (∀ r ∈ xs, 0 < checkRepOrbit r) ∧ (xs.map checkRepOrbit).sum = s := by
  have hpos : 0 < sumOrbits xs 0 := by omega
  rcases sumOrbits_spec xs 0 hpos with ⟨hall, hsum⟩
  rw [h, Nat.zero_add] at hsum
  exact ⟨hall, hsum.symm⟩

private theorem all_222_orbits_sum_65536 :
    (∀ r ∈ npn4Reps, 0 < checkRepOrbit r) ∧ (npn4Reps.map checkRepOrbit).sum = 65536 := by
  have c0 := chunk_spec (by omega) orb_chunk_0
  have c8 := chunk_spec (by omega) orb_chunk_8
  have c16 := chunk_spec (by omega) orb_chunk_16
  have c24 := chunk_spec (by omega) orb_chunk_24
  have c32 := chunk_spec (by omega) orb_chunk_32
  have c40 := chunk_spec (by omega) orb_chunk_40
  have c48 := chunk_spec (by omega) orb_chunk_48
  have c56 := chunk_spec (by omega) orb_chunk_56
  have c64 := chunk_spec (by omega) orb_chunk_64
  have c72 := chunk_spec (by omega) orb_chunk_72
  have c80 := chunk_spec (by omega) orb_chunk_80
  have c88 := chunk_spec (by omega) orb_chunk_88
  have c96 := chunk_spec (by omega) orb_chunk_96
  have c104 := chunk_spec (by omega) orb_chunk_104
  have c112 := chunk_spec (by omega) orb_chunk_112
  have c120 := chunk_spec (by omega) orb_chunk_120
  have c128 := chunk_spec (by omega) orb_chunk_128
  have c136 := chunk_spec (by omega) orb_chunk_136
  have c144 := chunk_spec (by omega) orb_chunk_144
  have c152 := chunk_spec (by omega) orb_chunk_152
  have c160 := chunk_spec (by omega) orb_chunk_160
  have c168 := chunk_spec (by omega) orb_chunk_168
  have c176 := chunk_spec (by omega) orb_chunk_176
  have c184 := chunk_spec (by omega) orb_chunk_184
  have c192 := chunk_spec (by omega) orb_chunk_192
  have c200 := chunk_spec (by omega) orb_chunk_200
  have c208 := chunk_spec (by omega) orb_chunk_208
  have c216 := chunk_spec (by omega) orb_chunk_216
  constructor
  · intro r hr
    rcases List.mem_flatten.mp hr with ⟨ch, hch, hrch⟩
    unfold npn4Chunks at hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0.1 r hrch
    · exact c8.1 r hrch
    · exact c16.1 r hrch
    · exact c24.1 r hrch
    · exact c32.1 r hrch
    · exact c40.1 r hrch
    · exact c48.1 r hrch
    · exact c56.1 r hrch
    · exact c64.1 r hrch
    · exact c72.1 r hrch
    · exact c80.1 r hrch
    · exact c88.1 r hrch
    · exact c96.1 r hrch
    · exact c104.1 r hrch
    · exact c112.1 r hrch
    · exact c120.1 r hrch
    · exact c128.1 r hrch
    · exact c136.1 r hrch
    · exact c144.1 r hrch
    · exact c152.1 r hrch
    · exact c160.1 r hrch
    · exact c168.1 r hrch
    · exact c176.1 r hrch
    · exact c184.1 r hrch
    · exact c192.1 r hrch
    · exact c200.1 r hrch
    · exact c208.1 r hrch
    · exact c216.1 r hrch
  · unfold npn4Reps npn4Chunks
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append,
      c0.2, c8.2, c16.2, c24.2, c32.2, c40.2, c48.2, c56.2, c64.2, c72.2,
      c80.2, c88.2, c96.2, c104.2, c112.2, c120.2, c128.2, c136.2, c144.2, c152.2,
      c160.2, c168.2, c176.2, c184.2, c192.2, c200.2, c208.2, c216.2]

theorem npn4Reps_canon {r : Nat} (hr : r ∈ npn4Reps) : canonNpn4 r = r :=
  (checkRepOrbit_sound (npn4Reps_lt65536 r hr) (all_222_orbits_sum_65536.1 r hr)).1

theorem canonNpn4_mem_npn4Reps {m : Nat} (hm : m < 65536) : canonNpn4 m ∈ npn4Reps := by
  let U : List Nat := npn4Reps.flatMap orbList
  have hU_nd : U.Nodup := by
    have hgen : ∀ rs : List Nat, rs.Nodup → (∀ r ∈ rs, canonNpn4 r = r) → (rs.flatMap orbList).Nodup := by
      intro rs
      induction rs with
      | nil => intro _ _; exact List.nodup_nil
      | cons r rest ih =>
        intro hnd hcan
        have ⟨hrnot, hrestnd⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]
        apply nodup_append_disjoint (dedupNat_nodup _)
          (ih hrestnd (fun x hx => hcan x (List.mem_cons_of_mem r hx)))
        intro u hu1 hu2
        rcases List.mem_map.mp ((mem_dedupNat _).mp hu1) with ⟨T1, _, hT1⟩
        rcases List.mem_flatMap.mp hu2 with ⟨q, hq, huq⟩
        rcases List.mem_map.mp ((mem_dedupNat _).mp huq) with ⟨T2, _, hT2⟩
        have hc1 : canonNpn4 u = r := by
          rw [← hT1, canonNpn4_invariant, hcan r List.mem_cons_self]
        have hc2 : canonNpn4 u = q := by
          rw [← hT2, canonNpn4_invariant, hcan q (List.mem_cons_of_mem r hq)]
        rw [hc1] at hc2
        exact hrnot (hc2 ▸ hq)
    exact hgen npn4Reps npn4Reps_nodup (fun r hr => npn4Reps_canon hr)
  have hU_lt : ∀ x ∈ U, x < 65536 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨r, _, hxr⟩
    rcases List.mem_map.mp ((mem_dedupNat _).mp hxr) with ⟨T, _, rfl⟩
    exact actMask16_lt T r
  have hU_len : U.length = 65536 := by
    have hfl : ∀ rs : List Nat, (rs.flatMap orbList).length = (rs.map (fun r => (orbList r).length)).sum := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rest ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [hfl]
    have hmap : npn4Reps.map (fun r => (orbList r).length) = npn4Reps.map checkRepOrbit := by
      apply List.map_congr_left
      intro r hr
      exact (checkRepOrbit_sound (npn4Reps_lt65536 r hr) (all_222_orbits_sum_65536.1 r hr)).2
    rw [hmap]
    exact all_222_orbits_sum_65536.2
  have hmU : m ∈ U := mem_of_nodup_lt_length hU_nd hU_lt hU_len m hm
  rcases List.mem_flatMap.mp hmU with ⟨r, hr, hmr⟩
  rcases List.mem_map.mp ((mem_dedupNat _).mp hmr) with ⟨T, _, hT⟩
  have hcm : canonNpn4 m = r := by
    rw [← hT, canonNpn4_invariant, npn4Reps_canon hr]
  rwa [hcm]

/-- **Headline Theorem (`canonNpn4_count_222`):**
    The canonicalization map `canonNpn4` maps all 65,536 4-input Boolean truth tables
    surjectively onto the exact 222 distinct canonical NPN-4 representatives `npn4Reps`. -/
theorem canonNpn4_count_222 :
    npn4Reps.length = 222 ∧
    npn4Reps.Nodup ∧
    (∀ r ∈ npn4Reps, r < 65536 ∧ canonNpn4 r = r) ∧
    (∀ m < 65536, canonNpn4 m ∈ npn4Reps) :=
  ⟨npn4Reps_length, npn4Reps_nodup,
   fun r hr => ⟨npn4Reps_lt65536 r hr, npn4Reps_canon hr⟩,
   fun _ hm => canonNpn4_mem_npn4Reps hm⟩

/-! ============================================================================
    SECTION 5: Pure-Kernel `rfl` Certification of Minimal AIG DAG Witnesses
               for ALL 222 NPN-4 Equivalence Classes (incl. Parity-4 = 9)
    ============================================================================ -/

/-- Computable verifier checking that `c` is a well-formed AIG DAG of size `≤ s`
    whose 16-bit packed truth table equals `tt`. -/
def checkAigWitness (tt s : Nat) (c : AigCircuit) : Bool :=
  c.isWellFormed && decide (c.gates.length ≤ s) && (evalAigMask16 c == tt)

theorem checkAigWitness_sound {tt s : Nat} {c : AigCircuit}
    (h : checkAigWitness tt s c = true) :
    AigUB (ofMask16 tt) s := by
  unfold checkAigWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨c, (AigCircuit.isWellFormed_iff c).mp h.1.1, h.1.2, ?_⟩
  rw [← h.2, evalAigMask16_sound]

/-- Computable chunk verifier confirming every `(tt, s, c)` entry in a chunk
    is a valid `s`-gate AIG DAG witness for `tt`. -/
def checkWitnessChunk (ch : List (Nat × Nat × AigCircuit)) : Bool :=
  ch.all fun e => checkAigWitness e.1 e.2.1 e.2.2

private theorem checkWitnessChunk_sound {ch : List (Nat × Nat × AigCircuit)}
    (h : checkWitnessChunk ch = true) :
    ∀ e ∈ ch, AigUB (ofMask16 e.1) e.2.1 := by
  intro e he
  exact checkAigWitness_sound (List.all_eq_true.mp h e he)

private def witChunk_0 : List (Nat × Nat × AigCircuit) := [
  (0x0000, 0, { gates := [], out := .const false }),
  (0x0001, 3, { gates := [⟨2, 3, true, true⟩, ⟨1, 4, true, false⟩, ⟨0, 5, true, false⟩], out := .wire 6 false }),
  (0x0003, 2, { gates := [⟨1, 3, true, true⟩, ⟨2, 4, true, false⟩], out := .wire 5 false }),
  (0x0006, 5, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨4, 5, true, true⟩, ⟨3, 6, true, true⟩, ⟨2, 7, true, false⟩], out := .wire 8 false }),
  (0x0007, 3, { gates := [⟨0, 1, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, false⟩], out := .wire 6 false }),
  (0x000f, 1, { gates := [⟨2, 3, true, true⟩], out := .wire 4 false }),
  (0x0016, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨2, 5, false, false⟩, ⟨5, 6, true, false⟩, ⟨7, 8, true, true⟩, ⟨3, 9, true, true⟩], out := .wire 10 false }),
  (0x0017, 5, { gates := [⟨0, 2, false, false⟩, ⟨0, 2, true, true⟩, ⟨1, 5, false, true⟩, ⟨4, 6, true, true⟩, ⟨3, 7, true, false⟩], out := .wire 8 false })
]
private theorem wit_ok_0 : checkWitnessChunk witChunk_0 = true := rfl
private theorem wit_reps_0 : witChunk_0.map Prod.fst = npn4Chunk_0 := rfl

private def witChunk_8 : List (Nat × Nat × AigCircuit) := [
  (0x0018, 6, { gates := [⟨0, 1, false, true⟩, ⟨0, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨4, 5, true, true⟩, ⟨6, 7, true, false⟩, ⟨3, 8, true, false⟩], out := .wire 9 false }),
  (0x0019, 5, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, false⟩, ⟨5, 6, true, true⟩, ⟨3, 7, true, true⟩], out := .wire 8 false }),
  (0x001b, 4, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, false⟩, ⟨4, 5, true, true⟩, ⟨3, 6, true, false⟩], out := .wire 7 false }),
  (0x001e, 5, { gates := [⟨0, 1, true, true⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨5, 6, true, true⟩, ⟨3, 7, true, true⟩], out := .wire 8 false }),
  (0x001f, 3, { gates := [⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨3, 5, true, true⟩], out := .wire 6 false }),
  (0x003c, 4, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨5, 6, true, false⟩], out := .wire 7 false }),
  (0x003d, 5, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 5, false, false⟩, ⟨3, 6, true, true⟩, ⟨4, 7, true, false⟩], out := .wire 8 false }),
  (0x003f, 2, { gates := [⟨1, 2, false, false⟩, ⟨3, 4, true, true⟩], out := .wire 5 false })
]
private theorem wit_ok_8 : checkWitnessChunk witChunk_8 = true := rfl
private theorem wit_reps_8 : witChunk_8.map Prod.fst = npn4Chunk_8 := rfl

private def witChunk_16 : List (Nat × Nat × AigCircuit) := [
  (0x0069, 7, { gates := [⟨1, 2, false, true⟩, ⟨1, 2, true, false⟩, ⟨4, 5, true, true⟩, ⟨0, 6, false, false⟩, ⟨0, 6, true, true⟩, ⟨3, 7, true, true⟩, ⟨8, 9, true, false⟩], out := .wire 10 false }),
  (0x006b, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 4, false, true⟩, ⟨5, 6, false, true⟩, ⟨5, 6, true, false⟩, ⟨3, 7, true, true⟩, ⟨8, 9, true, false⟩], out := .wire 10 false }),
  (0x006f, 5, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 5, true, true⟩, ⟨2, 6, false, true⟩, ⟨3, 7, true, true⟩], out := .wire 8 false }),
  (0x007e, 6, { gates := [⟨0, 2, false, false⟩, ⟨0, 2, true, true⟩, ⟨1, 4, false, false⟩, ⟨1, 5, true, false⟩, ⟨6, 7, true, true⟩, ⟨3, 8, true, false⟩], out := .wire 9 false }),
  (0x007f, 3, { gates := [⟨0, 2, false, false⟩, ⟨1, 4, false, false⟩, ⟨3, 5, true, true⟩], out := .wire 6 false }),
  (0x00ff, 0, { gates := [], out := .wire 3 true }),
  (0x0116, 9, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 3, false, false⟩, ⟨2, 5, true, true⟩, ⟨3, 7, true, false⟩, ⟨4, 8, true, false⟩, ⟨6, 8, true, true⟩, ⟨4, 10, false, false⟩, ⟨9, 11, true, true⟩], out := .wire 12 true }),
  (0x0117, 7, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨1, 5, false, true⟩, ⟨1, 5, true, false⟩, ⟨6, 8, true, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false })
]
private theorem wit_ok_16 : checkWitnessChunk witChunk_16 = true := rfl
private theorem wit_reps_16 : witChunk_16.map Prod.fst = npn4Chunk_16 := rfl

private def witChunk_24 : List (Nat × Nat × AigCircuit) := [
  (0x0118, 8, { gates := [⟨2, 3, true, true⟩, ⟨2, 3, false, false⟩, ⟨1, 4, true, true⟩, ⟨1, 4, false, false⟩, ⟨0, 5, true, true⟩, ⟨6, 8, false, false⟩, ⟨7, 8, false, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x0119, 7, { gates := [⟨0, 1, true, true⟩, ⟨1, 2, true, true⟩, ⟨0, 5, false, true⟩, ⟨3, 5, false, true⟩, ⟨2, 6, true, false⟩, ⟨4, 8, true, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x011a, 7, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨0, 5, false, false⟩, ⟨1, 5, true, true⟩, ⟨6, 8, false, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x011b, 6, { gates := [⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 6, false, false⟩, ⟨4, 7, true, true⟩, ⟨5, 8, true, true⟩], out := .wire 9 false }),
  (0x011e, 7, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨1, 6, true, false⟩, ⟨5, 7, false, false⟩, ⟨5, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x011f, 5, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨1, 6, true, false⟩, ⟨5, 7, true, true⟩], out := .wire 8 true }),
  (0x012c, 8, { gates := [⟨0, 2, true, false⟩, ⟨0, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨1, 6, false, true⟩, ⟨1, 6, true, false⟩, ⟨7, 8, true, true⟩, ⟨5, 9, true, false⟩, ⟨4, 10, true, false⟩], out := .wire 11 false }),
  (0x012d, 7, { gates := [⟨0, 1, true, true⟩, ⟨1, 3, false, true⟩, ⟨2, 3, false, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, true, true⟩, ⟨6, 7, false, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true })
]
private theorem wit_ok_24 : checkWitnessChunk witChunk_24 = true := rfl
private theorem wit_reps_24 : witChunk_24.map Prod.fst = npn4Chunk_24 := rfl

private def witChunk_32 : List (Nat × Nat × AigCircuit) := [
  (0x012f, 5, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨3, 5, false, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 false }),
  (0x013c, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨0, 6, true, true⟩, ⟨5, 6, true, false⟩, ⟨5, 7, false, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x013d, 6, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨0, 5, true, false⟩, ⟨5, 6, true, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 true }),
  (0x013e, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 5, true, false⟩, ⟨3, 6, false, false⟩, ⟨4, 6, true, true⟩, ⟨3, 8, true, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x013f, 5, { gates := [⟨0, 1, true, true⟩, ⟨1, 2, false, false⟩, ⟨2, 4, true, false⟩, ⟨3, 6, false, true⟩, ⟨5, 7, true, true⟩], out := .wire 8 false }),
  (0x0168, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, true, true⟩, ⟨3, 5, false, true⟩, ⟨2, 6, true, true⟩, ⟨5, 6, true, false⟩, ⟨2, 9, false, false⟩, ⟨8, 10, true, true⟩, ⟨7, 11, true, true⟩], out := .wire 12 false }),
  (0x0169, 8, { gates := [⟨1, 0, true, false⟩, ⟨0, 3, false, true⟩, ⟨1, 5, false, true⟩, ⟨4, 6, true, true⟩, ⟨2, 7, true, false⟩, ⟨3, 7, true, true⟩, ⟨2, 9, false, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x016a, 8, { gates := [⟨1, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨3, 4, false, true⟩, ⟨3, 5, true, true⟩, ⟨0, 7, false, false⟩, ⟨0, 7, true, true⟩, ⟨8, 9, true, true⟩, ⟨6, 10, true, true⟩], out := .wire 11 false })
]
private theorem wit_ok_32 : checkWitnessChunk witChunk_32 = true := rfl
private theorem wit_reps_32 : witChunk_32.map Prod.fst = npn4Chunk_32 := rfl

private def witChunk_40 : List (Nat × Nat × AigCircuit) := [
  (0x016b, 8, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, false⟩, ⟨0, 4, true, true⟩, ⟨6, 7, true, true⟩, ⟨3, 8, false, false⟩, ⟨5, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x016e, 8, { gates := [⟨1, 0, true, false⟩, ⟨0, 2, false, false⟩, ⟨2, 3, true, false⟩, ⟨1, 5, false, true⟩, ⟨4, 7, true, true⟩, ⟨3, 8, false, true⟩, ⟨6, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x016f, 6, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 5, false, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, false, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 false }),
  (0x017e, 8, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 4, true, false⟩, ⟨2, 5, false, false⟩, ⟨3, 6, false, true⟩, ⟨3, 6, true, false⟩, ⟨7, 9, true, true⟩, ⟨8, 10, true, false⟩], out := .wire 11 false }),
  (0x017f, 6, { gates := [⟨0, 2, false, false⟩, ⟨0, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨3, 5, false, true⟩, ⟨1, 6, false, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 false }),
  (0x0180, 7, { gates := [⟨1, 2, true, true⟩, ⟨1, 3, false, true⟩, ⟨3, 4, false, false⟩, ⟨2, 5, false, false⟩, ⟨0, 6, true, true⟩, ⟨0, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x0181, 6, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, true⟩, ⟨1, 3, false, true⟩, ⟨2, 6, false, true⟩, ⟨4, 7, true, true⟩, ⟨5, 8, true, false⟩], out := .wire 9 false }),
  (0x0182, 8, { gates := [⟨0, 3, false, false⟩, ⟨0, 3, true, true⟩, ⟨3, 1, true, false⟩, ⟨1, 2, true, true⟩, ⟨2, 6, false, false⟩, ⟨7, 8, true, true⟩, ⟨4, 9, true, true⟩, ⟨5, 10, true, false⟩], out := .wire 11 false })
]
private theorem wit_ok_40 : checkWitnessChunk witChunk_40 = true := rfl
private theorem wit_reps_40 : witChunk_40.map Prod.fst = npn4Chunk_40 := rfl

private def witChunk_48 : List (Nat × Nat × AigCircuit) := [
  (0x0183, 6, { gates := [⟨0, 1, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 3, false, false⟩, ⟨2, 4, false, false⟩, ⟨5, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 false }),
  (0x0186, 9, { gates := [⟨2, 3, false, false⟩, ⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 5, true, true⟩, ⟨3, 6, true, true⟩, ⟨4, 7, true, true⟩, ⟨8, 9, false, true⟩, ⟨8, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x0187, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨2, 4, true, false⟩, ⟨3, 5, false, true⟩, ⟨6, 8, true, true⟩, ⟨7, 9, true, false⟩], out := .wire 10 false }),
  (0x0189, 5, { gates := [⟨0, 1, false, true⟩, ⟨1, 2, true, true⟩, ⟨0, 3, false, true⟩, ⟨5, 6, true, true⟩, ⟨4, 7, true, true⟩], out := .wire 8 false }),
  (0x018b, 5, { gates := [⟨0, 1, true, false⟩, ⟨1, 2, true, false⟩, ⟨0, 3, false, false⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, false⟩], out := .wire 8 false }),
  (0x018f, 5, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨3, 5, false, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 false }),
  (0x0196, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 5, false, true⟩, ⟨4, 5, true, true⟩, ⟨3, 7, true, true⟩, ⟨2, 8, false, false⟩, ⟨2, 8, true, true⟩, ⟨9, 10, true, true⟩, ⟨6, 11, true, true⟩], out := .wire 12 false }),
  (0x0197, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨2, 4, true, false⟩, ⟨3, 5, true, false⟩, ⟨3, 7, true, true⟩, ⟨6, 8, false, true⟩, ⟨5, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false })
]
private theorem wit_ok_48 : checkWitnessChunk witChunk_48 = true := rfl
private theorem wit_reps_48 : witChunk_48.map Prod.fst = npn4Chunk_48 := rfl

private def witChunk_56 : List (Nat × Nat × AigCircuit) := [
  (0x0198, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, true⟩, ⟨3, 6, true, false⟩, ⟨7, 8, true, true⟩, ⟨9, 10, true, false⟩], out := .wire 11 false }),
  (0x0199, 6, { gates := [⟨0, 1, true, true⟩, ⟨1, 3, false, true⟩, ⟨2, 3, false, false⟩, ⟨0, 5, false, false⟩, ⟨4, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 false }),
  (0x019a, 8, { gates := [⟨1, 2, true, false⟩, ⟨0, 4, false, false⟩, ⟨0, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨1, 6, true, false⟩, ⟨6, 7, false, false⟩, ⟨7, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x019b, 7, { gates := [⟨1, 2, true, false⟩, ⟨0, 4, false, false⟩, ⟨0, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨1, 6, false, false⟩, ⟨6, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x019e, 9, { gates := [⟨0, 1, false, false⟩, ⟨2, 4, false, true⟩, ⟨3, 5, false, false⟩, ⟨3, 5, true, true⟩, ⟨0, 6, true, true⟩, ⟨1, 8, true, false⟩, ⟨7, 9, false, false⟩, ⟨7, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x019f, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 4, false, true⟩, ⟨5, 6, false, true⟩, ⟨3, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x01a8, 6, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, false, false⟩, ⟨0, 4, true, true⟩, ⟨3, 4, true, false⟩, ⟨5, 6, true, true⟩, ⟨7, 8, true, false⟩], out := .wire 9 false }),
  (0x01a9, 5, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, false, true⟩, ⟨0, 4, false, false⟩, ⟨4, 5, true, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 false })
]
private theorem wit_ok_56 : checkWitnessChunk witChunk_56 = true := rfl
private theorem wit_reps_56 : witChunk_56.map Prod.fst = npn4Chunk_56 := rfl

private def witChunk_64 : List (Nat × Nat × AigCircuit) := [
  (0x01aa, 5, { gates := [⟨0, 1, true, true⟩, ⟨0, 3, false, true⟩, ⟨3, 4, false, false⟩, ⟨2, 6, true, false⟩, ⟨5, 7, true, true⟩], out := .wire 8 true }),
  (0x01ab, 4, { gates := [⟨0, 1, true, true⟩, ⟨0, 3, false, true⟩, ⟨2, 4, true, false⟩, ⟨5, 6, true, true⟩], out := .wire 7 true }),
  (0x01ac, 7, { gates := [⟨1, 2, true, true⟩, ⟨2, 3, true, true⟩, ⟨3, 4, true, true⟩, ⟨0, 5, true, true⟩, ⟨4, 7, false, false⟩, ⟨6, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x01ad, 6, { gates := [⟨0, 2, true, false⟩, ⟨1, 2, true, true⟩, ⟨0, 5, true, false⟩, ⟨4, 5, true, true⟩, ⟨3, 7, true, false⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x01ae, 6, { gates := [⟨1, 2, false, true⟩, ⟨2, 3, true, false⟩, ⟨0, 4, true, true⟩, ⟨3, 6, true, true⟩, ⟨5, 6, false, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 true }),
  (0x01af, 4, { gates := [⟨0, 1, true, true⟩, ⟨0, 2, true, false⟩, ⟨3, 4, false, true⟩, ⟨5, 6, true, true⟩], out := .wire 7 false }),
  (0x01bc, 8, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨0, 6, true, true⟩, ⟨5, 7, false, false⟩, ⟨5, 7, true, true⟩, ⟨3, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x01bd, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, true, true⟩, ⟨0, 5, false, true⟩, ⟨3, 5, false, true⟩, ⟨6, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false })
]
private theorem wit_ok_64 : checkWitnessChunk witChunk_64 = true := rfl
private theorem wit_reps_64 : witChunk_64.map Prod.fst = npn4Chunk_64 := rfl

private def witChunk_72 : List (Nat × Nat × AigCircuit) := [
  (0x01be, 8, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨4, 5, true, true⟩, ⟨0, 6, true, true⟩, ⟨2, 7, true, false⟩, ⟨3, 7, true, false⟩, ⟨3, 8, false, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x01bf, 6, { gates := [⟨0, 1, true, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, true, true⟩, ⟨3, 5, false, true⟩, ⟨2, 6, false, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 false }),
  (0x01e8, 8, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨3, 2, false, true⟩, ⟨2, 5, true, true⟩, ⟨4, 6, false, false⟩, ⟨3, 7, true, true⟩, ⟨4, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x01e9, 7, { gates := [⟨0, 2, false, false⟩, ⟨0, 2, true, true⟩, ⟨1, 4, true, true⟩, ⟨1, 5, true, false⟩, ⟨3, 6, true, true⟩, ⟨5, 8, true, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x01ea, 7, { gates := [⟨1, 2, false, false⟩, ⟨2, 3, true, false⟩, ⟨0, 4, true, true⟩, ⟨1, 5, true, false⟩, ⟨3, 6, true, true⟩, ⟨6, 7, false, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x01eb, 6, { gates := [⟨0, 1, true, true⟩, ⟨0, 2, true, true⟩, ⟨3, 5, true, true⟩, ⟨4, 5, false, true⟩, ⟨4, 6, true, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 false }),
  (0x01ee, 5, { gates := [⟨0, 1, true, true⟩, ⟨2, 3, true, false⟩, ⟨3, 4, true, true⟩, ⟨4, 5, false, false⟩, ⟨6, 7, true, true⟩], out := .wire 8 true }),
  (0x01ef, 4, { gates := [⟨0, 1, true, true⟩, ⟨2, 4, true, false⟩, ⟨3, 4, true, true⟩, ⟨5, 6, true, true⟩], out := .wire 7 true })
]
private theorem wit_ok_72 : checkWitnessChunk witChunk_72 = true := rfl
private theorem wit_reps_72 : witChunk_72.map Prod.fst = npn4Chunk_72 := rfl

private def witChunk_80 : List (Nat × Nat × AigCircuit) := [
  (0x01fe, 5, { gates := [⟨0, 1, true, true⟩, ⟨2, 4, true, false⟩, ⟨3, 5, false, false⟩, ⟨3, 5, true, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 true }),
  (0x033c, 6, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨1, 5, false, true⟩, ⟨4, 5, true, true⟩, ⟨1, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 false }),
  (0x033d, 7, { gates := [⟨0, 2, false, true⟩, ⟨1, 3, false, false⟩, ⟨1, 3, true, true⟩, ⟨4, 6, true, false⟩, ⟨5, 6, true, true⟩, ⟨2, 8, true, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x033f, 4, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨1, 5, false, true⟩, ⟨4, 6, true, true⟩], out := .wire 7 false }),
  (0x0356, 5, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, true, true⟩, ⟨4, 5, false, false⟩, ⟨4, 5, true, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 false }),
  (0x0357, 3, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, true, true⟩, ⟨4, 5, true, true⟩], out := .wire 6 true }),
  (0x0358, 7, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, true, true⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, true⟩, ⟨6, 7, false, true⟩, ⟨6, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x0359, 7, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, false, true⟩, ⟨2, 3, false, true⟩, ⟨4, 6, true, true⟩, ⟨5, 7, false, false⟩, ⟨5, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true })
]
private theorem wit_ok_80 : checkWitnessChunk witChunk_80 = true := rfl
private theorem wit_reps_80 : witChunk_80.map Prod.fst = npn4Chunk_80 := rfl

private def witChunk_88 : List (Nat × Nat × AigCircuit) := [
  (0x035a, 6, { gates := [⟨0, 3, true, true⟩, ⟨1, 3, false, false⟩, ⟨2, 5, true, true⟩, ⟨4, 6, false, true⟩, ⟨4, 6, true, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 true }),
  (0x035b, 6, { gates := [⟨0, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨0, 5, true, false⟩, ⟨1, 5, false, true⟩, ⟨2, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x035e, 7, { gates := [⟨1, 2, true, true⟩, ⟨0, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨3, 4, false, true⟩, ⟨2, 5, true, true⟩, ⟨6, 8, true, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x035f, 4, { gates := [⟨0, 3, true, true⟩, ⟨1, 3, false, false⟩, ⟨2, 4, false, true⟩, ⟨5, 6, true, true⟩], out := .wire 7 false }),
  (0x0368, 8, { gates := [⟨1, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨0, 3, true, true⟩, ⟨3, 5, true, true⟩, ⟨4, 6, true, true⟩, ⟨7, 8, false, true⟩, ⟨7, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x0369, 8, { gates := [⟨3, 0, true, false⟩, ⟨3, 2, true, false⟩, ⟨1, 4, false, false⟩, ⟨1, 4, true, true⟩, ⟨6, 7, true, true⟩, ⟨2, 8, true, true⟩, ⟨5, 8, false, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x036a, 8, { gates := [⟨1, 2, false, false⟩, ⟨0, 4, false, false⟩, ⟨0, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨1, 7, true, true⟩, ⟨6, 7, true, false⟩, ⟨2, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x036b, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, true⟩, ⟨0, 4, true, false⟩, ⟨6, 7, true, true⟩, ⟨3, 8, true, true⟩, ⟨5, 9, true, true⟩], out := .wire 10 true })
]
private theorem wit_ok_88 : checkWitnessChunk witChunk_88 = true := rfl
private theorem wit_reps_88 : witChunk_88.map Prod.fst = npn4Chunk_88 := rfl

private def witChunk_96 : List (Nat × Nat × AigCircuit) := [
  (0x036c, 7, { gates := [⟨0, 2, false, false⟩, ⟨2, 3, false, false⟩, ⟨3, 4, true, true⟩, ⟨1, 6, false, true⟩, ⟨1, 6, true, false⟩, ⟨5, 8, true, true⟩, ⟨7, 9, true, false⟩], out := .wire 10 false }),
  (0x036d, 8, { gates := [⟨3, 0, true, false⟩, ⟨3, 1, true, false⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨5, 6, false, true⟩, ⟨6, 7, true, true⟩, ⟨1, 9, true, true⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x036e, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨1, 2, true, true⟩, ⟨2, 4, false, false⟩, ⟨3, 6, false, false⟩, ⟨3, 7, true, true⟩, ⟨5, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x036f, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 5, false, true⟩, ⟨1, 6, true, true⟩, ⟨4, 6, true, false⟩, ⟨3, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x037c, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, false⟩, ⟨3, 5, false, false⟩, ⟨5, 6, true, true⟩, ⟨3, 8, true, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x037d, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 5, false, false⟩, ⟨4, 5, true, true⟩, ⟨0, 7, false, true⟩, ⟨3, 8, true, true⟩, ⟨6, 9, true, true⟩], out := .wire 10 true }),
  (0x037e, 8, { gates := [⟨0, 1, false, false⟩, ⟨1, 2, true, true⟩, ⟨2, 4, false, false⟩, ⟨0, 5, true, false⟩, ⟨3, 5, false, true⟩, ⟨3, 7, true, false⟩, ⟨6, 9, true, true⟩, ⟨8, 10, true, false⟩], out := .wire 11 false }),
  (0x03c0, 5, { gates := [⟨1, 2, false, true⟩, ⟨1, 3, true, true⟩, ⟨2, 3, false, false⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, false⟩], out := .wire 8 false })
]
private theorem wit_ok_96 : checkWitnessChunk witChunk_96 = true := rfl
private theorem wit_reps_96 : witChunk_96.map Prod.fst = npn4Chunk_96 := rfl

private def witChunk_104 : List (Nat × Nat × AigCircuit) := [
  (0x03c1, 6, { gates := [⟨1, 2, false, false⟩, ⟨0, 3, false, true⟩, ⟨3, 4, true, false⟩, ⟨1, 5, true, true⟩, ⟨2, 7, true, false⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x03c3, 4, { gates := [⟨1, 2, false, true⟩, ⟨1, 3, false, true⟩, ⟨2, 5, false, true⟩, ⟨4, 6, true, true⟩], out := .wire 7 false }),
  (0x03c5, 6, { gates := [⟨1, 2, false, false⟩, ⟨0, 3, false, true⟩, ⟨1, 3, false, false⟩, ⟨2, 5, true, true⟩, ⟨4, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 false }),
  (0x03c6, 6, { gates := [⟨0, 3, true, true⟩, ⟨1, 3, false, true⟩, ⟨2, 4, true, true⟩, ⟨1, 6, false, false⟩, ⟨5, 6, true, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 false }),
  (0x03c7, 5, { gates := [⟨0, 2, false, true⟩, ⟨1, 2, true, true⟩, ⟨1, 3, false, true⟩, ⟨4, 6, true, false⟩, ⟨5, 7, true, true⟩], out := .wire 8 true }),
  (0x03cf, 3, { gates := [⟨1, 2, true, false⟩, ⟨1, 3, false, false⟩, ⟨4, 5, true, true⟩], out := .wire 6 false }),
  (0x03d4, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, true⟩, ⟨3, 5, false, false⟩, ⟨3, 6, true, true⟩, ⟨5, 8, true, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x03d5, 6, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨3, 5, false, true⟩, ⟨0, 6, false, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 false })
]
private theorem wit_ok_104 : checkWitnessChunk witChunk_104 = true := rfl
private theorem wit_reps_104 : witChunk_104.map Prod.fst = npn4Chunk_104 := rfl

private def witChunk_112 : List (Nat × Nat × AigCircuit) := [
  (0x03d6, 7, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, true⟩, ⟨3, 6, true, true⟩, ⟨5, 7, false, true⟩, ⟨5, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x03d7, 5, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨0, 4, false, true⟩, ⟨3, 6, true, true⟩, ⟨5, 7, true, true⟩], out := .wire 8 true }),
  (0x03d8, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 2, true, true⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨3, 6, false, false⟩, ⟨5, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x03d9, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 2, true, true⟩, ⟨1, 2, true, true⟩, ⟨3, 5, true, true⟩, ⟨4, 7, true, false⟩, ⟨6, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x03db, 6, { gates := [⟨0, 1, false, true⟩, ⟨0, 2, true, true⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨5, 7, true, false⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x03dc, 6, { gates := [⟨0, 3, false, true⟩, ⟨2, 4, false, true⟩, ⟨1, 5, true, true⟩, ⟨3, 6, false, true⟩, ⟨3, 6, true, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 false }),
  (0x03dd, 5, { gates := [⟨1, 2, true, true⟩, ⟨1, 3, true, true⟩, ⟨3, 4, false, true⟩, ⟨0, 5, false, false⟩, ⟨6, 7, true, true⟩], out := .wire 8 false }),
  (0x03de, 6, { gates := [⟨0, 1, false, true⟩, ⟨1, 2, true, true⟩, ⟨3, 4, true, true⟩, ⟨5, 6, false, false⟩, ⟨5, 6, true, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 false })
]
private theorem wit_ok_112 : checkWitnessChunk witChunk_112 = true := rfl
private theorem wit_reps_112 : witChunk_112.map Prod.fst = npn4Chunk_112 := rfl

private def witChunk_120 : List (Nat × Nat × AigCircuit) := [
  (0x03fc, 4, { gates := [⟨1, 2, true, true⟩, ⟨3, 4, false, true⟩, ⟨3, 4, true, false⟩, ⟨5, 6, true, true⟩], out := .wire 7 false }),
  (0x0660, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, true⟩, ⟨6, 7, true, true⟩, ⟨8, 9, true, false⟩], out := .wire 10 false }),
  (0x0661, 9, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, true⟩, ⟨7, 8, true, true⟩, ⟨8, 9, false, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x0662, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨5, 7, false, true⟩, ⟨4, 8, true, true⟩, ⟨6, 9, true, true⟩], out := .wire 10 false }),
  (0x0663, 7, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 5, true, true⟩, ⟨1, 6, false, true⟩, ⟨1, 6, true, false⟩, ⟨7, 8, true, true⟩, ⟨4, 9, true, false⟩], out := .wire 10 false }),
  (0x0666, 5, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, false⟩, ⟨4, 5, true, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 false }),
  (0x0667, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨5, 7, false, true⟩, ⟨4, 8, true, true⟩, ⟨6, 9, true, false⟩], out := .wire 10 false }),
  (0x0669, 9, { gates := [⟨2, 3, true, true⟩, ⟨2, 3, false, false⟩, ⟨1, 4, true, false⟩, ⟨1, 4, false, true⟩, ⟨6, 7, true, true⟩, ⟨0, 8, false, false⟩, ⟨0, 8, true, true⟩, ⟨9, 10, true, true⟩, ⟨5, 11, true, true⟩], out := .wire 12 false })
]
private theorem wit_ok_120 : checkWitnessChunk witChunk_120 = true := rfl
private theorem wit_reps_120 : witChunk_120.map Prod.fst = npn4Chunk_120 := rfl

private def witChunk_128 : List (Nat × Nat × AigCircuit) := [
  (0x066b, 9, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨5, 7, false, false⟩, ⟨5, 7, true, true⟩, ⟨6, 8, true, true⟩, ⟨4, 9, true, false⟩, ⟨10, 11, false, true⟩], out := .wire 12 false }),
  (0x066f, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, false⟩, ⟨3, 6, true, true⟩, ⟨2, 8, false, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x0672, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 2, true, true⟩, ⟨1, 3, false, false⟩, ⟨2, 3, false, false⟩, ⟨5, 6, false, true⟩, ⟨7, 8, true, true⟩, ⟨4, 9, true, false⟩], out := .wire 10 false }),
  (0x0673, 7, { gates := [⟨2, 3, true, true⟩, ⟨0, 4, true, true⟩, ⟨1, 5, false, true⟩, ⟨1, 5, true, false⟩, ⟨2, 7, true, true⟩, ⟨3, 8, false, true⟩, ⟨6, 9, true, true⟩], out := .wire 10 false }),
  (0x0676, 6, { gates := [⟨0, 1, false, false⟩, ⟨1, 2, true, true⟩, ⟨2, 3, false, false⟩, ⟨0, 5, true, false⟩, ⟨4, 6, true, true⟩, ⟨7, 8, true, false⟩], out := .wire 9 false }),
  (0x0678, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 2, true, true⟩, ⟨1, 3, false, false⟩, ⟨3, 4, true, true⟩, ⟨2, 6, true, true⟩, ⟨5, 7, true, true⟩, ⟨8, 9, false, false⟩, ⟨8, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x0679, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨3, 6, true, true⟩, ⟨5, 7, true, false⟩, ⟨3, 9, false, false⟩, ⟨8, 9, false, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x067a, 8, { gates := [⟨0, 1, false, false⟩, ⟨1, 3, false, false⟩, ⟨2, 3, false, false⟩, ⟨2, 5, true, true⟩, ⟨0, 7, false, false⟩, ⟨4, 7, true, true⟩, ⟨6, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true })
]
private theorem wit_ok_128 : checkWitnessChunk witChunk_128 = true := rfl
private theorem wit_reps_128 : witChunk_128.map Prod.fst = npn4Chunk_128 := rfl

private def witChunk_136 : List (Nat × Nat × AigCircuit) := [
  (0x067b, 9, { gates := [⟨1, 3, false, false⟩, ⟨0, 2, true, false⟩, ⟨0, 4, false, true⟩, ⟨0, 4, true, false⟩, ⟨1, 5, false, true⟩, ⟨6, 7, true, true⟩, ⟨3, 8, true, true⟩, ⟨2, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x067e, 8, { gates := [⟨0, 1, false, false⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨0, 6, true, false⟩, ⟨3, 6, false, true⟩, ⟨1, 7, true, false⟩, ⟨8, 9, true, true⟩, ⟨5, 10, true, false⟩], out := .wire 11 false }),
  (0x0690, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, true, false⟩, ⟨4, 5, true, true⟩, ⟨2, 7, false, true⟩, ⟨3, 7, false, true⟩, ⟨6, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x0691, 9, { gates := [⟨2, 3, true, false⟩, ⟨2, 3, true, true⟩, ⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨5, 6, true, false⟩, ⟨7, 8, true, true⟩, ⟨3, 9, true, true⟩, ⟨4, 9, false, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x0693, 8, { gates := [⟨0, 2, false, false⟩, ⟨0, 3, true, false⟩, ⟨2, 3, false, false⟩, ⟨4, 5, true, true⟩, ⟨1, 7, true, false⟩, ⟨6, 7, true, true⟩, ⟨1, 9, false, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x0696, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 5, true, true⟩, ⟨2, 6, true, false⟩, ⟨3, 6, true, true⟩, ⟨2, 8, false, false⟩, ⟨7, 9, true, true⟩], out := .wire 10 true }),
  (0x0697, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 5, true, true⟩, ⟨4, 5, true, true⟩, ⟨3, 6, true, true⟩, ⟨6, 7, true, false⟩, ⟨7, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x069f, 6, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨4, 5, true, true⟩, ⟨2, 6, false, true⟩, ⟨3, 6, false, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 false })
]
private theorem wit_ok_136 : checkWitnessChunk witChunk_136 = true := rfl
private theorem wit_reps_136 : witChunk_136.map Prod.fst = npn4Chunk_136 := rfl

private def witChunk_144 : List (Nat × Nat × AigCircuit) := [
  (0x06b0, 8, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, true, false⟩, ⟨3, 5, true, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, false, false⟩, ⟨6, 8, false, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x06b1, 9, { gates := [⟨1, 0, true, true⟩, ⟨1, 3, false, false⟩, ⟨2, 3, true, false⟩, ⟨2, 5, true, true⟩, ⟨0, 7, false, true⟩, ⟨4, 8, true, true⟩, ⟨3, 9, false, true⟩, ⟨6, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x06b2, 8, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, false⟩, ⟨2, 5, false, true⟩, ⟨3, 5, false, false⟩, ⟨4, 7, true, true⟩, ⟨8, 9, true, false⟩, ⟨6, 10, true, true⟩], out := .wire 11 false }),
  (0x06b3, 8, { gates := [⟨2, 0, true, false⟩, ⟨2, 1, true, false⟩, ⟨0, 1, true, false⟩, ⟨3, 4, false, true⟩, ⟨5, 6, true, true⟩, ⟨5, 7, false, false⟩, ⟨7, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x06b4, 8, { gates := [⟨0, 1, true, false⟩, ⟨0, 1, false, true⟩, ⟨3, 4, true, true⟩, ⟨2, 4, true, true⟩, ⟨3, 5, false, false⟩, ⟨2, 6, false, true⟩, ⟨7, 8, false, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x06b5, 8, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, true⟩, ⟨1, 2, false, true⟩, ⟨3, 4, true, true⟩, ⟨6, 7, true, true⟩, ⟨5, 8, false, false⟩, ⟨5, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x06b6, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨5, 6, true, false⟩, ⟨2, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x06b7, 8, { gates := [⟨1, 0, true, true⟩, ⟨2, 4, true, true⟩, ⟨0, 5, true, false⟩, ⟨0, 5, false, true⟩, ⟨3, 5, false, true⟩, ⟨1, 7, false, true⟩, ⟨6, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 false })
]
private theorem wit_ok_144 : checkWitnessChunk witChunk_144 = true := rfl
private theorem wit_reps_144 : witChunk_144.map Prod.fst = npn4Chunk_144 := rfl

private def witChunk_152 : List (Nat × Nat × AigCircuit) := [
  (0x06b9, 8, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, true⟩, ⟨1, 5, true, false⟩, ⟨4, 6, true, true⟩, ⟨3, 7, true, false⟩, ⟨2, 7, true, true⟩, ⟨3, 9, false, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x06bd, 8, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨3, 5, true, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, true, true⟩, ⟨6, 8, false, true⟩, ⟨6, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x06f0, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, true⟩, ⟨3, 4, false, true⟩, ⟨2, 5, true, true⟩, ⟨7, 8, false, false⟩, ⟨6, 9, true, true⟩], out := .wire 10 true }),
  (0x06f1, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 5, true, true⟩, ⟨3, 6, true, false⟩, ⟨4, 6, true, false⟩, ⟨3, 8, false, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x06f2, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 3, true, false⟩, ⟨2, 3, false, false⟩, ⟨1, 5, false, false⟩, ⟨4, 7, true, true⟩, ⟨2, 8, true, false⟩, ⟨6, 9, true, true⟩], out := .wire 10 false }),
  (0x06f6, 6, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨2, 3, false, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, true, true⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x06f9, 7, { gates := [⟨0, 1, false, true⟩, ⟨0, 1, true, false⟩, ⟨4, 5, true, true⟩, ⟨2, 6, true, true⟩, ⟨3, 7, false, false⟩, ⟨3, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x0776, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 6, true, true⟩, ⟨5, 7, false, false⟩, ⟨8, 9, false, true⟩], out := .wire 10 false })
]
private theorem wit_ok_152 : checkWitnessChunk witChunk_152 = true := rfl
private theorem wit_reps_152 : witChunk_152.map Prod.fst = npn4Chunk_152 := rfl

private def witChunk_160 : List (Nat × Nat × AigCircuit) := [
  (0x0778, 7, { gates := [⟨0, 1, false, false⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨3, 6, false, false⟩, ⟨3, 6, true, true⟩, ⟨7, 8, true, true⟩, ⟨5, 9, true, true⟩], out := .wire 10 false }),
  (0x0779, 9, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, true⟩, ⟨5, 7, true, true⟩, ⟨7, 8, false, true⟩, ⟨9, 10, true, true⟩, ⟨6, 11, true, true⟩], out := .wire 12 false }),
  (0x077a, 7, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 5, false, true⟩, ⟨0, 5, true, false⟩, ⟨1, 6, false, false⟩, ⟨4, 8, true, true⟩, ⟨7, 9, true, false⟩], out := .wire 10 false }),
  (0x077e, 8, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨5, 6, true, true⟩, ⟨5, 7, false, true⟩, ⟨8, 9, true, true⟩, ⟨4, 10, true, true⟩], out := .wire 11 false }),
  (0x07b0, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, false⟩, ⟨3, 4, false, true⟩, ⟨3, 5, true, true⟩, ⟨2, 6, true, true⟩, ⟨2, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x07b1, 8, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, true⟩, ⟨3, 2, false, true⟩, ⟨3, 4, true, true⟩, ⟨1, 6, true, false⟩, ⟨6, 7, true, true⟩, ⟨5, 8, false, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x07b4, 7, { gates := [⟨0, 1, true, false⟩, ⟨1, 3, true, false⟩, ⟨4, 5, true, true⟩, ⟨2, 6, true, false⟩, ⟨3, 6, true, false⟩, ⟨2, 8, false, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x07b5, 7, { gates := [⟨1, 3, true, false⟩, ⟨2, 3, false, true⟩, ⟨0, 4, false, true⟩, ⟨1, 6, false, true⟩, ⟨2, 6, true, true⟩, ⟨5, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true })
]
private theorem wit_ok_160 : checkWitnessChunk witChunk_160 = true := rfl
private theorem wit_reps_160 : witChunk_160.map Prod.fst = npn4Chunk_160 := rfl

private def witChunk_168 : List (Nat × Nat × AigCircuit) := [
  (0x07b6, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, false⟩, ⟨3, 5, true, true⟩, ⟨0, 6, true, false⟩, ⟨2, 6, false, true⟩, ⟨4, 7, true, true⟩, ⟨2, 9, true, true⟩, ⟨8, 10, true, true⟩], out := .wire 11 false }),
  (0x07bc, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, false⟩, ⟨2, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨6, 7, false, true⟩, ⟨6, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x07e0, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨3, 4, false, true⟩, ⟨2, 5, false, true⟩, ⟨7, 8, true, true⟩, ⟨6, 9, true, true⟩], out := .wire 10 false }),
  (0x07e1, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨2, 7, false, false⟩, ⟨6, 7, false, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x07e2, 7, { gates := [⟨0, 1, false, false⟩, ⟨1, 2, false, false⟩, ⟨0, 3, true, true⟩, ⟨2, 3, false, false⟩, ⟨4, 6, true, true⟩, ⟨5, 8, true, true⟩, ⟨7, 9, true, true⟩], out := .wire 10 false }),
  (0x07e3, 7, { gates := [⟨0, 1, true, true⟩, ⟨0, 3, true, false⟩, ⟨3, 4, true, true⟩, ⟨2, 5, true, true⟩, ⟨2, 6, false, true⟩, ⟨1, 7, false, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x07e6, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 4, true, false⟩, ⟨3, 5, true, false⟩, ⟨6, 8, true, true⟩, ⟨7, 9, true, false⟩], out := .wire 10 false }),
  (0x07e9, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨3, 5, true, true⟩, ⟨6, 7, false, false⟩, ⟨6, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false })
]
private theorem wit_ok_168 : checkWitnessChunk witChunk_168 = true := rfl
private theorem wit_reps_168 : witChunk_168.map Prod.fst = npn4Chunk_168 := rfl

private def witChunk_176 : List (Nat × Nat × AigCircuit) := [
  (0x07f0, 5, { gates := [⟨0, 1, false, false⟩, ⟨2, 3, false, true⟩, ⟨2, 4, true, true⟩, ⟨3, 6, false, false⟩, ⟨5, 7, true, true⟩], out := .wire 8 true }),
  (0x07f1, 7, { gates := [⟨0, 3, false, true⟩, ⟨0, 3, true, false⟩, ⟨2, 3, false, true⟩, ⟨2, 4, true, true⟩, ⟨1, 5, false, true⟩, ⟨7, 8, false, true⟩, ⟨6, 9, true, true⟩], out := .wire 10 true }),
  (0x07f2, 6, { gates := [⟨0, 1, false, false⟩, ⟨0, 3, true, true⟩, ⟨2, 3, false, true⟩, ⟨4, 5, true, true⟩, ⟨2, 7, true, false⟩, ⟨6, 8, true, true⟩], out := .wire 9 true }),
  (0x07f8, 5, { gates := [⟨0, 1, false, false⟩, ⟨2, 4, true, true⟩, ⟨3, 5, false, false⟩, ⟨3, 5, true, true⟩, ⟨6, 7, true, true⟩], out := .wire 8 true }),
  (0x0ff0, 3, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, true⟩], out := .wire 6 false }),
  (0x1668, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, true⟩, ⟨8, 9, false, true⟩, ⟨8, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x1669, 10, { gates := [⟨1, 3, true, false⟩, ⟨0, 2, false, false⟩, ⟨3, 5, false, true⟩, ⟨0, 2, true, true⟩, ⟨5, 7, true, true⟩, ⟨1, 6, false, true⟩, ⟨4, 9, true, true⟩, ⟨8, 10, false, false⟩, ⟨8, 10, true, true⟩, ⟨11, 12, true, true⟩], out := .wire 13 false }),
  (0x166a, 9, { gates := [⟨1, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨3, 4, false, true⟩, ⟨0, 5, true, true⟩, ⟨0, 5, false, false⟩, ⟨6, 8, true, true⟩, ⟨7, 9, false, true⟩, ⟨7, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true })
]
private theorem wit_ok_176 : checkWitnessChunk witChunk_176 = true := rfl
private theorem wit_reps_176 : witChunk_176.map Prod.fst = npn4Chunk_176 := rfl

private def witChunk_184 : List (Nat × Nat × AigCircuit) := [
  (0x166b, 10, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, true, true⟩, ⟨4, 5, true, true⟩, ⟨1, 6, true, false⟩, ⟨1, 6, false, true⟩, ⟨5, 7, true, true⟩, ⟨7, 8, true, true⟩, ⟨0, 10, true, true⟩, ⟨0, 9, false, false⟩, ⟨11, 12, true, true⟩], out := .wire 13 false }),
  (0x166e, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, false⟩, ⟨2, 4, true, true⟩, ⟨5, 6, true, true⟩, ⟨3, 7, false, true⟩, ⟨5, 9, true, false⟩, ⟨8, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x167e, 9, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 5, true, true⟩, ⟨3, 5, false, false⟩, ⟨2, 7, false, true⟩, ⟨4, 9, true, true⟩, ⟨6, 10, true, true⟩, ⟨8, 11, true, true⟩], out := .wire 12 false }),
  (0x1681, 10, { gates := [⟨0, 2, false, false⟩, ⟨1, 3, false, true⟩, ⟨1, 3, true, false⟩, ⟨0, 2, true, true⟩, ⟨5, 6, true, true⟩, ⟨4, 8, true, true⟩, ⟨5, 7, true, true⟩, ⟨9, 10, false, false⟩, ⟨9, 10, true, true⟩, ⟨11, 12, true, true⟩], out := .wire 13 true }),
  (0x1683, 10, { gates := [⟨0, 3, false, true⟩, ⟨1, 2, true, true⟩, ⟨0, 3, true, false⟩, ⟨5, 6, true, false⟩, ⟨1, 2, false, false⟩, ⟨4, 8, false, false⟩, ⟨5, 6, false, true⟩, ⟨9, 10, true, true⟩, ⟨7, 8, false, true⟩, ⟨11, 12, false, true⟩], out := .wire 13 true }),
  (0x1686, 9, { gates := [⟨2, 3, false, false⟩, ⟨2, 3, false, true⟩, ⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, true⟩, ⟨8, 9, false, false⟩, ⟨8, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x1687, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 3, true, false⟩, ⟨3, 4, false, false⟩, ⟨1, 5, true, false⟩, ⟨4, 7, true, true⟩, ⟨2, 8, false, false⟩, ⟨2, 8, true, true⟩, ⟨9, 10, true, true⟩, ⟨6, 11, true, false⟩], out := .wire 12 false }),
  (0x1689, 9, { gates := [⟨0, 1, true, true⟩, ⟨0, 1, false, false⟩, ⟨2, 4, false, true⟩, ⟨2, 4, true, false⟩, ⟨3, 6, false, true⟩, ⟨5, 7, true, true⟩, ⟨3, 9, true, true⟩, ⟨8, 9, false, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true })
]
private theorem wit_ok_184 : checkWitnessChunk witChunk_184 = true := rfl
private theorem wit_reps_184 : witChunk_184.map Prod.fst = npn4Chunk_184 := rfl

private def witChunk_192 : List (Nat × Nat × AigCircuit) := [
  (0x168b, 9, { gates := [⟨0, 3, true, false⟩, ⟨0, 3, false, true⟩, ⟨2, 4, false, true⟩, ⟨2, 4, true, false⟩, ⟨5, 7, true, true⟩, ⟨6, 7, true, true⟩, ⟨1, 8, false, false⟩, ⟨1, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x168e, 9, { gates := [⟨2, 3, false, false⟩, ⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 5, true, true⟩, ⟨2, 6, true, true⟩, ⟨6, 7, true, true⟩, ⟨7, 8, false, true⟩, ⟨3, 9, false, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x1696, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, false, false⟩, ⟨4, 5, true, true⟩, ⟨2, 6, false, true⟩, ⟨7, 8, false, true⟩, ⟨7, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x1697, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, true, false⟩, ⟨3, 5, false, false⟩, ⟨5, 6, true, true⟩, ⟨4, 7, true, true⟩, ⟨2, 8, false, false⟩, ⟨2, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x1698, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 5, false, false⟩, ⟨3, 5, false, true⟩, ⟨2, 7, true, false⟩, ⟨4, 7, false, true⟩, ⟨4, 8, true, false⟩, ⟨6, 10, true, true⟩, ⟨9, 11, true, false⟩], out := .wire 12 true }),
  (0x1699, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, false, true⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, true⟩, ⟨7, 8, false, true⟩, ⟨7, 8, true, false⟩, ⟨9, 10, true, true⟩], out := .wire 11 false }),
  (0x169a, 8, { gates := [⟨1, 2, false, false⟩, ⟨1, 2, true, true⟩, ⟨1, 3, false, true⟩, ⟨5, 6, true, true⟩, ⟨0, 7, false, true⟩, ⟨4, 7, true, false⟩, ⟨0, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x169b, 9, { gates := [⟨0, 2, false, true⟩, ⟨0, 3, false, false⟩, ⟨2, 3, true, false⟩, ⟨1, 5, false, true⟩, ⟨0, 6, true, true⟩, ⟨4, 8, true, true⟩, ⟨7, 8, false, true⟩, ⟨1, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 true })
]
private theorem wit_ok_192 : checkWitnessChunk witChunk_192 = true := rfl
private theorem wit_reps_192 : witChunk_192.map Prod.fst = npn4Chunk_192 := rfl

private def witChunk_200 : List (Nat × Nat × AigCircuit) := [
  (0x169e, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, true, false⟩, ⟨2, 5, false, true⟩, ⟨2, 5, true, false⟩, ⟨4, 8, true, true⟩, ⟨7, 9, true, false⟩, ⟨6, 10, true, true⟩], out := .wire 11 true }),
  (0x16a9, 9, { gates := [⟨1, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨0, 4, true, true⟩, ⟨0, 4, false, false⟩, ⟨6, 7, true, true⟩, ⟨3, 8, false, true⟩, ⟨3, 8, true, false⟩, ⟨5, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x16ac, 9, { gates := [⟨0, 2, true, false⟩, ⟨0, 2, false, false⟩, ⟨0, 3, false, false⟩, ⟨1, 5, true, true⟩, ⟨4, 6, true, true⟩, ⟨3, 7, false, false⟩, ⟨7, 8, false, false⟩, ⟨8, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x16ad, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 3, false, false⟩, ⟨1, 3, true, false⟩, ⟨2, 4, true, true⟩, ⟨0, 6, true, true⟩, ⟨5, 8, true, true⟩, ⟨7, 9, false, true⟩, ⟨7, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x16bc, 8, { gates := [⟨0, 3, false, false⟩, ⟨0, 1, true, false⟩, ⟨1, 2, true, true⟩, ⟨2, 5, false, false⟩, ⟨4, 6, false, false⟩, ⟨4, 7, true, true⟩, ⟨6, 9, true, false⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x16e9, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 5, false, false⟩, ⟨4, 5, true, true⟩, ⟨2, 7, true, false⟩, ⟨6, 8, true, true⟩, ⟨3, 9, false, true⟩, ⟨3, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true }),
  (0x177e, 9, { gates := [⟨0, 1, true, true⟩, ⟨2, 3, true, true⟩, ⟨3, 4, false, true⟩, ⟨0, 5, false, true⟩, ⟨1, 5, true, true⟩, ⟨2, 6, false, false⟩, ⟨4, 7, true, true⟩, ⟨8, 10, true, true⟩, ⟨9, 11, true, true⟩], out := .wire 12 false }),
  (0x178e, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨3, 4, false, false⟩, ⟨2, 5, true, true⟩, ⟨3, 5, false, false⟩, ⟨4, 7, true, true⟩, ⟨8, 9, true, false⟩, ⟨6, 10, true, true⟩], out := .wire 11 false })
]
private theorem wit_ok_200 : checkWitnessChunk witChunk_200 = true := rfl
private theorem wit_reps_200 : witChunk_200.map Prod.fst = npn4Chunk_200 := rfl

private def witChunk_208 : List (Nat × Nat × AigCircuit) := [
  (0x1796, 9, { gates := [⟨0, 3, false, false⟩, ⟨3, 1, true, true⟩, ⟨0, 2, false, true⟩, ⟨0, 2, true, false⟩, ⟨6, 7, true, true⟩, ⟨1, 8, true, true⟩, ⟨4, 8, true, false⟩, ⟨5, 10, true, false⟩, ⟨9, 11, true, true⟩], out := .wire 12 true }),
  (0x1798, 8, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨3, 4, true, false⟩, ⟨3, 6, false, false⟩, ⟨5, 7, true, true⟩, ⟨6, 9, true, true⟩, ⟨8, 10, true, true⟩], out := .wire 11 true }),
  (0x179a, 8, { gates := [⟨1, 3, false, false⟩, ⟨1, 2, true, false⟩, ⟨3, 2, false, true⟩, ⟨4, 5, true, true⟩, ⟨5, 6, true, true⟩, ⟨0, 7, false, false⟩, ⟨0, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x17ac, 8, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, false⟩, ⟨1, 2, false, true⟩, ⟨3, 4, false, true⟩, ⟨5, 6, true, true⟩, ⟨7, 8, false, false⟩, ⟨7, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x17e8, 7, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨2, 4, true, true⟩, ⟨5, 6, true, true⟩, ⟨3, 7, false, false⟩, ⟨3, 7, true, true⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x18e7, 8, { gates := [⟨0, 1, false, true⟩, ⟨0, 2, true, true⟩, ⟨1, 2, false, false⟩, ⟨4, 6, true, true⟩, ⟨5, 7, true, false⟩, ⟨3, 8, false, false⟩, ⟨3, 8, true, true⟩, ⟨9, 10, true, true⟩], out := .wire 11 true }),
  (0x19e1, 9, { gates := [⟨1, 0, true, false⟩, ⟨0, 3, false, false⟩, ⟨2, 3, false, true⟩, ⟨2, 5, true, false⟩, ⟨1, 7, false, true⟩, ⟨4, 8, true, true⟩, ⟨6, 9, false, false⟩, ⟨6, 9, true, true⟩, ⟨10, 11, true, true⟩], out := .wire 12 false }),
  (0x19e3, 9, { gates := [⟨0, 2, false, false⟩, ⟨0, 3, false, false⟩, ⟨1, 4, false, true⟩, ⟨3, 4, true, true⟩, ⟨2, 7, false, false⟩, ⟨5, 8, true, true⟩, ⟨6, 9, false, true⟩, ⟨6, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true })
]
private theorem wit_ok_208 : checkWitnessChunk witChunk_208 = true := rfl
private theorem wit_reps_208 : witChunk_208.map Prod.fst = npn4Chunk_208 := rfl

private def witChunk_216 : List (Nat × Nat × AigCircuit) := [
  (0x19e6, 7, { gates := [⟨0, 1, true, true⟩, ⟨1, 2, false, true⟩, ⟨0, 5, false, false⟩, ⟨4, 6, true, true⟩, ⟨3, 7, false, true⟩, ⟨3, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 true }),
  (0x1bd8, 9, { gates := [⟨0, 3, false, false⟩, ⟨0, 1, false, true⟩, ⟨3, 1, false, false⟩, ⟨0, 2, true, true⟩, ⟨2, 4, true, false⟩, ⟨5, 6, true, true⟩, ⟨3, 7, true, false⟩, ⟨9, 10, false, true⟩, ⟨8, 11, true, true⟩], out := .wire 12 true }),
  (0x1be4, 6, { gates := [⟨0, 1, true, false⟩, ⟨0, 2, false, false⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, false⟩, ⟨3, 6, true, true⟩, ⟨7, 8, true, true⟩], out := .wire 9 true }),
  (0x1ee1, 7, { gates := [⟨0, 1, true, true⟩, ⟨3, 4, false, true⟩, ⟨3, 4, true, false⟩, ⟨5, 6, true, true⟩, ⟨2, 7, false, true⟩, ⟨2, 7, true, false⟩, ⟨8, 9, true, true⟩], out := .wire 10 false }),
  (0x3cc3, 6, { gates := [⟨1, 2, false, true⟩, ⟨1, 2, true, false⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, true⟩, ⟨3, 6, true, false⟩, ⟨7, 8, true, true⟩], out := .wire 9 true }),
  (0x6996, 9, { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 5, true, true⟩, ⟨3, 6, false, false⟩, ⟨3, 6, true, true⟩, ⟨7, 8, true, true⟩, ⟨2, 9, false, true⟩, ⟨2, 9, true, false⟩, ⟨10, 11, true, true⟩], out := .wire 12 true })
]
private theorem wit_ok_216 : checkWitnessChunk witChunk_216 = true := rfl
private theorem wit_reps_216 : witChunk_216.map Prod.fst = npn4Chunk_216 := rfl

private def all222WitnessChunks : List (List (Nat × Nat × AigCircuit)) := [
  witChunk_0, witChunk_8, witChunk_16, witChunk_24, witChunk_32, witChunk_40, witChunk_48, witChunk_56, witChunk_64, witChunk_72, witChunk_80, witChunk_88, witChunk_96, witChunk_104, witChunk_112, witChunk_120, witChunk_128, witChunk_136, witChunk_144, witChunk_152, witChunk_160, witChunk_168, witChunk_176, witChunk_184, witChunk_192, witChunk_200, witChunk_208, witChunk_216
]

/-- Explicit minimal AIG DAG witnesses for all 222 canonical NPN-4 representatives. -/
def all222Witnesses : List (Nat × Nat × AigCircuit) := all222WitnessChunks.flatten

theorem all_222_witnesses_cover_reps : all222Witnesses.map Prod.fst = npn4Reps := by
  unfold all222Witnesses all222WitnessChunks npn4Reps npn4Chunks
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    wit_reps_0, wit_reps_8, wit_reps_16, wit_reps_24, wit_reps_32, wit_reps_40, wit_reps_48, wit_reps_56, wit_reps_64, wit_reps_72, wit_reps_80, wit_reps_88, wit_reps_96, wit_reps_104, wit_reps_112, wit_reps_120, wit_reps_128, wit_reps_136, wit_reps_144, wit_reps_152, wit_reps_160, wit_reps_168, wit_reps_176, wit_reps_184, wit_reps_192, wit_reps_200, wit_reps_208, wit_reps_216]

/-- **Headline Theorem (`all_222_aig_ub_certified`):**
    Pure-kernel `rfl` certification of explicit minimal AIG DAG witnesses (`AigUB`)
    covering all 222 canonical NPN-4 equivalence classes (and therefore all 65,536
    4-input Boolean functions via `aig_npn_invariant` and `canonNpn4_equiv`). -/
theorem all_222_aig_ub_certified :
    all222Witnesses.length = 222 ∧
    all222Witnesses.map Prod.fst = npn4Reps ∧
    (∀ e ∈ all222Witnesses, AigUB (ofMask16 e.1) e.2.1) := by
  refine ⟨?_, all_222_witnesses_cover_reps, ?_⟩
  · have h := congrArg List.length all_222_witnesses_cover_reps
    simp only [List.length_map, npn4Reps_length] at h
    exact h
  · intro e he
    rcases List.mem_flatten.mp he with ⟨ch, hch, hech⟩
    unfold all222WitnessChunks at hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkWitnessChunk_sound wit_ok_0 e hech
    · exact checkWitnessChunk_sound wit_ok_8 e hech
    · exact checkWitnessChunk_sound wit_ok_16 e hech
    · exact checkWitnessChunk_sound wit_ok_24 e hech
    · exact checkWitnessChunk_sound wit_ok_32 e hech
    · exact checkWitnessChunk_sound wit_ok_40 e hech
    · exact checkWitnessChunk_sound wit_ok_48 e hech
    · exact checkWitnessChunk_sound wit_ok_56 e hech
    · exact checkWitnessChunk_sound wit_ok_64 e hech
    · exact checkWitnessChunk_sound wit_ok_72 e hech
    · exact checkWitnessChunk_sound wit_ok_80 e hech
    · exact checkWitnessChunk_sound wit_ok_88 e hech
    · exact checkWitnessChunk_sound wit_ok_96 e hech
    · exact checkWitnessChunk_sound wit_ok_104 e hech
    · exact checkWitnessChunk_sound wit_ok_112 e hech
    · exact checkWitnessChunk_sound wit_ok_120 e hech
    · exact checkWitnessChunk_sound wit_ok_128 e hech
    · exact checkWitnessChunk_sound wit_ok_136 e hech
    · exact checkWitnessChunk_sound wit_ok_144 e hech
    · exact checkWitnessChunk_sound wit_ok_152 e hech
    · exact checkWitnessChunk_sound wit_ok_160 e hech
    · exact checkWitnessChunk_sound wit_ok_168 e hech
    · exact checkWitnessChunk_sound wit_ok_176 e hech
    · exact checkWitnessChunk_sound wit_ok_184 e hech
    · exact checkWitnessChunk_sound wit_ok_192 e hech
    · exact checkWitnessChunk_sound wit_ok_200 e hech
    · exact checkWitnessChunk_sound wit_ok_208 e hech
    · exact checkWitnessChunk_sound wit_ok_216 e hech

/-- Explicit 9-gate minimal AIG DAG witness for 4-input parity (`0x6996 = x0 ⊕ x1 ⊕ x2 ⊕ x3`). -/
def parity4Witness : AigCircuit :=
  { gates := [⟨0, 1, false, false⟩, ⟨0, 1, true, true⟩, ⟨4, 5, true, true⟩,
              ⟨3, 6, false, false⟩, ⟨3, 6, true, true⟩, ⟨7, 8, true, true⟩,
              ⟨2, 9, false, true⟩, ⟨2, 9, true, false⟩, ⟨10, 11, true, true⟩],
    out := .wire 12 true }

/-- **Headline Theorem (`parity4_aig_ub_9`):**
    4-input parity (`0x6996`) has an explicit well-formed 9-gate AIG DAG witness (`rfl`). -/
theorem parity4_aig_ub_9 : AigUB (ofMask16 0x6996) 9 :=
  checkAigWitness_sound (c := parity4Witness) rfl

/-- Negative pure-kernel `rfl` test: a wrong AIG witness for 4-input parity returns `false`. -/
theorem wrong_aig_witness_rejected :
    checkAigWitness 0x6996 1 { gates := [⟨0, 1, false, false⟩], out := .wire 4 false } = false := rfl

/-- Negative pure-kernel `rfl` test: an ill-formed out-of-bounds wire reference returns `false`. -/
theorem illformed_aig_witness_rejected :
    checkAigWitness 0x0000 1 { gates := [⟨0, 99, false, false⟩], out := .wire 4 false } = false := rfl

end OodAigNpn4
