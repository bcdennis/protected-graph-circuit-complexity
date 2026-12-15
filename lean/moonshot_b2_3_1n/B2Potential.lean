/-!
# B2Potential: Full-B₂ Circuit Semantics, Affine/Quadratic Substitution Gate Elimination,
# Exact Rational Potential Certificates, and Farkas Dual Obstruction Soundness

Pure Lean 4.36.0 (`Init`/`Std` only, zero Mathlib, complete kernel proofs).
-/

namespace B2Potential

/-! ## Section 1: Full-B₂ Binary Operators (all 16 Boolean binary ops) -/

/-- Truth-table representation of all 16 binary Boolean operators in B₂. -/
structure B2Op where
  tt00 : Bool
  tt01 : Bool
  tt10 : Bool
  tt11 : Bool
deriving DecidableEq, Repr, Inhabited

def evalOp (op : B2Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.tt00
  | false, true  => op.tt01
  | true,  false => op.tt10
  | true,  true  => op.tt11

def B2Op.ofFn (f : Bool → Bool → Bool) : B2Op :=
  ⟨f false false, f false true, f true false, f true true⟩

theorem evalOp_ofFn (f : Bool → Bool → Bool) (a b : Bool) :
    evalOp (B2Op.ofFn f) a b = f a b := by
  cases a <;> cases b <;> rfl

-- All 16 canonical binary Boolean operators in B₂
def B2Op.constFalse : B2Op := ⟨false, false, false, false⟩
def B2Op.andOp      : B2Op := ⟨false, false, false, true⟩
def B2Op.andNotOp   : B2Op := ⟨false, false, true,  false⟩
def B2Op.projL      : B2Op := ⟨false, false, true,  true⟩
def B2Op.notAndOp   : B2Op := ⟨false, true,  false, false⟩
def B2Op.projR      : B2Op := ⟨false, true,  false, true⟩
def B2Op.xorOp      : B2Op := ⟨false, true,  true,  false⟩
def B2Op.orOp       : B2Op := ⟨false, true,  true,  true⟩
def B2Op.norOp      : B2Op := ⟨true,  false, false, false⟩
def B2Op.xnorOp     : B2Op := ⟨true,  false, false, true⟩
def B2Op.notR       : B2Op := ⟨true,  false, true,  false⟩
def B2Op.orNotOp    : B2Op := ⟨true,  false, true,  true⟩
def B2Op.notL       : B2Op := ⟨true,  true,  false, false⟩
def B2Op.impOp      : B2Op := ⟨true,  true,  false, true⟩
def B2Op.nandOp     : B2Op := ⟨true,  true,  true,  false⟩
def B2Op.constTrue  : B2Op := ⟨true,  true,  true,  true⟩

def allB2Ops : List B2Op :=
  [ B2Op.constFalse, B2Op.andOp, B2Op.andNotOp, B2Op.projL,
    B2Op.notAndOp, B2Op.projR, B2Op.xorOp, B2Op.orOp,
    B2Op.norOp, B2Op.xnorOp, B2Op.notR, B2Op.orNotOp,
    B2Op.notL, B2Op.impOp, B2Op.nandOp, B2Op.constTrue ]

theorem allB2Ops_length : allB2Ops.length = 16 := rfl

theorem allB2Ops_complete (op : B2Op) : op ∈ allB2Ops := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

def B2Op.negL (op : B2Op) : B2Op := ⟨op.tt10, op.tt11, op.tt00, op.tt01⟩
def B2Op.negR (op : B2Op) : B2Op := ⟨op.tt01, op.tt00, op.tt11, op.tt10⟩
def B2Op.negOut (op : B2Op) : B2Op := ⟨!op.tt00, !op.tt01, !op.tt10, !op.tt11⟩
def B2Op.swap (op : B2Op) : B2Op := ⟨op.tt00, op.tt10, op.tt01, op.tt11⟩

def B2Op.applyNeg (op : B2Op) (nl nr : Bool) : B2Op :=
  let op1 := if nl then op.negL else op
  if nr then op1.negR else op1

theorem evalOp_negL (op : B2Op) (a b : Bool) :
    evalOp op.negL a b = evalOp op (!a) b := by
  cases a <;> cases b <;> rfl

theorem evalOp_negR (op : B2Op) (a b : Bool) :
    evalOp op.negR a b = evalOp op a (!b) := by
  cases a <;> cases b <;> rfl

theorem evalOp_negOut (op : B2Op) (a b : Bool) :
    evalOp op.negOut a b = !(evalOp op a b) := by
  cases a <;> cases b <;> rfl

theorem evalOp_swap (op : B2Op) (a b : Bool) :
    evalOp op.swap a b = evalOp op b a := by
  cases a <;> cases b <;> rfl

theorem evalOp_applyNeg (op : B2Op) (nl nr a b : Bool) :
    evalOp (op.applyNeg nl nr) a b = evalOp op (xor nl a) (xor nr b) := by
  cases nl <;> cases nr <;> cases a <;> cases b <;> rfl

def B2Op.isConst (op : B2Op) : Bool :=
  (op.tt00 == op.tt01) && (op.tt00 == op.tt10) && (op.tt00 == op.tt11)

def B2Op.isXorType (op : B2Op) : Bool :=
  (op.tt00 == op.tt11) && (op.tt01 == op.tt10) && (op.tt00 != op.tt01)

def B2Op.isAndType (op : B2Op) : Bool :=
  xor (xor op.tt00 op.tt01) (xor op.tt10 op.tt11)

def B2Op.isUnary (op : B2Op) : Bool :=
  !op.isConst && !op.isXorType && !op.isAndType

theorem b2Op_partition (op : B2Op) :
    (op.isConst = true ∨ op.isUnary = true ∨ op.isXorType = true ∨ op.isAndType = true) ∧
    (op.isConst = true → op.isUnary = false ∧ op.isXorType = false ∧ op.isAndType = false) ∧
    (op.isXorType = true → op.isConst = false ∧ op.isUnary = false ∧ op.isAndType = false) ∧
    (op.isAndType = true → op.isConst = false ∧ op.isUnary = false ∧ op.isXorType = false) := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem isConst_eval (op : B2Op) (h : op.isConst = true) (a b : Bool) :
    evalOp op a b = op.tt00 := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases a <;> cases b <;>
      simp_all [B2Op.isConst, evalOp]

/-- Killing input constant for the left argument of any AND-type (quadratic) gate. -/
def B2Op.killConstL (op : B2Op) : Bool :=
  if op.tt00 == op.tt01 then false else true

def B2Op.killOutL (op : B2Op) : Bool :=
  if op.tt00 == op.tt01 then op.tt00 else op.tt10

/-- Killing input constant for the right argument of any AND-type (quadratic) gate. -/
def B2Op.killConstR (op : B2Op) : Bool :=
  if op.tt00 == op.tt10 then false else true

def B2Op.killOutR (op : B2Op) : Bool :=
  if op.tt00 == op.tt10 then op.tt00 else op.tt01

theorem andType_killL (op : B2Op) (h : op.isAndType = true) (b : Bool) :
    evalOp op op.killConstL b = op.killOutL := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b <;>
      simp_all [B2Op.isAndType, B2Op.killConstL, B2Op.killOutL, evalOp]

theorem andType_killR (op : B2Op) (h : op.isAndType = true) (a : Bool) :
    evalOp op a op.killConstR = op.killOutR := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases a <;>
      simp_all [B2Op.isAndType, B2Op.killConstR, B2Op.killOutR, evalOp]

/-- For any XOR-type gate and desired constant output `k`, affine shift `c` forces `op(b ⊕ c, b) = k`. -/
def B2Op.xorKillShift (op : B2Op) (k : Bool) : Bool :=
  xor op.tt00 k

theorem xorType_kill_affine (op : B2Op) (h : op.isXorType = true) (k b : Bool) :
    evalOp op (xor b (op.xorKillShift k)) b = k := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases k <;> cases b <;>
      simp_all [B2Op.isXorType, B2Op.xorKillShift, evalOp]

theorem xorType_eval (op : B2Op) (h : op.isXorType = true) (a b : Bool) :
    evalOp op a b = xor op.tt00 (xor a b) := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases a <;> cases b <;>
      simp_all [B2Op.isXorType, evalOp]

theorem isAndType_applyNeg (op : B2Op) (nl nr : Bool) :
    (op.applyNeg nl nr).isAndType = op.isAndType := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases nl <;> cases nr <;> rfl

theorem isXorType_applyNeg (op : B2Op) (nl nr : Bool) :
    (op.applyNeg nl nr).isXorType = op.isXorType := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases nl <;> cases nr <;> rfl

/-- Check if `op` depends only on the left argument, returning `some neg` if `evalOp op a b = xor neg a`. -/
def B2Op.asLeftOnly (op : B2Op) : Option Bool :=
  if op.tt00 == op.tt01 && op.tt10 == op.tt11 && op.tt00 != op.tt10 then
    some op.tt00
  else none

/-- Check if `op` depends only on the right argument, returning `some neg` if `evalOp op a b = xor neg b`. -/
def B2Op.asRightOnly (op : B2Op) : Option Bool :=
  if op.tt00 == op.tt10 && op.tt01 == op.tt11 && op.tt00 != op.tt01 then
    some op.tt00
  else none

theorem asLeftOnly_spec (op : B2Op) (neg : Bool) (h : op.asLeftOnly = some neg) (a b : Bool) :
    evalOp op a b = xor neg a := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases a <;> cases b <;>
      simp_all [B2Op.asLeftOnly, evalOp]

theorem asRightOnly_spec (op : B2Op) (neg : Bool) (h : op.asRightOnly = some neg) (a b : Bool) :
    evalOp op a b = xor neg b := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases a <;> cases b <;>
      simp_all [B2Op.asRightOnly, evalOp]

theorem isUnary_cases (op : B2Op) (h : op.isUnary = true) :
    (∃ neg, op.asLeftOnly = some neg) ∨ (∃ neg, op.asRightOnly = some neg) := by
  cases op with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp_all [B2Op.isUnary, B2Op.isConst, B2Op.isXorType, B2Op.isAndType,
                B2Op.asLeftOnly, B2Op.asRightOnly]

/-! ## Section 2: Straight-Line Full-B₂ Circuits and Circuit Complexity Lower Bounds -/

structure B2Gate where
  op  : B2Op
  in1 : Nat
  in2 : Nat
deriving DecidableEq, Repr, Inhabited

/-- Output specification: either a constant bit or a possibly negated wire index. -/
inductive B2Output where
  | const (b : Bool)
  | wire (idx : Nat) (neg : Bool)
deriving DecidableEq, Repr, Inhabited

/-- Acyclic topological validity of a list of gates starting at wire index `base`. -/
def ValidGatesFrom : Nat → List B2Gate → Prop
  | _, [] => True
  | base, g :: gs => g.in1 < base ∧ g.in2 < base ∧ ValidGatesFrom (base + 1) gs

def ValidOutput (bound : Nat) : B2Output → Prop
  | .const _ => True
  | .wire idx _ => idx < bound

/-- Straight-line full-B₂ Boolean circuit on `n` primary inputs `0..n-1`. -/
structure B2Circuit (n : Nat) where
  gates : List B2Gate
  out   : B2Output
  wf    : ValidGatesFrom n gates
  outWf : ValidOutput (n + gates.length) out

def B2Circuit.size {n : Nat} (C : B2Circuit n) : Nat := C.gates.length

def initWires (n : Nat) (x : Fin n → Bool) : Nat → Bool :=
  fun w => if h : w < n then x ⟨w, h⟩ else false

def evalGatesFrom (vals : Nat → Bool) (nextIdx : Nat) : List B2Gate → (Nat → Bool)
  | [] => vals
  | g :: gs =>
    let v := evalOp g.op (vals g.in1) (vals g.in2)
    let vals' := fun w => if w == nextIdx then v else vals w
    evalGatesFrom vals' (nextIdx + 1) gs

def evalOutput (vals : Nat → Bool) : B2Output → Bool
  | .const b => b
  | .wire idx neg => xor neg (vals idx)

def evalB2 {n : Nat} (C : B2Circuit n) (x : Fin n → Bool) : Bool :=
  evalOutput (evalGatesFrom (initWires n x) n C.gates) C.out

/-- Lower bound predicate: every full-B₂ circuit computing `f` has at least `bound` gates. -/
def B2LB (n : Nat) (f : (Fin n → Bool) → Bool) (bound : Nat) : Prop :=
  ∀ C : B2Circuit n, evalB2 C = f → bound ≤ C.size

/-- Upper bound predicate: there exists a full-B₂ circuit computing `f` with at most `bound` gates. -/
def B2UB (n : Nat) (f : (Fin n → Bool) → Bool) (bound : Nat) : Prop :=
  ∃ C : B2Circuit n, evalB2 C = f ∧ C.size ≤ bound

theorem evalGatesFrom_lt (vals : Nat → Bool) (k : Nat) (gs : List B2Gate) (w : Nat) (hw : w < k) :
    evalGatesFrom vals k gs w = vals w := by
  induction gs generalizing vals k with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGatesFrom]
    rw [ih _ (k + 1) (by omega)]
    have hne : (w == k) = false := beq_false_of_ne (by omega)
    simp [hne]

theorem evalGatesFrom_append (vals : Nat → Bool) (k : Nat) (gs1 gs2 : List B2Gate) :
    evalGatesFrom vals k (gs1 ++ gs2) =
      evalGatesFrom (evalGatesFrom vals k gs1) (k + gs1.length) gs2 := by
  induction gs1 generalizing vals k with
  | nil => simp [evalGatesFrom]
  | cons g gs ih =>
    simp only [List.cons_append, evalGatesFrom, List.length_cons]
    rw [ih]
    have hEq : k + 1 + gs.length = k + (gs.length + 1) := by omega
    rw [hEq]

theorem validGatesFrom_append {k : Nat} {gs1 gs2 : List B2Gate}
    (h1 : ValidGatesFrom k gs1) (h2 : ValidGatesFrom (k + gs1.length) gs2) :
    ValidGatesFrom k (gs1 ++ gs2) := by
  induction gs1 generalizing k with
  | nil => simpa using h2
  | cons g gs ih =>
    rcases h1 with ⟨hi1, hi2, hrest⟩
    refine ⟨hi1, hi2, ih hrest ?_⟩
    have hEq : k + 1 + gs.length = k + (gs.length + 1) := by omega
    simpa [hEq] using h2

theorem evalGatesFrom_congr (vals1 vals2 : Nat → Bool) (k : Nat) (gs : List B2Gate)
    (hwf : ValidGatesFrom k gs)
    (hagree : ∀ w, w < k → vals1 w = vals2 w) :
    ∀ w, w < k + gs.length → evalGatesFrom vals1 k gs w = evalGatesFrom vals2 k gs w := by
  induction gs generalizing vals1 vals2 k with
  | nil =>
    intro w hw
    exact hagree w (by simpa using hw)
  | cons g gs ih =>
    rcases hwf with ⟨hi1, hi2, hrest⟩
    intro w hw
    simp only [evalGatesFrom]
    apply ih _ _ (k + 1) hrest
    · intro u hu
      by_cases huk : u = k
      · subst huk
        simp [hagree g.in1 hi1, hagree g.in2 hi2]
      · have hne : (u == k) = false := beq_false_of_ne huk
        simp [hne, hagree u (by omega)]
    · simp only [List.length_cons] at hw; omega

/-! ## Section 3: Affine & Quadratic Substitution Model and Circuit Gate Elimination -/

/-- Substitution degree hierarchy: constant (`0`), affine (`1`), quadratic (`2`). -/
inductive SubstKind where
  | const
  | affine
  | quadratic
deriving DecidableEq, Repr, Inhabited

def SubstKind.le : SubstKind → SubstKind → Bool
  | .const,     _          => true
  | .affine,    .const     => false
  | .affine,    _          => true
  | .quadratic, .quadratic => true
  | .quadratic, _          => false

/-- Explicit degree-≤2 polynomial over 𝔽₂: `constBit ⊕ (⨁ linTerms) ⊕ (⨁ quadTerms)`. -/
structure PolyF2 (n : Nat) where
  constBit  : Bool
  linTerms  : List (Fin n)
  quadTerms : List (Fin n × Fin n)
deriving DecidableEq, Repr

def PolyF2.eval {n : Nat} (p : PolyF2 n) (x : Fin n → Bool) : Bool :=
  let lVal := p.linTerms.foldl (fun acc j => xor acc (x j)) p.constBit
  p.quadTerms.foldl (fun acc jk => xor acc (x jk.1 && x jk.2)) lVal

def PolyF2.kind {n : Nat} (p : PolyF2 n) : SubstKind :=
  if !p.quadTerms.isEmpty then .quadratic
  else if !p.linTerms.isEmpty then .affine
  else .const

def PolyF2.const {n : Nat} (c : Bool) : PolyF2 n := ⟨c, [], []⟩
def PolyF2.affine1 {n : Nat} (j : Fin n) (c : Bool) : PolyF2 n := ⟨c, [j], []⟩
def PolyF2.affine {n : Nat} (c : Bool) (ls : List (Fin n)) : PolyF2 n := ⟨c, ls, []⟩
def PolyF2.quadPair {n : Nat} (j k : Fin n) (c : Bool) : PolyF2 n := ⟨c, [], [(j, k)]⟩

theorem PolyF2.kind_const {n : Nat} (c : Bool) : (PolyF2.const (n := n) c).kind = .const := rfl
theorem PolyF2.kind_affine1 {n : Nat} (j : Fin n) (c : Bool) :
    (PolyF2.affine1 j c).kind = .affine := rfl
theorem PolyF2.kind_affine_le {n : Nat} (c : Bool) (ls : List (Fin n)) :
    SubstKind.le (PolyF2.affine c ls).kind .affine = true := by
  cases ls <;> rfl
theorem PolyF2.kind_quadPair {n : Nat} (j k : Fin n) (c : Bool) :
    (PolyF2.quadPair j k c).kind = .quadratic := rfl

theorem PolyF2.eval_const {n : Nat} (c : Bool) (x : Fin n → Bool) :
    (PolyF2.const c).eval x = c := rfl

theorem PolyF2.eval_affine1 {n : Nat} (j : Fin n) (c : Bool) (x : Fin n → Bool) :
    (PolyF2.affine1 j c).eval x = xor c (x j) := rfl

theorem PolyF2.eval_quadPair {n : Nat} (j k : Fin n) (c : Bool) (x : Fin n → Bool) :
    (PolyF2.quadPair j k c).eval x = xor c (x j && x k) := rfl

/-- Single variable-elimination substitution `x_var := poly(x_{-var})` from `n+1` to `n` variables. -/
structure SubstStep (n : Nat) where
  var  : Fin (n + 1)
  poly : PolyF2 n

def SubstStep.kind {n : Nat} (s : SubstStep n) : SubstKind := s.poly.kind

/-- Variety embedding `(Fin n → Bool) → (Fin (n+1) → Bool)` inserting `poly(x)` at coordinate `var`. -/
def SubstStep.embed {n : Nat} (s : SubstStep n) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val < s.var.val then x ⟨k.val, by omega⟩
    else if h2 : k.val = s.var.val then s.poly.eval x
    else x ⟨k.val - 1, by omega⟩

theorem SubstStep.embed_var {n : Nat} (s : SubstStep n) (x : Fin n → Bool) :
    s.embed x s.var = s.poly.eval x := by
  simp [SubstStep.embed]

theorem SubstStep.embed_lt {n : Nat} (s : SubstStep n) (x : Fin n → Bool)
    (k : Fin (n + 1)) (hk : k.val < s.var.val) :
    s.embed x k = x ⟨k.val, by omega⟩ := by
  simp [SubstStep.embed, hk]

theorem SubstStep.embed_gt {n : Nat} (s : SubstStep n) (x : Fin n → Bool)
    (k : Fin (n + 1)) (hk : s.var.val < k.val) :
    s.embed x k = x ⟨k.val - 1, by omega⟩ := by
  have h1 : ¬ (k.val < s.var.val) := by omega
  have h2 : ¬ (k.val = s.var.val) := by omega
  simp [SubstStep.embed, h1, h2]

/-- A sequence of substitution steps of bounded degree `maxKind` reducing `n` vars to `m` vars. -/
inductive SubstSeq (maxKind : SubstKind) : Nat → Nat → Type where
  | nil {n : Nat} : SubstSeq maxKind n n
  | step {n m : Nat} (s : SubstStep n) (hs : SubstKind.le s.kind maxKind = true)
      (rest : SubstSeq maxKind n m) : SubstSeq maxKind (n + 1) m

def SubstSeq.embed {maxKind : SubstKind} : {n m : Nat} → SubstSeq maxKind n m → (Fin m → Bool) → (Fin n → Bool)
  | _, _, .nil, x => x
  | _, _, .step s _ rest, x => s.embed (rest.embed x)

/-- `IsDisperser maxKind n s0 f`: `f` is non-constant on every substituted variety of dimension `m ≥ s0`. -/
def IsDisperser (maxKind : SubstKind) (n s0 : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ m, s0 ≤ m → ∀ seq : SubstSeq maxKind n m, ∃ x y : Fin m → Bool, f (seq.embed x) ≠ f (seq.embed y)

theorem IsDisperser.restrict {maxKind : SubstKind} {n s0 : Nat} {f : (Fin (n + 1) → Bool) → Bool}
    (hf : IsDisperser maxKind (n + 1) s0 f)
    (s : SubstStep n) (hs : SubstKind.le s.kind maxKind = true) :
    IsDisperser maxKind n s0 (fun x => f (s.embed x)) := by
  intro m hm seq
  exact hf m hm (.step s hs seq)

theorem IsDisperser.nonConst {maxKind : SubstKind} {n s0 : Nat} {f : (Fin n → Bool) → Bool}
    (hf : IsDisperser maxKind n s0 f) (hle : s0 ≤ n) :
    ∃ x y : Fin n → Bool, f x ≠ f y :=
  hf n hle .nil

/-! ### Constructive Circuit Substitution, Constant/Bypass Simplification, and Dead-Gate Pruning -/

/-- Symbolic value of an old wire during circuit simplification. -/
inductive WireVal where
  | const (b : Bool)
  | wire (idx : Nat) (neg : Bool)
deriving DecidableEq, Repr, Inhabited

def evalWireVal (vals : Nat → Bool) : WireVal → Bool
  | .const b => b
  | .wire idx neg => xor neg (vals idx)

def ValidWireVal (bound : Nat) : WireVal → Prop
  | .const _ => True
  | .wire idx _ => idx < bound

def WireVal.toOutput : WireVal → B2Output
  | .const b => .const b
  | .wire idx neg => .wire idx neg

theorem evalOutput_toOutput (vals : Nat → Bool) (wv : WireVal) :
    evalOutput vals wv.toOutput = evalWireVal vals wv := by
  cases wv <;> rfl

theorem validOutput_toOutput {bound : Nat} {wv : WireVal} (h : ValidWireVal bound wv) :
    ValidOutput bound wv.toOutput := by
  cases wv <;> exact h

def emitXorWire (nextIdx : Nat) (acc : List B2Gate × WireVal) (w : Nat) :
    List B2Gate × WireVal :=
  match acc.2 with
  | .const c => (acc.1, .wire w c)
  | .wire idx neg =>
    let g : B2Gate := ⟨if neg then B2Op.xnorOp else B2Op.xorOp, idx, w⟩
    (acc.1 ++ [g], .wire (nextIdx + acc.1.length) false)

def emitQuadTerm (nextIdx : Nat) (acc : List B2Gate × WireVal) (jk : Nat × Nat) :
    List B2Gate × WireVal :=
  let (j, k) := jk
  if j == k then
    emitXorWire nextIdx acc j
  else
    let gAnd : B2Gate := ⟨B2Op.andOp, j, k⟩
    let andIdx := nextIdx + acc.1.length
    let gs1 := acc.1 ++ [gAnd]
    match acc.2 with
    | .const c => (gs1, .wire andIdx c)
    | .wire idx neg =>
      let gXor : B2Gate := ⟨if neg then B2Op.xnorOp else B2Op.xorOp, idx, andIdx⟩
      (gs1 ++ [gXor], .wire (nextIdx + gs1.length) false)

/-- Compile any `PolyF2 n` into a valid preamble of `B2Gate`s (0 gates for `const` and single-var `affine`). -/
def compilePolyF2 {n : Nat} (p : PolyF2 n) : List B2Gate × WireVal :=
  let s1 := p.linTerms.foldl (fun acc j => emitXorWire n acc j.val) ([], .const p.constBit)
  p.quadTerms.foldl (fun acc jk => emitQuadTerm n acc (jk.1.val, jk.2.val)) s1

theorem compilePolyF2_const {n : Nat} (c : Bool) :
    compilePolyF2 (PolyF2.const (n := n) c) = ([], .const c) := rfl

theorem compilePolyF2_affine1 {n : Nat} (j : Fin n) (c : Bool) :
    compilePolyF2 (PolyF2.affine1 j c) = ([], .wire j.val c) := rfl

theorem emitXorWire_spec (n : Nat) (acc : List B2Gate × WireVal) (w : Nat)
    (hw : w < n)
    (hwf : ValidGatesFrom n acc.1)
    (hwv : ValidWireVal (n + acc.1.length) acc.2) :
    let res := emitXorWire n acc w
    ValidGatesFrom n res.1 ∧
    ValidWireVal (n + res.1.length) res.2 ∧
    ∀ vals : Nat → Bool,
      evalWireVal (evalGatesFrom vals n res.1) res.2 =
        xor (evalWireVal (evalGatesFrom vals n acc.1) acc.2) (vals w) := by
  cases h2 : acc.2 with
  | const c =>
    simp only [emitXorWire, h2]
    refine ⟨hwf, by dsimp [ValidWireVal]; omega, ?_⟩
    intro vals
    simp only [evalWireVal]
    rw [evalGatesFrom_lt vals n acc.1 w hw]
  | wire idx neg =>
    simp only [emitXorWire, h2]
    simp only [ValidWireVal, h2] at hwv
    let g : B2Gate := ⟨if neg then B2Op.xnorOp else B2Op.xorOp, idx, w⟩
    have hgWf : ValidGatesFrom (n + acc.1.length) [g] := ⟨hwv, by dsimp [g]; omega, trivial⟩
    have hwf' : ValidGatesFrom n (acc.1 ++ [g]) := validGatesFrom_append hwf hgWf
    refine ⟨hwf', ?_, ?_⟩
    · dsimp [ValidWireVal]; simp
    · intro vals
      rw [evalGatesFrom_append]
      simp only [evalWireVal, evalGatesFrom, Bool.false_xor]
      have hself : (n + acc.1.length == n + acc.1.length) = true := beq_self_eq_true _
      simp only [hself, ↓reduceIte]
      rw [evalGatesFrom_lt vals n acc.1 w hw]
      cases neg <;> cases (evalGatesFrom vals n acc.1 idx) <;> cases (vals w) <;> rfl

theorem emitQuadTerm_spec (n : Nat) (acc : List B2Gate × WireVal) (j k : Nat)
    (hj : j < n) (hk : k < n)
    (hwf : ValidGatesFrom n acc.1)
    (hwv : ValidWireVal (n + acc.1.length) acc.2) :
    let res := emitQuadTerm n acc (j, k)
    ValidGatesFrom n res.1 ∧
    ValidWireVal (n + res.1.length) res.2 ∧
    ∀ vals : Nat → Bool,
      evalWireVal (evalGatesFrom vals n res.1) res.2 =
        xor (evalWireVal (evalGatesFrom vals n acc.1) acc.2) (vals j && vals k) := by
  by_cases hjk : j = k
  · subst hjk
    simp only [emitQuadTerm, beq_self_eq_true, ↓reduceIte]
    have hspec := emitXorWire_spec n acc j hj hwf hwv
    refine ⟨hspec.1, hspec.2.1, ?_⟩
    intro vals
    rw [hspec.2.2 vals]
    cases (vals j) <;> rfl
  · have hne : (j == k) = false := beq_false_of_ne hjk
    simp only [emitQuadTerm, hne, Bool.false_eq_true, ↓reduceIte]
    let gAnd : B2Gate := ⟨B2Op.andOp, j, k⟩
    have hgAndWf : ValidGatesFrom (n + acc.1.length) [gAnd] :=
      ⟨by dsimp [gAnd]; omega, by dsimp [gAnd]; omega, trivial⟩
    have hwf1 : ValidGatesFrom n (acc.1 ++ [gAnd]) := validGatesFrom_append hwf hgAndWf
    cases h2 : acc.2 with
    | const c =>
      refine ⟨hwf1, ?_, ?_⟩
      · dsimp [ValidWireVal]; simp
      · intro vals
        rw [evalGatesFrom_append]
        simp only [evalWireVal, evalGatesFrom]
        have hself : (n + acc.1.length == n + acc.1.length) = true := beq_self_eq_true _
        simp only [hself, ↓reduceIte]
        rw [evalGatesFrom_lt vals n acc.1 j hj, evalGatesFrom_lt vals n acc.1 k hk]
        cases c <;> cases (vals j) <;> cases (vals k) <;> rfl
    | wire idx neg =>
      simp only [ValidWireVal, h2] at hwv
      let gXor : B2Gate := ⟨if neg then B2Op.xnorOp else B2Op.xorOp, idx, n + acc.1.length⟩
      have hgXorWf : ValidGatesFrom (n + (acc.1 ++ [gAnd]).length) [gXor] :=
        ⟨by dsimp [gXor]; simp; omega, by dsimp [gXor]; simp, trivial⟩
      have hwf2 : ValidGatesFrom n ((acc.1 ++ [gAnd]) ++ [gXor]) :=
        validGatesFrom_append hwf1 hgXorWf
      refine ⟨hwf2, ?_, ?_⟩
      · dsimp [ValidWireVal]; simp
      · intro vals
        rw [evalGatesFrom_append, evalGatesFrom_append]
        simp only [evalWireVal, evalGatesFrom, Bool.false_xor]
        have hself2 : (n + (acc.1 ++ [gAnd]).length == n + (acc.1 ++ [gAnd]).length) = true :=
          beq_self_eq_true _
        have hself1 : (n + acc.1.length == n + acc.1.length) = true := beq_self_eq_true _
        have hneIdx : (idx == n + acc.1.length) = false := beq_false_of_ne (by omega)
        dsimp only [gAnd, gXor] at hself2 ⊢
        simp only [hself2, hself1, hneIdx, ↓reduceIte, Bool.false_eq_true]
        rw [evalGatesFrom_lt vals n acc.1 j hj, evalGatesFrom_lt vals n acc.1 k hk]
        cases neg <;> cases (evalGatesFrom vals n acc.1 idx) <;> cases (vals j) <;> cases (vals k) <;> rfl

theorem compilePolyF2_spec {n : Nat} (p : PolyF2 n) :
    let res := compilePolyF2 p
    ValidGatesFrom n res.1 ∧
    ValidWireVal (n + res.1.length) res.2 ∧
    ∀ x : Fin n → Bool,
      evalWireVal (evalGatesFrom (initWires n x) n res.1) res.2 = p.eval x := by
  have hLin : ∀ (ls : List (Fin n)) (init : (Fin n → Bool) → Bool) (acc : List B2Gate × WireVal),
      ValidGatesFrom n acc.1 →
      ValidWireVal (n + acc.1.length) acc.2 →
      (∀ x : Fin n → Bool, evalWireVal (evalGatesFrom (initWires n x) n acc.1) acc.2 = init x) →
      let r := ls.foldl (fun a j => emitXorWire n a j.val) acc
      ValidGatesFrom n r.1 ∧
      ValidWireVal (n + r.1.length) r.2 ∧
      ∀ x : Fin n → Bool,
        evalWireVal (evalGatesFrom (initWires n x) n r.1) r.2 =
          ls.foldl (fun b j => xor b (x j)) (init x) := by
    intro ls
    induction ls with
    | nil =>
      intro init acc hwf hwv hev
      exact ⟨hwf, hwv, hev⟩
    | cons j js ih =>
      intro init acc hwf hwv hev
      have hs := emitXorWire_spec n acc j.val j.isLt hwf hwv
      apply ih (fun x => xor (init x) (x j)) (emitXorWire n acc j.val) hs.1 hs.2.1
      intro x
      rw [hs.2.2 (initWires n x), hev x]
      simp [initWires, j.isLt]
  have hQuad : ∀ (qs : List (Fin n × Fin n)) (init : (Fin n → Bool) → Bool) (acc : List B2Gate × WireVal),
      ValidGatesFrom n acc.1 →
      ValidWireVal (n + acc.1.length) acc.2 →
      (∀ x : Fin n → Bool, evalWireVal (evalGatesFrom (initWires n x) n acc.1) acc.2 = init x) →
      let r := qs.foldl (fun a jk => emitQuadTerm n a (jk.1.val, jk.2.val)) acc
      ValidGatesFrom n r.1 ∧
      ValidWireVal (n + r.1.length) r.2 ∧
      ∀ x : Fin n → Bool,
        evalWireVal (evalGatesFrom (initWires n x) n r.1) r.2 =
          qs.foldl (fun b jk => xor b (x jk.1 && x jk.2)) (init x) := by
    intro qs
    induction qs with
    | nil =>
      intro init acc hwf hwv hev
      exact ⟨hwf, hwv, hev⟩
    | cons jk jks ih =>
      intro init acc hwf hwv hev
      have hs := emitQuadTerm_spec n acc jk.1.val jk.2.val jk.1.isLt jk.2.isLt hwf hwv
      apply ih (fun x => xor (init x) (x jk.1 && x jk.2)) (emitQuadTerm n acc (jk.1.val, jk.2.val)) hs.1 hs.2.1
      intro x
      rw [hs.2.2 (initWires n x), hev x]
      simp [initWires, jk.1.isLt, jk.2.isLt]
  have h1 := hLin p.linTerms (fun _ => p.constBit) ([], .const p.constBit) trivial trivial (fun _ => rfl)
  exact hQuad p.quadTerms (fun x => p.linTerms.foldl (fun b j => xor b (x j)) p.constBit) _ h1.1 h1.2.1 h1.2.2

/-- Simplify a single gate `(op, v1, v2)`, eliminating constant, unary/bypassed, and diagonal gates. -/
def simplifyGate (n : Nat) (acc : List B2Gate) (op : B2Op) (v1 v2 : WireVal) :
    List B2Gate × WireVal :=
  match v1, v2 with
  | .const a, .const b => (acc, .const (evalOp op a b))
  | .const a, .wire w neg =>
    let r0 := evalOp op a neg
    let r1 := evalOp op a (!neg)
    if r0 == r1 then (acc, .const r0) else (acc, .wire w r0)
  | .wire w neg, .const b =>
    let r0 := evalOp op neg b
    let r1 := evalOp op (!neg) b
    if r0 == r1 then (acc, .const r0) else (acc, .wire w r0)
  | .wire w1 n1, .wire w2 n2 =>
    if w1 == w2 then
      let r0 := evalOp op n1 n2
      let r1 := evalOp op (!n1) (!n2)
      if r0 == r1 then (acc, .const r0) else (acc, .wire w1 r0)
    else
      let op' := op.applyNeg n1 n2
      if op'.isConst then (acc, .const op'.tt00)
      else match op'.asLeftOnly with
        | some neg => (acc, .wire w1 neg)
        | none => match op'.asRightOnly with
          | some neg => (acc, .wire w2 neg)
          | none =>
            (acc ++ [⟨op', w1, w2⟩], .wire (n + acc.length) false)

theorem simplifyGate_len_le (n : Nat) (acc : List B2Gate) (op : B2Op) (v1 v2 : WireVal) :
    (simplifyGate n acc op v1 v2).1.length ≤ acc.length + 1 := by
  cases v1 <;> cases v2 <;> simp only [simplifyGate]
  · omega
  · split <;> (dsimp; omega)
  · split <;> (dsimp; omega)
  · split
    · split <;> (dsimp; omega)
    · split
      · dsimp; omega
      · split
        · dsimp; omega
        · split
          · dsimp; omega
          · simp

theorem simplifyGate_constL_no_emit (n : Nat) (acc : List B2Gate) (op : B2Op) (a : Bool) (v2 : WireVal) :
    (simplifyGate n acc op (.const a) v2).1 = acc := by
  cases v2 <;> simp only [simplifyGate]
  split <;> rfl

theorem simplifyGate_constR_no_emit (n : Nat) (acc : List B2Gate) (op : B2Op) (v1 : WireVal) (b : Bool) :
    (simplifyGate n acc op v1 (.const b)).1 = acc := by
  cases v1 <;> simp only [simplifyGate]
  split <;> rfl

theorem simplifyGate_sameWire_no_emit (n : Nat) (acc : List B2Gate) (op : B2Op) (w : Nat) (n1 n2 : Bool) :
    (simplifyGate n acc op (.wire w n1) (.wire w n2)).1 = acc := by
  simp only [simplifyGate, beq_self_eq_true, ↓reduceIte]
  split <;> rfl

theorem simplifyGate_spec (n : Nat) (acc : List B2Gate) (op : B2Op) (v1 v2 : WireVal)
    (hwf : ValidGatesFrom n acc)
    (hv1 : ValidWireVal (n + acc.length) v1)
    (hv2 : ValidWireVal (n + acc.length) v2) :
    let res := simplifyGate n acc op v1 v2
    ValidGatesFrom n res.1 ∧
    ValidWireVal (n + res.1.length) res.2 ∧
    acc.length ≤ res.1.length ∧
    (∀ vals u, u < n + acc.length →
      evalGatesFrom vals n res.1 u = evalGatesFrom vals n acc u) ∧
    (∀ vals,
      evalWireVal (evalGatesFrom vals n res.1) res.2 =
        evalOp op (evalWireVal (evalGatesFrom vals n acc) v1)
                  (evalWireVal (evalGatesFrom vals n acc) v2)) := by
  cases v1 with
  | const a =>
    cases v2 with
    | const b =>
      refine ⟨hwf, trivial, Nat.le_refl _, fun _ _ _ => rfl, fun _ => rfl⟩
    | wire w neg =>
      simp only [simplifyGate]
      by_cases heq : (evalOp op a neg == evalOp op a (!neg)) = true
      · simp only [heq, ↓reduceIte]
        have hEq : evalOp op a neg = evalOp op a (!neg) := eq_of_beq heq
        refine ⟨hwf, trivial, Nat.le_refl _, by simp, ?_⟩
        intro vals
        simp only [evalWireVal]
        cases (evalGatesFrom vals n acc w) <;> cases neg <;> simp_all
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hNe : evalOp op a neg ≠ evalOp op a (!neg) := fun h => heq (beq_iff_eq.mpr h)
        refine ⟨hwf, hv2, Nat.le_refl _, by simp, ?_⟩
        intro vals
        simp only [evalWireVal]
        cases h0 : evalOp op a neg <;> cases h1 : evalOp op a (!neg) <;>
          cases (evalGatesFrom vals n acc w) <;> cases neg <;> simp_all
  | wire w neg =>
    cases v2 with
    | const b =>
      simp only [simplifyGate]
      by_cases heq : (evalOp op neg b == evalOp op (!neg) b) = true
      · simp only [heq, ↓reduceIte]
        have hEq : evalOp op neg b = evalOp op (!neg) b := eq_of_beq heq
        refine ⟨hwf, trivial, Nat.le_refl _, by simp, ?_⟩
        intro vals
        simp only [evalWireVal]
        cases (evalGatesFrom vals n acc w) <;> cases neg <;> simp_all
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hNe : evalOp op neg b ≠ evalOp op (!neg) b := fun h => heq (beq_iff_eq.mpr h)
        refine ⟨hwf, hv1, Nat.le_refl _, by simp, ?_⟩
        intro vals
        simp only [evalWireVal]
        cases h0 : evalOp op neg b <;> cases h1 : evalOp op (!neg) b <;>
          cases (evalGatesFrom vals n acc w) <;> cases neg <;> simp_all
    | wire w2 n2 =>
      simp only [simplifyGate]
      by_cases hww : (w == w2) = true
      · have hEqW : w = w2 := eq_of_beq hww
        subst hEqW
        simp only [hww, ↓reduceIte]
        by_cases heq : (evalOp op neg n2 == evalOp op (!neg) (!n2)) = true
        · simp only [heq, ↓reduceIte]
          have hEq : evalOp op neg n2 = evalOp op (!neg) (!n2) := eq_of_beq heq
          refine ⟨hwf, trivial, Nat.le_refl _, by simp, ?_⟩
          intro vals
          simp only [evalWireVal]
          cases (evalGatesFrom vals n acc w) <;> cases neg <;> cases n2 <;> simp_all
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          have hNe : evalOp op neg n2 ≠ evalOp op (!neg) (!n2) := fun h => heq (beq_iff_eq.mpr h)
          refine ⟨hwf, hv1, Nat.le_refl _, by simp, ?_⟩
          intro vals
          simp only [evalWireVal]
          cases h0 : evalOp op neg n2 <;> cases h1 : evalOp op (!neg) (!n2) <;>
            cases (evalGatesFrom vals n acc w) <;> cases neg <;> cases n2 <;> simp_all
      · simp only [hww, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : (op.applyNeg neg n2).isConst = true
        · simp only [hc, ↓reduceIte]
          refine ⟨hwf, trivial, Nat.le_refl _, by simp, ?_⟩
          intro vals
          simp only [evalWireVal]
          rw [← evalOp_applyNeg, isConst_eval _ hc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          cases hL : (op.applyNeg neg n2).asLeftOnly with
          | some nl =>
            refine ⟨hwf, hv1, Nat.le_refl _, fun _ _ _ => rfl, ?_⟩
            intro vals
            simp only [evalWireVal]
            rw [← evalOp_applyNeg, asLeftOnly_spec _ nl hL]
          | none =>
            cases hR : (op.applyNeg neg n2).asRightOnly with
            | some nr =>
              refine ⟨hwf, hv2, Nat.le_refl _, fun _ _ _ => rfl, ?_⟩
              intro vals
              simp only [evalWireVal]
              rw [← evalOp_applyNeg, asRightOnly_spec _ nr hR]
            | none =>
              let gNew : B2Gate := ⟨op.applyNeg neg n2, w, w2⟩
              have hwf' : ValidGatesFrom n (acc ++ [gNew]) :=
                validGatesFrom_append hwf ⟨hv1, hv2, trivial⟩
              refine ⟨hwf', by dsimp [ValidWireVal]; simp, by simp, ?_, ?_⟩
              · intro vals u hu
                rw [evalGatesFrom_append]
                exact evalGatesFrom_lt _ _ _ _ hu
              · intro vals
                rw [evalGatesFrom_append]
                simp only [evalWireVal, evalGatesFrom, Bool.false_xor]
                have hself : (n + acc.length == n + acc.length) = true := beq_self_eq_true _
                simp only [hself, ↓reduceIte]
                rw [evalOp_applyNeg]

/-- Walk `oldGates` in topological order starting at `oldIdx`, simplifying against `env`. -/
def simplifyGatesLoop (n : Nat) (oldIdx : Nat) (acc : List B2Gate) (env : Nat → WireVal) :
    List B2Gate → List B2Gate × (Nat → WireVal)
  | [] => (acc, env)
  | g :: gs =>
    let (acc', wv) := simplifyGate n acc g.op (env g.in1) (env g.in2)
    let env' := fun w => if w == oldIdx then wv else env w
    simplifyGatesLoop n (oldIdx + 1) acc' env' gs

theorem simplifyGatesLoop_spec (n oldIdx : Nat) (acc : List B2Gate) (env : Nat → WireVal)
    (gs : List B2Gate)
    (hwfAcc : ValidGatesFrom n acc)
    (hwfGs : ValidGatesFrom oldIdx gs)
    (henvValid : ∀ w, w < oldIdx → ValidWireVal (n + acc.length) (env w))
    (oldVals newVals : Nat → Bool)
    (hmatch : ∀ w, w < oldIdx → evalWireVal (evalGatesFrom newVals n acc) (env w) = oldVals w) :
    let res := simplifyGatesLoop n oldIdx acc env gs
    ValidGatesFrom n res.1 ∧
    (∀ w, w < oldIdx + gs.length → ValidWireVal (n + res.1.length) (res.2 w)) ∧
    (∀ w, w < oldIdx + gs.length →
      evalWireVal (evalGatesFrom newVals n res.1) (res.2 w) = evalGatesFrom oldVals oldIdx gs w) := by
  induction gs generalizing oldIdx acc env oldVals with
  | nil =>
    refine ⟨hwfAcc, ?_, ?_⟩
    · intro w hw; exact henvValid w (by simpa using hw)
    · intro w hw; exact hmatch w (by simpa using hw)
  | cons g gs ih =>
    rcases hwfGs with ⟨hi1, hi2, hrest⟩
    simp only [simplifyGatesLoop]
    have hsg := simplifyGate_spec n acc g.op (env g.in1) (env g.in2)
      hwfAcc (henvValid g.in1 hi1) (henvValid g.in2 hi2)
    rcases hsg with ⟨hwf', hwv', hlen, hpres, heval⟩
    let res1 := simplifyGate n acc g.op (env g.in1) (env g.in2)
    have henv'Valid : ∀ w, w < oldIdx + 1 → ValidWireVal (n + res1.1.length)
        (if w == oldIdx then res1.2 else env w) := by
      intro w hw
      by_cases hwo : w = oldIdx
      · subst hwo; simp only [beq_self_eq_true, ↓reduceIte]; exact hwv'
      · have hne : (w == oldIdx) = false := beq_false_of_ne hwo
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hv := henvValid w (by omega)
        cases hEw : env w with
        | const _ => trivial
        | wire idx _ =>
          simp only [ValidWireVal, hEw] at hv ⊢
          dsimp [res1]
          omega
    have hmatch' : ∀ w, w < oldIdx + 1 →
        evalWireVal (evalGatesFrom newVals n res1.1) (if w == oldIdx then res1.2 else env w) =
          (if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w) := by
      intro w hw
      by_cases hwo : w = oldIdx
      · subst hwo
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [heval newVals, hmatch g.in1 hi1, hmatch g.in2 hi2]
      · have hne : (w == oldIdx) = false := beq_false_of_ne hwo
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hv := henvValid w (by omega)
        rw [← hmatch w (by omega)]
        cases hEw : env w with
        | const _ => rfl
        | wire idx neg =>
          simp only [evalWireVal]
          simp only [ValidWireVal, hEw] at hv
          rw [hpres newVals idx hv]
    have hIH := ih (oldIdx + 1) res1.1 (fun w => if w == oldIdx then res1.2 else env w)
      hwf' hrest henv'Valid
      (fun w => if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w)
      hmatch'
    refine ⟨hIH.1, ?_, ?_⟩
    · intro w hw
      exact hIH.2.1 w (by simp only [List.length_cons] at hw; omega)
    · intro w hw
      exact hIH.2.2 w (by simp only [List.length_cons] at hw; omega)

/-- Count how many gates in `gs` directly read wire `target` (either `in1` or `in2`). -/
def countReads (target : Nat) : List B2Gate → Nat
  | [] => 0
  | g :: gs => (if g.in1 == target || g.in2 == target then 1 else 0) + countReads target gs

/-- Count how many gates in `gs` take inputs `{w1, w2}` (in either order). -/
def countPairReads (w1 w2 : Nat) : List B2Gate → Nat
  | [] => 0
  | g :: gs =>
    (if (g.in1 == w1 && g.in2 == w2) || (g.in1 == w2 && g.in2 == w1) then 1 else 0) +
      countPairReads w1 w2 gs

theorem simplifyGatesLoop_const_elim (n oldIdx target : Nat) (c : Bool)
    (acc : List B2Gate) (env : Nat → WireVal) (gs : List B2Gate)
    (htarget : target < oldIdx) (henvT : env target = .const c) :
    (simplifyGatesLoop n oldIdx acc env gs).1.length + countReads target gs ≤
      acc.length + gs.length := by
  induction gs generalizing oldIdx acc env with
  | nil => simp [simplifyGatesLoop, countReads]
  | cons g gs ih =>
    simp only [simplifyGatesLoop, countReads, List.length_cons]
    have hT' : (if target == oldIdx then (simplifyGate n acc g.op (env g.in1) (env g.in2)).2 else env target) = .const c := by
      have hne : (target == oldIdx) = false := beq_false_of_ne (by omega)
      simp [hne, henvT]
    have hIH := ih (oldIdx + 1) (simplifyGate n acc g.op (env g.in1) (env g.in2)).1
      (fun w => if w == oldIdx then (simplifyGate n acc g.op (env g.in1) (env g.in2)).2 else env w)
      (by omega) hT'
    by_cases hread : (g.in1 == target || g.in2 == target) = true
    · simp only [hread, ↓reduceIte]
      have hno : (simplifyGate n acc g.op (env g.in1) (env g.in2)).1 = acc := by
        cases h1 : (g.in1 == target) with
        | true =>
          have heq1 : g.in1 = target := eq_of_beq h1
          rw [heq1, henvT]
          exact simplifyGate_constL_no_emit n acc g.op c (env g.in2)
        | false =>
          have heq2 : g.in2 = target := by simp [h1] at hread; exact hread
          rw [heq2, henvT]
          exact simplifyGate_constR_no_emit n acc g.op (env g.in1) c
      rw [hno] at hIH ⊢
      omega
    · simp only [hread, Bool.false_eq_true, ↓reduceIte]
      have hle := simplifyGate_len_le n acc g.op (env g.in1) (env g.in2)
      omega

theorem simplifyGatesLoop_sameWire_elim (n oldIdx w1 w2 targetW : Nat) (n1 n2 : Bool)
    (acc : List B2Gate) (env : Nat → WireVal) (gs : List B2Gate)
    (hw1 : w1 < oldIdx) (hw2 : w2 < oldIdx)
    (he1 : env w1 = .wire targetW n1) (he2 : env w2 = .wire targetW n2) :
    (simplifyGatesLoop n oldIdx acc env gs).1.length + countPairReads w1 w2 gs ≤
      acc.length + gs.length := by
  induction gs generalizing oldIdx acc env with
  | nil => simp [simplifyGatesLoop, countPairReads]
  | cons g gs ih =>
    simp only [simplifyGatesLoop, countPairReads, List.length_cons]
    have hne1 : (w1 == oldIdx) = false := beq_false_of_ne (by omega)
    have hne2 : (w2 == oldIdx) = false := beq_false_of_ne (by omega)
    have hIH := ih (oldIdx + 1) (simplifyGate n acc g.op (env g.in1) (env g.in2)).1
      (fun w => if w == oldIdx then (simplifyGate n acc g.op (env g.in1) (env g.in2)).2 else env w)
      (by omega) (by omega) (by simp [hne1, he1]) (by simp [hne2, he2])
    by_cases hpair : ((g.in1 == w1 && g.in2 == w2) || (g.in1 == w2 && g.in2 == w1)) = true
    · simp only [hpair, ↓reduceIte]
      have hno : (simplifyGate n acc g.op (env g.in1) (env g.in2)).1 = acc := by
        cases hA : (g.in1 == w1 && g.in2 == w2) with
        | true =>
          have ⟨h1, h2⟩ : g.in1 = w1 ∧ g.in2 = w2 := by
            have := Bool.and_eq_true_iff.mp hA
            exact ⟨eq_of_beq this.1, eq_of_beq this.2⟩
          rw [h1, h2, he1, he2]
          exact simplifyGate_sameWire_no_emit n acc g.op targetW n1 n2
        | false =>
          have ⟨h1, h2⟩ : g.in1 = w2 ∧ g.in2 = w1 := by
            simp [hA] at hpair; exact hpair
          rw [h1, h2, he1, he2]
          exact simplifyGate_sameWire_no_emit n acc g.op targetW n2 n1
      rw [hno] at hIH ⊢
      omega
    · simp only [hpair, Bool.false_eq_true, ↓reduceIte]
      have hle := simplifyGate_len_le n acc g.op (env g.in1) (env g.in2)
      omega

/-! ### Dead-Gate Pruning (Backward Reachability + Wire Remapping) -/

/-- Backward reachability pass marking every gate wire needed to compute `used`. -/
def markUsedBack (n : Nat) : List B2Gate → (Nat → Bool) → (Nat → Bool)
  | [], used => used
  | g :: gs, used =>
    let used' := markUsedBack (n + 1) gs used
    if used' n then
      fun w => used' w || (w == g.in1) || (w == g.in2)
    else
      used'

def ClosedUsed : Nat → List B2Gate → (Nat → Bool) → Prop
  | _, [], _ => True
  | k, g :: gs, used =>
    (used k = true → used g.in1 = true ∧ used g.in2 = true) ∧
    ClosedUsed (k + 1) gs used

theorem markUsedBack_mono (k : Nat) (gs : List B2Gate) (used : Nat → Bool) (w : Nat) :
    used w = true → markUsedBack k gs used w = true := by
  induction gs generalizing k with
  | nil => intro h; exact h
  | cons g gs ih =>
    intro h
    simp only [markUsedBack]
    have h' := ih (k + 1) h
    split
    · simp [h']
    · exact h'

theorem markUsedBack_closed (k : Nat) (gs : List B2Gate) (used : Nat → Bool)
    (hwf : ValidGatesFrom k gs) :
    ClosedUsed k gs (markUsedBack k gs used) := by
  induction gs generalizing k with
  | nil => trivial
  | cons g gs ih =>
    rcases hwf with ⟨hi1, hi2, hrest⟩
    have hIH := ih (k + 1) hrest
    simp only [ClosedUsed, markUsedBack]
    by_cases hkn : markUsedBack (k + 1) gs used k = true
    · simp only [hkn, ↓reduceIte]
      constructor
      · intro _
        exact ⟨by simp, by simp⟩
      · have hlift : ∀ m (hs : List B2Gate) (u : Nat → Bool),
            k < m → ClosedUsed m hs u →
            ClosedUsed m hs (fun w => u w || (w == g.in1) || (w == g.in2)) := by
          intro m hs u hkm hcl
          induction hs generalizing m with
          | nil => trivial
          | cons g' hs' ih' =>
            rcases hcl with ⟨hc1, hc2⟩
            refine ⟨?_, ih' (m + 1) (by omega) hc2⟩
            intro hu
            have hne1 : (m == g.in1) = false := beq_false_of_ne (by omega)
            have hne2 : (m == g.in2) = false := beq_false_of_ne (by omega)
            have hum : u m = true := by simp [hne1, hne2] at hu; exact hu
            have ⟨h1, h2⟩ := hc1 hum
            exact ⟨by simp [h1], by simp [h2]⟩
        exact hlift (k + 1) gs _ (by omega) hIH
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => False.elim h, hIH⟩

/-- Forward compaction removing every gate with `used oldIdx = false`. -/
def compactGatesLoop (n oldIdx : Nat) (used : Nat → Bool)
    (acc : List B2Gate) (remap : Nat → Nat) :
    List B2Gate → List B2Gate × (Nat → Nat)
  | [] => (acc, remap)
  | g :: gs =>
    if used oldIdx then
      let g' : B2Gate := ⟨g.op, remap g.in1, remap g.in2⟩
      let newIdx := n + acc.length
      let remap' := fun w => if w == oldIdx then newIdx else remap w
      compactGatesLoop n (oldIdx + 1) used (acc ++ [g']) remap' gs
    else
      compactGatesLoop n (oldIdx + 1) used acc remap gs

theorem compactGatesLoop_len_le (n oldIdx : Nat) (used : Nat → Bool)
    (acc : List B2Gate) (remap : Nat → Nat) (gs : List B2Gate) :
    (compactGatesLoop n oldIdx used acc remap gs).1.length ≤ acc.length + gs.length := by
  induction gs generalizing oldIdx acc remap with
  | nil => simp [compactGatesLoop]
  | cons g gs ih =>
    simp only [compactGatesLoop, List.length_cons]
    split
    · have h := ih (oldIdx + 1) (acc ++ [⟨g.op, remap g.in1, remap g.in2⟩])
        (fun w => if w == oldIdx then n + acc.length else remap w)
      simp only [List.length_append, List.length_singleton] at h
      omega
    · have h := ih (oldIdx + 1) acc remap
      omega

theorem compactGatesLoop_spec (n oldIdx : Nat) (used : Nat → Bool)
    (acc : List B2Gate) (remap : Nat → Nat) (gs : List B2Gate)
    (hwfAcc : ValidGatesFrom n acc)
    (hwfGs : ValidGatesFrom oldIdx gs)
    (hcl : ClosedUsed oldIdx gs used)
    (hremapValid : ∀ w, w < oldIdx → used w = true → remap w < n + acc.length)
    (oldVals newVals : Nat → Bool)
    (hmatch : ∀ w, w < oldIdx → used w = true →
      evalGatesFrom newVals n acc (remap w) = oldVals w) :
    let res := compactGatesLoop n oldIdx used acc remap gs
    ValidGatesFrom n res.1 ∧
    (∀ w, w < oldIdx + gs.length → used w = true → res.2 w < n + res.1.length) ∧
    (∀ w, w < oldIdx + gs.length → used w = true →
      evalGatesFrom newVals n res.1 (res.2 w) = evalGatesFrom oldVals oldIdx gs w) := by
  induction gs generalizing oldIdx acc remap oldVals with
  | nil =>
    refine ⟨hwfAcc, ?_, ?_⟩
    · intro w hw hu; exact hremapValid w (by simpa using hw) hu
    · intro w hw hu; exact hmatch w (by simpa using hw) hu
  | cons g gs ih =>
    rcases hwfGs with ⟨hi1, hi2, hrest⟩
    rcases hcl with ⟨hcl0, hclRest⟩
    simp only [compactGatesLoop]
    by_cases hu : used oldIdx = true
    · simp only [hu, ↓reduceIte]
      have ⟨hu1, hu2⟩ := hcl0 hu
      have hr1 := hremapValid g.in1 hi1 hu1
      have hr2 := hremapValid g.in2 hi2 hu2
      let g' : B2Gate := ⟨g.op, remap g.in1, remap g.in2⟩
      have hwf' : ValidGatesFrom n (acc ++ [g']) :=
        validGatesFrom_append hwfAcc ⟨hr1, hr2, trivial⟩
      have hremap' : ∀ w, w < oldIdx + 1 → used w = true →
          (if w == oldIdx then n + acc.length else remap w) < n + (acc ++ [g']).length := by
        intro w hw huw
        by_cases hwo : w = oldIdx
        · subst hwo; simp
        · have hne : (w == oldIdx) = false := beq_false_of_ne hwo
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          have := hremapValid w (by omega) huw
          omega
      have hmatch' : ∀ w, w < oldIdx + 1 → used w = true →
          evalGatesFrom newVals n (acc ++ [g'])
            (if w == oldIdx then n + acc.length else remap w) =
            (if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w) := by
        intro w hw huw
        rw [evalGatesFrom_append]
        by_cases hwo : w = oldIdx
        · subst hwo
          simp only [beq_self_eq_true, ↓reduceIte, evalGatesFrom, g']
          rw [hmatch g.in1 hi1 hu1, hmatch g.in2 hi2 hu2]
        · have hne : (w == oldIdx) = false := beq_false_of_ne hwo
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [evalGatesFrom_lt _ _ _ _ (hremapValid w (by omega) huw)]
          exact hmatch w (by omega) huw
      have hIH := ih (oldIdx + 1) (acc ++ [g'])
        (fun w => if w == oldIdx then n + acc.length else remap w)
        hwf' hrest hclRest hremap'
        (fun w => if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w)
        hmatch'
      refine ⟨hIH.1, ?_, ?_⟩
      · intro w hw huw; exact hIH.2.1 w (by simp only [List.length_cons] at hw; omega) huw
      · intro w hw huw; exact hIH.2.2 w (by simp only [List.length_cons] at hw; omega) huw
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      have hremap' : ∀ w, w < oldIdx + 1 → used w = true → remap w < n + acc.length := by
        intro w hw huw
        have hne : w ≠ oldIdx := fun h => hu (h ▸ huw)
        exact hremapValid w (by omega) huw
      have hmatch' : ∀ w, w < oldIdx + 1 → used w = true →
          evalGatesFrom newVals n acc (remap w) =
            (if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w) := by
        intro w hw huw
        have hne : w ≠ oldIdx := fun h => hu (h ▸ huw)
        have hbeq : (w == oldIdx) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact hmatch w (by omega) huw
      have hIH := ih (oldIdx + 1) acc remap
        hwfAcc hrest hclRest hremap'
        (fun w => if w == oldIdx then evalOp g.op (oldVals g.in1) (oldVals g.in2) else oldVals w)
        hmatch'
      refine ⟨hIH.1, ?_, ?_⟩
      · intro w hw huw; exact hIH.2.1 w (by simp only [List.length_cons] at hw; omega) huw
      · intro w hw huw; exact hIH.2.2 w (by simp only [List.length_cons] at hw; omega) huw

/-- Prune all dead (unreachable from `out`) gates from a `B2Circuit n`. -/
def pruneDeadGates {n : Nat} (C : B2Circuit n) : B2Circuit n :=
  match C with
  | ⟨gates, .const b, _, _⟩ => ⟨[], .const b, trivial, trivial⟩
  | ⟨gates, .wire idx neg, wf, outWf⟩ =>
    let used0 : Nat → Bool := fun w => w == idx
    let used := markUsedBack n gates used0
    let res := compactGatesLoop n n used [] id gates
    have hcl := markUsedBack_closed n gates used0 wf
    have hspec := compactGatesLoop_spec n n used [] id gates trivial wf hcl
      (fun w hw _ => by simpa using hw) (fun _ => false) (fun _ => false) (fun _ _ _ => rfl)
    have hidxUsed : used idx = true := markUsedBack_mono n gates used0 idx (beq_self_eq_true idx)
    ⟨res.1, .wire (res.2 idx) neg, hspec.1, hspec.2.1 idx outWf hidxUsed⟩

theorem pruneDeadGates_size_le {n : Nat} (C : B2Circuit n) :
    (pruneDeadGates C).size ≤ C.size := by
  cases C with
  | mk gates out wf outWf =>
    cases out with
    | const b => exact Nat.zero_le _
    | wire idx neg =>
      dsimp [pruneDeadGates, B2Circuit.size]
      have h := compactGatesLoop_len_le n n (markUsedBack n gates (fun w => w == idx)) [] id gates
      simpa using h

theorem pruneDeadGates_eval {n : Nat} (C : B2Circuit n) (x : Fin n → Bool) :
    evalB2 (pruneDeadGates C) x = evalB2 C x := by
  cases C with
  | mk gates out wf outWf =>
    cases out with
    | const b => rfl
    | wire idx neg =>
      dsimp [pruneDeadGates, evalB2, evalOutput]
      let used0 : Nat → Bool := fun w => w == idx
      let used := markUsedBack n gates used0
      have hcl := markUsedBack_closed n gates used0 wf
      have hspec := compactGatesLoop_spec n n used [] id gates trivial wf hcl
        (fun w hw _ => by simpa using hw) (initWires n x) (initWires n x) (fun _ _ _ => rfl)
      have hidxUsed : used idx = true := markUsedBack_mono n gates used0 idx (beq_self_eq_true idx)
      rw [hspec.2.2 idx outWf hidxUsed]

/-- Apply any substitution step `s : SubstStep n` (`const` / `affine` / `quadratic`) to a `B2Circuit (n+1)`,
    eliminating constant, bypassed, and diagonal gates while preserving exact evaluation on `s.embed`. -/
def applySubstRaw {n : Nat} (C : B2Circuit (n + 1)) (s : SubstStep n) : B2Circuit n :=
  let pre := compilePolyF2 s.poly
  let env0 : Nat → WireVal := fun w =>
    if w < s.var.val then .wire w false
    else if w == s.var.val then pre.2
    else .wire (w - 1) false
  let res := simplifyGatesLoop n (n + 1) pre.1 env0 C.gates
  let out' : B2Output :=
    match C.out with
    | .const b => .const b
    | .wire idx neg =>
      match res.2 idx with
      | .const b => .const (xor neg b)
      | .wire w n' => .wire w (xor neg n')
  have hpre := compilePolyF2_spec s.poly
  have henvValid : ∀ w, w < n + 1 → ValidWireVal (n + pre.1.length) (env0 w) := by
    intro w hw
    dsimp [env0]
    by_cases h1 : w < s.var.val
    · simp only [h1, ↓reduceIte, ValidWireVal]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = s.var.val
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte]; exact hpre.2.1
      · have hne : (w == s.var.val) = false := beq_false_of_ne h2
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ValidWireVal]; omega
  let x0 : Fin n → Bool := fun _ => false
  have hmatch0 : ∀ w, w < n + 1 →
      evalWireVal (evalGatesFrom (initWires n x0) n pre.1) (env0 w) =
        initWires (n + 1) (s.embed x0) w := by
    intro w hw
    simp only [env0, initWires, hw, ↓reduceDIte, SubstStep.embed]
    by_cases h1 : w < s.var.val
    · simp only [h1, ↓reduceIte, ↓reduceDIte, evalWireVal, Bool.false_xor]
      rw [evalGatesFrom_lt _ _ _ _ (by omega)]
      simp [initWires, show w < n by omega]
    · by_cases h2 : w = s.var.val
      · subst h2
        simp only [h1, ↓reduceIte, beq_self_eq_true, ↓reduceDIte]
        exact hpre.2.2 x0
      · have hne : (w == s.var.val) = false := beq_false_of_ne h2
        simp only [h1, h2, hne, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, evalWireVal, Bool.false_xor]
        rw [evalGatesFrom_lt _ _ _ _ (by omega)]
        simp [initWires, show w - 1 < n by omega]
  have hloop0 := simplifyGatesLoop_spec n (n + 1) pre.1 env0 C.gates hpre.1 C.wf henvValid
    (initWires (n + 1) (s.embed x0)) (initWires n x0) hmatch0
  have houtWf : ValidOutput (n + res.1.length) out' := by
    dsimp [out']
    cases hout : C.out with
    | const b => trivial
    | wire idx neg =>
      have hidx : idx < n + 1 + C.gates.length := by
        have := C.outWf; rw [hout] at this; exact this
      have hv := hloop0.2.1 idx hidx
      dsimp
      cases hres : res.2 idx with
      | const _ => trivial
      | wire w n' =>
        change ValidWireVal (n + res.1.length) (res.2 idx) at hv
        rw [hres] at hv
        exact hv
  ⟨res.1, out', hloop0.1, houtWf⟩

def applySubstCircuit {n : Nat} (C : B2Circuit (n + 1)) (s : SubstStep n) : B2Circuit n :=
  pruneDeadGates (applySubstRaw C s)

theorem applySubstRaw_eval {n : Nat} (C : B2Circuit (n + 1)) (s : SubstStep n) (x : Fin n → Bool) :
    evalB2 (applySubstRaw C s) x = evalB2 C (s.embed x) := by
  cases C with
  | mk gates out wf outWf =>
    dsimp [applySubstRaw, evalB2]
    let pre := compilePolyF2 s.poly
    let env0 : Nat → WireVal := fun w =>
      if w < s.var.val then .wire w false
      else if w == s.var.val then pre.2
      else .wire (w - 1) false
    have hpre := compilePolyF2_spec s.poly
    have henvValid : ∀ w, w < n + 1 → ValidWireVal (n + pre.1.length) (env0 w) := by
      intro w hw
      dsimp [env0]
      by_cases h1 : w < s.var.val
      · simp only [h1, ↓reduceIte, ValidWireVal]; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : w = s.var.val
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte]; exact hpre.2.1
        · have hne : (w == s.var.val) = false := beq_false_of_ne h2
          simp only [hne, Bool.false_eq_true, ↓reduceIte, ValidWireVal]; omega
    have hmatch : ∀ w, w < n + 1 →
        evalWireVal (evalGatesFrom (initWires n x) n pre.1) (env0 w) =
          initWires (n + 1) (s.embed x) w := by
      intro w hw
      simp only [env0, initWires, hw, ↓reduceDIte, SubstStep.embed]
      by_cases h1 : w < s.var.val
      · simp only [h1, ↓reduceIte, ↓reduceDIte, evalWireVal, Bool.false_xor]
        rw [evalGatesFrom_lt _ _ _ _ (by omega)]
        simp [initWires, show w < n by omega]
      · by_cases h2 : w = s.var.val
        · subst h2
          simp only [h1, ↓reduceIte, beq_self_eq_true, ↓reduceDIte]
          exact hpre.2.2 x
        · have hne : (w == s.var.val) = false := beq_false_of_ne h2
          simp only [h1, h2, hne, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, evalWireVal, Bool.false_xor]
          rw [evalGatesFrom_lt _ _ _ _ (by omega)]
          simp [initWires, show w - 1 < n by omega]
    have hloop := simplifyGatesLoop_spec n (n + 1) pre.1 env0 gates hpre.1 wf henvValid
      (initWires (n + 1) (s.embed x)) (initWires n x) hmatch
    cases out with
    | const b => rfl
    | wire idx neg =>
      have hev := hloop.2.2 idx outWf
      dsimp [evalOutput]
      cases hres : (simplifyGatesLoop n (n + 1) pre.1 env0 gates).2 idx with
      | const b =>
        rw [hres] at hev
        dsimp [evalWireVal] at hev
        simp [hev]
      | wire w n' =>
        rw [hres] at hev
        dsimp [evalWireVal] at hev
        simp only [← hev]
        cases neg <;> cases n' <;>
          cases (evalGatesFrom (initWires n x) n (simplifyGatesLoop n (n + 1) pre.1 env0 gates).1 w) <;> rfl

/-- Main substitution soundness theorem: `applySubstCircuit` preserves exact evaluation on the substituted variety
    for ALL `const`, `affine`, and `quadratic` substitutions! -/
theorem applySubstCircuit_eval {n : Nat} (C : B2Circuit (n + 1)) (s : SubstStep n) (x : Fin n → Bool) :
    evalB2 (applySubstCircuit C s) x = evalB2 C (s.embed x) := by
  unfold applySubstCircuit
  rw [pruneDeadGates_eval, applySubstRaw_eval]

/-- Constant substitution eliminates EVERY gate directly reading the substituted variable (plus dead gates). -/
theorem applySubstCircuit_const_elim {n : Nat} (C : B2Circuit (n + 1)) (v : Fin (n + 1)) (c : Bool) :
    (applySubstCircuit C ⟨v, PolyF2.const c⟩).size + countReads v.val C.gates ≤ C.size := by
  have hprune := pruneDeadGates_size_le (applySubstRaw C ⟨v, PolyF2.const c⟩)
  unfold applySubstCircuit
  have hraw : (applySubstRaw C ⟨v, PolyF2.const c⟩).size + countReads v.val C.gates ≤ C.size := by
    unfold applySubstRaw B2Circuit.size
    simp only [compilePolyF2_const]
    have h := simplifyGatesLoop_const_elim n (n + 1) v.val c []
      (fun w => if w < v.val then .wire w false else if w == v.val then .const c else .wire (w - 1) false)
      C.gates v.isLt (by simp)
    simpa using h
  omega

/-- Single-variable affine substitution `x_v := x_u ⊕ c` eliminates EVERY gate taking inputs `{v, u}` (plus dead gates). -/
theorem applySubstCircuit_affine1_elim {n : Nat} (C : B2Circuit (n + 1))
    (v : Fin (n + 1)) (j : Fin n) (c : Bool) :
    let uOld : Nat := if j.val < v.val then j.val else j.val + 1
    (applySubstCircuit C ⟨v, PolyF2.affine1 j c⟩).size + countPairReads v.val uOld C.gates ≤ C.size := by
  intro uOld
  have hprune := pruneDeadGates_size_le (applySubstRaw C ⟨v, PolyF2.affine1 j c⟩)
  unfold applySubstCircuit
  have hraw : (applySubstRaw C ⟨v, PolyF2.affine1 j c⟩).size + countPairReads v.val uOld C.gates ≤ C.size := by
    unfold applySubstRaw B2Circuit.size
    simp only [compilePolyF2_affine1]
    let env0 : Nat → WireVal :=
      fun w => if w < v.val then .wire w false else if w == v.val then .wire j.val c else .wire (w - 1) false
    have hev : env0 v.val = .wire j.val c := by simp [env0]
    have heu : env0 uOld = .wire j.val false := by
      dsimp [uOld, env0]
      by_cases hlt : j.val < v.val
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have h1 : ¬ (j.val + 1 < v.val) := by omega
        have h2 : (j.val + 1 == v.val) = false := beq_false_of_ne (by omega)
        simp [h1, h2]
    have huLt : uOld < n + 1 := by dsimp [uOld]; split <;> omega
    have h := simplifyGatesLoop_sameWire_elim n (n + 1) v.val uOld j.val c false [] env0 C.gates
      v.isLt huLt hev heu
    simpa [env0] using h
  omega

/-! ## Section 4: Exact Rational Arithmetic (`RatQ`, Zero Floating Point) -/

/-- Exact rational number `num / den` (valid when `den > 0`). -/
structure RatQ where
  num : Int
  den : Nat
deriving DecidableEq, Repr, Inhabited

def RatQ.Valid (q : RatQ) : Prop := 0 < q.den
def RatQ.NonNeg (q : RatQ) : Prop := 0 < q.den ∧ 0 ≤ q.num

def RatQ.isValid (q : RatQ) : Bool := 0 < q.den
def RatQ.isNonNeg (q : RatQ) : Bool := 0 < q.den && 0 ≤ q.num

def RatQ.zero : RatQ := ⟨0, 1⟩
def RatQ.one  : RatQ := ⟨1, 1⟩
def RatQ.ofInt (z : Int) : RatQ := ⟨z, 1⟩
def RatQ.ofNat (k : Nat) : RatQ := ⟨k, 1⟩

def RatQ.Eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def RatQ.Le  (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def RatQ.Lt  (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def RatQ.eqb (a b : RatQ) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))
def RatQ.le  (a b : RatQ) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def RatQ.lt  (a b : RatQ) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def RatQ.neg (a : RatQ) : RatQ := ⟨-a.num, a.den⟩
def RatQ.add (a b : RatQ) : RatQ := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def RatQ.sub (a b : RatQ) : RatQ := ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩
def RatQ.mul (a b : RatQ) : RatQ := ⟨a.num * b.num, a.den * b.den⟩
def RatQ.mulInt (a : RatQ) (k : Int) : RatQ := ⟨a.num * k, a.den⟩
def RatQ.mulNat (a : RatQ) (k : Nat) : RatQ := ⟨a.num * (k : Int), a.den⟩

/-- GCD-reduced rational keeping exact equality and preventing denominator blowup. -/
def RatQ.reduce (q : RatQ) : RatQ :=
  if q.den == 0 then q
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g ≤ 1 then q
    else ⟨q.num / (g : Int), q.den / g⟩

def RatQ.addRed (a b : RatQ) : RatQ := (RatQ.add a b).reduce
def RatQ.subRed (a b : RatQ) : RatQ := (RatQ.sub a b).reduce
def RatQ.mulRed (a b : RatQ) : RatQ := (RatQ.mul a b).reduce
def RatQ.mulIntRed (a : RatQ) (k : Int) : RatQ := (RatQ.mulInt a k).reduce

/-- Exact division `a / b` when `b > 0` (`b.num > 0`, `b.den > 0`). -/
def RatQ.divPos (a b : RatQ) : RatQ :=
  if 0 < b.num then
    RatQ.reduce ⟨a.num * (b.den : Int), a.den * b.num.natAbs⟩
  else RatQ.zero

-- Pure-Init Int helpers for exact cross-multiplication proofs
private theorem int_natMul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl
private theorem int_natAdd (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

private theorem int_pos_of_nat_pos {d : Nat} (h : 0 < d) : (0 : Int) < (d : Int) := by omega

private theorem int_le_of_mul_pos {x y k : Int} (hk : 0 < k) (h : x * k ≤ y * k) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hgt : y < x := by omega
    have hmul : y * k < x * k := Int.mul_lt_mul_of_pos_right hgt hk
    omega

private theorem int_eq_of_mul_pos {x y k : Int} (hk : 0 < k) (h : x * k = y * k) : x = y := by
  have h1 : x ≤ y := int_le_of_mul_pos hk (by omega)
  have h2 : y ≤ x := int_le_of_mul_pos hk (by omega)
  omega

private theorem int_dvd_of_natAbs_dvd (x : Int) (g : Nat) (h : g ∣ x.natAbs) : (g : Int) ∣ x := by
  rcases h with ⟨k, hk⟩
  cases x with
  | ofNat m =>
    refine ⟨(k : Int), ?_⟩
    change m = g * k at hk
    rw [hk]; rfl
  | negSucc m =>
    refine ⟨-(k : Int), ?_⟩
    change m + 1 = g * k at hk
    have h1 : (g : Int) * (k : Int) = ((m + 1 : Nat) : Int) := by
      rw [← int_natMul, ← hk]
    rw [Int.mul_neg, h1]
    omega

theorem RatQ.le_iff_Le (a b : RatQ) : a.le b = true ↔ a.Le b := by
  simp [RatQ.le, RatQ.Le]

theorem RatQ.lt_iff_Lt (a b : RatQ) : a.lt b = true ↔ a.Lt b := by
  simp [RatQ.lt, RatQ.Lt]

theorem RatQ.eqb_iff_Eqv (a b : RatQ) : a.eqb b = true ↔ a.Eqv b := by
  simp [RatQ.eqb, RatQ.Eqv]

theorem RatQ.isValid_iff (q : RatQ) : q.isValid = true ↔ q.Valid := by
  simp [RatQ.isValid, RatQ.Valid]

theorem RatQ.isNonNeg_iff (q : RatQ) : q.isNonNeg = true ↔ q.NonNeg := by
  simp [RatQ.isNonNeg, RatQ.NonNeg]

theorem RatQ.reduce_valid {q : RatQ} (hq : q.Valid) : q.reduce.Valid := by
  unfold RatQ.reduce RatQ.Valid at *
  have hne : (q.den == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · exact hq
  · dsimp
    have hdvd : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _
    have hmul := Nat.div_mul_cancel hdvd
    match Nat.eq_zero_or_pos (q.den / Nat.gcd q.num.natAbs q.den) with
    | Or.inl hz =>
      rw [hz, Nat.zero_mul] at hmul
      omega
    | Or.inr hpos => exact hpos

theorem RatQ.reduce_eqv {q : RatQ} (hq : q.Valid) : q.reduce.Eqv q := by
  unfold RatQ.reduce RatQ.Eqv
  have hq' : 0 < q.den := hq
  have hne : (q.den == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · dsimp
    let g := Nat.gcd q.num.natAbs q.den
    have hdvdNum : (g : Int) ∣ q.num := int_dvd_of_natAbs_dvd q.num g (Nat.gcd_dvd_left _ _)
    have hdvdDen : g ∣ q.den := Nat.gcd_dvd_right _ _
    have hnum : (q.num / (g : Int)) * (g : Int) = q.num := Int.ediv_mul_cancel hdvdNum
    have hdenNat : (q.den / g) * g = q.den := Nat.div_mul_cancel hdvdDen
    have hden : ((q.den / g : Nat) : Int) * (g : Int) = (q.den : Int) := by
      rw [← int_natMul, hdenNat]
    calc
      (q.num / (g : Int)) * (q.den : Int)
          = (q.num / (g : Int)) * (((q.den / g : Nat) : Int) * (g : Int)) := by rw [← hden]
      _   = ((q.num / (g : Int)) * (g : Int)) * ((q.den / g : Nat) : Int) := by ac_rfl
      _   = q.num * ((q.den / g : Nat) : Int) := by rw [hnum]

theorem RatQ.add_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.add b).Valid :=
  Nat.mul_pos ha hb

theorem RatQ.sub_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.sub b).Valid :=
  Nat.mul_pos ha hb

theorem RatQ.mul_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.mul b).Valid :=
  Nat.mul_pos ha hb

theorem RatQ.mulInt_valid {a : RatQ} (ha : a.Valid) (k : Int) : (a.mulInt k).Valid := ha

theorem RatQ.addRed_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.addRed b).Valid :=
  RatQ.reduce_valid (RatQ.add_valid ha hb)

theorem RatQ.addRed_eqv {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.addRed b).Eqv (a.add b) :=
  RatQ.reduce_eqv (RatQ.add_valid ha hb)

theorem RatQ.subRed_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.subRed b).Valid :=
  RatQ.reduce_valid (RatQ.sub_valid ha hb)

theorem RatQ.subRed_eqv {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.subRed b).Eqv (a.sub b) :=
  RatQ.reduce_eqv (RatQ.sub_valid ha hb)

theorem RatQ.mulRed_valid {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.mulRed b).Valid :=
  RatQ.reduce_valid (RatQ.mul_valid ha hb)

theorem RatQ.mulRed_eqv {a b : RatQ} (ha : a.Valid) (hb : b.Valid) : (a.mulRed b).Eqv (a.mul b) :=
  RatQ.reduce_eqv (RatQ.mul_valid ha hb)

theorem RatQ.mulIntRed_valid {a : RatQ} (ha : a.Valid) (k : Int) : (a.mulIntRed k).Valid :=
  RatQ.reduce_valid ha

theorem RatQ.mulIntRed_eqv {a : RatQ} (ha : a.Valid) (k : Int) : (a.mulIntRed k).Eqv (a.mulInt k) :=
  RatQ.reduce_eqv ha

theorem RatQ.Eqv_refl (a : RatQ) : a.Eqv a := rfl
theorem RatQ.Eqv_symm {a b : RatQ} (h : a.Eqv b) : b.Eqv a := h.symm

theorem RatQ.Eqv_trans {a b c : RatQ} (hb : b.Valid) (h1 : a.Eqv b) (h2 : b.Eqv c) : a.Eqv c := by
  unfold RatQ.Eqv at *
  apply int_eq_of_mul_pos (int_pos_of_nat_pos hb)
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _   = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _   = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _   = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _   = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl

theorem RatQ.Le_refl (a : RatQ) : a.Le a := Int.le_refl _

theorem RatQ.Le_of_Eqv {a b : RatQ} (h : a.Eqv b) : a.Le b := by
  unfold RatQ.Le RatQ.Eqv at *; omega

theorem RatQ.Le_trans {a b c : RatQ} (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  unfold RatQ.Le at *
  have ha' : (0 : Int) < (a.den : Int) := int_pos_of_nat_pos ha
  have hb' : (0 : Int) < (b.den : Int) := int_pos_of_nat_pos hb
  have hc' : (0 : Int) < (c.den : Int) := int_pos_of_nat_pos hc
  apply int_le_of_mul_pos hb'
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have eqL : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have eqM : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have eqR : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  omega

theorem RatQ.Le_of_eqv_left {a a' b : RatQ} (ha : a.Valid) (ha' : a'.Valid) (hb : b.Valid)
    (heq : a.Eqv a') (hle : a.Le b) : a'.Le b :=
  RatQ.Le_trans ha' ha hb (RatQ.Le_of_Eqv heq.symm) hle

theorem RatQ.Le_of_eqv_right {a b b' : RatQ} (ha : a.Valid) (hb : b.Valid) (hb' : b'.Valid)
    (heq : b.Eqv b') (hle : a.Le b) : a.Le b' :=
  RatQ.Le_trans ha hb hb' hle (RatQ.Le_of_Eqv heq)

theorem RatQ.add_comm_eqv (a b : RatQ) : (a.add b).Eqv (b.add a) := by
  unfold RatQ.Eqv RatQ.add
  simp only [int_natMul]
  rw [Int.add_comm, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem RatQ.add_assoc_eqv (a b c : RatQ) : ((a.add b).add c).Eqv (a.add (b.add c)) := by
  unfold RatQ.Eqv RatQ.add
  simp only [int_natMul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  omega

theorem RatQ.add_zero_eqv (a : RatQ) : (a.add RatQ.zero).Eqv a := by
  unfold RatQ.Eqv RatQ.add RatQ.zero
  simp

theorem RatQ.zero_add_eqv (a : RatQ) : (RatQ.zero.add a).Eqv a := by
  unfold RatQ.Eqv RatQ.add RatQ.zero
  simp

theorem RatQ.add_le_add {a b c d : RatQ} (_ha : a.Valid) (_hb : b.Valid) (_hc : c.Valid) (_hd : d.Valid)
    (h1 : a.Le b) (h2 : c.Le d) : (a.add c).Le (b.add d) := by
  unfold RatQ.Le RatQ.add at *
  simp only [int_natMul, Int.add_mul]
  have ha' : (0 : Int) ≤ (a.den : Int) := by omega
  have hb' : (0 : Int) ≤ (b.den : Int) := by omega
  have hc' : (0 : Int) ≤ (c.den : Int) := by omega
  have hd' : (0 : Int) ≤ (d.den : Int) := by omega
  have m1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc' hd')
  have m2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha' hb')
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
            d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem RatQ.add_eqv_add {a a' b b' : RatQ}
    (ha : a.Valid) (ha' : a'.Valid) (hb : b.Valid) (hb' : b'.Valid)
    (h1 : a.Eqv a') (h2 : b.Eqv b') : (a.add b).Eqv (a'.add b') := by
  have hle1 := RatQ.add_le_add ha ha' hb hb' (RatQ.Le_of_Eqv h1) (RatQ.Le_of_Eqv h2)
  have hle2 := RatQ.add_le_add ha' ha hb' hb (RatQ.Le_of_Eqv h1.symm) (RatQ.Le_of_Eqv h2.symm)
  unfold RatQ.Eqv RatQ.Le at *
  omega

theorem RatQ.sub_add_cancel_eqv {a b : RatQ} (_ha : a.Valid) (_hb : b.Valid) :
    ((a.sub b).add b).Eqv a := by
  unfold RatQ.Eqv RatQ.sub RatQ.add
  simp only [int_natMul, Int.add_mul, Int.sub_mul]
  have e1 : a.num * (b.den : Int) * (b.den : Int) * (a.den : Int) =
            a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
            b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by ac_rfl
  omega

theorem RatQ.le_sub_iff_add_le {a b c : RatQ} (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    a.Le (b.sub c) ↔ (a.add c).Le b := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add ha (RatQ.sub_valid hb hc) hc hc h (RatQ.Le_refl c)
    exact RatQ.Le_of_eqv_right (RatQ.add_valid ha hc) (RatQ.add_valid (RatQ.sub_valid hb hc) hc) hb
      (RatQ.sub_add_cancel_eqv hb hc) h1
  · intro h
    unfold RatQ.Le RatQ.sub RatQ.add at *
    simp only [int_natMul, Int.add_mul, Int.sub_mul] at *
    have e1 : a.num * ((b.den : Int) * (c.den : Int)) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
    have e2 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    have e3 : b.num * (c.den : Int) * (a.den : Int) = b.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl
    omega

theorem RatQ.mul_le_mul_left {c a b : RatQ} (hc : c.NonNeg) (h : a.Le b) :
    (c.mul a).Le (c.mul b) := by
  unfold RatQ.Le RatQ.mul at *
  simp only [int_natMul]
  have hc0 : 0 ≤ c.num := hc.2
  have hd0 : (0 : Int) ≤ (c.den : Int) := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hc0 hd0)
  have eL : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have eR : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by ac_rfl
  omega

theorem RatQ.mul_add_eqv (c a b : RatQ) : (c.mul (a.add b)).Eqv ((c.mul a).add (c.mul b)) := by
  unfold RatQ.Eqv RatQ.mul RatQ.add
  simp only [int_natMul, Int.mul_add, Int.add_mul]
  have e1 : c.num * (a.num * (b.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) =
            c.num * a.num * ((c.den : Int) * (b.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  have e2 : c.num * (b.num * (a.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) =
            c.num * b.num * ((c.den : Int) * (a.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  omega

theorem RatQ.mul_sub_eqv (c a b : RatQ) : (c.mul (a.sub b)).Eqv ((c.mul a).sub (c.mul b)) := by
  unfold RatQ.Eqv RatQ.mul RatQ.sub
  simp only [int_natMul, Int.mul_sub, Int.sub_mul]
  have e1 : c.num * (a.num * (b.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) =
            c.num * a.num * ((c.den : Int) * (b.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  have e2 : c.num * (b.num * (a.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int))) =
            c.num * b.num * ((c.den : Int) * (a.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  omega

theorem RatQ.mul_comm_eqv (a b : RatQ) : (a.mul b).Eqv (b.mul a) := by
  unfold RatQ.Eqv RatQ.mul
  simp only [int_natMul]
  ac_rfl

theorem RatQ.mul_assoc_eqv (a b c : RatQ) : ((a.mul b).mul c).Eqv (a.mul (b.mul c)) := by
  unfold RatQ.Eqv RatQ.mul
  simp only [int_natMul]
  ac_rfl

theorem RatQ.mulInt_eqv_mul (a : RatQ) (k : Int) : (a.mulInt k).Eqv (a.mul (RatQ.ofInt k)) := by
  unfold RatQ.Eqv RatQ.mulInt RatQ.mul RatQ.ofInt
  simp

theorem RatQ.mul_eqv_mul {a a' b b' : RatQ}
    (_ha : a.Valid) (_ha' : a'.Valid) (_hb : b.Valid) (_hb' : b'.Valid)
    (h1 : a.Eqv a') (h2 : b.Eqv b') : (a.mul b).Eqv (a'.mul b') := by
  unfold RatQ.Eqv RatQ.mul at *
  simp only [int_natMul]
  calc
    a.num * b.num * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _   = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [h1, h2]
    _   = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem RatQ.mulInt_le_mulInt {w : RatQ} (hw : w.NonNeg) {x y : Int} (hxy : x ≤ y) :
    (w.mulInt x).Le (w.mulInt y) := by
  unfold RatQ.Le RatQ.mulInt
  have h1 := Int.mul_le_mul_of_nonneg_left hxy hw.2
  exact Int.mul_le_mul_of_nonneg_right h1 (by have := hw.1; omega)

theorem RatQ.mulInt_add_eqv (w : RatQ) (x y : Int) :
    (w.mulInt (x + y)).Eqv ((w.mulInt x).add (w.mulInt y)) := by
  unfold RatQ.Eqv RatQ.mulInt RatQ.add
  simp only [int_natMul, Int.mul_add, Int.add_mul]
  have e1 : w.num * x * ((w.den : Int) * (w.den : Int)) = w.num * x * (w.den : Int) * (w.den : Int) := by ac_rfl
  have e2 : w.num * y * ((w.den : Int) * (w.den : Int)) = w.num * y * (w.den : Int) * (w.den : Int) := by ac_rfl
  omega

theorem RatQ.nonNeg_of_zero_le {q : RatQ} (hq : q.Valid) (h : RatQ.zero.Le q) : q.NonNeg := by
  unfold RatQ.Le RatQ.zero at h
  dsimp at h
  exact ⟨hq, by omega⟩

theorem RatQ.zero_le_of_nonNeg {q : RatQ} (hq : q.NonNeg) : RatQ.zero.Le q := by
  unfold RatQ.Le RatQ.zero
  dsimp
  have := hq.2; omega

theorem RatQ.nonNeg_of_eqv {a b : RatQ} (ha : a.NonNeg) (hb : b.Valid) (h : a.Eqv b) : b.NonNeg := by
  refine ⟨hb, ?_⟩
  unfold RatQ.Eqv at h
  have ha0 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha.2 (by omega)
  have hb0 : 0 ≤ b.num * (a.den : Int) := by omega
  have hden : (0 : Int) < (a.den : Int) := int_pos_of_nat_pos ha.1
  by_cases hge : 0 ≤ b.num
  · exact hge
  · have hneg : b.num < 0 := by omega
    have hm : b.num * (a.den : Int) < 0 * (a.den : Int) := Int.mul_lt_mul_of_pos_right hneg hden
    omega

theorem RatQ.pos_of_eqv {a b : RatQ} (ha : a.Valid) (hap : 0 < a.num) (hb : b.Valid) (h : a.Eqv b) :
    0 < b.num := by
  unfold RatQ.Eqv at h
  have ha0 : 0 < a.num * (b.den : Int) := Int.mul_pos hap (int_pos_of_nat_pos hb)
  have hb0 : 0 < b.num * (a.den : Int) := by omega
  have hden : (0 : Int) < (a.den : Int) := int_pos_of_nat_pos ha
  by_cases hpos : 0 < b.num
  · exact hpos
  · have hnp : b.num ≤ 0 := by omega
    have hm : b.num * (a.den : Int) ≤ 0 * (a.den : Int) := Int.mul_le_mul_of_nonneg_right hnp (by omega)
    omega

/-- Exact reduced sum of a list of rationals. -/
def sumRatQ : List RatQ → RatQ
  | [] => RatQ.zero
  | q :: qs => q.addRed (sumRatQ qs)

theorem sumRatQ_valid (qs : List RatQ) (h : ∀ q ∈ qs, q.Valid) : (sumRatQ qs).Valid := by
  induction qs with
  | nil => simp [sumRatQ, RatQ.zero, RatQ.Valid]
  | cons q qs ih =>
    exact RatQ.addRed_valid (h q (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sumRatQ_nonNeg (qs : List RatQ) (h : ∀ q ∈ qs, q.NonNeg) : (sumRatQ qs).NonNeg := by
  induction qs with
  | nil => exact ⟨by decide, by decide⟩
  | cons q qs ih =>
    have hq := h q (by simp)
    have hqs := ih (fun x hx => h x (by simp [hx]))
    have hadd : (q.add (sumRatQ qs)).NonNeg := by
      refine ⟨Nat.mul_pos hq.1 hqs.1, ?_⟩
      dsimp [RatQ.add]
      have h1 : 0 ≤ q.num * ((sumRatQ qs).den : Int) := Int.mul_nonneg hq.2 (by have := hqs.1; omega)
      have h2 : 0 ≤ (sumRatQ qs).num * (q.den : Int) := Int.mul_nonneg hqs.2 (by have := hq.1; omega)
      omega
    exact RatQ.nonNeg_of_eqv hadd (RatQ.addRed_valid hq.1 hqs.1) (RatQ.addRed_eqv hq.1 hqs.1).symm

/-- Indexed sum `∑_{i=0}^{k-1} f i` using exact reduced addition. -/
def finSumRatQ : (k : Nat) → (Nat → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | k + 1, f => (finSumRatQ k f).addRed (f k)

theorem finSumRatQ_valid (k : Nat) (f : Nat → RatQ) (hf : ∀ i, i < k → (f i).Valid) :
    (finSumRatQ k f).Valid := by
  induction k with
  | zero => simp [finSumRatQ, RatQ.zero, RatQ.Valid]
  | succ k ih =>
    exact RatQ.addRed_valid (ih (fun i hi => hf i (by omega))) (hf k (by omega))

theorem finSumRatQ_nonNeg (k : Nat) (f : Nat → RatQ) (hf : ∀ i, i < k → (f i).NonNeg) :
    (finSumRatQ k f).NonNeg := by
  induction k with
  | zero => exact ⟨by simp [finSumRatQ, RatQ.zero], by simp [finSumRatQ, RatQ.zero]⟩
  | succ k ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (by omega)
    have hadd : ((finSumRatQ k f).add (f k)).NonNeg := by
      refine ⟨Nat.mul_pos h1.1 h2.1, ?_⟩
      dsimp [RatQ.add]
      have p1 : 0 ≤ (finSumRatQ k f).num * ((f k).den : Int) := Int.mul_nonneg h1.2 (by have := h2.1; omega)
      have p2 : 0 ≤ (f k).num * ((finSumRatQ k f).den : Int) := Int.mul_nonneg h2.2 (by have := h1.1; omega)
      omega
    exact RatQ.nonNeg_of_eqv hadd (RatQ.addRed_valid h1.1 h2.1) (RatQ.addRed_eqv h1.1 h2.1).symm

theorem finSumRatQ_le (k : Nat) (f g : Nat → RatQ)
    (hf : ∀ i, i < k → (f i).Valid)
    (hg : ∀ i, i < k → (g i).Valid)
    (hle : ∀ i, i < k → (f i).Le (g i)) :
    (finSumRatQ k f).Le (finSumRatQ k g) := by
  induction k with
  | zero => exact RatQ.Le_refl _
  | succ k ih =>
    have hfv := finSumRatQ_valid k f (fun i hi => hf i (by omega))
    have hgv := finSumRatQ_valid k g (fun i hi => hg i (by omega))
    have hfk := hf k (by omega)
    have hgk := hg k (by omega)
    have hsum := RatQ.add_le_add hfv hgv hfk hgk
      (ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) (fun i hi => hle i (by omega)))
      (hle k (by omega))
    have h1 := RatQ.Le_of_eqv_left (RatQ.add_valid hfv hfk) (RatQ.addRed_valid hfv hfk)
      (RatQ.add_valid hgv hgk) (RatQ.addRed_eqv hfv hfk).symm hsum
    exact RatQ.Le_of_eqv_right (RatQ.addRed_valid hfv hfk) (RatQ.add_valid hgv hgk)
      (RatQ.addRed_valid hgv hgk) (RatQ.addRed_eqv hgv hgk).symm h1

theorem finSumRatQ_congr (k : Nat) (f g : Nat → RatQ)
    (hf : ∀ i, i < k → (f i).Valid)
    (hg : ∀ i, i < k → (g i).Valid)
    (heq : ∀ i, i < k → (f i).Eqv (g i)) :
    (finSumRatQ k f).Eqv (finSumRatQ k g) := by
  have h1 := finSumRatQ_le k f g hf hg (fun i hi => RatQ.Le_of_Eqv (heq i hi))
  have h2 := finSumRatQ_le k g f hg hf (fun i hi => RatQ.Le_of_Eqv (heq i hi).symm)
  unfold RatQ.Eqv RatQ.Le at *
  omega

theorem finSumRatQ_add (k : Nat) (f g : Nat → RatQ)
    (hf : ∀ i, i < k → (f i).Valid)
    (hg : ∀ i, i < k → (g i).Valid) :
    (finSumRatQ k (fun i => (f i).add (g i))).Eqv ((finSumRatQ k f).add (finSumRatQ k g)) := by
  induction k with
  | zero => exact (RatQ.add_zero_eqv RatQ.zero).symm
  | succ k ih =>
    have hf' : ∀ i, i < k → (f i).Valid := fun i hi => hf i (by omega)
    have hg' : ∀ i, i < k → (g i).Valid := fun i hi => hg i (by omega)
    have hfg' : ∀ i, i < k → ((f i).add (g i)).Valid := fun i hi => RatQ.add_valid (hf' i hi) (hg' i hi)
    have hSF := finSumRatQ_valid k f hf'
    have hSG := finSumRatQ_valid k g hg'
    have hSFG := finSumRatQ_valid k (fun i => (f i).add (g i)) hfg'
    have hfk := hf k (by omega)
    have hgk := hg k (by omega)
    have hfgk := RatQ.add_valid hfk hgk
    have hIH := ih hf' hg'
    have step1 := RatQ.addRed_eqv hSFG hfgk
    have step2 := RatQ.add_eqv_add hSFG (RatQ.add_valid hSF hSG) hfgk hfgk hIH (RatQ.Eqv_refl _)
    have rearr : (((finSumRatQ k f).add (finSumRatQ k g)).add ((f k).add (g k))).Eqv
                 (((finSumRatQ k f).add (f k)).add ((finSumRatQ k g).add (g k))) := by
      let A := finSumRatQ k f; let B := finSumRatQ k g; let C := f k; let D := g k
      have e1 := RatQ.add_assoc_eqv A B (C.add D)
      have e2 : (B.add (C.add D)).Eqv (C.add (B.add D)) := by
        have r1 := (RatQ.add_assoc_eqv B C D).symm
        have r2 := RatQ.add_eqv_add (RatQ.add_valid hSG hfk) (RatQ.add_valid hfk hSG) hgk hgk
          (RatQ.add_comm_eqv B C) (RatQ.Eqv_refl D)
        have r3 := RatQ.add_assoc_eqv C B D
        exact RatQ.Eqv_trans (RatQ.add_valid (RatQ.add_valid hSG hfk) hgk) r1
          (RatQ.Eqv_trans (RatQ.add_valid (RatQ.add_valid hfk hSG) hgk) r2 r3)
      have e3 := RatQ.add_eqv_add hSF hSF (RatQ.add_valid hSG hfgk) (RatQ.add_valid hfk (RatQ.add_valid hSG hgk))
        (RatQ.Eqv_refl A) e2
      have e4 := (RatQ.add_assoc_eqv A C (B.add D)).symm
      exact RatQ.Eqv_trans (RatQ.add_valid hSF (RatQ.add_valid hSG hfgk)) e1
        (RatQ.Eqv_trans (RatQ.add_valid hSF (RatQ.add_valid hfk (RatQ.add_valid hSG hgk))) e3 e4)
    have step4 := RatQ.add_eqv_add (RatQ.add_valid hSF hfk) (RatQ.addRed_valid hSF hfk)
      (RatQ.add_valid hSG hgk) (RatQ.addRed_valid hSG hgk)
      (RatQ.addRed_eqv hSF hfk).symm (RatQ.addRed_eqv hSG hgk).symm
    exact RatQ.Eqv_trans (RatQ.add_valid hSFG hfgk) step1
      (RatQ.Eqv_trans (RatQ.add_valid (RatQ.add_valid hSF hSG) hfgk) step2
        (RatQ.Eqv_trans (RatQ.add_valid (RatQ.add_valid hSF hfk) (RatQ.add_valid hSG hgk)) rearr step4))

theorem finSumRatQ_mul_left (k : Nat) (c : RatQ) (hc : c.Valid) (f : Nat → RatQ)
    (hf : ∀ i, i < k → (f i).Valid) :
    (finSumRatQ k (fun i => c.mul (f i))).Eqv (c.mul (finSumRatQ k f)) := by
  induction k with
  | zero =>
    unfold finSumRatQ RatQ.Eqv RatQ.mul RatQ.zero
    simp
  | succ k ih =>
    have hf' : ∀ i, i < k → (f i).Valid := fun i hi => hf i (by omega)
    have hcf' : ∀ i, i < k → (c.mul (f i)).Valid := fun i hi => RatQ.mul_valid hc (hf' i hi)
    have hSF := finSumRatQ_valid k f hf'
    have hSCF := finSumRatQ_valid k (fun i => c.mul (f i)) hcf'
    have hfk := hf k (by omega)
    have hcfk := RatQ.mul_valid hc hfk
    have s1 := RatQ.addRed_eqv hSCF hcfk
    have s2 := RatQ.add_eqv_add hSCF (RatQ.mul_valid hc hSF) hcfk hcfk (ih hf') (RatQ.Eqv_refl _)
    have s3 := (RatQ.mul_add_eqv c (finSumRatQ k f) (f k)).symm
    have s4 := RatQ.mul_eqv_mul hc hc (RatQ.add_valid hSF hfk) (RatQ.addRed_valid hSF hfk)
      (RatQ.Eqv_refl c) (RatQ.addRed_eqv hSF hfk).symm
    exact RatQ.Eqv_trans (RatQ.add_valid hSCF hcfk) s1
      (RatQ.Eqv_trans (RatQ.add_valid (RatQ.mul_valid hc hSF) hcfk) s2
        (RatQ.Eqv_trans (RatQ.mul_valid hc (RatQ.add_valid hSF hfk)) s3 s4))

theorem finSumRatQ_swap (B M : Nat) (f : Nat → Nat → RatQ)
    (hf : ∀ i j, i < B → j < M → (f i j).Valid) :
    (finSumRatQ B (fun i => finSumRatQ M (fun j => f i j))).Eqv
    (finSumRatQ M (fun j => finSumRatQ B (fun i => f i j))) := by
  have hzVal : RatQ.zero.Valid := by simp [RatQ.zero, RatQ.Valid]
  induction B with
  | zero =>
    have hzero : ∀ j, j < M → (finSumRatQ 0 (fun i => f i j)).Eqv RatQ.zero := fun _ _ => rfl
    have hconstZero : ∀ m, (finSumRatQ m (fun _ => RatQ.zero)).Eqv RatQ.zero := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hvm := finSumRatQ_valid m (fun _ => RatQ.zero) (fun _ _ => hzVal)
        have h1 := RatQ.addRed_eqv hvm hzVal
        have h2 := RatQ.add_eqv_add hvm hzVal hzVal hzVal ihm (RatQ.Eqv_refl _)
        exact RatQ.Eqv_trans (RatQ.add_valid hvm hzVal) h1
          (RatQ.Eqv_trans (RatQ.add_valid hzVal hzVal) h2 (RatQ.add_zero_eqv _))
    have hc := finSumRatQ_congr M (fun j => finSumRatQ 0 (fun i => f i j)) (fun _ => RatQ.zero)
      (fun j _ => hzVal) (fun _ _ => hzVal) hzero
    exact (RatQ.Eqv_trans (finSumRatQ_valid M (fun _ => RatQ.zero) (fun _ _ => hzVal)) hc (hconstZero M)).symm
  | succ B ih =>
    have hf' : ∀ i j, i < B → j < M → (f i j).Valid := fun i j hi hj => hf i j (by omega) hj
    have hLHS1 := finSumRatQ_valid B (fun i => finSumRatQ M (fun j => f i j))
      (fun i hi => finSumRatQ_valid M (fun j => f i j) (fun j hj => hf' i j hi hj))
    have hLHS2 := finSumRatQ_valid M (fun j => f B j) (fun j hj => hf B j (by omega) hj)
    have hRHS1 := finSumRatQ_valid M (fun j => finSumRatQ B (fun i => f i j))
      (fun j hj => finSumRatQ_valid B (fun i => f i j) (fun i hi => hf' i j hi hj))
    have s1 := RatQ.addRed_eqv hLHS1 hLHS2
    have s2 := RatQ.add_eqv_add hLHS1 hRHS1 hLHS2 hLHS2 (ih hf') (RatQ.Eqv_refl _)
    have s3 := (finSumRatQ_add M (fun j => finSumRatQ B (fun i => f i j)) (fun j => f B j)
      (fun j hj => finSumRatQ_valid B (fun i => f i j) (fun i hi => hf' i j hi hj))
      (fun j hj => hf B j (by omega) hj)).symm
    have s4 := finSumRatQ_congr M
      (fun j => (finSumRatQ B (fun i => f i j)).add (f B j))
      (fun j => (finSumRatQ B (fun i => f i j)).addRed (f B j))
      (fun j hj => RatQ.add_valid (finSumRatQ_valid B _ (fun i hi => hf' i j hi hj)) (hf B j (by omega) hj))
      (fun j hj => RatQ.addRed_valid (finSumRatQ_valid B _ (fun i hi => hf' i j hi hj)) (hf B j (by omega) hj))
      (fun j hj => (RatQ.addRed_eqv (finSumRatQ_valid B _ (fun i hi => hf' i j hi hj)) (hf B j (by omega) hj)).symm)
    exact RatQ.Eqv_trans (RatQ.add_valid hLHS1 hLHS2) s1
      (RatQ.Eqv_trans (RatQ.add_valid hRHS1 hLHS2) s2
        (RatQ.Eqv_trans (finSumRatQ_valid M _ (fun j hj => RatQ.add_valid (finSumRatQ_valid B _ (fun i hi => hf' i j hi hj)) (hf B j (by omega) hj))) s3 s4))

/-! ## Section 5: Amortized Potential Certificate, Decidable Checker, and Kernel Soundness -/

/-- A single gate-elimination case-tree transition rule. -/
structure BranchRule where
  id        : String
  deltaN    : Nat
  deltaG    : Nat
  deltaFeat : Array Int
  coverTag  : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- Amortized potential certificate over `m = weights.size` non-negative structural features. -/
structure PotentialCert where
  targetNum    : Nat
  targetDen    : Nat
  weights      : Array RatQ
  branches     : Array BranchRule
  requiredTags : Array Nat := #[]
deriving DecidableEq, Repr, Inhabited

/-- Exact rational weighted sum `∑_{j=0}^{m-1} w_j * v_j`. -/
def weightedSumInt (weights : Array RatQ) (vals : Array Int) : RatQ :=
  finSumRatQ weights.size (fun j => (weights.getD j RatQ.zero).mulIntRed (vals.getD j 0))

/-- Exact rational initial potential `initPot(F) = ∑_{j=0}^{m-1} w_j * F_j`. -/
def initPot (weights : Array RatQ) (feat : Array Nat) : RatQ :=
  finSumRatQ weights.size (fun j => (weights.getD j RatQ.zero).mulIntRed (feat.getD j 0 : Int))

/-- Total circuit potential `Φ(G, F) = G + initPot(F)`. -/
def totalPot (weights : Array RatQ) (sizeG : Nat) (feat : Array Nat) : RatQ :=
  (RatQ.ofNat sizeG).add (initPot weights feat)

def checkWeights (weights : Array RatQ) : Bool :=
  (List.range weights.size).all (fun j => (weights.getD j RatQ.zero).isNonNeg)

def checkBranch (targetNum targetDen : Nat) (weights : Array RatQ) (br : BranchRule) : Bool :=
  (1 ≤ br.deltaN) &&
  (br.deltaFeat.size == weights.size) &&
  let req : RatQ := ⟨(targetNum * br.deltaN : Int), targetDen⟩
  let drop : RatQ := (RatQ.ofNat br.deltaG).sub (weightedSumInt weights br.deltaFeat)
  req.le drop

def checkDistinctIds (branches : Array BranchRule) : Bool :=
  (List.range branches.size).all fun i =>
    let bi := branches.getD i default
    (!bi.id.isEmpty) &&
    (List.range i).all fun j => (branches.getD j default).id != bi.id

/-- Finite case-tree completeness check: non-empty, arity-consistent, distinct IDs, and all required tags covered. -/
def checkCaseCoverage (cert : PotentialCert) : Bool :=
  (0 < cert.branches.size) &&
  checkDistinctIds cert.branches &&
  (List.range cert.branches.size).all (fun i =>
    (cert.branches.getD i default).deltaFeat.size == cert.weights.size) &&
  (List.range cert.requiredTags.size).all (fun k =>
    let tag := cert.requiredTags.getD k 0
    (List.range cert.branches.size).any (fun i =>
      (cert.branches.getD i default).coverTag == tag))

/-- Decidable exact-rational verifier for an amortized full-B₂ potential certificate. -/
def checkB2Potential (cert : PotentialCert) : Bool :=
  (0 < cert.targetDen) &&
  checkWeights cert.weights &&
  checkCaseCoverage cert &&
  (List.range cert.branches.size).all (fun i =>
    checkBranch cert.targetNum cert.targetDen cert.weights (cert.branches.getD i default))

theorem checkWeights_sound {weights : Array RatQ} (h : checkWeights weights = true)
    (j : Nat) (hj : j < weights.size) :
    (weights.getD j RatQ.zero).NonNeg := by
  unfold checkWeights at h
  have hall := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact (RatQ.isNonNeg_iff _).mp hall

theorem checkB2Potential_targetDen_pos {cert : PotentialCert} (h : checkB2Potential cert = true) :
    0 < cert.targetDen := by
  unfold checkB2Potential at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem checkB2Potential_weight_nonNeg {cert : PotentialCert} (h : checkB2Potential cert = true)
    (j : Nat) (hj : j < cert.weights.size) :
    (cert.weights.getD j RatQ.zero).NonNeg := by
  unfold checkB2Potential at h
  simp only [Bool.and_eq_true] at h
  exact checkWeights_sound h.1.1.2 j hj

theorem checkB2Potential_branch {cert : PotentialCert} (h : checkB2Potential cert = true)
    (i : Nat) (hi : i < cert.branches.size) :
    checkBranch cert.targetNum cert.targetDen cert.weights (cert.branches.getD i default) = true := by
  unfold checkB2Potential at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)

theorem initPot_valid {weights : Array RatQ} (hw : ∀ j, j < weights.size → (weights.getD j RatQ.zero).NonNeg)
    (feat : Array Nat) : (initPot weights feat).Valid :=
  finSumRatQ_valid weights.size _ (fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _)

theorem initPot_nonNeg {weights : Array RatQ} (hw : ∀ j, j < weights.size → (weights.getD j RatQ.zero).NonNeg)
    (feat : Array Nat) : (initPot weights feat).NonNeg := by
  apply finSumRatQ_nonNeg
  intro j hj
  have hwj := hw j hj
  have hmul : ((weights.getD j RatQ.zero).mulInt (feat.getD j 0 : Int)).NonNeg :=
    ⟨hwj.1, Int.mul_nonneg hwj.2 (by omega)⟩
  exact RatQ.nonNeg_of_eqv hmul (RatQ.mulIntRed_valid hwj.1 _) (RatQ.mulIntRed_eqv hwj.1 _).symm

theorem weightedSumInt_valid {weights : Array RatQ} (hw : ∀ j, j < weights.size → (weights.getD j RatQ.zero).NonNeg)
    (vals : Array Int) : (weightedSumInt weights vals).Valid :=
  finSumRatQ_valid weights.size _ (fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _)

/-- Core feature-change amortization inequality:
    if `feat'[j] ≤ feat[j] + deltaFeat[j]` for every feature `j` and `w_j ≥ 0`, then
    `initPot w feat' ≤ initPot w feat + weightedSumInt w deltaFeat`. -/
theorem initPot_step_le {weights : Array RatQ}
    (hw : ∀ j, j < weights.size → (weights.getD j RatQ.zero).NonNeg)
    (feat feat' : Array Nat) (df : Array Int)
    (hstep : ∀ j, j < weights.size → (feat'.getD j 0 : Int) ≤ (feat.getD j 0 : Int) + df.getD j 0) :
    (initPot weights feat').Le ((initPot weights feat).add (weightedSumInt weights df)) := by
  have hf1 : ∀ j, j < weights.size → ((weights.getD j RatQ.zero).mulIntRed (feat'.getD j 0 : Int)).Valid :=
    fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _
  have hf2 : ∀ j, j < weights.size →
      (((weights.getD j RatQ.zero).mulIntRed (feat.getD j 0 : Int)).add
       ((weights.getD j RatQ.zero).mulIntRed (df.getD j 0))).Valid :=
    fun j hj => RatQ.add_valid (RatQ.mulIntRed_valid (hw j hj).1 _) (RatQ.mulIntRed_valid (hw j hj).1 _)
  have hterm : ∀ j, j < weights.size →
      ((weights.getD j RatQ.zero).mulIntRed (feat'.getD j 0 : Int)).Le
      (((weights.getD j RatQ.zero).mulIntRed (feat.getD j 0 : Int)).add
       ((weights.getD j RatQ.zero).mulIntRed (df.getD j 0))) := by
    intro j hj
    have hwj := hw j hj
    let w := weights.getD j RatQ.zero
    have hv1 : (w.mulInt (feat'.getD j 0 : Int)).Valid := hwj.1
    have hv2 : (w.mulInt ((feat.getD j 0 : Int) + df.getD j 0)).Valid := hwj.1
    have hvF : (w.mulInt (feat.getD j 0 : Int)).Valid := hwj.1
    have hvD : (w.mulInt (df.getD j 0)).Valid := hwj.1
    have h1 := RatQ.mulInt_le_mulInt hwj (hstep j hj)
    have h2 := RatQ.mulInt_add_eqv w (feat.getD j 0 : Int) (df.getD j 0)
    have h3 := RatQ.Le_of_eqv_right hv1 hv2 (RatQ.add_valid hvF hvD) h2 h1
    have h4 := RatQ.Le_of_eqv_left hv1 (RatQ.mulIntRed_valid hwj.1 _) (RatQ.add_valid hvF hvD)
      (RatQ.mulIntRed_eqv hwj.1 (feat'.getD j 0 : Int)).symm h3
    have h5 := RatQ.add_eqv_add hvF (RatQ.mulIntRed_valid hwj.1 _) hvD (RatQ.mulIntRed_valid hwj.1 _)
      (RatQ.mulIntRed_eqv hwj.1 (feat.getD j 0 : Int)).symm (RatQ.mulIntRed_eqv hwj.1 (df.getD j 0)).symm
    exact RatQ.Le_of_eqv_right (RatQ.mulIntRed_valid hwj.1 _) (RatQ.add_valid hvF hvD)
      (RatQ.add_valid (RatQ.mulIntRed_valid hwj.1 _) (RatQ.mulIntRed_valid hwj.1 _)) h5 h4
  have hsum := finSumRatQ_le weights.size _ _ hf1 hf2 hterm
  have hadd := finSumRatQ_add weights.size
    (fun j => (weights.getD j RatQ.zero).mulIntRed (feat.getD j 0 : Int))
    (fun j => (weights.getD j RatQ.zero).mulIntRed (df.getD j 0))
    (fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _)
    (fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _)
  exact RatQ.Le_of_eqv_right (initPot_valid hw feat') (finSumRatQ_valid weights.size _ hf2)
    (RatQ.add_valid (initPot_valid hw feat) (weightedSumInt_valid hw df)) hadd hsum

/-- Abstract gate-elimination step system realizing a `PotentialCert`'s branch transitions on circuits
    with threshold `s0`. Supports both 0-variable cleanup reductions (strictly reducing `size` without
    increasing potential) and certified branch transitions (`deltaN ≥ 1`). -/
structure GateElimStepSystem (cert : PotentialCert) (s0 : Nat) where
  State      : Nat → Type
  size       : ∀ {n}, State n → Nat
  feat       : ∀ {n}, State n → Array Nat
  ValidState : ∀ {n}, State n → Prop
  step       : ∀ {n : Nat} (s : State n), s0 < n → ValidState s →
    (∃ s' : State n, ValidState s' ∧ size s' < size s ∧
      (totalPot cert.weights (size s') (feat s')).Le (totalPot cert.weights (size s) (feat s))) ∨
    (∃ (idx : Nat) (_ : idx < cert.branches.size),
      let br := cert.branches.getD idx default
      ∃ (s' : State (n - br.deltaN)),
        ValidState s' ∧
        size s' + br.deltaG ≤ size s ∧
        (∀ j, j < cert.weights.size →
          ((feat s').getD j 0 : Int) ≤ ((feat s).getD j 0 : Int) + br.deltaFeat.getD j 0))

/-- Helper: one certified branch step drops `totalPot` by at least `(targetNum / targetDen) * deltaN`. -/
theorem totalPot_branch_drop {cert : PotentialCert} (hcert : checkB2Potential cert = true)
    {idx : Nat} (hidx : idx < cert.branches.size)
    {g g' : Nat} {f f' : Array Nat}
    (hg : g' + (cert.branches.getD idx default).deltaG ≤ g)
    (hf : ∀ j, j < cert.weights.size →
      (f'.getD j 0 : Int) ≤ (f.getD j 0 : Int) + (cert.branches.getD idx default).deltaFeat.getD j 0) :
    let br := cert.branches.getD idx default
    let req : RatQ := ⟨(cert.targetNum * br.deltaN : Int), cert.targetDen⟩
    ((totalPot cert.weights g' f').add req).Le (totalPot cert.weights g f) := by
  intro br req
  have hden : 0 < cert.targetDen := checkB2Potential_targetDen_pos hcert
  have hw : ∀ j, j < cert.weights.size → (cert.weights.getD j RatQ.zero).NonNeg :=
    checkB2Potential_weight_nonNeg hcert
  have hbr := checkB2Potential_branch hcert idx hidx
  unfold checkBranch at hbr
  simp only [Bool.and_eq_true] at hbr
  have hreqLe : req.Le ((RatQ.ofNat br.deltaG).sub (weightedSumInt cert.weights br.deltaFeat)) :=
    (RatQ.le_iff_Le _ _).mp hbr.2
  have hpotStep := initPot_step_le hw f f' br.deltaFeat hf
  have hP := initPot_valid hw f
  have hP' := initPot_valid hw f'
  have hW := weightedSumInt_valid hw br.deltaFeat
  have hR : req.Valid := hden
  have hG' : (RatQ.ofNat g').Valid := by simp [RatQ.ofNat, RatQ.Valid]
  have hG : (RatQ.ofNat g).Valid := by simp [RatQ.ofNat, RatQ.Valid]
  have hDG : (RatQ.ofNat br.deltaG).Valid := by simp [RatQ.ofNat, RatQ.Valid]
  have hreqW : (req.add (weightedSumInt cert.weights br.deltaFeat)).Le (RatQ.ofNat br.deltaG) :=
    (RatQ.le_sub_iff_add_le hR hDG hW).mp hreqLe
  have h1 : (totalPot cert.weights g' f').Le ((RatQ.ofNat g').add ((initPot cert.weights f).add (weightedSumInt cert.weights br.deltaFeat))) :=
    RatQ.add_le_add hG' hG' hP' (RatQ.add_valid hP hW) (RatQ.Le_refl _) hpotStep
  have h2 : ((totalPot cert.weights g' f').add req).Le
            (((RatQ.ofNat g').add ((initPot cert.weights f).add (weightedSumInt cert.weights br.deltaFeat))).add req) :=
    RatQ.add_le_add (RatQ.add_valid hG' hP') (RatQ.add_valid hG' (RatQ.add_valid hP hW)) hR hR h1 (RatQ.Le_refl _)
  have hrearr :
      (((RatQ.ofNat g').add ((initPot cert.weights f).add (weightedSumInt cert.weights br.deltaFeat))).add req).Eqv
      (((RatQ.ofNat g').add (req.add (weightedSumInt cert.weights br.deltaFeat))).add (initPot cert.weights f)) := by
    let A := RatQ.ofNat g'; let B := initPot cert.weights f
    let C := weightedSumInt cert.weights br.deltaFeat; let D := req
    have e1 := RatQ.add_assoc_eqv A (B.add C) D
    have e2 := RatQ.add_eqv_add hG' hG' (RatQ.add_valid (RatQ.add_valid hP hW) hR)
      (RatQ.add_valid hP (RatQ.add_valid hW hR)) (RatQ.Eqv_refl A) (RatQ.add_assoc_eqv B C D)
    have e3 := RatQ.add_eqv_add hG' hG' (RatQ.add_valid hP (RatQ.add_valid hW hR))
      (RatQ.add_valid hP (RatQ.add_valid hR hW)) (RatQ.Eqv_refl A)
      (RatQ.add_eqv_add hP hP (RatQ.add_valid hW hR) (RatQ.add_valid hR hW) (RatQ.Eqv_refl B) (RatQ.add_comm_eqv C D))
    have e4 := RatQ.add_eqv_add hG' hG' (RatQ.add_valid hP (RatQ.add_valid hR hW))
      (RatQ.add_valid (RatQ.add_valid hR hW) hP) (RatQ.Eqv_refl A) (RatQ.add_comm_eqv B (D.add C))
    have e5 := (RatQ.add_assoc_eqv A (D.add C) B).symm
    exact RatQ.Eqv_trans (RatQ.add_valid hG' (RatQ.add_valid (RatQ.add_valid hP hW) hR)) e1
      (RatQ.Eqv_trans (RatQ.add_valid hG' (RatQ.add_valid hP (RatQ.add_valid hW hR))) e2
        (RatQ.Eqv_trans (RatQ.add_valid hG' (RatQ.add_valid hP (RatQ.add_valid hR hW))) e3
          (RatQ.Eqv_trans (RatQ.add_valid hG' (RatQ.add_valid (RatQ.add_valid hR hW) hP)) e4 e5)))
  have h3 := RatQ.Le_of_eqv_right (RatQ.add_valid (RatQ.add_valid hG' hP') hR)
    (RatQ.add_valid (RatQ.add_valid hG' (RatQ.add_valid hP hW)) hR)
    (RatQ.add_valid (RatQ.add_valid hG' (RatQ.add_valid hR hW)) hP) hrearr h2
  have h4 : (((RatQ.ofNat g').add (req.add (weightedSumInt cert.weights br.deltaFeat))).add (initPot cert.weights f)).Le
            (((RatQ.ofNat g').add (RatQ.ofNat br.deltaG)).add (initPot cert.weights f)) :=
    RatQ.add_le_add (RatQ.add_valid hG' (RatQ.add_valid hR hW)) (RatQ.add_valid hG' hDG) hP hP
      (RatQ.add_le_add hG' hG' (RatQ.add_valid hR hW) hDG (RatQ.Le_refl _) hreqW) (RatQ.Le_refl _)
  have h5 : ((RatQ.ofNat g').add (RatQ.ofNat br.deltaG)).Le (RatQ.ofNat g) := by
    unfold RatQ.Le RatQ.add RatQ.ofNat
    dsimp [br]; omega
  have h6 : (((RatQ.ofNat g').add (RatQ.ofNat br.deltaG)).add (initPot cert.weights f)).Le
            (totalPot cert.weights g f) :=
    RatQ.add_le_add (RatQ.add_valid hG' hDG) hG hP hP h5 (RatQ.Le_refl _)
  exact RatQ.Le_trans (RatQ.add_valid (RatQ.add_valid hG' hP') hR)
    (RatQ.add_valid (RatQ.add_valid hG' (RatQ.add_valid hR hW)) hP)
    (RatQ.add_valid hG hP)
    h3
    (RatQ.Le_trans (RatQ.add_valid (RatQ.add_valid hG' (RatQ.add_valid hR hW)) hP)
      (RatQ.add_valid (RatQ.add_valid hG' hDG) hP) (RatQ.add_valid hG hP) h4 h6)

/-- **Kernel-Proved Soundness Theorem (`checkB2Potential_sound`):**
    Any `PotentialCert` passing `checkB2Potential cert = true`, coupled with a `GateElimStepSystem`,
    implies by lexicographic strong induction on `(n, size s)` that:
    `(targetNum / targetDen) * (n - s0) ≤ size(s) + initPot(s)`. -/
theorem checkB2Potential_sound {cert : PotentialCert} {s0 : Nat}
    (hcert : checkB2Potential cert = true)
    (sys : GateElimStepSystem cert s0) :
    ∀ (n : Nat) (s : sys.State n), sys.ValidState s →
      (RatQ.mk ((cert.targetNum * (n - s0) : Nat) : Int) cert.targetDen).Le
        (totalPot cert.weights (sys.size s) (sys.feat s)) := by
  have hden : 0 < cert.targetDen := checkB2Potential_targetDen_pos hcert
  have hReqVal : ∀ k : Int, (RatQ.mk k cert.targetDen).Valid := fun _ => hden
  have hw : ∀ j, j < cert.weights.size → (cert.weights.getD j RatQ.zero).NonNeg :=
    checkB2Potential_weight_nonNeg hcert
  have hOfNatVal : ∀ k, (RatQ.ofNat k).Valid := fun _ => by simp [RatQ.ofNat, RatQ.Valid]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihN =>
    intro s hs
    by_cases hle : n ≤ s0
    · have hsub : n - s0 = 0 := by omega
      rw [hsub, Nat.mul_zero]
      have hP := initPot_nonNeg hw (sys.feat s)
      unfold totalPot RatQ.Le RatQ.add RatQ.ofNat
      dsimp
      have h1 : 0 ≤ (sys.size s : Int) * ((initPot cert.weights (sys.feat s)).den : Int) :=
        Int.mul_nonneg (by omega) (by have := hP.1; omega)
      have h2 : 0 ≤ (initPot cert.weights (sys.feat s)).num := hP.2
      have h3 := Int.mul_nonneg
        (show 0 ≤ (sys.size s : Int) * ((initPot cert.weights (sys.feat s)).den : Int) + (initPot cert.weights (sys.feat s)).num * (1 : Int) by omega)
        (show (0 : Int) ≤ (cert.targetDen : Int) by omega)
      omega
    · have hgt : s0 < n := by omega
      suffices hinner : ∀ (k : Nat) (st : sys.State n), sys.size st = k → sys.ValidState st →
          (RatQ.mk ((cert.targetNum * (n - s0) : Nat) : Int) cert.targetDen).Le
            (totalPot cert.weights (sys.size st) (sys.feat st)) from
        hinner (sys.size s) s rfl hs
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihK =>
        intro st hsz hst
        rcases sys.step st hgt hst with ⟨st', hst', hltSz, hpotLe⟩ | ⟨idx, hidx, st', hst', hszDrop, hfeatStep⟩
        · have hprev := ihK (sys.size st') (by omega) st' rfl hst'
          exact RatQ.Le_trans (hReqVal _)
            (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st')))
            (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st)))
            hprev hpotLe
        · let br := cert.branches.getD idx default
          have hbr := checkB2Potential_branch hcert idx hidx
          unfold checkBranch at hbr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
          have hdnPos : 1 ≤ br.deltaN := hbr.1.1
          have hn'Lt : n - br.deltaN < n := by omega
          have hIH := ihN (n - br.deltaN) hn'Lt st' hst'
          have hdrop := totalPot_branch_drop hcert hidx hszDrop hfeatStep
          let req1 : RatQ := ⟨((cert.targetNum * ((n - br.deltaN) - s0) : Nat) : Int), cert.targetDen⟩
          let req2 : RatQ := ⟨(cert.targetNum * br.deltaN : Int), cert.targetDen⟩
          let reqAll : RatQ := ⟨((cert.targetNum * (n - s0) : Nat) : Int), cert.targetDen⟩
          have haddLe : (req1.add req2).Le ((totalPot cert.weights (sys.size st') (sys.feat st')).add req2) :=
            RatQ.add_le_add (hReqVal _) (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st')))
              (hReqVal _) (hReqVal _) hIH (RatQ.Le_refl _)
          have hcomb := RatQ.Le_trans (RatQ.add_valid (hReqVal _) (hReqVal _))
            (RatQ.add_valid (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st'))) (hReqVal _))
            (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st)))
            haddLe hdrop
          have hmono : reqAll.Le (req1.add req2) := by
            unfold reqAll req1 req2 RatQ.Le RatQ.add
            dsimp
            have hnIneq : n - s0 ≤ (n - br.deltaN - s0) + br.deltaN := by omega
            have hmulNat : cert.targetNum * (n - s0) ≤
                cert.targetNum * (n - br.deltaN - s0) + cert.targetNum * br.deltaN := by
              rw [← Nat.mul_add]
              exact Nat.mul_le_mul_left _ hnIneq
            have hmulInt : (cert.targetNum : Int) * ((n - s0 : Nat) : Int) ≤
                (cert.targetNum : Int) * ((n - br.deltaN - s0 : Nat) : Int) +
                (cert.targetNum : Int) * (br.deltaN : Int) := by
              have hleI := Int.ofNat_le.mpr hmulNat
              rw [int_natMul, int_natAdd, int_natMul, int_natMul] at hleI
              exact hleI
            have hd2 : (0 : Int) ≤ (cert.targetDen : Int) * (cert.targetDen : Int) :=
              Int.mul_nonneg (by omega) (by omega)
            have hstep1 := Int.mul_le_mul_of_nonneg_right hmulInt hd2
            have eR : ((cert.targetNum : Int) * ((n - br.deltaN - s0 : Nat) : Int) +
                       (cert.targetNum : Int) * (br.deltaN : Int)) *
                      ((cert.targetDen : Int) * (cert.targetDen : Int)) =
                      ((cert.targetNum : Int) * ((n - br.deltaN - s0 : Nat) : Int) * (cert.targetDen : Int) +
                       (cert.targetNum : Int) * (br.deltaN : Int) * (cert.targetDen : Int)) * (cert.targetDen : Int) := by
              rw [Int.add_mul, Int.add_mul]
              congr 1 <;> ac_rfl
            have hgoal : ((cert.targetNum * (n - s0) : Nat) : Int) * ((cert.targetDen * cert.targetDen : Nat) : Int) ≤
                (((cert.targetNum * (n - br.deltaN - s0) : Nat) : Int) * (cert.targetDen : Int) +
                 (cert.targetNum : Int) * (br.deltaN : Int) * (cert.targetDen : Int)) * (cert.targetDen : Int) := by
              rw [int_natMul, int_natMul, int_natMul]
              omega
            exact hgoal
          exact RatQ.Le_trans (hReqVal _) (RatQ.add_valid (hReqVal _) (hReqVal _))
            (RatQ.add_valid (hOfNatVal _) (initPot_valid hw (sys.feat st))) hmono hcomb

/-- Cleared-denominator integer form of `checkB2Potential_sound`:
    `targetNum * (n - s0) * P.den ≤ (size(s) * P.den + P.num) * targetDen`. -/
theorem checkB2Potential_sound_cleared {cert : PotentialCert} {s0 : Nat}
    (hcert : checkB2Potential cert = true)
    (sys : GateElimStepSystem cert s0)
    (n : Nat) (s : sys.State n) (hs : sys.ValidState s) :
    let P := initPot cert.weights (sys.feat s)
    ((cert.targetNum * (n - s0) : Nat) : Int) * (P.den : Int) ≤
      ((sys.size s : Int) * (P.den : Int) + P.num) * (cert.targetDen : Int) := by
  have h := checkB2Potential_sound hcert sys n s hs
  unfold totalPot RatQ.Le RatQ.add RatQ.ofNat at h
  dsimp at h
  simp only [Int.one_mul, Int.mul_one] at h
  exact h

/-- Direct integer-potential form when `initPot ≤ K` (`RatQ.ofNat K`), yielding
    `targetNum * (n - s0) ≤ size(s) * targetDen + K * targetDen`. -/
theorem checkB2Potential_sound_natBound {cert : PotentialCert} {s0 : Nat}
    (hcert : checkB2Potential cert = true)
    (sys : GateElimStepSystem cert s0)
    (n : Nat) (s : sys.State n) (hs : sys.ValidState s) (K : Nat)
    (hK : (initPot cert.weights (sys.feat s)).Le (RatQ.ofNat K)) :
    cert.targetNum * (n - s0) ≤ sys.size s * cert.targetDen + K * cert.targetDen := by
  have hden : 0 < cert.targetDen := checkB2Potential_targetDen_pos hcert
  have hReqVal : (RatQ.mk ((cert.targetNum * (n - s0) : Nat) : Int) cert.targetDen).Valid := hden
  have hw := checkB2Potential_weight_nonNeg hcert
  have hOfNatVal : ∀ k, (RatQ.ofNat k).Valid := fun _ => by simp [RatQ.ofNat, RatQ.Valid]
  have h1 := checkB2Potential_sound hcert sys n s hs
  have h2 : (totalPot cert.weights (sys.size s) (sys.feat s)).Le
            ((RatQ.ofNat (sys.size s)).add (RatQ.ofNat K)) :=
    RatQ.add_le_add (hOfNatVal _) (hOfNatVal _) (initPot_valid hw _) (hOfNatVal _) (RatQ.Le_refl _) hK
  have h3 := RatQ.Le_trans hReqVal (RatQ.add_valid (hOfNatVal _) (initPot_valid hw _))
    (RatQ.add_valid (hOfNatVal _) (hOfNatVal _)) h1 h2
  unfold RatQ.Le RatQ.add RatQ.ofNat at h3
  dsimp at h3
  simp only [Int.mul_one] at h3
  have h4 : ((cert.targetNum * (n - s0) : Nat) : Int) ≤
      ((sys.size s * cert.targetDen + K * cert.targetDen : Nat) : Int) := by
    rw [int_natAdd, int_natMul, int_natMul]
    rw [Int.add_mul] at h3
    omega
  exact Int.ofNat_le.mp h4

/-! ## Section 6: LP Dual Obstruction Certificate & Farkas Soundness -/

/-- Farkas dual certificate proving an upper bound `boundNum / boundDen` on EVERY non-negative
    potential weight vector over a given branch matrix. -/
structure DualCert where
  boundNum    : Nat
  boundDen    : Nat
  multipliers : Array RatQ
deriving DecidableEq, Repr, Inhabited

def dualSumN (branches : Array BranchRule) (y : Array RatQ) : RatQ :=
  finSumRatQ branches.size (fun i =>
    (y.getD i RatQ.zero).mulIntRed ((branches.getD i default).deltaN : Int))

def dualSumG (branches : Array BranchRule) (y : Array RatQ) : RatQ :=
  finSumRatQ branches.size (fun i =>
    (y.getD i RatQ.zero).mulIntRed ((branches.getD i default).deltaG : Int))

def dualSumFeat (branches : Array BranchRule) (y : Array RatQ) (j : Nat) : RatQ :=
  finSumRatQ branches.size (fun i =>
    (y.getD i RatQ.zero).mulIntRed ((branches.getD i default).deltaFeat.getD j 0))

/-- Decidable verifier for a Farkas dual obstruction over `(branches, numFeat)`. -/
def checkDualObstruction (branches : Array BranchRule) (numFeat : Nat) (dual : DualCert) : Bool :=
  (0 < dual.boundDen) &&
  (0 < branches.size) &&
  (dual.multipliers.size == branches.size) &&
  (List.range branches.size).all (fun i =>
    (dual.multipliers.getD i RatQ.zero).isNonNeg &&
    ((branches.getD i default).deltaFeat.size == numFeat)) &&
  let sumN := dualSumN branches dual.multipliers
  let sumG := dualSumG branches dual.multipliers
  (0 < sumN.num) &&
  (List.range numFeat).all (fun j => (dualSumFeat branches dual.multipliers j).isNonNeg) &&
  sumG.le ((RatQ.mk (dual.boundNum : Int) dual.boundDen).mul sumN)

/-- **LP Dual Obstruction Soundness (`checkDualObstruction_sound`):**
    If `dual` passes `checkDualObstruction` on `(cert.branches, cert.weights.size)`, then ANY
    `PotentialCert` on that branch matrix passing `checkB2Potential` MUST satisfy
    `(cert.targetNum / cert.targetDen) ≤ (sum_i y_i ΔG_i) / (sum_i y_i ΔN_i) ≤ (dual.boundNum / dual.boundDen)`!
    In particular, NO valid non-negative weight vector `w ≥ 0` can certify any `c > dual.boundNum / dual.boundDen`. -/
theorem checkDualObstruction_sound {cert : PotentialCert} {dual : DualCert}
    (hcert : checkB2Potential cert = true)
    (hdual : checkDualObstruction cert.branches cert.weights.size dual = true) :
    (RatQ.mk (cert.targetNum : Int) cert.targetDen).Le
      (RatQ.mk (dual.boundNum : Int) dual.boundDen) := by
  have hTden : 0 < cert.targetDen := checkB2Potential_targetDen_pos hcert
  have hw : ∀ j, j < cert.weights.size → (cert.weights.getD j RatQ.zero).NonNeg :=
    checkB2Potential_weight_nonNeg hcert
  have hOfNatVal : ∀ k, (RatQ.ofNat k).Valid := fun _ => by simp [RatQ.ofNat, RatQ.Valid]
  unfold checkDualObstruction at hdual
  dsimp only at hdual
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdual
  have hBden : 0 < dual.boundDen := hdual.1.1.1.1
  have hAllBr := hdual.1.2
  have hSumNPos : 0 < (dualSumN cert.branches dual.multipliers).num := hdual.2.1.1
  have hAllFeat := hdual.2.1.2
  have hDualBound := hdual.2.2
  have hy : ∀ i, i < cert.branches.size → (dual.multipliers.getD i RatQ.zero).NonNeg := by
    intro i hi
    have h := List.all_eq_true.mp hAllBr i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at h
    exact (RatQ.isNonNeg_iff _).mp h.1
  have hFnonneg : ∀ j, j < cert.weights.size → (dualSumFeat cert.branches dual.multipliers j).NonNeg := by
    intro j hj
    exact (RatQ.isNonNeg_iff _).mp (List.all_eq_true.mp hAllFeat j (List.mem_range.mpr hj))
  let B := cert.branches.size
  let M := cert.weights.size
  let cQ : RatQ := ⟨(cert.targetNum : Int), cert.targetDen⟩
  let dQ : RatQ := ⟨(dual.boundNum : Int), dual.boundDen⟩
  have hcQVal : cQ.Valid := hTden
  have hdQVal : dQ.Valid := hBden
  have hReqVal : ∀ k : Int, (RatQ.mk k cert.targetDen).Valid := fun _ => hTden
  let sumN := dualSumN cert.branches dual.multipliers
  let sumG := dualSumG cert.branches dual.multipliers
  have hSumNVal : sumN.Valid :=
    finSumRatQ_valid B _ (fun i hi => RatQ.mulIntRed_valid (hy i hi).1 _)
  have hSumGVal : sumG.Valid :=
    finSumRatQ_valid B _ (fun i hi => RatQ.mulIntRed_valid (hy i hi).1 _)
  -- Step 1: For every branch `i`, `cQ * (y_i * ΔN_i) + y_i * W_i ≤ y_i * ΔG_i`
  have hbranchIneq : ∀ i, i < B →
      let br := cert.branches.getD i default
      let yi := dual.multipliers.getD i RatQ.zero
      ((cQ.mul (yi.mulIntRed (br.deltaN : Int))).add
        (yi.mul (weightedSumInt cert.weights br.deltaFeat))).Le
      (yi.mulIntRed (br.deltaG : Int)) := by
    intro i hi
    let br := cert.branches.getD i default
    let yi := dual.multipliers.getD i RatQ.zero
    have hyi := hy i hi
    have hbr := checkB2Potential_branch hcert i hi
    unfold checkBranch at hbr
    simp only [Bool.and_eq_true] at hbr
    have hreqLe : (RatQ.mk (cert.targetNum * br.deltaN : Int) cert.targetDen).Le
                  ((RatQ.ofNat br.deltaG).sub (weightedSumInt cert.weights br.deltaFeat)) :=
      (RatQ.le_iff_Le _ _).mp hbr.2
    have hW := weightedSumInt_valid hw br.deltaFeat
    have haddLe : ((RatQ.mk (cert.targetNum * br.deltaN : Int) cert.targetDen).add
                    (weightedSumInt cert.weights br.deltaFeat)).Le (RatQ.ofNat br.deltaG) :=
      (RatQ.le_sub_iff_add_le (hReqVal _) (hOfNatVal _) hW).mp hreqLe
    have hmul := RatQ.mul_le_mul_left hyi haddLe
    have hreqEqv : (yi.mul (RatQ.mk (cert.targetNum * br.deltaN : Int) cert.targetDen)).Eqv
                   (cQ.mul (yi.mulIntRed (br.deltaN : Int))) := by
      have e1 : (yi.mul (RatQ.mk (cert.targetNum * br.deltaN : Int) cert.targetDen)).Eqv
                (cQ.mul (yi.mulInt (br.deltaN : Int))) := by
        unfold RatQ.Eqv RatQ.mul RatQ.mulInt cQ
        dsimp
        ac_rfl
      have e2 := RatQ.mul_eqv_mul hcQVal hcQVal (RatQ.mulInt_valid hyi.1 _) (RatQ.mulIntRed_valid hyi.1 _)
        (RatQ.Eqv_refl cQ) (RatQ.mulIntRed_eqv hyi.1 (br.deltaN : Int)).symm
      exact RatQ.Eqv_trans (RatQ.mul_valid hcQVal (RatQ.mulInt_valid hyi.1 _)) e1 e2
    have hLHS := RatQ.Eqv_trans (RatQ.add_valid (RatQ.mul_valid hyi.1 (hReqVal _)) (RatQ.mul_valid hyi.1 hW))
      (RatQ.mul_add_eqv yi _ _)
      (RatQ.add_eqv_add (RatQ.mul_valid hyi.1 (hReqVal _)) (RatQ.mul_valid hcQVal (RatQ.mulIntRed_valid hyi.1 _))
        (RatQ.mul_valid hyi.1 hW) (RatQ.mul_valid hyi.1 hW) hreqEqv (RatQ.Eqv_refl _))
    have hRHS : (yi.mul (RatQ.ofNat br.deltaG)).Eqv (yi.mulIntRed (br.deltaG : Int)) :=
      RatQ.Eqv_trans (RatQ.mulInt_valid hyi.1 (br.deltaG : Int))
        (RatQ.mulInt_eqv_mul yi (br.deltaG : Int)).symm (RatQ.mulIntRed_eqv hyi.1 (br.deltaG : Int)).symm
    have s1 := RatQ.Le_of_eqv_left (RatQ.mul_valid hyi.1 (RatQ.add_valid (hReqVal _) hW))
      (RatQ.add_valid (RatQ.mul_valid hcQVal (RatQ.mulIntRed_valid hyi.1 _)) (RatQ.mul_valid hyi.1 hW))
      (RatQ.mul_valid hyi.1 (hOfNatVal _)) hLHS hmul
    exact RatQ.Le_of_eqv_right
      (RatQ.add_valid (RatQ.mul_valid hcQVal (RatQ.mulIntRed_valid hyi.1 _)) (RatQ.mul_valid hyi.1 hW))
      (RatQ.mul_valid hyi.1 (hOfNatVal _)) (RatQ.mulIntRed_valid hyi.1 _) hRHS s1
  -- Step 2: Sum over all branches `i < B`
  have hValL1 : ∀ i, i < B → (cQ.mul ((dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaN : Int))).Valid :=
    fun i hi => RatQ.mul_valid hcQVal (RatQ.mulIntRed_valid (hy i hi).1 _)
  have hValL2 : ∀ i, i < B → ((dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat)).Valid :=
    fun i hi => RatQ.mul_valid (hy i hi).1 (weightedSumInt_valid hw _)
  have hSumLe := finSumRatQ_le B
    (fun i => (cQ.mul ((dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaN : Int))).add
              ((dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat)))
    (fun i => (dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaG : Int))
    (fun i hi => RatQ.add_valid (hValL1 i hi) (hValL2 i hi))
    (fun i hi => RatQ.mulIntRed_valid (hy i hi).1 _)
    hbranchIneq
  have hSplit := finSumRatQ_add B
    (fun i => cQ.mul ((dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaN : Int)))
    (fun i => (dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat))
    hValL1 hValL2
  have hS1Val := finSumRatQ_valid B _ hValL1
  have hS2Val := finSumRatQ_valid B _ hValL2
  have hS1Eqv : (finSumRatQ B (fun i => cQ.mul ((dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaN : Int)))).Eqv
                (cQ.mul sumN) :=
    finSumRatQ_mul_left B cQ hcQVal _ (fun i hi => RatQ.mulIntRed_valid (hy i hi).1 _)
  -- Step 3: Prove `S2 ≥ 0` via double-sum interchange `finSumRatQ_swap`!
  have hS2NonNeg : (finSumRatQ B (fun i =>
      (dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat))).NonNeg := by
    let term : Nat → Nat → RatQ := fun i j =>
      (dual.multipliers.getD i RatQ.zero).mul
        ((cert.weights.getD j RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaFeat.getD j 0))
    let term' : Nat → Nat → RatQ := fun i j =>
      (cert.weights.getD j RatQ.zero).mul
        ((dual.multipliers.getD i RatQ.zero).mulIntRed ((cert.branches.getD i default).deltaFeat.getD j 0))
    have htVal : ∀ i j, i < B → j < M → (term i j).Valid :=
      fun i j hi hj => RatQ.mul_valid (hy i hi).1 (RatQ.mulIntRed_valid (hw j hj).1 _)
    have ht'Val : ∀ i j, i < B → j < M → (term' i j).Valid :=
      fun i j hi hj => RatQ.mul_valid (hw j hj).1 (RatQ.mulIntRed_valid (hy i hi).1 _)
    have htt' : ∀ i j, i < B → j < M → (term i j).Eqv (term' i j) := by
      intro i j hi hj
      have hyi := (hy i hi).1
      have hwj := (hw j hj).1
      let yi := dual.multipliers.getD i RatQ.zero
      let wj := cert.weights.getD j RatQ.zero
      let d := (cert.branches.getD i default).deltaFeat.getD j 0
      have e1 := RatQ.mul_eqv_mul hyi hyi (RatQ.mulIntRed_valid hwj d) (RatQ.mulInt_valid hwj d)
        (RatQ.Eqv_refl yi) (RatQ.mulIntRed_eqv hwj d)
      have e2 : (yi.mul (wj.mulInt d)).Eqv (wj.mul (yi.mulInt d)) := by
        unfold RatQ.Eqv RatQ.mul RatQ.mulInt
        dsimp
        ac_rfl
      have e3 := RatQ.mul_eqv_mul hwj hwj (RatQ.mulInt_valid hyi d) (RatQ.mulIntRed_valid hyi d)
        (RatQ.Eqv_refl wj) (RatQ.mulIntRed_eqv hyi d).symm
      exact RatQ.Eqv_trans (RatQ.mul_valid hyi (RatQ.mulInt_valid hwj d)) e1
        (RatQ.Eqv_trans (RatQ.mul_valid hwj (RatQ.mulInt_valid hyi d)) e2 e3)
    have eA : (finSumRatQ B (fun i =>
        (dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat))).Eqv
        (finSumRatQ B (fun i => finSumRatQ M (fun j => term i j))) :=
      finSumRatQ_congr B _ _ hValL2
        (fun i hi => finSumRatQ_valid M _ (fun j hj => htVal i j hi hj))
        (fun i hi => (finSumRatQ_mul_left M (dual.multipliers.getD i RatQ.zero) (hy i hi).1 _
          (fun j hj => RatQ.mulIntRed_valid (hw j hj).1 _)).symm)
    have eB := finSumRatQ_swap B M term htVal
    have eC : (finSumRatQ M (fun j => finSumRatQ B (fun i => term i j))).Eqv
              (finSumRatQ M (fun j => (cert.weights.getD j RatQ.zero).mul (dualSumFeat cert.branches dual.multipliers j))) :=
      finSumRatQ_congr M _ _
        (fun j hj => finSumRatQ_valid B _ (fun i hi => htVal i j hi hj))
        (fun j hj => RatQ.mul_valid (hw j hj).1 (hFnonneg j hj).1)
        (fun j hj =>
          RatQ.Eqv_trans (finSumRatQ_valid B _ (fun i hi => ht'Val i j hi hj))
            (finSumRatQ_congr B _ _ (fun i hi => htVal i j hi hj) (fun i hi => ht'Val i j hi hj)
              (fun i hi => htt' i j hi hj))
            (finSumRatQ_mul_left B (cert.weights.getD j RatQ.zero) (hw j hj).1 _
              (fun i hi => RatQ.mulIntRed_valid (hy i hi).1 _)))
    have hTargetNN : (finSumRatQ M (fun j =>
        (cert.weights.getD j RatQ.zero).mul (dualSumFeat cert.branches dual.multipliers j))).NonNeg := by
      apply finSumRatQ_nonNeg
      intro j hj
      exact ⟨RatQ.mul_valid (hw j hj).1 (hFnonneg j hj).1, Int.mul_nonneg (hw j hj).2 (hFnonneg j hj).2⟩
    have eAll := RatQ.Eqv_trans (finSumRatQ_valid B _ (fun i hi => finSumRatQ_valid M _ (fun j hj => htVal i j hi hj)))
      eA (RatQ.Eqv_trans (finSumRatQ_valid M _ (fun j hj => finSumRatQ_valid B _ (fun i hi => htVal i j hi hj))) eB eC)
    exact RatQ.nonNeg_of_eqv hTargetNN hS2Val eAll.symm
  -- Step 4: Drop `S2 ≥ 0`, obtaining `cQ * sumN ≤ sumG ≤ dQ * sumN`, then cancel `sumN > 0`!
  have hzVal : RatQ.zero.Valid := by simp [RatQ.zero, RatQ.Valid]
  have hDropS2 : (cQ.mul sumN).Le ((cQ.mul sumN).add (finSumRatQ B (fun i =>
      (dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat)))) := by
    have h0 := RatQ.add_le_add (RatQ.mul_valid hcQVal hSumNVal) (RatQ.mul_valid hcQVal hSumNVal)
      hzVal hS2Val (RatQ.Le_refl _) (RatQ.zero_le_of_nonNeg hS2NonNeg)
    exact RatQ.Le_of_eqv_left (RatQ.add_valid (RatQ.mul_valid hcQVal hSumNVal) hzVal)
      (RatQ.mul_valid hcQVal hSumNVal) (RatQ.add_valid (RatQ.mul_valid hcQVal hSumNVal) hS2Val)
      (RatQ.add_zero_eqv _) h0
  have hCombEqv := RatQ.Eqv_trans (RatQ.add_valid hS1Val hS2Val) hSplit
    (RatQ.add_eqv_add hS1Val (RatQ.mul_valid hcQVal hSumNVal) hS2Val hS2Val hS1Eqv (RatQ.Eqv_refl _))
  have hLHSLe : ((cQ.mul sumN).add (finSumRatQ B (fun i =>
      (dual.multipliers.getD i RatQ.zero).mul (weightedSumInt cert.weights (cert.branches.getD i default).deltaFeat)))).Le sumG :=
    RatQ.Le_of_eqv_left (finSumRatQ_valid B _ (fun i hi => RatQ.add_valid (hValL1 i hi) (hValL2 i hi)))
      (RatQ.add_valid (RatQ.mul_valid hcQVal hSumNVal) hS2Val) hSumGVal hCombEqv hSumLe
  have hcSumNLeG := RatQ.Le_trans (RatQ.mul_valid hcQVal hSumNVal)
    (RatQ.add_valid (RatQ.mul_valid hcQVal hSumNVal) hS2Val) hSumGVal hDropS2 hLHSLe
  have hGLeD : sumG.Le (dQ.mul sumN) := (RatQ.le_iff_Le _ _).mp hDualBound
  have hcLeD_mul := RatQ.Le_trans (RatQ.mul_valid hcQVal hSumNVal) hSumGVal
    (RatQ.mul_valid hdQVal hSumNVal) hcSumNLeG hGLeD
  unfold RatQ.Le at hcLeD_mul ⊢
  unfold RatQ.mul at hcLeD_mul
  dsimp [cQ, dQ] at hcLeD_mul ⊢
  have hKpos : (0 : Int) < sumN.num * (sumN.den : Int) :=
    Int.mul_pos hSumNPos (int_pos_of_nat_pos hSumNVal)
  apply int_le_of_mul_pos hKpos
  have eL : (cert.targetNum : Int) * (dual.boundDen : Int) * (sumN.num * (sumN.den : Int)) =
            (cert.targetNum : Int) * sumN.num * ((dual.boundDen : Int) * (sumN.den : Int)) := by ac_rfl
  have eR : (dual.boundNum : Int) * (cert.targetDen : Int) * (sumN.num * (sumN.den : Int)) =
            (dual.boundNum : Int) * sumN.num * ((cert.targetDen : Int) * (sumN.den : Int)) := by ac_rfl
  omega

/-- Corollary: NO valid `PotentialCert` on a Farkas-obstructed branch matrix can strictly exceed the dual bound. -/
theorem checkDualObstruction_no_better {cert : PotentialCert} {dual : DualCert}
    (hdual : checkDualObstruction cert.branches cert.weights.size dual = true)
    (hstrict : (RatQ.mk (dual.boundNum : Int) dual.boundDen).Lt
               (RatQ.mk (cert.targetNum : Int) cert.targetDen)) :
    checkB2Potential cert = false := by
  by_cases hc : checkB2Potential cert = true
  · have hle := checkDualObstruction_sound hc hdual
    unfold RatQ.Le at hle
    unfold RatQ.Lt at hstrict
    dsimp at hle hstrict
    omega
  · cases h : checkB2Potential cert with
    | false => rfl
    | true => exact absurd h hc

/-! ## Section 7: Kernel `rfl` Negative Rejection Tests -/

/-- Negative test 1: branch violates the amortized drop inequality (`deltaG - w*df = 2 < 3*1`). -/
def negBadDropCert : PotentialCert :=
  { targetNum := 3
    targetDen := 1
    weights := #[⟨1, 1⟩]
    branches := #[
      { id := "good_branch", deltaN := 1, deltaG := 3, deltaFeat := #[0], coverTag := 0 },
      { id := "violating_branch", deltaN := 1, deltaG := 2, deltaFeat := #[0], coverTag := 1 }
    ]
    requiredTags := #[0, 1] }

theorem negTest_bad_amortized_drop : checkB2Potential negBadDropCert = false := rfl

/-- Negative test 2: negative potential weight (`-1/2`) must be rejected. -/
def negWeightCert : PotentialCert :=
  { targetNum := 3
    targetDen := 1
    weights := #[⟨-1, 2⟩]
    branches := #[
      { id := "b0", deltaN := 1, deltaG := 3, deltaFeat := #[-2], coverTag := 0 }
    ]
    requiredTags := #[0] }

theorem negTest_negative_weight : checkB2Potential negWeightCert = false := rfl

/-- Negative test 3: zero-variable-drop branch (`deltaN = 0`) must be rejected. -/
def negZeroDeltaNCert : PotentialCert :=
  { targetNum := 3
    targetDen := 1
    weights := #[⟨1, 1⟩]
    branches := #[
      { id := "zero_dn", deltaN := 0, deltaG := 1, deltaFeat := #[0], coverTag := 0 }
    ]
    requiredTags := #[0] }

theorem negTest_zero_deltaN : checkB2Potential negZeroDeltaNCert = false := rfl

/-- Negative test 4: incomplete finite case tree (missing required coverage tag `2`) must be rejected. -/
def negMissingCoverCert : PotentialCert :=
  { targetNum := 3
    targetDen := 1
    weights := #[⟨1, 1⟩]
    branches := #[
      { id := "c0", deltaN := 1, deltaG := 3, deltaFeat := #[0], coverTag := 0 },
      { id := "c1", deltaN := 1, deltaG := 4, deltaFeat := #[1], coverTag := 1 }
    ]
    requiredTags := #[0, 1, 2] }

theorem negTest_missing_cover_tag : checkB2Potential negMissingCoverCert = false := rfl

/-- Negative test 5: inconsistent Farkas dual obstruction (feature sum `< 0`) must be rejected. -/
def negBadDual : DualCert :=
  { boundNum := 2
    boundDen := 1
    multipliers := #[⟨1, 1⟩] }

theorem negTest_bad_dual_obstruction :
    checkDualObstruction #[{ id := "b0", deltaN := 1, deltaG := 2, deltaFeat := #[-1] }] 1 negBadDual = false := rfl

end B2Potential
