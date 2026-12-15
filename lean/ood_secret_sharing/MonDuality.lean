/-!
# Monotone Boolean Circuits, Formulas, and De Morgan Duality

Standalone Lean 4 formalization (`Init`/`Std` only, zero Mathlib, zero axioms) of:
- Monotone Boolean circuits (`MonCircuit n`: DAG of `AND`/`OR` gates),
- Monotone Boolean formulas (`MonFormula n`: inductive trees of `var`/`and`/`or`),
- Exact De Morgan duality preserving monotone circuit size and monotone formula leaf count,
- Compilation of any monotone formula `F` to a monotone circuit of size `F.leafCount - 1`,
- Lifting monotone circuit lower bounds to monotone formula leaf lower bounds on both `f`
  and its De Morgan dual `dualFn f` (including dual vertex-star hypergraph bounds).
-/

/-- Binary monotone Boolean gate operations (`AND`, `OR`). -/
inductive MonOp where
  | and
  | or
  deriving DecidableEq, Repr, BEq

namespace MonOp

/-- Evaluate a monotone binary gate on two Booleans. -/
def eval : MonOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b

/-- De Morgan dual of a monotone gate (`and ↔ or`). -/
def dual : MonOp → MonOp
  | .and => .or
  | .or => .and

@[simp] theorem dual_involutive (op : MonOp) : op.dual.dual = op := by
  cases op <;> rfl

theorem eval_dual (op : MonOp) (a b : Bool) :
    op.dual.eval (!a) (!b) = !(op.eval a b) := by
  cases op <;> cases a <;> cases b <;> rfl

theorem eval_monotone (op : MonOp) {a1 a2 b1 b2 : Bool}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true) :
    op.eval a1 b1 = true → op.eval a2 b2 = true := by
  cases op <;> cases a1 <;> cases b1 <;> simp [eval] at *
  · exact ⟨ha, hb⟩
  · exact Or.inr hb
  · exact Or.inl ha
  · exact Or.inl ha

end MonOp

/-- A well-formed acyclic list of `k` monotone gates over `n` input wires `0 .. n-1`.
Gate `j` (`0 ≤ j < k`) sits at wire index `n + j` and reads from earlier wires `< n + j`. -/
inductive MonGateList (n : Nat) : Nat → Type where
  | nil : MonGateList n 0
  | snoc {k : Nat} (prev : MonGateList n k) (op : MonOp)
      (left right : Fin (n + k)) : MonGateList n (k + 1)

namespace MonGateList

/-- Evaluate wire `w : Fin (n + k)` of a monotone gate DAG on input `x : Fin n → Bool`. -/
def evalWire {n : Nat} : {k : Nat} → MonGateList n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x, w => x w
  | k + 1, .snoc prev op l r, x, w =>
    if h : w.val < n + k then
      evalWire prev x ⟨w.val, h⟩
    else
      op.eval (evalWire prev x l) (evalWire prev x r)

theorem evalWire_input {n : Nat} :
    {k : Nat} → (gs : MonGateList n k) → (x : Fin n → Bool) → (i : Fin n) →
    evalWire gs x ⟨i.val, by omega⟩ = x i
  | 0, .nil, _, _ => rfl
  | k + 1, .snoc prev _ _ _, x, i => by
    have hlt : i.val < n + k := by omega
    simp [evalWire, hlt]
    exact evalWire_input prev x i

/-- Pointwise De Morgan dual of a gate DAG (replaces every `AND` with `OR` and vice versa). -/
def dual {n : Nat} : {k : Nat} → MonGateList n k → MonGateList n k
  | _, .nil => .nil
  | _, .snoc prev op l r => .snoc prev.dual op.dual l r

theorem dual_involutive {n : Nat} : {k : Nat} → (gs : MonGateList n k) → gs.dual.dual = gs
  | _, .nil => rfl
  | _, .snoc prev op l r => by
    simp [dual, dual_involutive prev]

theorem evalWire_dual {n : Nat} :
    {k : Nat} → (gs : MonGateList n k) → (x : Fin n → Bool) → (w : Fin (n + k)) →
    evalWire gs.dual x w = !(evalWire gs (fun i => !(x i)) w)
  | 0, .nil, x, w => by
    simp [dual, evalWire]
  | k + 1, .snoc prev op l r, x, w => by
    simp only [dual, evalWire]
    split
    · next h => exact evalWire_dual prev x ⟨w.val, h⟩
    · rw [evalWire_dual prev x l, evalWire_dual prev x r, MonOp.eval_dual]

theorem evalWire_monotone {n : Nat} :
    {k : Nat} → (gs : MonGateList n k) → {x y : Fin n → Bool} →
    (∀ i, x i = true → y i = true) →
    (w : Fin (n + k)) → evalWire gs x w = true → evalWire gs y w = true
  | 0, .nil, _, _, hxy, w, hw => hxy w hw
  | k + 1, .snoc prev op l r, _, _, hxy, w, hw => by
    simp only [evalWire] at hw ⊢
    split at hw
    · next h =>
      simp only [h, ↓reduceDIte]
      exact evalWire_monotone prev hxy ⟨w.val, h⟩ hw
    · next h =>
      simp only [h, ↓reduceDIte]
      exact op.eval_monotone
        (evalWire_monotone prev hxy l)
        (evalWire_monotone prev hxy r)
        hw

/-- Shift a wire from a `k2`-gate DAG so it sits after a `k1`-gate DAG, keeping inputs `< n` fixed. -/
def shiftWire (n k1 k2 : Nat) (w : Fin (n + k2)) : Fin (n + (k1 + k2)) :=
  if h : w.val < n then
    ⟨w.val, by omega⟩
  else
    ⟨w.val + k1, by omega⟩

/-- Append `gs2` after `gs1` on the same `n` input wires, shifting `gs2`'s internal gate wires by `k1`. -/
def append {n k1 : Nat} (gs1 : MonGateList n k1) :
    {k2 : Nat} → MonGateList n k2 → MonGateList n (k1 + k2)
  | 0, .nil => gs1
  | k2 + 1, .snoc prev op l r =>
    .snoc (gs1.append prev) op (shiftWire n k1 k2 l) (shiftWire n k1 k2 r)

theorem evalWire_append_left {n k1 : Nat} (gs1 : MonGateList n k1) :
    {k2 : Nat} → (gs2 : MonGateList n k2) → (x : Fin n → Bool) → (w : Fin (n + k1)) →
    evalWire (gs1.append gs2) x ⟨w.val, by omega⟩ = evalWire gs1 x w
  | 0, .nil, _, _ => rfl
  | k2 + 1, .snoc prev _ _ _, x, w => by
    have hlt : w.val < n + (k1 + k2) := by omega
    simp [append, evalWire, hlt]
    exact evalWire_append_left gs1 prev x w

theorem evalWire_append_right {n k1 : Nat} (gs1 : MonGateList n k1) :
    {k2 : Nat} → (gs2 : MonGateList n k2) → (x : Fin n → Bool) → (w : Fin (n + k2)) →
    evalWire (gs1.append gs2) x (shiftWire n k1 k2 w) = evalWire gs2 x w
  | 0, .nil, x, w => by
    have hlt : w.val < n := w.isLt
    simp only [append, shiftWire, hlt, ↓reduceDIte]
    exact evalWire_input gs1 x ⟨w.val, hlt⟩
  | k2 + 1, .snoc prev op l r, x, w => by
    by_cases hIn : w.val < n
    · have hlt1 : w.val < n + (k1 + k2) := by omega
      have hlt2 : w.val < n + k2 := by omega
      simp only [shiftWire, hIn, ↓reduceDIte, append, evalWire, hlt1, hlt2]
      have h1 := evalWire_input (gs1.append prev) x ⟨w.val, hIn⟩
      have h2 := evalWire_input prev x ⟨w.val, hIn⟩
      exact h1.trans h2.symm
    · by_cases hPrev : w.val < n + k2
      · have hlt1 : w.val + k1 < n + (k1 + k2) := by omega
        simp only [shiftWire, hIn, ↓reduceDIte, append, evalWire, hlt1, hPrev]
        have ih := evalWire_append_right gs1 prev x ⟨w.val, hPrev⟩
        simp only [shiftWire, hIn, ↓reduceDIte] at ih
        exact ih
      · have hnot : ¬ (w.val + k1 < n + (k1 + k2)) := by omega
        have hsw : shiftWire n k1 (k2 + 1) w = ⟨w.val + k1, by omega⟩ := by
          simp [shiftWire, hIn]
        rw [hsw]
        simp only [append, evalWire, hnot, hPrev, ↓reduceDIte]
        rw [evalWire_append_right gs1 prev x l, evalWire_append_right gs1 prev x r]

end MonGateList

/-- A monotone Boolean circuit over `n` inputs: a DAG of `gateCount` `AND`/`OR` gates
with a designated output wire `out : Fin (n + gateCount)`. -/
structure MonCircuit (n : Nat) where
  gateCount : Nat
  gates : MonGateList n gateCount
  out : Fin (n + gateCount)

/-- Evaluate a monotone Boolean circuit `C` on input assignment `x : Fin n → Bool`. -/
def evalMonCircuit {n : Nat} (C : MonCircuit n) (x : Fin n → Bool) : Bool :=
  MonGateList.evalWire C.gates x C.out

/-- Semantic predicate: monotone circuit `C` computes Boolean function `f`. -/
def ComputesMonCircuit {n : Nat} (C : MonCircuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, evalMonCircuit C x = f x

/-- Monotone circuit lower bound: every monotone circuit computing `f` has at least `k` gates. -/
def MonLB {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∀ C : MonCircuit n, ComputesMonCircuit C f → k ≤ C.gateCount

/-- Monotone circuit upper bound: some monotone circuit of at most `k` gates computes `f`. -/
def MonUB {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∃ C : MonCircuit n, C.gateCount ≤ k ∧ ComputesMonCircuit C f

theorem evalMonCircuit_monotone {n : Nat} (C : MonCircuit n) {x y : Fin n → Bool}
    (hxy : ∀ i, x i = true → y i = true) :
    evalMonCircuit C x = true → evalMonCircuit C y = true :=
  MonGateList.evalWire_monotone C.gates hxy C.out

/-- A monotone Boolean formula over `n` variables (fan-out 1 binary tree of `AND`/`OR` gates). -/
inductive MonFormula (n : Nat) where
  | var (i : Fin n)
  | and (l r : MonFormula n)
  | or (l r : MonFormula n)
  deriving DecidableEq, Repr, BEq

namespace MonFormula

/-- Number of variable leaves in a monotone formula (equals total shares in Benaloh-Leichter). -/
def leafCount {n : Nat} : MonFormula n → Nat
  | .var _ => 1
  | .and l r => l.leafCount + r.leafCount
  | .or l r => l.leafCount + r.leafCount

theorem leafCount_pos {n : Nat} : (F : MonFormula n) → 1 ≤ F.leafCount
  | .var _ => Nat.le_refl 1
  | .and l r => by
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp only [leafCount]
    omega
  | .or l r => by
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp only [leafCount]
    omega

/-- Number of binary `AND`/`OR` gates in a monotone formula (`leafCount - 1`). -/
def gateCount {n : Nat} (F : MonFormula n) : Nat :=
  F.leafCount - 1

theorem gateCount_add_one {n : Nat} (F : MonFormula n) : F.gateCount + 1 = F.leafCount := by
  have h := F.leafCount_pos
  simp only [gateCount]
  omega

end MonFormula

/-- Evaluate a monotone Boolean formula `F` on input assignment `x : Fin n → Bool`. -/
def evalMonFormula {n : Nat} : MonFormula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .and l r, x => evalMonFormula l x && evalMonFormula r x
  | .or l r, x => evalMonFormula l x || evalMonFormula r x

/-- Semantic predicate: monotone formula `F` computes Boolean function `f`. -/
def ComputesMonFormula {n : Nat} (F : MonFormula n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, evalMonFormula F x = f x

/-- Monotone formula leaf lower bound: every monotone formula computing `f` has at least `L` leaves. -/
def MonFormulaLB {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) : Prop :=
  ∀ F : MonFormula n, ComputesMonFormula F f → L ≤ F.leafCount

/-- Monotone formula leaf upper bound: some monotone formula of at most `L` leaves computes `f`. -/
def MonFormulaUB {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) : Prop :=
  ∃ F : MonFormula n, F.leafCount ≤ L ∧ ComputesMonFormula F f

/-- Exact monotone formula leaf complexity: `L` is both a lower bound and an upper bound. -/
def MonFormulaExact {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) : Prop :=
  MonFormulaLB f L ∧ MonFormulaUB f L

theorem evalMonFormula_monotone {n : Nat} :
    (F : MonFormula n) → {x y : Fin n → Bool} →
    (∀ i, x i = true → y i = true) →
    evalMonFormula F x = true → evalMonFormula F y = true
  | .var i, _, _, hxy, hx => hxy i hx
  | .and l r, _, _, hxy, hx => by
    simp only [evalMonFormula, Bool.and_eq_true] at hx ⊢
    exact ⟨evalMonFormula_monotone l hxy hx.1, evalMonFormula_monotone r hxy hx.2⟩
  | .or l r, _, _, hxy, hx => by
    simp only [evalMonFormula, Bool.or_eq_true] at hx ⊢
    cases hx with
    | inl hl => exact Or.inl (evalMonFormula_monotone l hxy hl)
    | inr hr => exact Or.inr (evalMonFormula_monotone r hxy hr)

/-! ## De Morgan Duality -/

/-- De Morgan dual of an `n`-variable Boolean function: `f^d(x) = ¬ f(¬ x)`. -/
def dualFn {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !(f (fun i => !(x i)))

theorem dualFn_involutive {n : Nat} (f : (Fin n → Bool) → Bool) :
    dualFn (dualFn f) = f := by
  funext x
  simp only [dualFn, Bool.not_not]

/-- De Morgan dual of a monotone circuit (flips every `AND` gate to `OR` and vice versa). -/
def dualCircuit {n : Nat} (C : MonCircuit n) : MonCircuit n :=
  { gateCount := C.gateCount
    gates := C.gates.dual
    out := C.out }

@[simp] theorem dualCircuit_gateCount {n : Nat} (C : MonCircuit n) :
    (dualCircuit C).gateCount = C.gateCount := rfl

theorem dualCircuit_involutive {n : Nat} (C : MonCircuit n) :
    dualCircuit (dualCircuit C) = C := by
  cases C
  simp [dualCircuit, MonGateList.dual_involutive]

theorem evalMonCircuit_dual {n : Nat} (C : MonCircuit n) (x : Fin n → Bool) :
    evalMonCircuit (dualCircuit C) x = !(evalMonCircuit C (fun i => !(x i))) :=
  MonGateList.evalWire_dual C.gates x C.out

theorem computesMonCircuit_dual {n : Nat} {C : MonCircuit n} {f : (Fin n → Bool) → Bool}
    (h : ComputesMonCircuit C f) : ComputesMonCircuit (dualCircuit C) (dualFn f) := by
  intro x
  rw [evalMonCircuit_dual, h, dualFn]

/-- De Morgan dual of a monotone formula (recursively swaps `and` and `or`). -/
def dualFormula {n : Nat} : MonFormula n → MonFormula n
  | .var i => .var i
  | .and l r => .or (dualFormula l) (dualFormula r)
  | .or l r => .and (dualFormula l) (dualFormula r)

@[simp] theorem dualFormula_leafCount {n : Nat} :
    (F : MonFormula n) → (dualFormula F).leafCount = F.leafCount
  | .var _ => rfl
  | .and l r => by simp [dualFormula, MonFormula.leafCount, dualFormula_leafCount l, dualFormula_leafCount r]
  | .or l r => by simp [dualFormula, MonFormula.leafCount, dualFormula_leafCount l, dualFormula_leafCount r]

theorem dualFormula_involutive {n : Nat} :
    (F : MonFormula n) → dualFormula (dualFormula F) = F
  | .var _ => rfl
  | .and l r => by simp [dualFormula, dualFormula_involutive l, dualFormula_involutive r]
  | .or l r => by simp [dualFormula, dualFormula_involutive l, dualFormula_involutive r]

theorem evalMonFormula_dual {n : Nat} :
    (F : MonFormula n) → (x : Fin n → Bool) →
    evalMonFormula (dualFormula F) x = !(evalMonFormula F (fun i => !(x i)))
  | .var i, x => by simp [dualFormula, evalMonFormula]
  | .and l r, x => by
    simp only [dualFormula, evalMonFormula, evalMonFormula_dual l x, evalMonFormula_dual r x]
    cases evalMonFormula l (fun i => !x i) <;> cases evalMonFormula r (fun i => !x i) <;> rfl
  | .or l r, x => by
    simp only [dualFormula, evalMonFormula, evalMonFormula_dual l x, evalMonFormula_dual r x]
    cases evalMonFormula l (fun i => !x i) <;> cases evalMonFormula r (fun i => !x i) <;> rfl

theorem computesMonFormula_dual {n : Nat} {F : MonFormula n} {f : (Fin n → Bool) → Bool}
    (h : ComputesMonFormula F f) : ComputesMonFormula (dualFormula F) (dualFn f) := by
  intro x
  rw [evalMonFormula_dual, h, dualFn]

/-- Exact De Morgan duality for monotone circuit lower bounds. -/
theorem monLB_dual_iff {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) :
    MonLB (dualFn f) k ↔ MonLB f k := by
  constructor
  · intro hDual C hC
    have h := hDual (dualCircuit C) (computesMonCircuit_dual hC)
    simpa [dualCircuit_gateCount] using h
  · intro hF C hC
    have hC' : ComputesMonCircuit (dualCircuit C) f := by
      simpa [dualFn_involutive] using computesMonCircuit_dual hC
    have h := hF (dualCircuit C) hC'
    simpa [dualCircuit_gateCount] using h

/-- Exact De Morgan duality for monotone circuit upper bounds. -/
theorem monUB_dual_iff {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) :
    MonUB (dualFn f) k ↔ MonUB f k := by
  constructor
  · rintro ⟨C, hSize, hComp⟩
    refine ⟨dualCircuit C, hSize, ?_⟩
    simpa [dualFn_involutive] using computesMonCircuit_dual hComp
  · rintro ⟨C, hSize, hComp⟩
    exact ⟨dualCircuit C, hSize, computesMonCircuit_dual hComp⟩

/-- Exact De Morgan duality for monotone formula leaf lower bounds. -/
theorem monFormulaLB_dual_iff {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) :
    MonFormulaLB (dualFn f) L ↔ MonFormulaLB f L := by
  constructor
  · intro hDual F hF
    have h := hDual (dualFormula F) (computesMonFormula_dual hF)
    simpa [dualFormula_leafCount] using h
  · intro hF F hComp
    have hComp' : ComputesMonFormula (dualFormula F) f := by
      simpa [dualFn_involutive] using computesMonFormula_dual hComp
    have h := hF (dualFormula F) hComp'
    simpa [dualFormula_leafCount] using h

/-- Exact De Morgan duality for monotone formula leaf upper bounds. -/
theorem monFormulaUB_dual_iff {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) :
    MonFormulaUB (dualFn f) L ↔ MonFormulaUB f L := by
  constructor
  · rintro ⟨F, hSize, hComp⟩
    refine ⟨dualFormula F, ?_, ?_⟩
    · simpa [dualFormula_leafCount] using hSize
    · simpa [dualFn_involutive] using computesMonFormula_dual hComp
  · rintro ⟨F, hSize, hComp⟩
    refine ⟨dualFormula F, ?_, computesMonFormula_dual hComp⟩
    simpa [dualFormula_leafCount] using hSize

/-- Exact De Morgan duality for exact monotone formula leaf complexity. -/
theorem monFormulaExact_dual_iff {n : Nat} (f : (Fin n → Bool) → Bool) (L : Nat) :
    MonFormulaExact (dualFn f) L ↔ MonFormulaExact f L := by
  simp only [MonFormulaExact, monFormulaLB_dual_iff, monFormulaUB_dual_iff]

/-! ## Compiling Monotone Formulas to Monotone Circuits & Lifting Bounds -/

/-- Combine two subcircuits with a fresh binary gate `op`, using `C1.gateCount + C2.gateCount + 1` gates. -/
def MonCircuit.combine {n : Nat} (op : MonOp) (C1 C2 : MonCircuit n) : MonCircuit n :=
  let merged := C1.gates.append C2.gates
  let leftWire : Fin (n + (C1.gateCount + C2.gateCount)) := ⟨C1.out.val, by omega⟩
  let rightWire : Fin (n + (C1.gateCount + C2.gateCount)) :=
    MonGateList.shiftWire n C1.gateCount C2.gateCount C2.out
  { gateCount := C1.gateCount + C2.gateCount + 1
    gates := .snoc merged op leftWire rightWire
    out := ⟨n + (C1.gateCount + C2.gateCount), by omega⟩ }

theorem MonCircuit.eval_combine {n : Nat} (op : MonOp) (C1 C2 : MonCircuit n) (x : Fin n → Bool) :
    evalMonCircuit (MonCircuit.combine op C1 C2) x =
      op.eval (evalMonCircuit C1 x) (evalMonCircuit C2 x) := by
  simp only [combine, evalMonCircuit, MonGateList.evalWire]
  have hnot : ¬ (n + (C1.gateCount + C2.gateCount) < n + (C1.gateCount + C2.gateCount)) :=
    Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte]
  rw [MonGateList.evalWire_append_left C1.gates C2.gates x C1.out]
  rw [MonGateList.evalWire_append_right C1.gates C2.gates x C2.out]

/-- Compile any monotone formula `F` into a monotone circuit with exactly `F.leafCount - 1` gates. -/
def MonFormula.toCircuit {n : Nat} : MonFormula n → MonCircuit n
  | .var i =>
    { gateCount := 0
      gates := .nil
      out := i }
  | .and l r => MonCircuit.combine .and l.toCircuit r.toCircuit
  | .or l r => MonCircuit.combine .or l.toCircuit r.toCircuit

theorem MonFormula.toCircuit_gateCount {n : Nat} :
    (F : MonFormula n) → F.toCircuit.gateCount = F.leafCount - 1
  | .var _ => rfl
  | .and l r => by
    have hl := l.toCircuit_gateCount
    have hr := r.toCircuit_gateCount
    have hlp := l.leafCount_pos
    have hrp := r.leafCount_pos
    simp only [toCircuit, MonCircuit.combine, leafCount]
    omega
  | .or l r => by
    have hl := l.toCircuit_gateCount
    have hr := r.toCircuit_gateCount
    have hlp := l.leafCount_pos
    have hrp := r.leafCount_pos
    simp only [toCircuit, MonCircuit.combine, leafCount]
    omega

theorem MonFormula.evalMonCircuit_toCircuit {n : Nat} :
    (F : MonFormula n) → (x : Fin n → Bool) →
    evalMonCircuit F.toCircuit x = evalMonFormula F x
  | .var _, _ => rfl
  | .and l r, x => by
    simp only [toCircuit, evalMonFormula, MonCircuit.eval_combine, MonOp.eval]
    rw [l.evalMonCircuit_toCircuit x, r.evalMonCircuit_toCircuit x]
  | .or l r, x => by
    simp only [toCircuit, evalMonFormula, MonCircuit.eval_combine, MonOp.eval]
    rw [l.evalMonCircuit_toCircuit x, r.evalMonCircuit_toCircuit x]

/-- Every monotone formula computing `f` yields a monotone circuit of size `F.leafCount - 1`,
so any monotone circuit lower bound `MonLB f k` implies `MonFormulaLB f (k + 1)`. -/
theorem monFormula_leaves_ge_monCircuit_plus_one {n : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (hLB : MonLB f k) : MonFormulaLB f (k + 1) := by
  intro F hF
  have hComp : ComputesMonCircuit F.toCircuit f := by
    intro x
    rw [F.evalMonCircuit_toCircuit x, hF x]
  have hGates : k ≤ F.toCircuit.gateCount := hLB F.toCircuit hComp
  have hEq : F.toCircuit.gateCount = F.leafCount - 1 := F.toCircuit_gateCount
  have hPos : 1 ≤ F.leafCount := F.leafCount_pos
  omega

/-- Dual version: any monotone circuit lower bound `MonLB f k` lifts by De Morgan duality to a
monotone formula leaf lower bound `MonFormulaLB (dualFn f) (k + 1)`. -/
theorem monFormula_dual_leaves_ge_monCircuit_plus_one {n : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (hLB : MonLB f k) : MonFormulaLB (dualFn f) (k + 1) :=
  (monFormulaLB_dual_iff f (k + 1)).mpr (monFormula_leaves_ge_monCircuit_plus_one hLB)

/-! ## Lifted Dual Vertex-Star Hypergraph Formula Lower Bounds -/

/-- Lifted dual ladder family bound: `MonLB f (7*k - 5)` lifts to `MonFormulaLB (dualFn f) (7*k - 4)`
for all `k ≥ 1`. -/
theorem lifted_dual_ladder_formula_lb {n : Nat} {f : (Fin n → Bool) → Bool}
    (k : Nat) (hk : k ≥ 1) (hLB : MonLB f (7 * k - 5)) :
    MonFormulaLB (dualFn f) (7 * k - 4) := by
  have h := monFormula_dual_leaves_ge_monCircuit_plus_one hLB
  have hEq : 7 * k - 5 + 1 = 7 * k - 4 := by omega
  rwa [hEq] at h

/-- Lifted dual 3-cube cover bound: `MonLB f 19` lifts to `MonFormulaLB (dualFn f) 20`. -/
theorem lifted_dual_q3cover_formula_lb {n : Nat} {f : (Fin n → Bool) → Bool}
    (hLB : MonLB f 19) : MonFormulaLB (dualFn f) 20 :=
  monFormula_dual_leaves_ge_monCircuit_plus_one hLB

/-- Lifted dual Petersen cover bound: `MonLB f 34` lifts to `MonFormulaLB (dualFn f) 35`. -/
theorem lifted_dual_petersen_formula_lb {n : Nat} {f : (Fin n → Bool) → Bool}
    (hLB : MonLB f 34) : MonFormulaLB (dualFn f) 35 :=
  monFormula_dual_leaves_ge_monCircuit_plus_one hLB
