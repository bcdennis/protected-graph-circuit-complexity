/-
  discovery_engine/lean_gate/GateKernel.lean

  Self-contained Pure Lean 4.36.0 (`Init`/`Std` only, ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide` / `Lean.ofReduceBool`)
  verification kernel for the Closed-Loop Discovery Engine (`Moonshot 3`).

  Contents:
  1. Free-Complement De Morgan (`FC` / `U_2`) and Monotone (`B_mon`) circuit model,
     exact complexity predicates (`FcLB`, `FcUB`, `MonUB`, `ExactComplexity`),
     variable-renaming invariance (`fcLB_of_mapVars`), and minimum-circuit lemmas.
  2. Master Wire-Counting Inequality (`master_wire_count_lb`) and first-principles
     soundness proofs of `PIN_1`, `SPLIT_2`, `ESS`, `NO_CHERRY` (non-read-once core),
     `LEMMA_P2`, `LEMMA_P3`, and `LEMMA_P4`.
  3. Protected-graph definitions (`FinGraph`, exact `maxMatchingSize`, `Phi(G)`,
     `protectedCNF`, `coverCNF`, `pinnedCNF`, `isValidPinnedSet`), Universal
     Matching-Factorization Monotone Upper Bound (`protectedFn_monUB_of_matching`),
     Explicit Circuit Equiv Checker, and **Theorem 5B (`+2` Amplification)**.
  4. Symmetry-quotiented compressed DAG lower-bound certificate checker
     (`checkDagCert` + `checkDagCert_sound`) supporting isomorphism sharing (`perm`),
     `TRIV`, `ESS`, `NO_CHERRY`, `PIN_1`, `SPLIT_2`, and `FIRST_GATE` (`CTRL` + `P2/P3/P4`).
  5. Finite Ramsey & Schur combinatorics kernel (`RamseyHolds`, `ramsey_lb_of_check`,
     `ramsey_3_3_le_6`, `SchurHolds`, `schur_lb_of_check`, `schur_2_holds_5`).
-/

namespace GateKernel

open Classical

/-! ============================================================================
    PART 1: BOOLEAN FUNCTIONS, CIRCUITS, AND MINIMUM-CIRCUIT STRUCTURAL LEMMAS
    ============================================================================ -/

abbrev BoolFn (α : Type) := (α → Bool) → Bool

def update {α : Type} [DecidableEq α] (env : α → Bool) (x : α) (b : Bool) : α → Bool :=
  fun y => if y = x then b else env y

def restrictFn {α : Type} [DecidableEq α] (f : BoolFn α) (x : α) (b : Bool) : BoolFn α :=
  fun env => f (update env x b)

def applyPartial {α : Type} (σ : α → Option Bool) (env : α → Bool) : α → Bool :=
  fun y => match σ y with | some b => b | none => env y

def restrictPartial {α : Type} (f : BoolFn α) (σ : α → Option Bool) : BoolFn α :=
  fun env => f (applyPartial σ env)

def DependsOn {α : Type} [DecidableEq α] (f : BoolFn α) (x : α) : Prop :=
  ∃ env : α → Bool, f (update env x false) ≠ f (update env x true)

def NonConst {α : Type} (f : BoolFn α) : Prop :=
  ∃ env₁ env₂, f env₁ ≠ f env₂

theorem update_same {α : Type} [DecidableEq α] (env : α → Bool) (x : α) (b : Bool) :
    update env x b x = b := by
  simp [update]

theorem update_other {α : Type} [DecidableEq α] (env : α → Bool) {x y : α} (h : y ≠ x) (b : Bool) :
    update env x b y = env y := by
  simp [update, h]

theorem update_self {α : Type} [DecidableEq α] (env : α → Bool) (x : α) :
    update env x (env x) = env := by
  funext y
  by_cases h : y = x <;> simp [update, h]

theorem update_comm {α : Type} [DecidableEq α] (env : α → Bool) {x y : α} (h : x ≠ y) (a b : Bool) :
    update (update env x a) y b = update (update env y b) x a := by
  funext z
  by_cases h1 : z = y
  · subst h1; simp [update, Ne.symm h]
  · by_cases h2 : z = x
    · subst h2; simp [update, h]
    · simp [update, h1, h2]

theorem restrictFn_comm {α : Type} [DecidableEq α] (f : BoolFn α) {x y : α} (h : x ≠ y) (a b : Bool) :
    restrictFn (restrictFn f x a) y b = restrictFn (restrictFn f y b) x a := by
  funext env
  simp only [restrictFn, update_comm env h]

theorem not_dependsOn_eq {α : Type} [DecidableEq α] {f : BoolFn α} {x : α}
    (h : ¬ DependsOn f x) (env : α → Bool) (b : Bool) :
    f (update env x b) = f env := by
  have heq : f (update env x false) = f (update env x true) :=
    Classical.byContradiction fun hne => h ⟨env, hne⟩
  cases hb : env x
  · cases b
    · rw [← hb, update_self]
    · rw [← heq, ← hb, update_self]
  · cases b
    · rw [heq, ← hb, update_self]
    · rw [← hb, update_self]

theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      exact Classical.byContradiction fun hgt => hlt ⟨k, Nat.lt_of_not_le hgt, hk⟩

inductive Wire (α : Type) where
  | const (b : Bool)
  | var (x : α)
  | gate (i : Nat)
deriving DecidableEq, Repr

def Wire.lt {α : Type} : Wire α → Nat → Prop
  | .const _, _ => True
  | .var _, _   => True
  | .gate j, n  => j < n

theorem Wire.lt_mono {α : Type} {w : Wire α} {m n : Nat} (h : w.lt m) (hmn : m ≤ n) : w.lt n := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j => exact Nat.lt_of_lt_of_le h hmn

structure Lit (α : Type) where
  wire : Wire α
  neg  : Bool := false
deriving DecidableEq, Repr

def Lit.const {α : Type} (b : Bool) : Lit α := ⟨.const b, false⟩
def Lit.var {α : Type} (x : α) (neg : Bool := false) : Lit α := ⟨.var x, neg⟩
def Lit.gate {α : Type} (i : Nat) (neg : Bool := false) : Lit α := ⟨.gate i, neg⟩
def Lit.flip {α : Type} (l : Lit α) (neg : Bool) : Lit α := ⟨l.wire, xor l.neg neg⟩

inductive GateOp where
  | and
  | or
deriving DecidableEq, Repr

def GateOp.eval : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

def GateOp.ctrlVal : GateOp → Bool
  | .and => false
  | .or  => true

theorem GateOp.eval_ctrl_left (op : GateOp) (b : Bool) :
    op.eval op.ctrlVal b = op.ctrlVal := by
  cases op <;> cases b <;> rfl

theorem GateOp.eval_ctrl_right (op : GateOp) (a : Bool) :
    op.eval a op.ctrlVal = op.ctrlVal := by
  cases op <;> cases a <;> rfl

structure Gate (α : Type) where
  op  : GateOp
  lhs : Lit α
  rhs : Lit α
deriving DecidableEq, Repr

def Gate.lt {α : Type} (g : Gate α) (n : Nat) : Prop :=
  g.lhs.wire.lt n ∧ g.rhs.wire.lt n

def Gate.usesWire {α : Type} (g : Gate α) (w : Wire α) : Prop :=
  g.lhs.wire = w ∨ g.rhs.wire = w

def ctrlOfLit {α : Type} (op : GateOp) (l : Lit α) : Bool :=
  xor op.ctrlVal l.neg

theorem evalLit_ctrlOfLit {α : Type} (op : GateOp) (l : Lit α) :
    xor (ctrlOfLit op l) l.neg = op.ctrlVal := by
  unfold ctrlOfLit
  cases op <;> cases l.neg <;> rfl

structure Circuit (α : Type) where
  size : Nat
  gate : Nat → Gate α
  out  : Lit α

def Circuit.WellFormed {α : Type} (C : Circuit α) : Prop :=
  (∀ i < C.size, (C.gate i).lt i) ∧ C.out.wire.lt C.size

def Circuit.IsMonotone {α : Type} (C : Circuit α) : Prop :=
  (∀ i < C.size, (C.gate i).lhs.neg = false ∧ (C.gate i).rhs.neg = false) ∧ C.out.neg = false

def Circuit.evalGate {α : Type} (C : Circuit α) (env : α → Bool) (i : Nat) : Bool :=
  let g := C.gate i
  let lv := xor (match g.lhs.wire with
    | .const b => b
    | .var x => env x
    | .gate j => if _h : j < i then C.evalGate env j else false) g.lhs.neg
  let rv := xor (match g.rhs.wire with
    | .const b => b
    | .var x => env x
    | .gate j => if _h : j < i then C.evalGate env j else false) g.rhs.neg
  g.op.eval lv rv
termination_by i

def Circuit.evalWire {α : Type} (C : Circuit α) (env : α → Bool) : Wire α → Bool
  | .const b => b
  | .var x => env x
  | .gate j => C.evalGate env j

def Circuit.evalLit {α : Type} (C : Circuit α) (env : α → Bool) (l : Lit α) : Bool :=
  xor (C.evalWire env l.wire) l.neg

def Circuit.eval {α : Type} (C : Circuit α) : BoolFn α :=
  fun env => C.evalLit env C.out

theorem Circuit.evalLit_flip {α : Type} (C : Circuit α) (env : α → Bool) (l : Lit α) (neg : Bool) :
    C.evalLit env (l.flip neg) = xor (C.evalLit env l) neg := by
  simp only [Circuit.evalLit, Lit.flip]
  cases C.evalWire env l.wire <;> cases l.neg <;> cases neg <;> rfl

theorem Circuit.evalLit_const {α : Type} (C : Circuit α) (env : α → Bool) (b : Bool) :
    C.evalLit env (Lit.const b) = b := by
  simp [Circuit.evalLit, Circuit.evalWire, Lit.const]

theorem Circuit.evalGate_eq {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (env : α → Bool) {i : Nat} (hi : i < C.size) :
    C.evalGate env i =
      (C.gate i).op.eval (C.evalLit env (C.gate i).lhs) (C.evalLit env (C.gate i).rhs) := by
  rw [Circuit.evalGate]
  have ⟨hl, hr⟩ := hwf.1 i hi
  have haux : ∀ (w : Wire α), w.lt i →
      (match w with
        | .const b => b
        | .var x => env x
        | .gate j => if _h : j < i then C.evalGate env j else false) =
      C.evalWire env w := by
    intro w hw
    cases w with
    | const b => rfl
    | var x => rfl
    | gate j =>
      have hj : j < i := hw
      simp [Circuit.evalWire, hj]
  simp only [Circuit.evalLit, haux _ hl, haux _ hr]

/-! ### Complexity Predicates -/

def FcLB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ C : Circuit α, C.WellFormed → C.eval = f → n ≤ C.size

def FcUB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∃ C : Circuit α, C.WellFormed ∧ C.eval = f ∧ C.size ≤ n

def MonUB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size ≤ n

/-- Exact complexity across `FC` (`U_2`), counted De Morgan (`C`), and monotone (`B_mon`):
    `FcLB f n` together with `MonUB f n` pins `B(f) = C(f) = B_mon(f) = n`! -/
def ExactComplexity {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  FcLB f n ∧ MonUB f n

theorem exactComplexity_of_bounds {α : Type} {f : BoolFn α} {n : Nat}
    (hlb : FcLB f n) (hub : MonUB f n) : ExactComplexity f n :=
  ⟨hlb, hub⟩

theorem monUB_implies_fcUB {α : Type} {f : BoolFn α} {n : Nat} (h : MonUB f n) : FcUB f n := by
  rcases h with ⟨C, hwf, _, hev, hsz⟩
  exact ⟨C, hwf, hev, hsz⟩

theorem fcLB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : FcLB f n) (hmn : m ≤ n) : FcLB f m :=
  fun C hwf hev => Nat.le_trans hmn (h C hwf hev)

theorem fcLB_zero {α : Type} (f : BoolFn α) : FcLB f 0 :=
  fun _ _ _ => Nat.zero_le _

/-! ### Variable-Renaming Invariance (`fcLB_of_mapVars`) -/

def Circuit.mapVars {α β : Type} (φ : α → β) (C : Circuit α) : Circuit β :=
  let mapW : Wire α → Wire β
    | .const b => .const b
    | .var x => .var (φ x)
    | .gate j => .gate j
  let mapL (l : Lit α) : Lit β := ⟨mapW l.wire, l.neg⟩
  { size := C.size
    gate := fun i =>
      let g := C.gate i
      ⟨g.op, mapL g.lhs, mapL g.rhs⟩
    out := mapL C.out }

theorem Circuit.mapVars_wf {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed) :
    (C.mapVars φ).WellFormed := by
  have hW : ∀ (w : Wire α) n, w.lt n →
      (match w with | .const b => Wire.const b | .var x => .var (φ x) | .gate j => .gate j).lt n := by
    intro w n hlt; cases w <;> exact hlt
  refine ⟨fun i hi => ?_, hW C.out.wire C.size hwf.2⟩
  have ⟨hl, hr⟩ := hwf.1 i hi
  exact ⟨hW _ i hl, hW _ i hr⟩

theorem Circuit.mapVars_evalGate {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed)
    (env : β → Bool) (i : Nat) (hi : i < C.size) :
    (C.mapVars φ).evalGate env i = C.evalGate (fun x => env (φ x)) i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq (C.mapVars_wf φ hwf) env hi, Circuit.evalGate_eq hwf _ hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hL : ∀ (l : Lit α), l.wire.lt i →
        (C.mapVars φ).evalLit env ⟨match l.wire with
          | .const b => .const b | .var x => .var (φ x) | .gate j => .gate j, l.neg⟩ =
        C.evalLit (fun x => env (φ x)) l := by
      intro l hlt
      cases hw : l.wire with
      | const b => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    have hMg : (C.mapVars φ).gate i =
        ⟨(C.gate i).op,
         ⟨match (C.gate i).lhs.wire with | .const b => .const b | .var x => .var (φ x) | .gate j => .gate j, (C.gate i).lhs.neg⟩,
         ⟨match (C.gate i).rhs.wire with | .const b => .const b | .var x => .var (φ x) | .gate j => .gate j, (C.gate i).rhs.neg⟩⟩ := rfl
    rw [hMg, hL _ hl, hL _ hr]

theorem Circuit.mapVars_eval {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed)
    (env : β → Bool) :
    (C.mapVars φ).eval env = C.eval (fun x => env (φ x)) := by
  simp only [Circuit.eval, Circuit.evalLit]
  have hMo : (C.mapVars φ).out =
      ⟨match C.out.wire with | .const b => .const b | .var x => .var (φ x) | .gate j => .gate j, C.out.neg⟩ := rfl
  rw [hMo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => rfl
  | var x => rfl
  | gate j =>
    rw [hw] at hwf2
    simp only [Circuit.evalWire]
    rw [C.mapVars_evalGate φ hwf env j hwf2]

theorem fcLB_of_mapVars {α β : Type} {f : BoolFn α} {g : BoolFn β} {n : Nat}
    (φ : α → β) (hfg : ∀ env : β → Bool, f (fun x => env (φ x)) = g env)
    (h : FcLB g n) : FcLB f n := by
  intro C hwf hev
  have hCwf := C.mapVars_wf φ hwf
  have hCev : (C.mapVars φ).eval = g := by
    funext env
    rw [C.mapVars_eval φ hwf env, hev, hfg env]
  exact h (C.mapVars φ) hCwf hCev

/-! ### Partial Substitution, Gate Inlining & Circuit Compression -/

def Wire.substPartial {α : Type} (σ : α → Option Bool) : Wire α → Wire α
  | .const b => .const b
  | .var x   => match σ x with | some b => .const b | none => .var x
  | .gate j  => .gate j

def Lit.substPartial {α : Type} (σ : α → Option Bool) (l : Lit α) : Lit α :=
  ⟨l.wire.substPartial σ, l.neg⟩

def Gate.substPartial {α : Type} (σ : α → Option Bool) (g : Gate α) : Gate α :=
  ⟨g.op, g.lhs.substPartial σ, g.rhs.substPartial σ⟩

def Circuit.substPartial {α : Type} (C : Circuit α) (σ : α → Option Bool) : Circuit α :=
  { size := C.size
    gate := fun i => (C.gate i).substPartial σ
    out  := C.out.substPartial σ }

theorem Wire.substPartial_lt {α : Type} (σ : α → Option Bool) {w : Wire α} {n : Nat}
    (h : w.lt n) : (w.substPartial σ).lt n := by
  cases w with
  | const _ => trivial
  | var x => simp only [Wire.substPartial]; cases σ x <;> trivial
  | gate j => exact h

theorem Circuit.substPartial_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) : (C.substPartial σ).WellFormed := by
  refine ⟨fun i hi => ?_, Wire.substPartial_lt σ hwf.2⟩
  have ⟨hl, hr⟩ := hwf.1 i hi
  exact ⟨Wire.substPartial_lt σ hl, Wire.substPartial_lt σ hr⟩

theorem Circuit.substPartial_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) (env : α → Bool) (i : Nat) (hi : i < C.size) :
    (C.substPartial σ).evalGate env i = C.evalGate (applyPartial σ env) i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq (C.substPartial_wf hwf σ) env hi, Circuit.evalGate_eq hwf _ hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hL : ∀ (l : Lit α), l.wire.lt i →
        (C.substPartial σ).evalLit env (l.substPartial σ) = C.evalLit (applyPartial σ env) l := by
      intro l hlt
      cases hw : l.wire with
      | const b => simp [Lit.substPartial, Wire.substPartial, Circuit.evalLit, Circuit.evalWire, hw]
      | var x =>
        simp only [Lit.substPartial, Wire.substPartial, Circuit.evalLit, Circuit.evalWire, applyPartial, hw]
        cases σ x <;> rfl
      | gate j =>
        rw [hw] at hlt
        simp only [Lit.substPartial, Wire.substPartial, Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    have hSg : (C.substPartial σ).gate i = (C.gate i).substPartial σ := rfl
    rw [hSg]; simp only [Gate.substPartial]
    rw [hL _ hl, hL _ hr]

theorem Circuit.substPartial_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) :
    (C.substPartial σ).eval = restrictPartial C.eval σ := by
  funext env
  simp only [Circuit.eval, restrictPartial, Circuit.evalLit]
  have hSo : (C.substPartial σ).out = C.out.substPartial σ := rfl
  rw [hSo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => simp [Lit.substPartial, Wire.substPartial, Circuit.evalWire, hw]
  | var x =>
    simp only [Lit.substPartial, Wire.substPartial, Circuit.evalWire, applyPartial, hw]
    cases σ x <;> rfl
  | gate j =>
    rw [hw] at hwf2
    simp only [Lit.substPartial, Wire.substPartial, Circuit.evalWire, hw]
    rw [C.substPartial_evalGate hwf σ env j hwf2]

def shiftDown (k j : Nat) : Nat := if j < k then j else j - 1
def shiftUp (k i : Nat) : Nat := if i < k then i else i + 1

theorem shiftUp_shiftDown {k j : Nat} (h : j ≠ k) : shiftUp k (shiftDown k j) = j := by
  unfold shiftUp shiftDown
  by_cases hlt : j < k
  · simp [hlt]
  · have hge : ¬ (j - 1 < k) := by omega
    simp [hlt, hge]; omega

theorem shiftDown_lt_of_lt_shiftUp {k j i : Nat} (hjk : j ≠ k) (hlt : j < shiftUp k i) :
    shiftDown k j < i := by
  unfold shiftUp at hlt; unfold shiftDown
  by_cases hi : i < k
  · simp only [hi, ite_true] at hlt
    have hjk' : j < k := Nat.lt_trans hlt hi
    simp [hjk', hlt]
  · simp only [hi, ite_false] at hlt
    by_cases hjk' : j < k
    · simp only [hjk', ite_true]; omega
    · simp only [hjk', ite_false]; omega

theorem shiftDown_lt_pred {k j n : Nat} (hk : k < n) (hjk : j ≠ k) (hj : j < n) :
    shiftDown k j < n - 1 := by
  unfold shiftDown
  by_cases hlt : j < k
  · simp only [hlt, ite_true]; omega
  · simp only [hlt, ite_false]; omega

def inlineLit {α : Type} (k : Nat) (r : Lit α) (l : Lit α) : Lit α :=
  match l.wire with
  | .const b => ⟨.const b, l.neg⟩
  | .var x   => ⟨.var x, l.neg⟩
  | .gate j  =>
    if j = k then r.flip l.neg
    else ⟨.gate (shiftDown k j), l.neg⟩

def inlineGate {α : Type} (C : Circuit α) (k : Nat) (r : Lit α) : Circuit α :=
  { size := C.size - 1
    gate := fun i =>
      let g := C.gate (shiftUp k i)
      ⟨g.op, inlineLit k r g.lhs, inlineLit k r g.rhs⟩
    out := inlineLit k r C.out }

theorem inlineLit_lt {α : Type} {k i : Nat} {r l : Lit α}
    (hr : r.wire.lt k) (hl : l.wire.lt (shiftUp k i)) :
    (inlineLit k r l).wire.lt i := by
  cases hw : l.wire with
  | const _ => simp [inlineLit, hw, Wire.lt]
  | var _ => simp [inlineLit, hw, Wire.lt]
  | gate j =>
    rw [hw] at hl
    simp only [inlineLit, hw]
    by_cases hjk : j = k
    · rcases hjk with rfl; simp only [ite_true, Lit.flip]
      have hki : j ≤ i := by
        unfold shiftUp at hl
        by_cases hi : i < j
        · simp only [hi, ite_true] at hl; have : j < i := hl; omega
        · omega
      exact Wire.lt_mono hr hki
    · simp only [hjk, ite_false]
      exact shiftDown_lt_of_lt_shiftUp hjk hl

theorem inlineLit_lt_size {α : Type} {k n : Nat} {r l : Lit α}
    (hk : k < n) (hr : r.wire.lt k) (hl : l.wire.lt n) :
    (inlineLit k r l).wire.lt (n - 1) := by
  cases hw : l.wire with
  | const _ => simp [inlineLit, hw, Wire.lt]
  | var _ => simp [inlineLit, hw, Wire.lt]
  | gate j =>
    rw [hw] at hl
    simp only [inlineLit, hw]
    by_cases hjk : j = k
    · simp only [hjk, ite_true, Lit.flip]
      exact Wire.lt_mono hr (by omega)
    · simp only [hjk, ite_false]
      exact shiftDown_lt_pred hk hjk hl

theorem inlineGate_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k) :
    (inlineGate C k r).WellFormed := by
  refine ⟨fun i hi => ?_, inlineLit_lt_size hk hr hwf.2⟩
  have hsu : shiftUp k i < C.size := by
    simp only [inlineGate] at hi; unfold shiftUp
    by_cases h : i < k <;> simp [h] <;> omega
  have ⟨hl, hrr⟩ := hwf.1 (shiftUp k i) hsu
  exact ⟨inlineLit_lt hr hl, inlineLit_lt hr hrr⟩

theorem inlineGate_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (env : α → Bool) (heq : C.evalGate env k = C.evalLit env r)
    (i : Nat) (hi : i < C.size - 1) :
    (inlineGate C k r).evalGate env i = C.evalGate env (shiftUp k i) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have hwf' := inlineGate_wf hwf hk hr
    have hsu : shiftUp k i < C.size := by
      unfold shiftUp; by_cases h : i < k <;> simp [h] <;> omega
    rw [Circuit.evalGate_eq hwf' env hi, Circuit.evalGate_eq hwf env hsu]
    have hL : ∀ (l : Lit α), l.wire.lt (shiftUp k i) →
        (inlineGate C k r).evalLit env (inlineLit k r l) = C.evalLit env l := by
      intro l hlt
      cases hw : l.wire with
      | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt
        simp only [inlineLit, hw]
        by_cases hjk : j = k
        · rcases hjk with rfl
          simp only [ite_true, Circuit.evalLit_flip]
          simp only [Circuit.evalLit, Circuit.evalWire, hw, heq]
          have hr' := hr
          cases hwr : r.wire with
          | const b => rfl
          | var x => rfl
          | gate p =>
            rw [hwr] at hr'
            have hpk : p < j := hr'
            have hpi : p < i := by
              unfold shiftUp at hlt
              by_cases h : i < j
              · simp only [h, ite_true] at hlt; have : j < i := hlt; omega
              · omega
            have hpsu : shiftUp j p = p := by simp [shiftUp, hpk]
            dsimp only; rw [ih p hpi (Nat.lt_trans hpi hi), hpsu]
        · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
          have hsd : shiftDown k j < i := shiftDown_lt_of_lt_shiftUp hjk hlt
          rw [ih (shiftDown k j) hsd (Nat.lt_trans hsd hi), shiftUp_shiftDown hjk]
    have hIg : (inlineGate C k r).gate i = ⟨(C.gate (shiftUp k i)).op, inlineLit k r (C.gate (shiftUp k i)).lhs, inlineLit k r (C.gate (shiftUp k i)).rhs⟩ := rfl
    rw [hIg]
    have ⟨hl, hrr⟩ := hwf.1 (shiftUp k i) hsu
    rw [hL _ hl, hL _ hrr]

theorem inlineGate_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (heq : ∀ env, C.evalGate env k = C.evalLit env r) :
    (inlineGate C k r).eval = C.eval := by
  funext env
  simp only [Circuit.eval]
  have hIo : (inlineGate C k r).out = inlineLit k r C.out := rfl
  rw [hIo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | gate j =>
    rw [hw] at hwf2
    simp only [inlineLit, hw]
    by_cases hjk : j = k
    · rcases hjk with rfl
      simp only [ite_true, Circuit.evalLit_flip]
      simp only [Circuit.evalLit, Circuit.evalWire, hw, heq env]
      have hr' := hr
      cases hwr : r.wire with
      | const b => rfl
      | var x => rfl
      | gate p =>
        rw [hwr] at hr'
        have hpj : p < j := hr'
        have hp_lt : p < C.size - 1 := by omega
        have hpsu : shiftUp j p = p := by simp [shiftUp, hpj]
        dsimp only; rw [inlineGate_evalGate hwf hk hr env (heq env) p hp_lt, hpsu]
    · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
      have hsd : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hwf2
      rw [inlineGate_evalGate hwf hk hr env (heq env) (shiftDown k j) hsd, shiftUp_shiftDown hjk]

theorem inlineGate_evalGate_unused {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k))
    (env : α → Bool) (i : Nat) (hi : i < C.size - 1) :
    (inlineGate C k r).evalGate env i = C.evalGate env (shiftUp k i) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have hwf' := inlineGate_wf hwf hk hr
    have hsu : shiftUp k i < C.size := by
      unfold shiftUp; by_cases h : i < k <;> simp [h] <;> omega
    rw [Circuit.evalGate_eq hwf' env hi, Circuit.evalGate_eq hwf env hsu]
    have hnu := hno_g (shiftUp k i) hsu
    have hL : ∀ (l : Lit α), l.wire.lt (shiftUp k i) → l.wire ≠ .gate k →
        (inlineGate C k r).evalLit env (inlineLit k r l) = C.evalLit env l := by
      intro l hlt hnek
      cases hw : l.wire with
      | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt hnek
        have hjk : j ≠ k := fun e => hnek (by rw [e])
        simp only [inlineLit, hw, hjk, ite_false, Circuit.evalLit, Circuit.evalWire]
        have hsd : shiftDown k j < i := shiftDown_lt_of_lt_shiftUp hjk hlt
        rw [ih (shiftDown k j) hsd (Nat.lt_trans hsd hi), shiftUp_shiftDown hjk]
    have hIg : (inlineGate C k r).gate i = ⟨(C.gate (shiftUp k i)).op, inlineLit k r (C.gate (shiftUp k i)).lhs, inlineLit k r (C.gate (shiftUp k i)).rhs⟩ := rfl
    rw [hIg]
    have ⟨hl, hrr⟩ := hwf.1 (shiftUp k i) hsu
    rw [hL _ hl (fun h => hnu (Or.inl h)), hL _ hrr (fun h => hnu (Or.inr h))]

theorem inlineGate_eval_unused {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k))
    (hno_o : C.out.wire ≠ .gate k) :
    (inlineGate C k r).eval = C.eval := by
  funext env
  simp only [Circuit.eval]
  have hIo : (inlineGate C k r).out = inlineLit k r C.out := rfl
  rw [hIo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | gate j =>
    rw [hw] at hwf2 hno_o
    have hjk : j ≠ k := fun e => hno_o (by rw [e])
    simp only [inlineLit, hw, hjk, ite_false, Circuit.evalLit, Circuit.evalWire]
    have hsd : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hwf2
    rw [inlineGate_evalGate_unused hwf hk hr hno_g env (shiftDown k j) hsd, shiftUp_shiftDown hjk]

/-! ### Counting Helpers & Multi-Gate Compression -/

def countTrue (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue P n + if P n then 1 else 0

theorem countTrue_le (P : Nat → Bool) (n : Nat) : countTrue P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih => simp only [countTrue]; split <;> omega

theorem countTrue_pos_of_true {P : Nat → Bool} {n k : Nat} (hk : k < n) (hPk : P k = true) :
    0 < countTrue P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countTrue]
    by_cases hkm : k = m
    · subst hkm; simp [hPk]
    · have := ih (by omega); omega

theorem exists_min_true {P : Nat → Bool} {n : Nat} (h : 0 < countTrue P n) :
    ∃ k < n, P k = true ∧ ∀ j < k, P j = false := by
  have hex : ∃ k, k < n ∧ P k = true := by
    induction n with
    | zero => simp [countTrue] at h
    | succ m ih =>
      simp only [countTrue] at h
      cases hPm : P m
      · simp only [hPm, Bool.false_eq_true, ite_false, Nat.add_zero] at h
        rcases ih h with ⟨k, hk, hPk⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
      · exact ⟨m, Nat.lt_succ_self m, hPm⟩
  rcases exists_min_nat hex with ⟨k, ⟨hkn, hPk⟩, hmin⟩
  refine ⟨k, hkn, hPk, fun j hjk => ?_⟩
  cases hPj : P j
  · rfl
  · have := hmin j ⟨Nat.lt_trans hjk hkn, hPj⟩; omega

theorem countTrue_shift_min {P : Nat → Bool} {n k : Nat} (hk : k < n)
    (hPk : P k = true) (hmin : ∀ j < k, P j = false) :
    countTrue (fun i => if i < k then false else P (i + 1)) (n - 1) + 1 = countTrue P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [Nat.add_sub_cancel]
    by_cases hkm : k = m
    · subst hkm
      have h0 : ∀ r ≤ k, countTrue (fun i => if i < k then false else P (i + 1)) r = 0 := by
        intro r hr; induction r with
        | zero => rfl
        | succ t iht =>
          have htk : t < k := by omega
          simp only [countTrue, htk, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
          exact iht (by omega)
      have hP0 : ∀ r ≤ k, countTrue P r = 0 := by
        intro r hr; induction r with
        | zero => rfl
        | succ t iht => simp [countTrue, hmin t (by omega), iht (by omega)]
      rw [h0 k (Nat.le_refl k)]; simp [countTrue, hP0 k (Nat.le_refl k), hPk]
    · have hk_lt : k < m := by omega
      have h1 := ih hk_lt
      have hm_eq : m = (m - 1) + 1 := by omega
      have hge : ¬ (m - 1 < k) := by omega
      have h1' : countTrue (fun i => if i < k then false else P (i + 1)) m =
                 countTrue (fun i => if i < k then false else P (i + 1)) (m - 1) +
                 if P m then 1 else 0 := by
        conv => lhs; rw [hm_eq]
        simp only [countTrue, hge, ite_false]
        rw [← hm_eq]
      simp only [countTrue]; omega

theorem compress_of_reducible {α : Type} :
    ∀ (m : Nat) (C : Circuit α) (R : Nat → Bool),
      C.WellFormed →
      countTrue R C.size = m →
      (∀ i < C.size, R i = true →
        ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C.evalGate env i = C.evalLit env r) →
      ∃ C' : Circuit α, C'.WellFormed ∧ C'.eval = C.eval ∧ C'.size = C.size - m := by
  intro m
  induction m with
  | zero => intro C R hwf _ _; exact ⟨C, hwf, rfl, by omega⟩
  | succ m ih =>
    intro C R hwf hcnt hred
    have hpos : 0 < countTrue R C.size := by omega
    rcases exists_min_true hpos with ⟨k, hk, hRk, hmin⟩
    rcases hred k hk hRk with ⟨rk, hrk_lt, hrk_eq⟩
    let C1 := inlineGate C k rk
    let R1 : Nat → Bool := fun i => if i < k then false else R (i + 1)
    have hC1wf : C1.WellFormed := inlineGate_wf hwf hk hrk_lt
    have hC1ev : C1.eval = C.eval := inlineGate_eval hwf hk hrk_lt hrk_eq
    have hC1cnt : countTrue R1 C1.size = m := by
      have hsh := countTrue_shift_min hk hRk hmin
      simp only [C1, inlineGate, R1]; omega
    have hC1red : ∀ i < C1.size, R1 i = true →
        ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C1.evalGate env i = C1.evalLit env r := by
      intro i hi hR1i
      simp only [R1] at hR1i
      have hge : ¬ (i < k) := fun hlt => by simp [hlt] at hR1i
      simp only [hge, ite_false] at hR1i
      have hsu : shiftUp k i = i + 1 := by simp [shiftUp, hge]
      have hi1 : i + 1 < C.size := by simp only [C1, inlineGate] at hi; omega
      rcases hred (i + 1) hi1 hR1i with ⟨ri, hri_lt, hri_eq⟩
      refine ⟨inlineLit k rk ri, inlineLit_lt hrk_lt (by rw [hsu]; exact hri_lt), fun env => ?_⟩
      rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) i hi, hsu, hri_eq env]
      cases hw : ri.wire with
      | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hri_lt; simp only [inlineLit, hw]
        by_cases hjk : j = k
        · rcases hjk with rfl
          simp only [ite_true, Circuit.evalLit_flip]
          simp only [Circuit.evalLit, Circuit.evalWire, hw, hrk_eq env]
          have hrk' := hrk_lt
          cases hwr : rk.wire with
          | const b => rfl
          | var x => rfl
          | gate p =>
            rw [hwr] at hrk'
            have hpj : p < j := hrk'
            have hpsu : shiftUp j p = p := by simp [shiftUp, hpj]
            dsimp only; rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) p (by omega), hpsu]
        · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
          have hsd_lt : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk (Nat.lt_trans hri_lt hi1)
          rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) (shiftDown k j) hsd_lt, shiftUp_shiftDown hjk]
    rcases ih C1 R1 hC1wf hC1cnt hC1red with ⟨C', hC'wf, hC'ev, hC'sz⟩
    refine ⟨C', hC'wf, by rw [hC'ev, hC1ev], ?_⟩
    simp only [C1, inlineGate] at hC'sz; omega

/-! ### Minimum Circuits & Structural Lemmas -/

def IsMinCircuit {α : Type} (C : Circuit α) (f : BoolFn α) : Prop :=
  C.WellFormed ∧ C.eval = f ∧ ∀ C' : Circuit α, C'.WellFormed → C'.eval = f → C.size ≤ C'.size

theorem exists_min_circuit {α : Type} {f : BoolFn α} {n : Nat}
    (h : ¬ FcLB f n) : ∃ C : Circuit α, IsMinCircuit C f ∧ C.size < n := by
  have hex : ∃ s, ∃ C : Circuit α, C.WellFormed ∧ C.eval = f ∧ C.size = s :=
    Classical.byContradiction fun hall =>
      h (fun C hwf hev => (hall ⟨C.size, C, hwf, hev, rfl⟩).elim)
  rcases exists_min_nat hex with ⟨s, ⟨C, hwf, hev, hsz⟩, hmin_s⟩
  have hmin : IsMinCircuit C f := ⟨hwf, hev, fun C' hwf' hev' => by rw [hsz]; exact hmin_s C'.size ⟨C', hwf', hev', rfl⟩⟩
  have hlt : C.size < n := Classical.byContradiction fun hge =>
    h (fun C' hwf' hev' => by have := hmin.2.2 C' hwf' hev'; omega)
  exact ⟨C, hmin, hlt⟩

theorem min_no_reducible_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (heq : ∀ env, C.evalGate env k = C.evalLit env r) : False := by
  let C' := inlineGate C k r
  have hle := hmin.2.2 C' (inlineGate_wf hmin.1 hk hr) (by rw [inlineGate_eval hmin.1 hk hr heq, hmin.2.1])
  simp only [C', inlineGate] at hle; omega

theorem min_no_const_lhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).lhs.wire ≠ .const b := by
  intro h
  have ⟨_, hr⟩ := hmin.1.1 k hk
  cases hctrl : (xor b (C.gate k).lhs.neg == (C.gate k).op.ctrlVal)
  · apply min_no_reducible_gate hmin hk hr; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]; simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]; simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]

theorem min_no_const_rhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).rhs.wire ≠ .const b := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  cases hctrl : (xor b (C.gate k).rhs.neg == (C.gate k).op.ctrlVal)
  · apply min_no_reducible_gate hmin hk hl; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]; simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]; simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]

theorem min_distinct_inputs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) :
    (C.gate k).lhs.wire ≠ (C.gate k).rhs.wire := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  by_cases hneg : (C.gate k).lhs.neg = (C.gate k).rhs.neg
  · apply min_no_reducible_gate hmin hk hl; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]; simp only [Circuit.evalLit, h, hneg]
    cases (C.gate k).op <;> cases xor (C.evalWire env (C.gate k).rhs.wire) (C.gate k).rhs.neg <;> rfl
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial; intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]; simp only [Circuit.evalLit, h]
    cases (C.gate k).op <;> cases hln : (C.gate k).lhs.neg <;> cases hrn : (C.gate k).rhs.neg <;>
      cases C.evalWire env (C.gate k).rhs.wire <;> simp_all [GateOp.eval, GateOp.ctrlVal]

theorem min_gate_live {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) :
    C.out.wire = .gate k ∨ ∃ j, k < j ∧ j < C.size ∧ (C.gate j).usesWire (.gate k) := by
  apply Classical.byContradiction
  intro h
  have hno_out : C.out.wire ≠ .gate k := fun ho => h (Or.inl ho)
  have hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k) := by
    intro j hj huse
    by_cases hkj : k < j
    · exact h (Or.inr ⟨j, hkj, hj, huse⟩)
    · have ⟨hl, hr⟩ := hmin.1.1 j hj
      rcases huse with hl' | hr'
      · rw [hl'] at hl; exact (by omega : ¬ k < j) hl
      · rw [hr'] at hr; exact (by omega : ¬ k < j) hr
  let C' := inlineGate C k (Lit.const false)
  have hle := hmin.2.2 C' (inlineGate_wf hmin.1 hk (r := Lit.const false) trivial)
    (by rw [inlineGate_eval_unused hmin.1 hk (r := Lit.const false) trivial hno_g hno_out, hmin.2.1])
  simp only [C', inlineGate] at hle; omega

def replaceGate {α : Type} (C : Circuit α) (j : Nat) (gNew : Gate α) : Circuit α :=
  { size := C.size, gate := fun i => if i = j then gNew else C.gate i, out := C.out }

theorem replaceGate_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {j : Nat} {gNew : Gate α} (hg : gNew.lt j) : (replaceGate C j gNew).WellFormed := by
  refine ⟨fun i hi => ?_, hwf.2⟩
  show (if i = j then gNew else C.gate i).lt i
  split
  · next heq => subst heq; exact hg
  · exact hwf.1 i hi

theorem replaceGate_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {j : Nat} {gNew : Gate α} (hg : gNew.lt j) (env : α → Bool)
    (heq : gNew.op.eval (C.evalLit env gNew.lhs) (C.evalLit env gNew.rhs) = C.evalGate env j)
    (i : Nat) (hi : i < C.size) :
    (replaceGate C j gNew).evalGate env i = C.evalGate env i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq (replaceGate_wf hwf hg) env hi]
    have hL : ∀ (l : Lit α), l.wire.lt i → (replaceGate C j gNew).evalLit env l = C.evalLit env l := by
      intro l hlt
      cases hw : l.wire with
      | const b => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate m => rw [hw] at hlt; simp only [Circuit.evalLit, Circuit.evalWire, hw]; rw [ih m hlt (Nat.lt_trans hlt hi)]
    have hRg : (replaceGate C j gNew).gate i = if i = j then gNew else C.gate i := rfl
    rw [hRg]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [hL _ hg.1, hL _ hg.2, heq]
    · simp only [hij, ite_false]; rw [Circuit.evalGate_eq hwf env hi]
      have ⟨hl, hr⟩ := hwf.1 i hi; rw [hL _ hl, hL _ hr]

theorem replaceGate_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {j : Nat} {gNew : Gate α} (hg : gNew.lt j)
    (heq : ∀ env, gNew.op.eval (C.evalLit env gNew.lhs) (C.evalLit env gNew.rhs) = C.evalGate env j) :
    (replaceGate C j gNew).eval = C.eval := by
  funext env
  simp only [Circuit.eval, Circuit.evalLit]
  have hRo : (replaceGate C j gNew).out = C.out := rfl
  rw [hRo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => rfl
  | var x => rfl
  | gate m => rw [hw] at hwf2; simp only [Circuit.evalWire]; rw [replaceGate_evalGate hwf hg env (heq env) m hwf2]

theorem two_var_dm_synth (h : Bool → Bool → Bool) (c : Bool) (hconst : h c false = h c true) :
    (∃ b : Bool, ∀ a x, h a x = b) ∨
    (∃ neg : Bool, ∀ a x, h a x = xor a neg) ∨
    (∃ (op : GateOp) (na nx : Bool), ∀ a x, h a x = op.eval (xor a na) (xor x nx)) := by
  cases hc : c <;> rw [hc] at hconst
  · cases h00 : h false false <;> cases h10 : h true false <;> cases h11 : h true true
    · exact Or.inl ⟨false, fun a x => by cases a <;> cases x <;> simp_all⟩
    · exact Or.inr (Or.inr ⟨.and, false, false, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨.and, false, true, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inl ⟨false, fun a x => by cases a <;> cases x <;> simp_all⟩)
    · exact Or.inr (Or.inl ⟨true, fun a x => by cases a <;> cases x <;> simp_all⟩)
    · exact Or.inr (Or.inr ⟨.or, true, false, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨.or, true, true, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inl ⟨true, fun a x => by cases a <;> cases x <;> simp_all⟩
  · cases h10 : h true false <;> cases h00 : h false false <;> cases h01 : h false true
    · exact Or.inl ⟨false, fun a x => by cases a <;> cases x <;> simp_all⟩
    · exact Or.inr (Or.inr ⟨.and, true, false, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨.and, true, true, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inl ⟨true, fun a x => by cases a <;> cases x <;> simp_all⟩)
    · exact Or.inr (Or.inl ⟨false, fun a x => by cases a <;> cases x <;> simp_all⟩)
    · exact Or.inr (Or.inr ⟨.or, false, false, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inr (Or.inr ⟨.or, false, true, fun a x => by cases a <;> cases x <;> simp_all [GateOp.eval]⟩)
    · exact Or.inl ⟨true, fun a x => by cases a <;> cases x <;> simp_all⟩

theorem min_two_var_collapse {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i j : Nat} (hij : i < j) (hj : j < C.size)
    (hno_out : C.out.wire ≠ .gate i)
    (honly_j : ∀ k < C.size, k ≠ j → ¬ (C.gate k).usesWire (.gate i))
    {w u : Wire α}
    (hi_wires : ((C.gate i).lhs.wire = w ∧ (C.gate i).rhs.wire = u) ∨
                ((C.gate i).lhs.wire = u ∧ (C.gate i).rhs.wire = w))
    (hj_wires : ((C.gate j).lhs.wire = .gate i ∧ (C.gate j).rhs.wire = w) ∨
                ((C.gate j).lhs.wire = w ∧ (C.gate j).rhs.wire = .gate i)) : False := by
  have hi : i < C.size := Nat.lt_trans hij hj
  have ⟨hw_lt, hu_lt⟩ : w.lt i ∧ u.lt i := by
    have ⟨hl, hr⟩ := hmin.1.1 i hi
    rcases hi_wires with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hl; rw [h2] at hr; exact ⟨hl, hr⟩
    · rw [h1] at hl; rw [h2] at hr; exact ⟨hr, hl⟩
  have hfunc : ∃ (h : Bool → Bool → Bool) (c : Bool),
      h c false = h c true ∧
      ∀ env, C.evalGate env j = h (C.evalWire env w) (C.evalWire env u) := by
    rcases hi_wires with ⟨hil, hir⟩ | ⟨hil, hir⟩
    · let c := ctrlOfLit (C.gate i).op (C.gate i).lhs
      rcases hj_wires with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor ((C.gate i).op.eval (xor a (C.gate i).lhs.neg) (xor b (C.gate i).rhs.neg)) (C.gate j).lhs.neg)
                  (xor a (C.gate j).rhs.neg), c, by simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_left], fun env => ?_⟩
        rw [Circuit.evalGate_eq hmin.1 env hj]; simp only [Circuit.evalLit, hjl, hjr]
        change (C.gate j).op.eval (xor (C.evalGate env i) (C.gate j).lhs.neg) (xor (C.evalWire env w) (C.gate j).rhs.neg) = _
        rw [Circuit.evalGate_eq hmin.1 env hi]; simp only [Circuit.evalLit, hil, hir]
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor a (C.gate j).lhs.neg)
                  (xor ((C.gate i).op.eval (xor a (C.gate i).lhs.neg) (xor b (C.gate i).rhs.neg)) (C.gate j).rhs.neg), c,
                  by simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_left], fun env => ?_⟩
        rw [Circuit.evalGate_eq hmin.1 env hj]; simp only [Circuit.evalLit, hjl, hjr]
        change (C.gate j).op.eval (xor (C.evalWire env w) (C.gate j).lhs.neg) (xor (C.evalGate env i) (C.gate j).rhs.neg) = _
        rw [Circuit.evalGate_eq hmin.1 env hi]; simp only [Circuit.evalLit, hil, hir]
    · let c := ctrlOfLit (C.gate i).op (C.gate i).rhs
      rcases hj_wires with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor ((C.gate i).op.eval (xor b (C.gate i).lhs.neg) (xor a (C.gate i).rhs.neg)) (C.gate j).lhs.neg)
                  (xor a (C.gate j).rhs.neg), c, by simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_right], fun env => ?_⟩
        rw [Circuit.evalGate_eq hmin.1 env hj]; simp only [Circuit.evalLit, hjl, hjr]
        change (C.gate j).op.eval (xor (C.evalGate env i) (C.gate j).lhs.neg) (xor (C.evalWire env w) (C.gate j).rhs.neg) = _
        rw [Circuit.evalGate_eq hmin.1 env hi]; simp only [Circuit.evalLit, hil, hir]
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor a (C.gate j).lhs.neg)
                  (xor ((C.gate i).op.eval (xor b (C.gate i).lhs.neg) (xor a (C.gate i).rhs.neg)) (C.gate j).rhs.neg), c,
                  by simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_right], fun env => ?_⟩
        rw [Circuit.evalGate_eq hmin.1 env hj]; simp only [Circuit.evalLit, hjl, hjr]
        change (C.gate j).op.eval (xor (C.evalWire env w) (C.gate j).lhs.neg) (xor (C.evalGate env i) (C.gate j).rhs.neg) = _
        rw [Circuit.evalGate_eq hmin.1 env hi]; simp only [Circuit.evalLit, hil, hir]
  rcases hfunc with ⟨h, c, hconst, hjeval⟩
  rcases two_var_dm_synth h c hconst with ⟨b, hb⟩ | ⟨neg, hneg⟩ | ⟨op, na, nx, hop⟩
  · exact min_no_reducible_gate hmin hj (r := Lit.const b) trivial
      (fun env => by rw [hjeval env, hb, Circuit.evalLit_const])
  · exact min_no_reducible_gate hmin hj (r := ⟨w, neg⟩) (Wire.lt_mono hw_lt (Nat.le_of_lt hij))
      (fun env => by rw [hjeval env, hneg]; rfl)
  · let gNew : Gate α := ⟨op, ⟨w, na⟩, ⟨u, nx⟩⟩
    have hgNew_lt : gNew.lt j := ⟨Wire.lt_mono hw_lt (Nat.le_of_lt hij), Wire.lt_mono hu_lt (Nat.le_of_lt hij)⟩
    let C1 := replaceGate C j gNew
    have hC1wf : C1.WellFormed := replaceGate_wf hmin.1 hgNew_lt
    have hC1ev : C1.eval = f := by
      rw [replaceGate_eval hmin.1 hgNew_lt, hmin.2.1]; intro env; rw [hjeval env, hop]; rfl
    have hno_g1 : ∀ k < C1.size, ¬ (C1.gate k).usesWire (.gate i) := by
      intro k hk huse; simp only [C1, replaceGate] at hk huse
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true, gNew, Gate.usesWire] at huse
        rcases huse with h1 | h2
        · rw [h1] at hw_lt; exact Nat.lt_irrefl i hw_lt
        · rw [h2] at hu_lt; exact Nat.lt_irrefl i hu_lt
      · simp only [hkj, ite_false] at huse; exact honly_j k hk hkj huse
    let C2 := inlineGate C1 i (Lit.const false)
    have hle := hmin.2.2 C2 (inlineGate_wf hC1wf hi (r := Lit.const false) trivial)
      (by rw [inlineGate_eval_unused hC1wf hi (r := Lit.const false) trivial hno_g1 hno_out, hC1ev])
    simp only [C2, C1, inlineGate, replaceGate] at hle; omega

theorem min_gate0_vars {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) :
    ∃ x y : α, x ≠ y ∧ (C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y := by
  have ⟨hl, hr⟩ := hmin.1.1 0 hpos
  have hdis := min_distinct_inputs hmin hpos
  cases hwl : (C.gate 0).lhs.wire with
  | const b => exact (min_no_const_lhs hmin hpos b hwl).elim
  | gate j => rw [hwl] at hl; exact (Nat.not_lt_zero j hl).elim
  | var x =>
    cases hwr : (C.gate 0).rhs.wire with
    | const b => exact (min_no_const_rhs hmin hpos b hwr).elim
    | gate j => rw [hwr] at hr; exact (Nat.not_lt_zero j hr).elim
    | var y => exact ⟨x, y, fun h => hdis (by rw [hwl, hwr, h]), rfl, rfl⟩

theorem evalGate_indep_of_not_used {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} (hno : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x))
    (env : α → Bool) (b : Bool) (i : Nat) (hi : i < C.size) :
    C.evalGate (update env x b) i = C.evalGate env i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq hwf _ hi, Circuit.evalGate_eq hwf _ hi]
    have ⟨hl, hr⟩ := hwf.1 i hi; have hnu := hno i hi
    have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var x →
        C.evalLit (update env x b) l = C.evalLit env l := by
      intro l hlt hne
      cases hw : l.wire with
      | const c => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var y =>
        have hyx : y ≠ x := fun h => hne (by rw [hw, h])
        simp [Circuit.evalLit, Circuit.evalWire, hw, update_other env hyx b]
      | gate j => rw [hw] at hlt; simp only [Circuit.evalLit, Circuit.evalWire, hw]; rw [ih j hlt (Nat.lt_trans hlt hi)]
    rw [hL _ hl (fun h => hnu (Or.inl h)), hL _ hr (fun h => hnu (Or.inr h))]

theorem not_dependsOn_of_not_used {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} (hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x))
    (hno_o : C.out.wire ≠ .var x) : ¬ DependsOn C.eval x := by
  rintro ⟨env, hne⟩; apply hne
  simp only [Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const c => rfl
  | var y => have hyx : y ≠ x := fun h => hno_o (by rw [hw, h]); simp [Circuit.evalWire, update_other env hyx]
  | gate j =>
    rw [hw] at hwf2; simp only [Circuit.evalWire]
    rw [evalGate_indep_of_not_used hwf hno_g env false j hwf2, evalGate_indep_of_not_used hwf hno_g env true j hwf2]

theorem min_var_in_gate_essential {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x)) : DependsOn f x := by
  apply Classical.byContradiction; intro hnd
  let σ : α → Option Bool := fun y => if y = x then some false else none
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hmin.1 σ
  have hDev : D.eval = f := by
    funext env; rw [C.substPartial_eval hmin.1 σ]; simp only [restrictPartial]
    have hupd : applyPartial σ env = update env x false := by
      funext y; by_cases hy : y = x <;> simp [applyPartial, σ, update, hy]
    rw [hupd, hmin.2.1, not_dependsOn_eq hnd env false]
  have hred : ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    have ⟨hl, hr⟩ := hDwf.1 i hi
    rcases huse with hlw | hrw
    · have hcl : (D.gate i).lhs.wire = .const false := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, hlw, Wire.substPartial, σ]
      cases hctrl : (xor false (D.gate i).lhs.neg == (D.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).rhs, hr, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi]; simp only [Circuit.evalLit, Circuit.evalWire, hcl]
        cases hop : (D.gate i).op <;> cases hln : (D.gate i).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (D.gate i).op.ctrlVal, trivial, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi, Circuit.evalLit_const]; simp only [Circuit.evalLit, Circuit.evalWire, hcl]
        cases hop : (D.gate i).op <;> cases hln : (D.gate i).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
    · have hcr : (D.gate i).rhs.wire = .const false := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, hrw, Wire.substPartial, σ]
      cases hctrl : (xor false (D.gate i).rhs.neg == (D.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).lhs, hl, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi]; simp only [Circuit.evalLit, Circuit.evalWire, hcr]
        cases hop : (D.gate i).op <;> cases hrn : (D.gate i).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (D.gate i).op.ctrlVal, trivial, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi, Circuit.evalLit_const]; simp only [Circuit.evalLit, Circuit.evalWire, hcr]
        cases hop : (D.gate i).op <;> cases hrn : (D.gate i).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  rcases hred with ⟨r, hrl, hreq⟩
  let D' := inlineGate D i r
  have hle := hmin.2.2 D' (inlineGate_wf hDwf hi hrl) (by rw [inlineGate_eval hDwf hi hrl hreq, hDev])
  simp only [D', D, inlineGate, Circuit.substPartial] at hle; omega

theorem essential_var_in_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) {x : α} (hdep : DependsOn f x)
    (hnc : ∃ a : Bool, NonConst (restrictFn f x a)) :
    ∃ i < C.size, (C.gate i).usesWire (.var x) := by
  apply Classical.byContradiction; intro hno
  have hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x) := fun j hj hu => hno ⟨j, hj, hu⟩
  by_cases ho : C.out.wire = .var x
  · rcases hnc with ⟨a, e1, e2, hne⟩; apply hne
    simp only [restrictFn, ← hev, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_same]
  · exact not_dependsOn_of_not_used hwf hno_g ho (by rw [hev]; exact hdep)

theorem min_out_is_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) :
    ∃ o < C.size, C.out.wire = .gate o := by
  have hwf2 := hmin.1.2
  cases ho : C.out.wire with
  | gate o => rw [ho] at hwf2; exact ⟨o, hwf2, rfl⟩
  | const b =>
    let C0 : Circuit α := ⟨0, C.gate, C.out⟩
    have hle := hmin.2.2 C0 ⟨fun _ hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
      (by funext env; rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0])
    simp only [C0] at hle; omega
  | var y =>
    let C0 : Circuit α := ⟨0, C.gate, C.out⟩
    have hle := hmin.2.2 C0 ⟨fun _ hi => by simp only [C0] at hi; omega, by simp [C0, ho, Wire.lt]⟩
      (by funext env; rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, C0])
    simp only [C0] at hle; omega

theorem min_out_ne_var {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) (x : α) :
    C.out.wire ≠ .var x := by
  rcases min_out_is_gate hmin hpos with ⟨_, _, ho⟩; rw [ho]; simp

/-! ============================================================================
    PART 2: MASTER WIRE-COUNTING & GATE-ELIMINATION RULES
    ============================================================================ -/

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_le {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    sumNat f n ≤ sumNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have := h n (Nat.lt_succ_self n); omega

theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

theorem sumNat_zero (n : Nat) : sumNat (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

theorem sumNat_eq_countTrue (P : Nat → Bool) (n : Nat) :
    sumNat (fun i => if P i then 1 else 0) n = countTrue P n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, countTrue, ih]

theorem sumNat_ge_of_elem {f : Nat → Nat} {n k : Nat} (hk : k < n) :
    f k ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hkm : k = m
    · subst hkm; omega
    · have := ih (by omega); omega

theorem sumNat_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumNat (fun i => sumNat (fun j => f i j) n) m =
    sumNat (fun j => sumNat (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [sumNat]; symm; exact sumNat_zero n
  | succ m ih => simp only [sumNat]; rw [ih, ← sumNat_add]

theorem list_sum_map_sumNat {α : Type} (xs : List α) (f : α → Nat → Nat) (n : Nat) :
    (xs.map (fun x => sumNat (f x) n)).sum = sumNat (fun i => (xs.map (fun x => f x i)).sum) n := by
  induction xs with
  | nil => simp [sumNat_zero]
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, ← sumNat_add]

theorem list_sum_map_zero {α : Type} (xs : List α) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_eq_one_of_mem_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) {w : α} :
    (xs.map (fun x => if w = x then 1 else 0)).sum = if w ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    rw [ih hnd.2]
    by_cases hwa : w = a
    · subst hwa; simp [hnd.1]
    · simp [hwa]

theorem sumNat_indicator_eq {n k : Nat} (P : Nat → Bool) :
    sumNat (fun u => if P u then (if k = u then 1 else 0) else 0) n =
    if k < n ∧ P k = true then 1 else 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    by_cases hkm : k = m
    · subst hkm
      have h1 : ¬ (k < k) := Nat.lt_irrefl k
      have h2 : k < k + 1 := Nat.lt_succ_self k
      cases P k <;> simp [h1, h2]
    · by_cases hlt : k < m
      · simp [hlt, Nat.lt_succ_of_lt hlt, hkm]
      · have hlt' : ¬ (k < m + 1) := by omega
        simp [hlt, hlt', hkm]

theorem sumNat_skip_one (o n : Nat) :
    sumNat (fun u => if u = o then 0 else 1) n = if o < n then n - 1 else n := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    by_cases hom : m = o
    · subst hom; simp [Nat.lt_irrefl]
    · by_cases hlt : o < m
      · simp only [hom, ite_false, hlt, ite_true, Nat.lt_succ_of_lt hlt]; omega
      · have hlt' : ¬ (o < m + 1) := by omega
        simp only [hom, ite_false, hlt, hlt']

theorem list_sum_ge_len {α : Type} (xs : List α) (g : α → Nat) (h : ∀ x ∈ xs, 1 ≤ g x) :
    xs.length ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)); omega

theorem list_sum_ge_len_succ {α : Type} (xs : List α) (g : α → Nat)
    (h : ∀ x ∈ xs, 1 ≤ g x) {x : α} (hx : x ∈ xs) (hx2 : 2 ≤ g x) :
    xs.length + 1 ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at hx
  | cons a r ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxr
    · have := list_sum_ge_len r g (fun z hz => h z (List.mem_cons_of_mem _ hz)); omega
    · have := h a (List.mem_cons_self ..)
      have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hxr; omega

def slotUses {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Nat :=
  (if g.lhs.wire = w then 1 else 0) + (if g.rhs.wire = w then 1 else 0)

def fanout {α : Type} [DecidableEq α] (C : Circuit α) (w : Wire α) : Nat :=
  sumNat (fun i => slotUses (C.gate i) w) C.size

theorem slotUses_min {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) (w : Wire α) :
    slotUses (C.gate i) w = if (C.gate i).usesWire w then 1 else 0 := by
  have hdis := min_distinct_inputs hmin hi
  unfold slotUses Gate.usesWire
  by_cases hl : (C.gate i).lhs.wire = w
  · have hr : (C.gate i).rhs.wire ≠ w := fun h => hdis (by rw [hl, h])
    simp [hl, hr]
  · by_cases hr : (C.gate i).rhs.wire = w <;> simp [hl, hr]

theorem fanout_pos_of_uses {α : Type} [DecidableEq α] {C : Circuit α} {w : Wire α}
    {i : Nat} (hi : i < C.size) (hu : (C.gate i).usesWire w) :
    1 ≤ fanout C w := by
  have h1 : 1 ≤ slotUses (C.gate i) w := by
    unfold slotUses; rcases hu with hl | hr
    · simp [hl]
    · simp [hr]
  exact Nat.le_trans h1 (sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) hi)

theorem fanout_ge_two_of_two_gates {α : Type} [DecidableEq α] {C : Circuit α} {w : Wire α}
    {i j : Nat} (hi : i < C.size) (hj : j < C.size) (hij : i ≠ j)
    (hui : (C.gate i).usesWire w) (huj : (C.gate j).usesWire w) :
    2 ≤ fanout C w := by
  have hsi : 1 ≤ slotUses (C.gate i) w := by
    unfold slotUses; rcases hui with h | h <;> simp [h] <;> omega
  have hsj : 1 ≤ slotUses (C.gate j) w := by
    unfold slotUses; rcases huj with h | h <;> simp [h] <;> omega
  have haux : ∀ n, i < n → j < n →
      slotUses (C.gate i) w + slotUses (C.gate j) w ≤ sumNat (fun k => slotUses (C.gate k) w) n := by
    intro n; induction n with
    | zero => omega
    | succ m ih =>
      intro him hjm; simp only [sumNat]
      by_cases h1 : i = m
      · rcases h1 with rfl; have := sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) (by omega : j < i); omega
      · by_cases h2 : j = m
        · rcases h2 with rfl; have := sumNat_ge_of_elem (f := fun k => slotUses (C.gate k) w) (by omega : i < j); omega
        · have := ih (by omega) (by omega); omega
  have := haux C.size hi hj; unfold fanout; omega

theorem unique_consumer_of_fanout_le_one {α : Type} [DecidableEq α] {C : Circuit α} {w : Wire α}
    (hfo : fanout C w ≤ 1) {i j : Nat} (hi : i < C.size) (hj : j < C.size)
    (hui : (C.gate i).usesWire w) (huj : (C.gate j).usesWire w) : i = j := by
  apply Classical.byContradiction; intro hij
  have := fanout_ge_two_of_two_gates hi hj hij hui huj; omega

noncomputable def constUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  decide (∃ b : Bool, ∀ env, C.evalGate (applyPartial σ env) i = b)

noncomputable def wireConstUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) : Wire α → Bool
  | .const _ => true
  | .var x   => (σ x).isSome
  | .gate j  => decide (j < C.size) && constUnder C σ j

noncomputable def inConst {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Nat :=
  (if wireConstUnder C σ (C.gate i).lhs.wire then 1 else 0) +
  (if wireConstUnder C σ (C.gate i).rhs.wire then 1 else 0)

noncomputable def slackUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Nat :=
  2 - inConst C σ i

noncomputable def frontierUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  !constUnder C σ i && (wireConstUnder C σ (C.gate i).lhs.wire || wireConstUnder C σ (C.gate i).rhs.wire)

noncomputable def deadUnder {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) : Bool :=
  constUnder C σ i || frontierUnder C σ i

theorem constUnder_iff {α : Type} (C : Circuit α) (σ : α → Option Bool) (i : Nat) :
    constUnder C σ i = true ↔ ∃ b : Bool, ∀ env, C.evalGate (applyPartial σ env) i = b := by
  simp [constUnder]

theorem wireConstUnder_iff_eval_const {α : Type} {C : Circuit α} (σ : α → Option Bool)
    (w : Wire α) (h : wireConstUnder C σ w = true) :
    ∃ b : Bool, ∀ env, C.evalWire (applyPartial σ env) w = b := by
  cases w with
  | const b => exact ⟨b, fun _ => rfl⟩
  | var x =>
    simp only [wireConstUnder] at h
    cases hσ : σ x with
    | none => simp [hσ] at h
    | some b => exact ⟨b, fun env => by simp [Circuit.evalWire, applyPartial, hσ]⟩
  | gate j =>
    simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [constUnder_iff] at h; exact h.2

theorem constUnder_of_both_wireConst {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size)
    (hl : wireConstUnder C σ (C.gate i).lhs.wire = true)
    (hr : wireConstUnder C σ (C.gate i).rhs.wire = true) :
    constUnder C σ i = true := by
  rcases wireConstUnder_iff_eval_const σ _ hl with ⟨bl, hbl⟩
  rcases wireConstUnder_iff_eval_const σ _ hr with ⟨br, hbr⟩
  rw [constUnder_iff]
  refine ⟨(C.gate i).op.eval (xor bl (C.gate i).lhs.neg) (xor br (C.gate i).rhs.neg), fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf _ hi]; simp only [Circuit.evalLit, hbl env, hbr env]

theorem inConst_eq_one_of_frontier {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size)
    (hf : frontierUnder C σ i = true) :
    inConst C σ i = 1 := by
  simp only [frontierUnder, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hf
  rcases hf with ⟨hnc, hl | hr⟩
  · have hnr : wireConstUnder C σ (C.gate i).rhs.wire = false := by
      cases hr' : wireConstUnder C σ (C.gate i).rhs.wire
      · rfl
      · have := constUnder_of_both_wireConst hwf σ hi hl hr'; simp_all
    simp [inConst, hl, hnr]
  · have hnl : wireConstUnder C σ (C.gate i).lhs.wire = false := by
      cases hl' : wireConstUnder C σ (C.gate i).lhs.wire
      · rfl
      · have := constUnder_of_both_wireConst hwf σ hi hl' hr; simp_all
    simp [inConst, hnl, hr]

theorem deadUnder_lb {α : Type} {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) (σ : α → Option Bool) {m : Nat}
    (hlb : FcLB (restrictPartial f σ) m) :
    m + countTrue (deadUnder C σ) C.size ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDev : D.eval = restrictPartial f σ := by rw [C.substPartial_eval hwf σ, hev]
  have hred : ∀ i < D.size, deadUnder C σ i = true →
      ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hdead
    have hiC : i < C.size := hi
    simp only [deadUnder, Bool.or_eq_true] at hdead
    rcases hdead with hconst | hfront
    · rw [constUnder_iff] at hconst; rcases hconst with ⟨b, hb⟩
      refine ⟨Lit.const b, trivial, fun env => ?_⟩
      rw [C.substPartial_evalGate hwf σ env i hiC, hb env, Circuit.evalLit_const]
    · simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hfront
      have ⟨hl_lt, hr_lt⟩ := hDwf.1 i hi
      rcases hfront.2 with hwl | hwr
      · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
        cases hctrl : (xor bl (C.gate i).lhs.neg == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).rhs, hr_lt, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hlD : D.evalLit env (D.gate i).lhs = xor bl (C.gate i).lhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbl env]; have ⟨hlC, _⟩ := hwf.1 i hiC
            cases hw : (C.gate i).lhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hlC; simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).lhs.neg) (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hiC))
          rw [hlD]; have hDop : (D.gate i).op = (C.gate i).op := rfl; rw [hDop]
          cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbl env]
          cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
      · rcases wireConstUnder_iff_eval_const σ _ hwr with ⟨br, hbr⟩
        cases hctrl : (xor br (C.gate i).rhs.neg == (C.gate i).op.ctrlVal)
        · refine ⟨(D.gate i).lhs, hl_lt, fun env => ?_⟩
          rw [Circuit.evalGate_eq hDwf env hi]
          have hrD : D.evalLit env (D.gate i).rhs = xor br (C.gate i).rhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbr env]; have ⟨_, hrC⟩ := hwf.1 i hiC
            cases hw : (C.gate i).rhs.wire with
            | const b => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hrC; simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).rhs.neg) (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hiC))
          rw [hrD]; have hDop : (D.gate i).op = (C.gate i).op := rfl; rw [hDop]
          cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
        · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
          rw [C.substPartial_evalGate hwf σ env i hiC, Circuit.evalGate_eq hwf _ hiC, Circuit.evalLit_const]
          simp only [Circuit.evalLit, hbr env]
          cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;> simp_all [GateOp.ctrlVal, GateOp.eval]
  rcases compress_of_reducible (countTrue (deadUnder C σ) D.size) D (deadUnder C σ) hDwf rfl hred
    with ⟨D', hD'wf, hD'ev, hD'sz⟩
  have hge := hlb D' hD'wf (by rw [hD'ev, hDev])
  have hle := countTrue_le (deadUnder C σ) C.size
  simp only [D, Circuit.substPartial] at hD'sz; omega

theorem constUnder_not_out {α : Type} {C : Circuit α} {f : BoolFn α}
    (hev : C.eval = f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ)) {u : Nat} (hu : constUnder C σ u = true) :
    C.out.wire ≠ .gate u := by
  intro ho; rw [constUnder_iff] at hu; rcases hu with ⟨b, hb⟩; rcases hnc with ⟨e1, e2, hne⟩
  apply hne; simp only [restrictPartial, ← hev, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, hb e1, hb e2]

theorem constUnder_fanout_pos {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ)) {u : Nat} (hu_lt : u < C.size)
    (hu : constUnder C σ u = true) :
    1 ≤ fanout C (.gate u) := by
  rcases min_gate_live hmin hu_lt with ho | ⟨j, _, hj, huse⟩
  · exact (constUnder_not_out hmin.2.1 σ hnc hu ho).elim
  · exact fanout_pos_of_uses hj huse

theorem wire_slot_count_le {α : Type} [DecidableEq α] (C : Circuit α) (σ : α → Option Bool)
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome) (w : Wire α) :
    (dom.map (fun x => if w = .var x then 1 else 0)).sum +
    sumNat (fun u => if constUnder C σ u then (if w = .gate u then 1 else 0) else 0) C.size ≤
    if wireConstUnder C σ w then 1 else 0 := by
  cases w with
  | const b =>
    have h1 : (dom.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)) = dom.map (fun _ => 0) := by simp
    have h2 : (fun u => if constUnder C σ u then (if (Wire.const b : Wire α) = .gate u then 1 else 0) else 0) = fun _ => 0 := by
      funext u; simp
    rw [h1, list_sum_map_zero, h2, sumNat_zero]; simp [wireConstUnder]
  | var y =>
    have h1 : (dom.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)) =
              (dom.map (fun x => if y = x then 1 else 0)) := by congr 1; funext x; simp
    have h2 : (fun u => if constUnder C σ u then (if (Wire.var y : Wire α) = .gate u then 1 else 0) else 0) = fun _ => 0 := by
      funext u; simp
    rw [h1, list_sum_eq_one_of_mem_nodup hnd, h2, sumNat_zero, Nat.add_zero]
    by_cases hy : y ∈ dom <;> simp [hy, wireConstUnder, hdom]
  | gate k =>
    have h1 : (dom.map (fun x => if (Wire.gate k : Wire α) = .var x then 1 else 0)) = dom.map (fun _ => 0) := by simp
    have h2 : (fun u => if constUnder C σ u then (if (Wire.gate k : Wire α) = .gate u then 1 else 0) else 0) =
              (fun u => if constUnder C σ u then (if k = u then 1 else 0) else 0) := by funext u; simp
    rw [h1, list_sum_map_zero, Nat.zero_add, h2, sumNat_indicator_eq]
    simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq]; exact Nat.le_refl _

theorem master_wire_count {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome) :
    (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    countTrue (deadUnder C σ) C.size := by
  have hdouble :
      (dom.map (fun x => fanout C (.var x))).sum +
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) C.size ≤
      sumNat (fun i => if deadUnder C σ i then inConst C σ i else 0) C.size := by
    unfold fanout; rw [list_sum_map_sumNat]
    have hSswap :
        sumNat (fun u => if constUnder C σ u then sumNat (fun i => slotUses (C.gate i) (.gate u)) C.size else 0) C.size =
        sumNat (fun i => sumNat (fun u => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size) C.size := by
      have hite : ∀ u, (if constUnder C σ u then sumNat (fun i => slotUses (C.gate i) (.gate u)) C.size else 0) =
                       sumNat (fun i => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size := by
        intro u; cases constUnder C σ u <;> simp [sumNat_zero]
      simp only [hite]
      exact sumNat_swap (fun u i => if constUnder C σ u then slotUses (C.gate i) (.gate u) else 0) C.size C.size
    rw [hSswap, ← sumNat_add]
    apply sumNat_le; intro i _
    unfold slotUses
    have hLsum := list_sum_map_add dom (fun x => if (C.gate i).lhs.wire = .var x then 1 else 0)
                                       (fun x => if (C.gate i).rhs.wire = .var x then 1 else 0)
    have hRsum : sumNat (fun u => if constUnder C σ u then
                          (if (C.gate i).lhs.wire = .gate u then 1 else 0) +
                          (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size =
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).lhs.wire = .gate u then 1 else 0) else 0) C.size +
                 sumNat (fun u => if constUnder C σ u then (if (C.gate i).rhs.wire = .gate u then 1 else 0) else 0) C.size := by
      rw [← sumNat_add]; congr 1; funext u; cases constUnder C σ u <;> simp
    rw [hLsum, hRsum]
    have h1 := wire_slot_count_le C σ dom hnd hdom (C.gate i).lhs.wire
    have h2 := wire_slot_count_le C σ dom hnd hdom (C.gate i).rhs.wire
    by_cases hdead : deadUnder C σ i = true
    · simp only [hdead, ite_true, inConst]; omega
    · have hnl : wireConstUnder C σ (C.gate i).lhs.wire = false := by
        cases hl : wireConstUnder C σ (C.gate i).lhs.wire
        · rfl
        · exfalso; apply hdead; simp only [deadUnder, frontierUnder, hl, Bool.true_or, Bool.and_true]
          cases constUnder C σ i <;> rfl
      have hnr : wireConstUnder C σ (C.gate i).rhs.wire = false := by
        cases hr : wireConstUnder C σ (C.gate i).rhs.wire
        · rfl
        · exfalso; apply hdead; simp only [deadUnder, frontierUnder, hr, Bool.or_true, Bool.and_true]
          cases constUnder C σ i <;> rfl
      simp only [hnl, hnr, Bool.false_eq_true, ite_false] at h1 h2; omega
  have hfoSplit :
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) C.size =
      countTrue (constUnder C σ) C.size +
      sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_add]
    have haux : ∀ n, n ≤ C.size →
        sumNat (fun u => if constUnder C σ u then fanout C (.gate u) else 0) n =
        sumNat (fun u => (if constUnder C σ u then 1 else 0) +
                         (if constUnder C σ u then fanout C (.gate u) - 1 else 0)) n := by
      intro n hn; induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumNat]; rw [ih (by omega)]
        cases hcm : constUnder C σ m
        · simp
        · have hpos := constUnder_fanout_pos hmin σ hnc (by omega) hcm; simp only [ite_true]; omega
    exact haux C.size (Nat.le_refl _)
  have hcap :
      sumNat (fun i => if deadUnder C σ i then inConst C σ i else 0) C.size +
      sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
      countTrue (constUnder C σ) C.size + countTrue (deadUnder C σ) C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_add, ← sumNat_add]
    apply sumNat_le; intro i hi
    cases hc : constUnder C σ i
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add]
      cases hd : deadUnder C σ i
      · simp
      · have hf : frontierUnder C σ i = true := by simp only [deadUnder, hc, Bool.false_or] at hd; exact hd
        rw [inConst_eq_one_of_frontier hmin.1 σ hi hf]; simp
    · have hd : deadUnder C σ i = true := by simp [deadUnder, hc]
      have hinLe : inConst C σ i ≤ 2 := by unfold inConst; split <;> split <;> omega
      simp only [hd, ite_true, slackUnder]; omega
  omega

theorem master_wire_count_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool)
    (hnc : NonConst (restrictPartial f σ))
    (dom : List α) (hnd : dom.Nodup) (hdom : ∀ x ∈ dom, (σ x).isSome)
    {m : Nat} (hlb : FcLB (restrictPartial f σ) m) :
    m + (dom.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) C.size +
    sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) C.size ≤
    C.size := by
  have h1 := master_wire_count hmin σ hnc dom hnd hdom
  have h2 := deadUnder_lb hmin.1 hmin.2.1 σ hlb
  omega

/-! ### Deduction Rules: `PIN_1`, `SPLIT_2`, `ESS`, `LEMMA_P2`, `NO_CHERRY`, `LEMMA_P3`, `LEMMA_P4` -/

def assign1 {α : Type} [DecidableEq α] (x : α) (a : Bool) : α → Option Bool :=
  fun y => if y = x then some a else none

theorem restrictPartial_assign1 {α : Type} [DecidableEq α] (f : BoolFn α) (x : α) (a : Bool) :
    restrictPartial f (assign1 x a) = restrictFn f x a := by
  funext env; simp only [restrictPartial, restrictFn]; congr 1; funext z
  by_cases hz : z = x <;> simp [applyPartial, assign1, update, hz]

def Gate.ctrlOfWire {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Bool :=
  if g.lhs.wire = w then ctrlOfLit g.op g.lhs else ctrlOfLit g.op g.rhs

theorem constUnder_of_ctrl_var {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x))
    (hσ : σ x = some ((C.gate i).ctrlOfWire (.var x))) :
    constUnder C σ i = true := by
  rw [constUnder_iff]; refine ⟨(C.gate i).op.ctrlVal, fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf _ hi]
  by_cases hl : (C.gate i).lhs.wire = .var x
  · have hc : (C.gate i).ctrlOfWire (.var x) = ctrlOfLit (C.gate i).op (C.gate i).lhs := by simp [Gate.ctrlOfWire, hl]
    rw [hc] at hσ; simp only [Circuit.evalLit, hl, Circuit.evalWire, applyPartial, hσ, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_left _ _
  · have hr : (C.gate i).rhs.wire = .var x := by rcases huse with h | h; exact (hl h).elim; exact h
    have hc : (C.gate i).ctrlOfWire (.var x) = ctrlOfLit (C.gate i).op (C.gate i).rhs := by simp [Gate.ctrlOfWire, hl]
    rw [hc] at hσ; simp only [Circuit.evalLit, hr, Circuit.evalWire, applyPartial, hσ, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_right _ _

theorem min_constUnder_slack_pos_assign1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (x : α) (a : Bool) {k : Nat} (hk : k < C.size)
    (hmin_k : ∀ j < k, constUnder C (assign1 x a) j = false) :
    1 ≤ slackUnder C (assign1 x a) k := by
  have h_not_both : ¬ (wireConstUnder C (assign1 x a) (C.gate k).lhs.wire = true ∧
                       wireConstUnder C (assign1 x a) (C.gate k).rhs.wire = true) := by
    rintro ⟨hl, hr⟩
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 k hk
    cases hwl : (C.gate k).lhs.wire with
    | const b => exact min_no_const_lhs hmin hk b hwl
    | gate j =>
      rw [hwl] at hl hl_lt; simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hl
      have := hmin_k j hl_lt; simp_all
    | var x1 =>
      cases hwr : (C.gate k).rhs.wire with
      | const b => exact min_no_const_rhs hmin hk b hwr
      | gate j =>
        rw [hwr] at hr hr_lt; simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hr
        have := hmin_k j hr_lt; simp_all
      | var x2 =>
        rw [hwl] at hl; rw [hwr] at hr
        simp only [wireConstUnder, assign1] at hl hr
        have hx1 : x1 = x := by split at hl <;> simp_all
        have hx2 : x2 = x := by split at hr <;> simp_all
        subst hx1; subst hx2; exact min_distinct_inputs hmin hk (by rw [hwl, hwr])
  unfold slackUnder inConst
  cases hl : wireConstUnder C (assign1 x a) (C.gate k).lhs.wire <;>
  cases hr : wireConstUnder C (assign1 x a) (C.gate k).rhs.wire
  · simp
  · simp
  · simp
  · exact (h_not_both ⟨hl, hr⟩).elim

/-- **Rule `PIN_1`:** pinning an essential variable `x = a` with non-constant residual drops size by `≥ 1`. -/
theorem pin1_rule {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {a : Bool} {need : Nat}
    (hdep : DependsOn f x) (hnc : NonConst (restrictFn f x a))
    (hsub : FcLB (restrictFn f x a) (need - 1)) : FcLB f need := by
  apply Classical.byContradiction; intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨a, hnc⟩ with ⟨g, hg, huse⟩
  have hfo : 1 ≤ fanout C (.var x) := fanout_pos_of_uses hg huse
  have hwc := master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc) [x] (by simp)
    (fun y hy => by simp at hy; subst hy; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hsub)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc; omega

/-- **Rule `SPLIT_2`:** branching on an essential variable `x` with both cofactors non-constant drops size by `≥ 2`. -/
theorem split2_rule {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {need : Nat}
    (hdep : DependsOn f x)
    (hnc0 : NonConst (restrictFn f x false)) (hnc1 : NonConst (restrictFn f x true))
    (h0 : FcLB (restrictFn f x false) (need - 2)) (h1 : FcLB (restrictFn f x true) (need - 2)) :
    FcLB f need := by
  apply Classical.byContradiction; intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases essential_var_in_gate hmin.1 hmin.2.1 hdep ⟨false, hnc0⟩ with ⟨g, hg, huse⟩
  by_cases hfo2 : 2 ≤ fanout C (.var x)
  · have hwc := master_wire_count_lb hmin (assign1 x false)
      (by rw [restrictPartial_assign1]; exact hnc0) [x] (by simp)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact h0)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc; omega
  · have hfo1 : 1 ≤ fanout C (.var x) := fanout_pos_of_uses hg huse
    let c := (C.gate g).ctrlOfWire (.var x)
    have hnc_c : NonConst (restrictFn f x c) := by cases hc : c; exact hnc0; exact hnc1
    have hlb_c : FcLB (restrictFn f x c) (need - 2) := by cases hc : c; exact h0; exact h1
    have hcg : constUnder C (assign1 x c) g = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x c) hg huse (by simp [assign1, c])
    rcases exists_min_true (countTrue_pos_of_true hg hcg) with ⟨k, hk, hck, hmin_k⟩
    have hslack := min_constUnder_slack_pos_assign1 hmin x c hk hmin_k
    have hsum_slack := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x c) u then slackUnder C (assign1 x c) u else 0) hk
    simp only [hck, ite_true] at hsum_slack
    have hwc := master_wire_count_lb hmin (assign1 x c)
      (by rw [restrictPartial_assign1]; exact hnc_c) [x] (by simp)
      (fun y hy => by simp at hy; subst hy; simp [assign1])
      (by rw [restrictPartial_assign1]; exact hlb_c)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc; omega

theorem total_fanout_le_two_size {α : Type} [DecidableEq α] (C : Circuit α)
    (vars : List α) (hnd : vars.Nodup) :
    (vars.map (fun x => fanout C (.var x))).sum +
    sumNat (fun u => fanout C (.gate u)) C.size ≤ 2 * C.size := by
  unfold fanout
  rw [list_sum_map_sumNat, sumNat_swap (fun u i => slotUses (C.gate i) (.gate u)) C.size C.size, ← sumNat_add]
  have htwo : ∀ n, sumNat (fun _ => 2) n = 2 * n := by
    intro n; induction n with | zero => rfl | succ m ih => simp [sumNat, ih]; omega
  rw [← htwo C.size]
  apply sumNat_le; intro i _
  unfold slotUses
  rw [list_sum_map_add vars (fun x => if (C.gate i).lhs.wire = .var x then 1 else 0)
                            (fun x => if (C.gate i).rhs.wire = .var x then 1 else 0),
      sumNat_add (fun u => if (C.gate i).lhs.wire = .gate u then 1 else 0)
                 (fun u => if (C.gate i).rhs.wire = .gate u then 1 else 0)]
  have hslot : ∀ w : Wire α,
      (vars.map (fun x => if w = .var x then 1 else 0)).sum +
      sumNat (fun u => if w = .gate u then 1 else 0) C.size ≤ 1 := by
    intro w; cases w with
    | const b =>
      have h1 : (vars.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)) = vars.map (fun _ => 0) := by simp
      have h2 : (fun u => if (Wire.const b : Wire α) = .gate u then 1 else 0) = fun _ => 0 := by funext u; simp
      rw [h1, list_sum_map_zero, h2, sumNat_zero]; omega
    | var y =>
      have h1 : (vars.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)) =
                vars.map (fun x => if y = x then 1 else 0) := by congr 1; funext x; simp
      have h2 : (fun u => if (Wire.var y : Wire α) = .gate u then 1 else 0) = fun _ => 0 := by funext u; simp
      rw [h1, list_sum_eq_one_of_mem_nodup hnd, h2, sumNat_zero]; split <;> omega
    | gate k =>
      have h1 : (vars.map (fun x => if (Wire.gate k : Wire α) = .var x then 1 else 0)) = vars.map (fun _ => 0) := by simp
      have h2 : sumNat (fun u => if (Wire.gate k : Wire α) = .gate u then 1 else 0) C.size =
                sumNat (fun u => if (fun _ => true) u then (if k = u then 1 else 0) else 0) C.size := by
        congr 1; funext u; simp
      rw [h1, list_sum_map_zero, h2, sumNat_indicator_eq]; split <;> omega
  have := hslot (C.gate i).lhs.wire; have := hslot (C.gate i).rhs.wire; omega

theorem size_pos_of_two_ess {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {x1 x2 : α} (hne : x1 ≠ x2)
    (h1 : DependsOn f x1) (h2 : DependsOn f x2) : 0 < C.size := by
  cases hC : C.size with
  | succ _ => omega
  | zero =>
    exfalso
    have hno_g : ∀ y, ∀ j < C.size, ¬ (C.gate j).usesWire (.var y) := fun _ _ hj => by omega
    have hwf2 := hmin.1.2
    cases ho : C.out.wire with
    | const _ => exact not_dependsOn_of_not_used hmin.1 (hno_g x1) (by rw [ho]; simp) (by rw [hmin.2.1]; exact h1)
    | gate j => rw [ho, hC] at hwf2; exact Nat.not_lt_zero j hwf2
    | var y =>
      by_cases hy : x1 = y
      · subst hy
        exact not_dependsOn_of_not_used hmin.1 (hno_g x2) (by rw [ho]; intro h; exact hne (Wire.var.inj h))
          (by rw [hmin.2.1]; exact h2)
      · exact not_dependsOn_of_not_used hmin.1 (hno_g x1) (by rw [ho]; intro h; exact hy (Wire.var.inj h).symm)
          (by rw [hmin.2.1]; exact h1)

/-- **Rule `ESS`:** any function with `N` distinct essential variables requires `≥ N - 1` gates. -/
theorem ess_rule {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (hnd : vars.Nodup) (hess : ∀ x ∈ vars, DependsOn f x) :
    FcLB f (vars.length - 1) := by
  apply Classical.byContradiction; intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hge2 : 2 ≤ vars.length := by omega
  cases hvars : vars with
  | nil => rw [hvars] at hge2; simp at hge2
  | cons x1 rest =>
    cases rest with
    | nil => rw [hvars] at hge2; simp at hge2
    | cons x2 tail =>
      rw [hvars] at hnd hess
      have hne : x1 ≠ x2 := by rw [List.nodup_cons] at hnd; intro h; subst h; exact hnd.1 (List.mem_cons_self ..)
      have hpos := size_pos_of_two_ess hmin hne (hess x1 (List.mem_cons_self ..))
        (hess x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rcases min_out_is_gate hmin hpos with ⟨o, ho_lt, ho_eq⟩
      have hvar_fo : ∀ x ∈ (x1 :: x2 :: tail), 1 ≤ fanout C (.var x) := by
        intro x hx
        have hno_o : C.out.wire ≠ .var x := min_out_ne_var hmin hpos x
        have hex : ∃ i < C.size, (C.gate i).usesWire (.var x) := by
          apply Classical.byContradiction; intro hno
          exact not_dependsOn_of_not_used hmin.1 (fun j hj hu => hno ⟨j, hj, hu⟩) hno_o
            (by rw [hmin.2.1]; exact hess x hx)
        rcases hex with ⟨i, hi, hu⟩; exact fanout_pos_of_uses hi hu
      have hgate_fo : ∀ u < C.size, u ≠ o → 1 ≤ fanout C (.gate u) := by
        intro u hu huo
        rcases min_gate_live hmin hu with h1 | ⟨j, _, hj, huse⟩
        · rw [ho_eq] at h1; exact (huo (Wire.gate.inj h1.symm)).elim
        · exact fanout_pos_of_uses hj huse
      have htot := total_fanout_le_two_size C (x1 :: x2 :: tail) hnd
      have hv_sum := list_sum_ge_len (x1 :: x2 :: tail) (fun x => fanout C (.var x)) hvar_fo
      have hg_sum : C.size - 1 ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
        have h1 : sumNat (fun u => if u = o then 0 else 1) C.size ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
          apply sumNat_le; intro u hu; by_cases huo : u = o <;> simp [huo, hgate_fo u hu]
        rw [sumNat_skip_one o C.size] at h1; simp only [ho_lt, ite_true] at h1; exact h1
      rw [hvars] at hsz; omega

/-- **`LEMMA_P2` (Quad Form):** If gate 0 on `(p, q)` with controlling values `(a, b)` does NOT
    satisfy the 3-cofactor equality `f|_{p=a,q=0} = f|_{p=a,q=1} = f|_{p=!a,q=b}`, then
    `fo_C(p) ≥ 2 ∨ fo_C(q) ≥ 2`! -/
theorem lemma_P2_quad {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {p q : α} (hpq : p ≠ q)
    (huse_p : (C.gate 0).usesWire (.var p)) (huse_q : (C.gate 0).usesWire (.var q))
    {a b : Bool}
    (hctrl_p : (C.gate 0).ctrlOfWire (.var p) = a)
    (hctrl_q : (C.gate 0).ctrlOfWire (.var q) = b)
    (h3cof : ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
                restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b)) :
    2 ≤ fanout C (.var p) ∨ 2 ≤ fanout C (.var q) := by
  apply Classical.byContradiction; intro hneither
  have hfop : fanout C (.var p) ≤ 1 := by omega
  have hfoq : fanout C (.var q) ≤ 1 := by omega
  have hno_out_p := min_out_ne_var hmin hpos p
  have hno_out_q := min_out_ne_var hmin hpos q
  have honly_p : ∀ j < C.size, (C.gate j).usesWire (.var p) → j = 0 :=
    fun j hj hu => unique_consumer_of_fanout_le_one hfop hj hpos hu huse_p
  have honly_q : ∀ j < C.size, (C.gate j).usesWire (.var q) → j = 0 :=
    fun j hj hu => unique_consumer_of_fanout_le_one hfoq hj hpos hu huse_q
  have hsame : ∀ (e1 e2 : α → Bool),
      (∀ z, z ≠ p → z ≠ q → e1 z = e2 z) → C.evalGate e1 0 = C.evalGate e2 0 → C.eval e1 = C.eval e2 := by
    intro e1 e2 hag hg0
    have hge : ∀ i < C.size, C.evalGate e1 i = C.evalGate e2 i := by
      intro i; induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        by_cases hi0 : i = 0
        · subst hi0; exact hg0
        · rw [Circuit.evalGate_eq hmin.1 e1 hi, Circuit.evalGate_eq hmin.1 e2 hi]
          have ⟨hl, hr⟩ := hmin.1.1 i hi
          have hnp : ¬ (C.gate i).usesWire (.var p) := fun hu => hi0 (honly_p i hi hu)
          have hnq : ¬ (C.gate i).usesWire (.var q) := fun hu => hi0 (honly_q i hi hu)
          have hW : ∀ w : Wire α, w.lt i → w ≠ .var p → w ≠ .var q → C.evalWire e1 w = C.evalWire e2 w := by
            intro w hw h1 h2; cases w with
            | const _ => rfl
            | var z => exact hag z (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
            | gate j => exact ih j hw (Nat.lt_trans hw hi)
          simp only [Circuit.evalLit,
            hW _ hl (fun e => hnp (Or.inl e)) (fun e => hnq (Or.inl e)),
            hW _ hr (fun e => hnp (Or.inr e)) (fun e => hnq (Or.inr e))]
    simp only [Circuit.eval, Circuit.evalLit]; have hwf2 := hmin.1.2
    cases ho : C.out.wire with
    | const _ => rfl
    | var z => simp [Circuit.evalWire, hag z (fun e => hno_out_p (by rw [ho, e])) (fun e => hno_out_q (by rw [ho, e]))]
    | gate j => rw [ho] at hwf2; simp only [Circuit.evalWire]; exact congrArg (fun v => xor v C.out.neg) (hge j hwf2)
  have hctrl_p_val : ∀ env, C.evalGate (update env p a) 0 = (C.gate 0).op.ctrlVal := by
    intro env; rw [Circuit.evalGate_eq hmin.1 _ hpos]
    by_cases hl : (C.gate 0).lhs.wire = .var p
    · have ha : a = ctrlOfLit (C.gate 0).op (C.gate 0).lhs := by rw [← hctrl_p]; simp [Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hl, Circuit.evalWire, update_same, ha, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_left _ _
    · have hr : (C.gate 0).rhs.wire = .var p := by rcases huse_p with h | h; exact (hl h).elim; exact h
      have ha : a = ctrlOfLit (C.gate 0).op (C.gate 0).rhs := by rw [← hctrl_p]; simp [Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hr, Circuit.evalWire, update_same, ha, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_right _ _
  have hctrl_q_val : ∀ env, C.evalGate (update env q b) 0 = (C.gate 0).op.ctrlVal := by
    intro env; rw [Circuit.evalGate_eq hmin.1 _ hpos]
    by_cases hl : (C.gate 0).lhs.wire = .var q
    · have hb : b = ctrlOfLit (C.gate 0).op (C.gate 0).lhs := by rw [← hctrl_q]; simp [Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hl, Circuit.evalWire, update_same, hb, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_left _ _
    · have hr : (C.gate 0).rhs.wire = .var q := by rcases huse_q with h | h; exact (hl h).elim; exact h
      have hb : b = ctrlOfLit (C.gate 0).op (C.gate 0).rhs := by rw [← hctrl_q]; simp [Gate.ctrlOfWire, hl]
      simp only [Circuit.evalLit, hr, Circuit.evalWire, update_same, hb, evalLit_ctrlOfLit]
      exact GateOp.eval_ctrl_right _ _
  apply h3cof; constructor
  · funext env; rw [← hmin.2.1]; simp only [restrictFn]
    apply hsame
    · intro z hzp hzq; simp [update, hzp, hzq]
    · rw [hctrl_p_val (update env q false), hctrl_p_val (update env q true)]
  · funext env; rw [← hmin.2.1]; simp only [restrictFn]
    apply hsame
    · intro z hzp hzq; simp [update, hzp, hzq]
    · rw [hctrl_p_val (update env q b), update_comm env (Ne.symm hpq) b (!a), hctrl_q_val (update env p (!a))]

theorem lemma_P2_general {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {p q : α} (hpq : p ≠ q)
    (huse_p : (C.gate 0).usesWire (.var p)) (huse_q : (C.gate 0).usesWire (.var q))
    (h3cof : ∀ a b : Bool,
      ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
         restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b)) :
    2 ≤ fanout C (.var p) ∨ 2 ≤ fanout C (.var q) :=
  lemma_P2_quad hmin hpos hpq huse_p huse_q rfl rfl (h3cof _ _)

/-- **Rule `NO_CHERRY` (Non-Read-Once Core Theorem):**
    If `f` has `N ≥ 2` distinct essential variables `vars` (covering ALL essential variables
    of `f` — wait: we don't even need `vars` to cover all essential variables! We just need every
    gate-0 pair `p, q` to satisfy `h3cof`, i.e., `∀ p q, DependsOn f p → DependsOn f q → p ≠ q → h3cof p q`!),
    then `FcLB f vars.length`!
    Proof: If `|C| < N`, by `ESS` we have `|C| = N - 1`, so `total_fanout_le_two_size` forces
    `fanout C (.var x) = 1` for EVERY `x ∈ vars` AND `fanout C (.var y) = 0` for `y ∉ vars`,
    contradicting `lemma_P2_general` on gate 0! -/
theorem no_cherry_rule {α : Type} [DecidableEq α] {f : BoolFn α} {vars : List α}
    (hnd : vars.Nodup) (hge2 : 2 ≤ vars.length)
    (hess : ∀ x ∈ vars, DependsOn f x)
    (hcov : ∀ x, DependsOn f x → x ∈ vars)
    (h3cof : ∀ p ∈ vars, ∀ q ∈ vars, p ≠ q → ∀ a b : Bool,
      ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
         restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b)) :
    FcLB f vars.length := by
  apply Classical.byContradiction; intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hess_lb := ess_rule hnd hess C hmin.1 hmin.2.1
  have hpos : 0 < C.size := by omega
  rcases min_out_is_gate hmin hpos with ⟨o, ho_lt, ho_eq⟩
  have hvar_fo : ∀ x ∈ vars, 1 ≤ fanout C (.var x) := by
    intro x hx
    have hno_o := min_out_ne_var hmin hpos x
    have hex : ∃ i < C.size, (C.gate i).usesWire (.var x) := by
      apply Classical.byContradiction; intro hno
      exact not_dependsOn_of_not_used hmin.1 (fun j hj hu => hno ⟨j, hj, hu⟩) hno_o
        (by rw [hmin.2.1]; exact hess x hx)
    rcases hex with ⟨i, hi, hu⟩; exact fanout_pos_of_uses hi hu
  have hgate_fo : ∀ u < C.size, u ≠ o → 1 ≤ fanout C (.gate u) := by
    intro u hu huo
    rcases min_gate_live hmin hu with h1 | ⟨j, _, hj, huse⟩
    · rw [ho_eq] at h1; exact (huo (Wire.gate.inj h1.symm)).elim
    · exact fanout_pos_of_uses hj huse
  have htot := total_fanout_le_two_size C vars hnd
  have hg_sum : C.size - 1 ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
    have h1 : sumNat (fun u => if u = o then 0 else 1) C.size ≤ sumNat (fun u => fanout C (.gate u)) C.size := by
      apply sumNat_le; intro u hu; by_cases huo : u = o <;> simp [huo, hgate_fo u hu]
    rw [sumNat_skip_one o C.size] at h1; simp only [ho_lt, ite_true] at h1; exact h1
  have hfo_le1 : ∀ x ∈ vars, fanout C (.var x) ≤ 1 := by
    intro x hx; apply Classical.byContradiction; intro hgt
    have hbig := list_sum_ge_len_succ vars (fun z => fanout C (.var z)) hvar_fo hx (by omega)
    omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hp_mem : p ∈ vars := hcov p (min_var_in_gate_essential hmin hpos (Or.inl hlp))
  have hq_mem : q ∈ vars := hcov q (min_var_in_gate_essential hmin hpos (Or.inr hrq))
  have h2 := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) (h3cof p hp_mem q hq_mem hpq)
  rcases h2 with h2p | h2q
  · have := hfo_le1 p hp_mem; omega
  · have := hfo_le1 q hq_mem; omega

theorem gate0_ctrl_elim {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {x : α} {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a)
    (hnc : NonConst (restrictFn f x a)) {m : Nat}
    (hlb : FcLB (restrictFn f x a) m) :
    m + fanout C (.var x) + 1 ≤ C.size := by
  have hcg0 : constUnder C (assign1 x a) 0 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 x a) hpos huse_x (by simp [assign1, hctrl_x])
  have hsl0 := min_constUnder_slack_pos_assign1 hmin x a hpos (fun _ hj => by omega)
  have hsum := sumNat_ge_of_elem
    (f := fun u => if constUnder C (assign1 x a) u then slackUnder C (assign1 x a) u else 0) hpos
  simp only [hcg0, ite_true] at hsum
  have hwc := master_wire_count_lb hmin (assign1 x a)
    (by rw [restrictPartial_assign1]; exact hnc) [x] (by simp)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc; omega

theorem no_fo2_of_restrict_N_sub_2 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) {v : α} {b : Bool}
    (hnc : NonConst (restrictFn f v b)) (hlb : FcLB (restrictFn f v b) (N - 2)) :
    ¬ (2 ≤ fanout C (.var v)) := by
  intro hfo2
  have hwc := master_wire_count_lb hmin (assign1 v b)
    (by rw [restrictPartial_assign1]; exact hnc) [v] (by simp)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc; omega

theorem lemma_P3 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size)
    {p : α} {a : Bool}
    (huse_p : (C.gate 0).usesWire (.var p)) (hctrl_p : (C.gate 0).ctrlOfWire (.var p) = a)
    (hfo2 : 2 ≤ fanout C (.var p))
    (hnc : NonConst (restrictFn f p a)) {m : Nat} (hlb : FcLB (restrictFn f p a) m) :
    m + 3 ≤ C.size := by
  have := gate0_ctrl_elim hmin hpos huse_p hctrl_p hnc hlb; omega

theorem gate0_fo2_second_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x : α} {a : Bool}
    (huse0 : (C.gate 0).usesWire (.var x)) (_hctrl0 : (C.gate 0).ctrlOfWire (.var x) = a)
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (need - 3)) :
    ∃ h : Nat, 0 < h ∧ h < C.size ∧
      fanout C (.var x) = 2 ∧
      (C.gate h).usesWire (.var x) ∧
      (C.gate h).ctrlOfWire (.var x) = a := by
  have hwc := master_wire_count_lb hmin (assign1 x (!a))
    (by rw [restrictPartial_assign1]; exact hnc_nc) [x] (by simp)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb_nc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo_eq2 : fanout C (.var x) = 2 := by omega
  have hex_h : ∃ h, 0 < h ∧ h < C.size ∧ (C.gate h).usesWire (.var x) := by
    apply Classical.byContradiction; intro hno
    have hfo_le1 : fanout C (.var x) ≤ 1 := by
      unfold fanout
      have haux : ∀ n, 1 ≤ n → n ≤ C.size →
          sumNat (fun i => slotUses (C.gate i) (.var x)) n = slotUses (C.gate 0) (.var x) := by
        intro n; induction n with
        | zero => omega
        | succ m ih =>
          intro h1 hm; cases m with
          | zero => simp [sumNat]
          | succ m' =>
            have hnu : ¬ (C.gate (m' + 1)).usesWire (.var x) := fun hu => hno ⟨m' + 1, by omega, by omega, hu⟩
            have hs0 : slotUses (C.gate (m' + 1)) (.var x) = 0 := by rw [slotUses_min hmin (by omega)]; simp [hnu]
            show sumNat (fun i => slotUses (C.gate i) (.var x)) (m' + 1) + slotUses (C.gate (m' + 1)) (.var x) = _
            rw [ih (by omega) (by omega), hs0, Nat.add_zero]
      rw [haux C.size hpos (Nat.le_refl _), slotUses_min hmin hpos]; split <;> omega
    omega
  rcases hex_h with ⟨h, hh0, hh_lt, huse_h⟩
  have hctrl_h : (C.gate h).ctrlOfWire (.var x) = a := by
    apply Classical.byContradiction; intro hne
    have hca : (C.gate h).ctrlOfWire (.var x) = !a := by
      cases hval : (C.gate h).ctrlOfWire (.var x) <;> cases a <;> simp_all
    have hcgh : constUnder C (assign1 x (!a)) h = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 x (!a)) hh_lt huse_h (by simp [assign1, hca])
    rcases exists_min_true (countTrue_pos_of_true hh_lt hcgh) with ⟨k, hk, hck, hmin_k⟩
    have hsl := min_constUnder_slack_pos_assign1 hmin x (!a) hk hmin_k
    have hsum := sumNat_ge_of_elem
      (f := fun u => if constUnder C (assign1 x (!a)) u then slackUnder C (assign1 x (!a)) u else 0) hk
    simp only [hck, ite_true] at hsum; omega
  exact ⟨h, hh0, hh_lt, hfo_eq2, huse_h, hctrl_h⟩

/-- **`LEMMA_P4` (Minimum-Circuit Fanout-2 First-Gate Elimination):**
    If gate 0 has inputs `(x, y)` with `ctrl(x) = a`, `fo_C(x) ≥ 2`,
    `B(f|_{x = !a}) ≥ N - 3`, and `B(f|_{x = a}) ≥ N - 4`, contradiction! -/
theorem lemma_P4 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a)
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc_c : NonConst (restrictFn f x a)) (hlb_c : FcLB (restrictFn f x a) (N - 4))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (N - 3)) :
    False := by
  rcases gate0_fo2_second_gate hmin hsz hpos huse_x hctrl_x hfo2 hnc_nc hlb_nc
    with ⟨h, hh0, hh_lt, hfo_eq2, huse_h, hctrl_h⟩
  let σ := assign1 x a
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos huse_x (by simp [σ, assign1, hctrl_x])
  have hcgh : constUnder C σ h = true :=
    constUnder_of_ctrl_var hmin.1 σ hh_lt huse_h (by simp [σ, assign1, hctrl_h])
  have hsl0 : 1 ≤ slackUnder C σ 0 :=
    min_constUnder_slack_pos_assign1 hmin x a hpos (fun _ hj => by omega)
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign1]; exact hnc_c) [x] (by simp)
    (fun z hz => by simp at hz; subst hz; simp [σ, assign1])
    (by rw [restrictPartial_assign1]; exact hlb_c)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo0_pos := constUnder_fanout_pos hmin σ (by rw [restrictPartial_assign1]; exact hnc_c) hpos hcg0
  have hsum_fo0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) hpos
  simp only [hcg0, ite_true] at hsum_fo0
  have hsum_sl0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hpos
  simp only [hcg0, ite_true] at hsum_sl0
  have hfo0_eq1 : fanout C (.gate 0) = 1 := by omega
  let S' : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hS'h : S' h = true := by
    have hh_ne0 : (h == 0) = false := beq_false_of_ne (Nat.ne_of_gt hh0)
    simp [S', hcgh, hh_ne0]
  rcases exists_min_true (countTrue_pos_of_true hh_lt hS'h) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hS'm_c : constUnder C σ m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hS'm_ne0 : m ≠ 0 := by
    have h1 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1; exact h1
  have hm0 : 0 < m := by omega
  have hslm_zero : slackUnder C σ m = 0 := by
    apply Classical.byContradiction; intro hne
    have htwo : ∀ n, 0 < n → m < n →
        (if constUnder C σ 0 then slackUnder C σ 0 else 0) +
        (if constUnder C σ m then slackUnder C σ m else 0) ≤
        sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) n := by
      intro n; induction n with
      | zero => omega
      | succ t iht =>
        intro h0t hmt; simp only [sumNat]
        by_cases hteq : m = t
        · subst hteq
          have := sumNat_ge_of_elem (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm0; omega
        · have := iht (by omega) (by omega); omega
    have := htwo C.size hpos hm_lt; simp only [hcg0, hS'm_c, ite_true] at this; omega
  have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m).lhs.wire = true ∧
                      wireConstUnder C σ (C.gate m).rhs.wire = true := by
    unfold slackUnder inConst at hslm_zero
    cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
    cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
  have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
      w = .gate 0 ∨ w = .var x := by
    intro w hw hwc' hnc'
    cases w with
    | const c => exact (hnc' c rfl).elim
    | var z =>
      by_cases hzx : z = x
      · exact Or.inr (by rw [hzx])
      · simp [wireConstUnder, σ, assign1, hzx] at hwc'
    | gate j =>
      have hjm : j < m := hw
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
      by_cases hj0 : j = 0
      · exact Or.inl (by rw [hj0])
      · have := hmin_m j hjm; simp [S', hwc'.2, hj0] at this
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
  have hdis := min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (fun c => min_no_const_lhs hmin hm_lt c)
  have hR := hmem _ hr_lt hr_c (fun c => min_no_const_rhs hmin hm_lt c)
  have hm_wires : ((C.gate m).lhs.wire = .gate 0 ∧ (C.gate m).rhs.wire = .var x) ∨
                  ((C.gate m).lhs.wire = .var x ∧ (C.gate m).rhs.wire = .gate 0) := by
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact (hdis (by rw [h1, h2])).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (hdis (by rw [h1, h2])).elim
  have h0_wires : ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y) ∨
                  ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = .var x) := by
    rcases huse_x with hx1 | hx2 <;> rcases huse_y with hy1 | hy2
    · exact (hxy (Wire.var.inj (hx1.symm.trans hy1))).elim
    · exact Or.inl ⟨hx1, hy2⟩
    · exact Or.inr ⟨hy1, hx2⟩
    · exact (hxy (Wire.var.inj (hx2.symm.trans hy2))).elim
  have huse_0m : (C.gate m).usesWire (.gate 0) := by
    rcases hm_wires with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have hno_out0 := constUnder_not_out hmin.2.1 σ (by rw [restrictPartial_assign1]; exact hnc_c) hcg0
  have honly_0 : ∀ k < C.size, k ≠ m → ¬ (C.gate k).usesWire (.gate 0) :=
    fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm_lt hu huse_0m)
  exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 h0_wires hm_wires

theorem lemma_P4_both {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y)
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc0 : NonConst (restrictFn f x false)) (hnc1 : NonConst (restrictFn f x true))
    (hpair : (FcLB (restrictFn f x false) (N - 3) ∧ FcLB (restrictFn f x true) (N - 4)) ∨
             (FcLB (restrictFn f x true) (N - 3) ∧ FcLB (restrictFn f x false) (N - 4))) :
    False := by
  cases ha : (C.gate 0).ctrlOfWire (.var x) with
  | false =>
    rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have := lemma_P3 hmin hpos huse_x ha hfo2 hnc0 h0; omega
    · exact lemma_P4 hmin hsz hpos hxy huse_x huse_y ha hfo2 hnc0 h0 hnc1 h1
  | true =>
    rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact lemma_P4 hmin hsz hpos hxy huse_x huse_y ha hfo2 hnc1 h1 hnc0 h0
    · have := lemma_P3 hmin hpos huse_x ha hfo2 hnc1 h1; omega


/-! ============================================================================
    PART 3: MONOTONE COMBINATORS, PROTECTED GRAPHS, PHI(G), VALID PINNED SETS,
            MATCHING UPPER BOUND, EXPLICIT CIRCUIT CHECKER, AND THEOREM 5B
    ============================================================================ -/

def shiftWire {α : Type} (d : Nat) : Wire α → Wire α
  | .const b => .const b
  | .var x   => .var x
  | .gate i  => .gate (i + d)

def shiftLit {α : Type} (d : Nat) (l : Lit α) : Lit α := ⟨shiftWire d l.wire, l.neg⟩
def shiftGate {α : Type} (d : Nat) (g : Gate α) : Gate α := ⟨g.op, shiftLit d g.lhs, shiftLit d g.rhs⟩

def combineCircuit {α : Type} (op : GateOp) (C1 C2 : Circuit α) : Circuit α where
  size := C1.size + C2.size + 1
  gate i :=
    if i < C1.size then C1.gate i
    else if i < C1.size + C2.size then shiftGate C1.size (C2.gate (i - C1.size))
    else ⟨op, C1.out, shiftLit C1.size C2.out⟩
  out := ⟨.gate (C1.size + C2.size), false⟩

theorem shiftWire_lt_of_le {α : Type} {w : Wire α} {d i k : Nat} (h : w.lt i) (hle : i + d ≤ k) :
    (shiftWire d w).lt k := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j => have : j < i := h; show j + d < k; omega

theorem combineCircuit_wf {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) : (combineCircuit op C1 C2).WellFormed := by
  refine ⟨fun i hi => ?_, by show C1.size + C2.size < C1.size + C2.size + 1; omega⟩
  simp only [combineCircuit] at hi ⊢
  by_cases hlt1 : i < C1.size
  · simp only [hlt1, ite_true]; exact h1.1 i hlt1
  · simp only [hlt1, ite_false]
    by_cases hlt2 : i < C1.size + C2.size
    · simp only [hlt2, ite_true]
      have ⟨hl, hr⟩ := h2.1 (i - C1.size) (by omega)
      exact ⟨shiftWire_lt_of_le hl (by omega), shiftWire_lt_of_le hr (by omega)⟩
    · simp only [hlt2, ite_false]
      have hi_eq : i = C1.size + C2.size := by omega
      subst hi_eq
      exact ⟨Wire.lt_mono h1.2 (by omega), shiftWire_lt_of_le h2.2 (by omega)⟩

theorem combineCircuit_mon {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.IsMonotone) (h2 : C2.IsMonotone) : (combineCircuit op C1 C2).IsMonotone := by
  refine ⟨fun i hi => ?_, rfl⟩
  simp only [combineCircuit] at hi ⊢
  by_cases hlt1 : i < C1.size
  · simp only [hlt1, ite_true]; exact h1.1 i hlt1
  · simp only [hlt1, ite_false]
    by_cases hlt2 : i < C1.size + C2.size
    · simp only [hlt2, ite_true]; exact h2.1 (i - C1.size) (by omega)
    · simp only [hlt2, ite_false]; exact ⟨h1.2, h2.2⟩

theorem combineCircuit_evalGate_left {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    ∀ i < C1.size, (combineCircuit op C1 C2).evalGate env i = C1.evalGate env i := by
  intro i; induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hwf := combineCircuit_wf (op := op) h1 h2
    rw [Circuit.evalGate_eq hwf env (show i < C1.size + C2.size + 1 by omega), Circuit.evalGate_eq h1 env hi]
    have hgi : (combineCircuit op C1 C2).gate i = C1.gate i := by simp [combineCircuit, hi]
    rw [hgi]
    have hlit : ∀ l : Lit α, l.wire.lt i → (combineCircuit op C1 C2).evalLit env l = C1.evalLit env l := by
      intro l hl; cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hl; simp only [Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih j hl (Nat.lt_trans hl hi))
    have ⟨hl, hr⟩ := h1.1 i hi; rw [hlit _ hl, hlit _ hr]

theorem combineCircuit_evalGate_right {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    ∀ j < C2.size, (combineCircuit op C1 C2).evalGate env (j + C1.size) = C2.evalGate env j := by
  intro j; induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    have hwf := combineCircuit_wf (op := op) h1 h2
    rw [Circuit.evalGate_eq hwf env (show j + C1.size < C1.size + C2.size + 1 by omega), Circuit.evalGate_eq h2 env hj]
    have hgj : (combineCircuit op C1 C2).gate (j + C1.size) = shiftGate C1.size (C2.gate j) := by
      have hnot1 : ¬ (j + C1.size < C1.size) := by omega
      have hlt2 : j + C1.size < C1.size + C2.size := by omega
      have hsub : j + C1.size - C1.size = j := by omega
      simp [combineCircuit, hnot1, hlt2, hsub]
    rw [hgj]; simp only [shiftGate]
    have hlit : ∀ l : Lit α, l.wire.lt j →
        (combineCircuit op C1 C2).evalLit env (shiftLit C1.size l) = C2.evalLit env l := by
      intro l hl; cases hw : l.wire with
      | const _ => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      | var _ => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      | gate k =>
        rw [hw] at hl; simp only [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih k hl (Nat.lt_trans hl hj))
    have ⟨hl, hr⟩ := h2.1 j hj; rw [hlit _ hl, hlit _ hr]

theorem combineCircuit_eval {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    (combineCircuit op C1 C2).eval env = op.eval (C1.eval env) (C2.eval env) := by
  have hwf := combineCircuit_wf (op := op) h1 h2
  change (combineCircuit op C1 C2).evalLit env ⟨.gate (C1.size + C2.size), false⟩ =
         op.eval (C1.evalLit env C1.out) (C2.evalLit env C2.out)
  simp only [Circuit.evalLit, Circuit.evalWire, Bool.xor_false]
  rw [Circuit.evalGate_eq hwf env (show C1.size + C2.size < C1.size + C2.size + 1 by omega)]
  have hgo : (combineCircuit op C1 C2).gate (C1.size + C2.size) = ⟨op, C1.out, shiftLit C1.size C2.out⟩ := by
    have hnot1 : ¬ (C1.size + C2.size < C1.size) := by omega
    have hnot2 : ¬ (C1.size + C2.size < C1.size + C2.size) := by omega
    simp [combineCircuit, hnot1, hnot2]
  rw [hgo]
  have hL : (combineCircuit op C1 C2).evalLit env C1.out = C1.evalLit env C1.out := by
    cases hw : C1.out.wire with
    | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | var _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | gate i =>
      have hi : i < C1.size := by have h := h1.2; rw [hw] at h; exact h
      simp only [Circuit.evalLit, Circuit.evalWire, hw]
      exact congrArg (fun v => xor v C1.out.neg) (combineCircuit_evalGate_left h1 h2 env i hi)
  have hR : (combineCircuit op C1 C2).evalLit env (shiftLit C1.size C2.out) = C2.evalLit env C2.out := by
    cases hw : C2.out.wire with
    | const _ => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
    | var _ => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
    | gate j =>
      have hj : j < C2.size := by have h := h2.2; rw [hw] at h; exact h
      simp only [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      exact congrArg (fun v => xor v C2.out.neg) (combineCircuit_evalGate_right h1 h2 env j hj)
  rw [hL, hR]; rfl

theorem monUB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : MonUB f m) (hle : m ≤ n) : MonUB f n := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩; exact ⟨C, hwf, hmon, hev, Nat.le_trans hsz hle⟩

theorem monUB_eq {α : Type} {f g : BoolFn α} {n : Nat} (h : MonUB f n) (heq : ∀ env, f env = g env) :
    MonUB g n := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩
  exact ⟨C, hwf, hmon, by funext env; rw [← heq env, hev], hsz⟩

theorem monUB_const {α : Type} (b : Bool) : MonUB (fun _ : α → Bool => b) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, ⟨.const false, false⟩, ⟨.const false, false⟩⟩, ⟨.const b, false⟩⟩,
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩, ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_var {α : Type} (x : α) : MonUB (fun env : α → Bool => env x) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, ⟨.const false, false⟩, ⟨.const false, false⟩⟩, ⟨.var x, false⟩⟩,
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩, ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_op {α : Type} (op : GateOp) {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) : MonUB (fun env => op.eval (f env) (g env)) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hmon1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hmon2, hev2, hsz2⟩
  refine ⟨combineCircuit op C1 C2, combineCircuit_wf hwf1 hwf2, combineCircuit_mon hmon1 hmon2, ?_, ?_⟩
  · funext env; rw [combineCircuit_eval hwf1 hwf2 env, hev1, hev2]
  · show C1.size + C2.size + 1 ≤ m + n + 1; omega

theorem monUB_and {α : Type} {f g : BoolFn α} {m n : Nat} (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env && g env) (m + n + 1) := monUB_op .and hf hg

theorem monUB_or {α : Type} {f g : BoolFn α} {m n : Nat} (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env || g env) (m + n + 1) := monUB_op .or hf hg

theorem monUB_orList {α : Type} :
    ∀ (xs : List α), xs ≠ [] → MonUB (fun env => xs.any env) (xs.length - 1) := by
  intro xs; induction xs with
  | nil => intro h; exact (h rfl).elim
  | cons x rest ih =>
    intro _; cases rest with
    | nil => exact monUB_eq (monUB_var x) (fun env => by simp)
    | cons y ys =>
      have hrest := ih (by simp)
      have hcomb := monUB_or (monUB_var x) hrest
      apply monUB_mono (monUB_eq hcomb (fun env => by simp))
      simp only [List.length_cons]; omega

theorem monUB_andList {α : Type} :
    ∀ (fs : List (BoolFn α × Nat)), fs ≠ [] → (∀ p ∈ fs, MonUB p.1 p.2) →
      MonUB (fun env => fs.all (fun p => p.1 env)) ((fs.map Prod.snd).sum + fs.length - 1) := by
  intro fs; induction fs with
  | nil => intro h; exact (h rfl).elim
  | cons p rest ih =>
    intro _ hall; cases rest with
    | nil =>
      have hp := hall p (List.mem_cons_self ..)
      apply monUB_mono (monUB_eq hp (fun env => by simp))
      simp
    | cons q qs =>
      have hp := hall p (List.mem_cons_self ..)
      have hr := ih (by simp) (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      have hcomb := monUB_and hp hr
      apply monUB_mono (monUB_eq hcomb (fun env => by simp))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-! ### Positive CNF Semantics & Core Computable Checkers -/

abbrev Clause := List Nat
abbrev CNF := List Clause

def evalClause (c : Clause) (env : Nat → Bool) : Bool := c.any env
def evalCNF (f : CNF) (env : Nat → Bool) : Bool := f.all (fun c => evalClause c env)

theorem evalClause_iff (c : Clause) (env : Nat → Bool) :
    evalClause c env = true ↔ ∃ v ∈ c, env v = true := by
  simp [evalClause]

theorem evalCNF_iff (f : CNF) (env : Nat → Bool) :
    evalCNF f env = true ↔ ∀ c ∈ f, evalClause c env = true := by
  simp [evalCNF]

def clauseSubsumes (a b : Clause) : Bool := a.all (fun v => b.contains v)

theorem clauseSubsumes_sound {a b : Clause} (h : clauseSubsumes a b = true)
    (env : Nat → Bool) (ha : evalClause a env = true) : evalClause b env = true := by
  rw [evalClause_iff] at ha ⊢
  rcases ha with ⟨v, hva, hve⟩
  simp only [clauseSubsumes, List.all_eq_true] at h
  exact ⟨v, List.contains_iff_mem.mp (h v hva), hve⟩

def cnfSubsumes (f g : CNF) : Bool := g.all (fun c => f.any (fun k => clauseSubsumes k c))

theorem cnfSubsumes_sound {f g : CNF} (h : cnfSubsumes f g = true)
    (env : Nat → Bool) (hf : evalCNF f env = true) : evalCNF g env = true := by
  rw [evalCNF_iff] at hf ⊢
  simp only [cnfSubsumes, List.all_eq_true, List.any_eq_true] at h
  intro c hc
  rcases h c hc with ⟨k, hkf, hsub⟩
  exact clauseSubsumes_sound hsub env (hf k hkf)

def cnfEquiv (f g : CNF) : Bool := cnfSubsumes f g && cnfSubsumes g f

theorem cnfEquiv_sound {f g : CNF} (h : cnfEquiv f g = true) :
    ∀ env, evalCNF f env = evalCNF g env := by
  simp only [cnfEquiv, Bool.and_eq_true] at h
  intro env; apply Bool.eq_iff_iff.mpr
  exact ⟨cnfSubsumes_sound h.1 env, cnfSubsumes_sound h.2 env⟩

theorem fcLB_of_cnfEquiv {f g : CNF} {k : Nat} (h : cnfEquiv f g = true)
    (hlb : FcLB (evalCNF g) k) : FcLB (evalCNF f) k := by
  have heq : evalCNF f = evalCNF g := funext (cnfEquiv_sound h)
  rw [heq]; exact hlb

def cnfNotImplies (f g : CNF) : Bool := g.any (fun c => !f.any (fun k => clauseSubsumes k c))

theorem cnfNotImplies_sound {f g : CNF} (h : cnfNotImplies f g = true) :
    evalCNF f ≠ evalCNF g := by
  simp only [cnfNotImplies, List.any_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨c, hcg, hno⟩
  let env : Nat → Bool := fun v => !c.contains v
  have hg_false : evalCNF g env = false := by
    cases hgt : evalCNF g env
    · rfl
    · exfalso; rw [evalCNF_iff] at hgt
      rcases (evalClause_iff c env).mp (hgt c hcg) with ⟨v, hvc, hve⟩
      have h1 : (!c.contains v) = true := hve
      rw [List.contains_iff_mem.mpr hvc] at h1; cases h1
  have hf_true : evalCNF f env = true := by
    rw [evalCNF_iff]; intro k hkf
    have hnk : clauseSubsumes k c = false := by
      cases hs : clauseSubsumes k c
      · rfl
      · exfalso
        have : f.any (fun k => clauseSubsumes k c) = true := List.any_eq_true.mpr ⟨k, hkf, hs⟩
        rw [this] at hno; cases hno
    have hex : ∃ w ∈ k, c.contains w = false := by
      apply Classical.byContradiction; intro hall
      have htrue : clauseSubsumes k c = true := by
        simp only [clauseSubsumes, List.all_eq_true]
        intro w hwk; cases hw : c.contains w
        · exact (hall ⟨w, hwk, hw⟩).elim
        · rfl
      rw [htrue] at hnk; cases hnk
    rcases hex with ⟨w, hwk, hwc⟩
    refine (evalClause_iff k env).mpr ⟨w, hwk, ?_⟩
    show (!c.contains w) = true; rw [hwc]; rfl
  intro heq
  have h1 := congrFun heq env
  rw [hf_true, hg_false] at h1; cases h1

def cnfNeq (f g : CNF) : Bool := cnfNotImplies f g || cnfNotImplies g f

theorem cnfNeq_sound {f g : CNF} (h : cnfNeq f g = true) : evalCNF f ≠ evalCNF g := by
  simp only [cnfNeq, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact cnfNotImplies_sound h1
  · exact Ne.symm (cnfNotImplies_sound h2)

def cnfNonConst (f : CNF) : Bool := !f.isEmpty && f.all (fun c => !c.isEmpty)

theorem cnfNonConst_sound {f : CNF} (h : cnfNonConst f = true) : NonConst (evalCNF f) := by
  simp only [cnfNonConst, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hf0 : evalCNF f (fun _ => false) = false := by
    cases f with
    | nil => simp at h
    | cons c rest =>
      have hc0 : evalClause c (fun _ => false) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        rcases (evalClause_iff c _).mp ht with ⟨_, _, hv⟩; cases hv
      simp [evalCNF, hc0]
  have hf1 : evalCNF f (fun _ => true) = true := by
    rw [evalCNF_iff]; intro c hc
    have hne := h.2 c hc
    cases c with
    | nil => simp at hne
    | cons v _ => exact (evalClause_iff _ _).mpr ⟨v, List.mem_cons_self .., rfl⟩
  rw [hf0, hf1]; decide

def cnfDependsOn (f : CNF) (v : Nat) : Bool :=
  f.any (fun c => c.contains v && !f.any (fun k => clauseSubsumes k (c.filter (fun u => u != v))))

theorem cnfDependsOn_sound {f : CNF} {v : Nat} (h : cnfDependsOn f v = true) :
    DependsOn (evalCNF f) v := by
  simp only [cnfDependsOn, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨c, hcf, hcv, hno⟩
  let c' := c.filter (fun u => u != v)
  let env : Nat → Bool := fun u => !c'.contains u
  refine ⟨env, ?_⟩
  have hfalse : evalCNF f (update env v false) = false := by
    cases hft : evalCNF f (update env v false)
    · rfl
    · exfalso; rw [evalCNF_iff] at hft
      rcases (evalClause_iff c _).mp (hft c hcf) with ⟨w, hwc, hwe⟩
      by_cases hwv : w = v
      · subst hwv; simp [update] at hwe
      · have hw_in : w ∈ c' := List.mem_filter.mpr ⟨hwc, bne_iff_ne.mpr hwv⟩
        simp only [update, hwv, ite_false] at hwe
        have h1 : (!c'.contains w) = true := hwe
        rw [List.contains_iff_mem.mpr hw_in] at h1; cases h1
  have htrue : evalCNF f (update env v true) = true := by
    rw [evalCNF_iff]; intro k hkf
    have hnk : clauseSubsumes k c' = false := by
      cases hs : clauseSubsumes k c'
      · rfl
      · exfalso
        have : f.any (fun k => clauseSubsumes k c') = true := List.any_eq_true.mpr ⟨k, hkf, hs⟩
        rw [this] at hno; cases hno
    have hex : ∃ w ∈ k, c'.contains w = false := by
      apply Classical.byContradiction; intro hall
      have ht : clauseSubsumes k c' = true := by
        simp only [clauseSubsumes, List.all_eq_true]
        intro w hwk; cases hw : c'.contains w
        · exact (hall ⟨w, hwk, hw⟩).elim
        · rfl
      rw [ht] at hnk; cases hnk
    rcases hex with ⟨w, hwk, hwc⟩
    refine (evalClause_iff k _).mpr ⟨w, hwk, ?_⟩
    by_cases hwv : w = v
    · subst hwv; simp [update]
    · simp only [update, hwv, ite_false]; show (!c'.contains w) = true; rw [hwc]; rfl
  rw [hfalse, htrue]; decide

def restrictCNF (f : CNF) (v : Nat) (val : Bool) : CNF :=
  if val then f.filter (fun c => !c.contains v)
  else f.map (fun c => c.filter (fun u => u != v))

theorem evalCNF_restrictCNF (f : CNF) (v : Nat) (val : Bool) (env : Nat → Bool) :
    evalCNF (restrictCNF f v val) env = evalCNF f (update env v val) := by
  cases val
  · simp only [restrictCNF, Bool.false_eq_true, ite_false]
    apply Bool.eq_iff_iff.mpr; rw [evalCNF_iff, evalCNF_iff]
    constructor
    · intro h c hc
      have h1 := h (c.filter (fun u => u != v)) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rcases (evalClause_iff _ _).mp h1 with ⟨w, hw, hwe⟩
      rcases List.mem_filter.mp hw with ⟨hwc, hwne⟩
      have hne : w ≠ v := bne_iff_ne.mp hwne
      exact (evalClause_iff c _).mpr ⟨w, hwc, by simp [update, hne, hwe]⟩
    · intro h c' hc'
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rcases (evalClause_iff c _).mp (h c hc) with ⟨w, hwc, hwe⟩
      by_cases hwv : w = v
      · subst hwv; simp [update] at hwe
      · simp [update, hwv] at hwe
        exact (evalClause_iff _ _).mpr ⟨w, List.mem_filter.mpr ⟨hwc, by simp [hwv]⟩, hwe⟩
  · simp only [restrictCNF, ite_true]
    apply Bool.eq_iff_iff.mpr; rw [evalCNF_iff, evalCNF_iff]
    constructor
    · intro h c hc
      by_cases hcv : c.contains v = true
      · exact (evalClause_iff c _).mpr ⟨v, List.contains_iff_mem.mp hcv, by simp [update]⟩
      · have hcvf : c.contains v = false := by cases hc' : c.contains v <;> simp_all
        have h1 := h c (List.mem_filter.mpr ⟨hc, by show (!c.contains v) = true; rw [hcvf]; rfl⟩)
        rcases (evalClause_iff c _).mp h1 with ⟨w, hwc, hwe⟩
        have hwv : w ≠ v := by intro heq; subst heq; have := List.contains_iff_mem.mpr hwc; rw [this] at hcvf; cases hcvf
        exact (evalClause_iff c _).mpr ⟨w, hwc, by simp [update, hwv, hwe]⟩
    · intro h c hc
      rcases List.mem_filter.mp hc with ⟨hcf, hnc⟩
      have hcvf : c.contains v = false := by cases hc' : c.contains v; rfl; rw [hc'] at hnc; cases hnc
      rcases (evalClause_iff c _).mp (h c hcf) with ⟨w, hwc, hwe⟩
      have hwv : w ≠ v := by intro heq; subst heq; have := List.contains_iff_mem.mpr hwc; rw [this] at hcvf; cases hcvf
      simp [update, hwv] at hwe
      exact (evalClause_iff c _).mpr ⟨w, hwc, hwe⟩

theorem restrictFn_evalCNF (f : CNF) (v : Nat) (val : Bool) :
    restrictFn (evalCNF f) v val = evalCNF (restrictCNF f v val) := by
  funext env; exact (evalCNF_restrictCNF f v val env).symm

def applyPerm (perm : List Nat) (v : Nat) : Nat := perm.getD v v
def relabelCNF (perm : List Nat) (f : CNF) : CNF := f.map (fun c => c.map (applyPerm perm))

theorem evalCNF_relabelCNF (perm : List Nat) (f : CNF) (env : Nat → Bool) :
    evalCNF (relabelCNF perm f) env = evalCNF f (fun x => env (applyPerm perm x)) := by
  apply Bool.eq_iff_iff.mpr; rw [evalCNF_iff, evalCNF_iff]
  constructor
  · intro h c hc
    have h1 := h (c.map (applyPerm perm)) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rcases (evalClause_iff _ _).mp h1 with ⟨y, hy, hye⟩
    rcases List.mem_map.mp hy with ⟨x, hxc, rfl⟩
    exact (evalClause_iff c _).mpr ⟨x, hxc, hye⟩
  · intro h c' hc'
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    rcases (evalClause_iff c _).mp (h c hc) with ⟨x, hxc, hxe⟩
    exact (evalClause_iff _ _).mpr ⟨applyPerm perm x, List.mem_map.mpr ⟨x, hxc, rfl⟩, hxe⟩

theorem fcLB_of_relabel_equiv {f g : CNF} {perm : List Nat} {k : Nat}
    (heq : cnfEquiv (relabelCNF perm f) g = true) (hg : FcLB (evalCNF g) k) :
    FcLB (evalCNF f) k :=
  fcLB_of_mapVars (applyPerm perm)
    (fun env => by rw [← evalCNF_relabelCNF perm f env, cnfEquiv_sound heq env]) hg

def allVarsIn (f : CNF) (vars : List Nat) : Bool :=
  f.all (fun c => c.all (fun v => vars.contains v))

theorem dependsOn_mem_of_allVarsIn {f : CNF} {vars : List Nat}
    (h : allVarsIn f vars = true) {x : Nat} (hd : DependsOn (evalCNF f) x) : x ∈ vars := by
  apply Classical.byContradiction; intro hnot
  rcases hd with ⟨env, hne⟩
  apply hne
  apply Bool.eq_iff_iff.mpr; rw [evalCNF_iff, evalCNF_iff]
  simp only [allVarsIn, List.all_eq_true] at h
  have hcl : ∀ c ∈ f, evalClause c (update env x false) = true ↔ evalClause c (update env x true) = true := by
    intro c hc; rw [evalClause_iff, evalClause_iff]
    constructor
    · rintro ⟨w, hwc, hwe⟩
      have hwx : w ≠ x := fun e => hnot (e ▸ List.contains_iff_mem.mp (h c hc w hwc))
      simp [update, hwx] at hwe; exact ⟨w, hwc, by simp [update, hwx, hwe]⟩
    · rintro ⟨w, hwc, hwe⟩
      have hwx : w ≠ x := fun e => hnot (e ▸ List.contains_iff_mem.mp (h c hc w hwc))
      simp [update, hwx] at hwe; exact ⟨w, hwc, by simp [update, hwx, hwe]⟩
  exact ⟨fun hf c hc => (hcl c hc).mp (hf c hc), fun hf c hc => (hcl c hc).mpr (hf c hc)⟩

def checkNodup : List Nat → Bool
  | [] => true
  | x :: rest => !rest.contains x && checkNodup rest

theorem nodup_of_checkNodup {xs : List Nat} (h : checkNodup xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h.2⟩
    have := List.contains_iff_mem.mpr hmem; rw [this] at h; cases h.1

/-! ### Finite Simple Graphs, `Phi(G)`, Valid Pinned Sets & Matching Upper Bound -/

structure FinGraph where
  n : Nat
  edges : List (Nat × Nat)
  wf : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

def checkFinGraph (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  edges.all (fun e => decide (e.1 < n) && decide (e.2 < n) && (e.1 != e.2))

def mkFinGraph (n : Nat) (edges : List (Nat × Nat)) (h : checkFinGraph n edges = true) : FinGraph where
  n := n
  edges := edges
  wf := by
    intro e he
    simp only [checkFinGraph, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    have ⟨⟨h1, h2⟩, h3⟩ := h e he
    exact ⟨h1, h2, h3⟩

def edgeIncident (e : Nat × Nat) (v : Nat) : Bool := (e.1 == v) || (e.2 == v)

def incidentEdgeIdxsAux : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, _ => []
  | e :: rest, idx, v =>
    if edgeIncident e v then idx :: incidentEdgeIdxsAux rest (idx + 1) v
    else incidentEdgeIdxsAux rest (idx + 1) v

def incidentEdgeIdxs (es : List (Nat × Nat)) (v : Nat) : List Nat :=
  incidentEdgeIdxsAux es 0 v

def FinGraph.deg (G : FinGraph) (v : Nat) : Nat := (incidentEdgeIdxs G.edges v).length

def FinGraph.neighbors (G : FinGraph) (u : Nat) : List Nat :=
  G.edges.filterMap (fun e => if e.1 == u then some e.2 else if e.2 == u then some e.1 else none)

def FinGraph.hasLeafNeighbor (G : FinGraph) (u : Nat) : Bool :=
  (G.neighbors u).any (fun w => G.deg w == 1)

/-- Valid pinned set predicate: every `u ∈ S` is a vertex of `G` with `deg_G(u) ≥ 2` and a leaf neighbor. -/
def isValidPinnedSet (G : FinGraph) (S : List Nat) : Bool :=
  S.all (fun u => decide (u < G.n) && decide (2 ≤ G.deg u) && G.hasLeafNeighbor u)

/-- Exact maximum matching size `ν(G)` via bitmask edge branching. -/
def maxMatchingAux (used : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest =>
    let skip := maxMatchingAux used rest
    let bu := 1 <<< u
    let bv := 1 <<< v
    if (used &&& bu) == 0 && (used &&& bv) == 0 && u != v then
      Nat.max skip (1 + maxMatchingAux (used ||| bu ||| bv) rest)
    else skip

def FinGraph.maxMatchingSize (G : FinGraph) : Nat := maxMatchingAux 0 G.edges

/-- Exact matching complexity potential `Φ(G) = 2|E| + |V| - 1 - ν(G)`. -/
def FinGraph.phi (G : FinGraph) : Nat := 2 * G.edges.length + G.n - 1 - G.maxMatchingSize

def protectedClause (G : FinGraph) (v : Nat) : Clause :=
  v :: (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)

def protectedCNF (G : FinGraph) : CNF :=
  (List.range G.n).map (protectedClause G)

def protectedFn (G : FinGraph) : BoolFn Nat := evalCNF (protectedCNF G)

def coverCNF (G : FinGraph) : CNF :=
  (List.range G.n).map (fun v => incidentEdgeIdxs G.edges v)

def coverFn (G : FinGraph) : BoolFn Nat := evalCNF (coverCNF G)

def pinnedCNF (G : FinGraph) (S : List Nat) : CNF :=
  (List.range G.n).map (fun v =>
    if S.contains v then (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)
    else protectedClause G v)

def pinnedFn (G : FinGraph) (S : List Nat) : BoolFn Nat := evalCNF (pinnedCNF G S)

/-- Theorem 5B numerical vertex bound checker: `deg_G(u) + childLB ≥ Φ(G) - 4`. -/
def checkThm5BVertexBound (G : FinGraph) (u childLB : Nat) : Bool :=
  Nat.ble (G.phi - 4) (G.deg u + childLB)

/-! ### Universal Matching-Factorization Monotone Upper Bound -/

theorem mem_incidentEdgeIdxsAux_iff :
    ∀ (es : List (Nat × Nat)) (idx v j : Nat),
      j ∈ incidentEdgeIdxsAux es idx v ↔
        idx ≤ j ∧ ∃ (h : j - idx < es.length), edgeIncident es[j - idx] v = true := by
  intro es; induction es with
  | nil => intro idx v j; simp [incidentEdgeIdxsAux]
  | cons e rest ih =>
    intro idx v j; simp only [incidentEdgeIdxsAux]
    cases hinc : edgeIncident e v
    · simp only [Bool.false_eq_true, ite_false]
      rw [ih (idx + 1) v j]; constructor
      · rintro ⟨hle, hlt, hi⟩
        have hs : j - idx = (j - (idx + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩; simp only [hs, List.getElem_cons_succ]; exact hi
      · rintro ⟨hle, hlt, hi⟩
        have hne : j ≠ idx := by intro heq; subst heq; simp at hi; rw [hinc] at hi; cases hi
        have hs : j - idx = (j - (idx + 1)) + 1 := by omega
        refine ⟨by omega, by simp at hlt; omega, ?_⟩; simp only [hs, List.getElem_cons_succ] at hi; exact hi
    · simp only [ite_true, List.mem_cons, ih (idx + 1) v j]; constructor
      · rintro (rfl | ⟨hle, hlt, hi⟩)
        · exact ⟨Nat.le_refl _, by simp, by simpa using hinc⟩
        · have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_⟩; simp only [hs, List.getElem_cons_succ]; exact hi
      · rintro ⟨hle, hlt, hi⟩
        by_cases hj : j = idx
        · exact Or.inl hj
        · right; have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp at hlt; omega, ?_⟩; simp only [hs, List.getElem_cons_succ] at hi; exact hi

theorem mem_incidentEdgeIdxs_iff (es : List (Nat × Nat)) (v j : Nat) :
    j ∈ incidentEdgeIdxs es v ↔ ∃ (h : j < es.length), edgeIncident es[j] v = true := by
  simp [incidentEdgeIdxs, mem_incidentEdgeIdxsAux_iff]

theorem incidentEdgeIdxsAux_ge (es : List (Nat × Nat)) (idx v j : Nat)
    (h : j ∈ incidentEdgeIdxsAux es idx v) : idx ≤ j :=
  ((mem_incidentEdgeIdxsAux_iff es idx v j).mp h).1

theorem incidentEdgeIdxsAux_nodup :
    ∀ (es : List (Nat × Nat)) (idx v : Nat), (incidentEdgeIdxsAux es idx v).Nodup := by
  intro es; induction es with
  | nil => intro _ _; exact List.nodup_nil
  | cons e rest ih =>
    intro idx v; simp only [incidentEdgeIdxsAux]
    cases edgeIncident e v
    · exact ih (idx + 1) v
    · simp only [ite_true]
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih (idx + 1) v⟩
      have := incidentEdgeIdxsAux_ge rest (idx + 1) v idx hmem; omega

theorem incidentEdgeIdxs_nodup (es : List (Nat × Nat)) (v : Nat) : (incidentEdgeIdxs es v).Nodup :=
  incidentEdgeIdxsAux_nodup es 0 v

theorem incidentEdgeIdxsAux_len_indep :
    ∀ (es : List (Nat × Nat)) (i1 i2 v : Nat),
      (incidentEdgeIdxsAux es i1 v).length = (incidentEdgeIdxsAux es i2 v).length := by
  intro es; induction es with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
    intro i1 i2 v; simp only [incidentEdgeIdxsAux]
    cases edgeIncident e v
    · exact ih (i1 + 1) (i2 + 1) v
    · simp only [ite_true, List.length_cons, ih (i1 + 1) (i2 + 1) v]

theorem sum_range_deg (G : FinGraph) :
    ((List.range G.n).map G.deg).sum = 2 * G.edges.length := by
  have haux : ∀ (es : List (Nat × Nat)), (∀ e ∈ es, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2) →
      ((List.range G.n).map (fun v => (incidentEdgeIdxs es v).length)).sum = 2 * es.length := by
    intro es; induction es with
    | nil =>
      intro _
      have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
      simpa [incidentEdgeIdxs, incidentEdgeIdxsAux] using h0 (List.range G.n)
    | cons e rest ih =>
      intro hwf
      have he := hwf e (List.mem_cons_self ..)
      have hrest := ih (fun e' he' => hwf e' (List.mem_cons_of_mem _ he'))
      have hstep : ∀ v, (incidentEdgeIdxs (e :: rest) v).length =
          (if edgeIncident e v then 1 else 0) + (incidentEdgeIdxs rest v).length := by
        intro v; simp only [incidentEdgeIdxs, incidentEdgeIdxsAux]
        cases edgeIncident e v
        · simp [incidentEdgeIdxsAux_len_indep rest 1 0 v]
        · simp [incidentEdgeIdxsAux_len_indep rest 1 0 v]; omega
      have hsum_ind : ∀ m, ((List.range m).map (fun v => if edgeIncident e v then 1 else 0)).sum =
          (if e.1 < m then 1 else 0) + (if e.2 < m then 1 else 0) := by
        intro m; induction m with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, ihk]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases h1 : e.1 = k
          · have h2 : e.2 ≠ k := fun h => he.2.2 (h1.trans h.symm)
            have hinc : edgeIncident e k = true := by simp [edgeIncident, h1]
            have ha : ¬ (e.1 < k) := by omega
            have hb : e.1 < k + 1 := by omega
            have hc : (e.2 < k + 1) ↔ (e.2 < k) := by omega
            simp [hinc, ha, hb, hc]; omega
          · by_cases h2 : e.2 = k
            · have hinc : edgeIncident e k = true := by simp [edgeIncident, h2]
              have ha : ¬ (e.2 < k) := by omega
              have hb : e.2 < k + 1 := by omega
              have hc : (e.1 < k + 1) ↔ (e.1 < k) := by omega
              simp [hinc, ha, hb, hc]
            · have hinc : edgeIncident e k = false := by simp [edgeIncident, beq_false_of_ne h1, beq_false_of_ne h2]
              have ha : (e.1 < k + 1) ↔ (e.1 < k) := by omega
              have hb : (e.2 < k + 1) ↔ (e.2 < k) := by omega
              simp [hinc, ha, hb]
      have hmap : (List.range G.n).map (fun v => (incidentEdgeIdxs (e :: rest) v).length) =
                  (List.range G.n).map (fun v => (if edgeIncident e v then 1 else 0) + (incidentEdgeIdxs rest v).length) := by
        congr 1; funext v; exact hstep v
      rw [hmap, list_sum_map_add, hsum_ind G.n, hrest]
      simp [he.1, he.2.1]; omega
  exact haux G.edges G.wf

def FinGraph.IsMatching (G : FinGraph) (M : List Nat) : Prop :=
  M.Nodup ∧ (∀ j ∈ M, j < G.edges.length) ∧
  ∀ j1 ∈ M, ∀ j2 ∈ M, j1 ≠ j2 →
    let e1 := G.edges.getD j1 (0, 0)
    let e2 := G.edges.getD j2 (0, 0)
    e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2

def checkMatchingDisj (G : FinGraph) : List Nat → Bool
  | [] => true
  | j :: rest =>
    decide (j < G.edges.length) &&
    let e1 := G.edges.getD j (0, 0)
    rest.all (fun k =>
      let e2 := G.edges.getD k (0, 0)
      (e1.1 != e2.1) && (e1.1 != e2.2) && (e1.2 != e2.1) && (e1.2 != e2.2)) &&
    checkMatchingDisj G rest

def checkMatching (G : FinGraph) (M : List Nat) : Bool :=
  checkNodup M && checkMatchingDisj G M

theorem isMatching_of_check {G : FinGraph} {M : List Nat} (h : checkMatching G M = true) :
    G.IsMatching M := by
  simp only [checkMatching, Bool.and_eq_true] at h
  have hnd := nodup_of_checkNodup h.1
  have haux : ∀ L : List Nat, checkMatchingDisj G L = true →
      (∀ j ∈ L, j < G.edges.length) ∧
      ∀ j1 ∈ L, ∀ j2 ∈ L, j1 ≠ j2 →
        let e1 := G.edges.getD j1 (0, 0); let e2 := G.edges.getD j2 (0, 0)
        e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
    intro L; induction L with
    | nil => intro _; exact ⟨(fun _ hm => nomatch hm), (fun _ hm _ _ _ => nomatch hm)⟩
    | cons a rest ih =>
      intro hd; simp only [checkMatchingDisj, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hd
      rcases hd with ⟨ha_lt, hrest_disj, hd_tail⟩
      rcases ih hd_tail with ⟨hlt_r, hdisj_r⟩
      refine ⟨fun j hj => ?_, fun j1 h1 j2 h2 hne => ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hr; exact ha_lt; exact hlt_r j hr
      · rcases List.mem_cons.mp h1 with rfl | hr1 <;> rcases List.mem_cons.mp h2 with rfl | hr2
        · exact (hne rfl).elim
        · have ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩ := hrest_disj j2 hr2; exact ⟨h11, h12, h21, h22⟩
        · have ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩ := hrest_disj j1 hr1; exact ⟨h11.symm, h21.symm, h12.symm, h22.symm⟩
        · exact hdisj_r j1 hr1 j2 hr2 hne
  rcases haux M h.2 with ⟨hlt, hdisj⟩
  exact ⟨hnd, hlt, hdisj⟩

theorem mem_erase_iff_of_nodup (xs : List Nat) (a x : Nat) (hnd : xs.Nodup) :
    x ∈ xs.erase a ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba; simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨fun hx => ⟨Or.inr hx, fun h => hnd.1 (h ▸ hx)⟩, fun ⟨hx, hne⟩ => by rcases hx with rfl | hr; exact (hne rfl).elim; exact hr⟩
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase, hbeq, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hr, hne⟩); exact ⟨Or.inl rfl, hba⟩; exact ⟨Or.inr hr, hne⟩
      · rintro ⟨rfl | hr, hne⟩; exact Or.inl rfl; exact Or.inr ⟨hr, hne⟩

theorem length_erase_of_mem (xs : List Nat) (a : Nat) (hm : a ∈ xs) :
    (xs.erase a).length + 1 = xs.length := by
  induction xs with
  | nil => simp at hm
  | cons b rest ih =>
    by_cases hba : b = a
    · subst hba; simp
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      have hr : a ∈ rest := by rcases List.mem_cons.mp hm with rfl | h; exact (hba rfl).elim; exact h
      simp only [List.erase, hbeq, List.length_cons]; have := ih hr; omega

theorem monUB_matched_edge (G : FinGraph) {j : Nat} (hj : j < G.edges.length) :
    MonUB (fun env => evalClause (protectedClause G G.edges[j].1) env &&
                      evalClause (protectedClause G G.edges[j].2) env)
          (G.deg G.edges[j].1 + G.deg G.edges[j].2) := by
  let u := G.edges[j].1; let v := G.edges[j].2
  have hju : j ∈ incidentEdgeIdxs G.edges u :=
    (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by simp [edgeIncident, u]⟩
  have hjv : j ∈ incidentEdgeIdxs G.edges v :=
    (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, by simp [edgeIncident, v]⟩
  have hdu_pos : 1 ≤ G.deg u := by
    have := length_erase_of_mem (incidentEdgeIdxs G.edges u) j hju; unfold FinGraph.deg; omega
  have hdv_pos : 1 ≤ G.deg v := by
    have := length_erase_of_mem (incidentEdgeIdxs G.edges v) j hjv; unfold FinGraph.deg; omega
  let lu := u :: ((incidentEdgeIdxs G.edges u).erase j).map (fun k => G.n + k)
  let lv := v :: ((incidentEdgeIdxs G.edges v).erase j).map (fun k => G.n + k)
  have hlu_len : lu.length = G.deg u := by
    simp only [lu, List.length_cons, List.length_map, FinGraph.deg]
    have := length_erase_of_mem (incidentEdgeIdxs G.edges u) j hju; omega
  have hlv_len : lv.length = G.deg v := by
    simp only [lv, List.length_cons, List.length_map, FinGraph.deg]
    have := length_erase_of_mem (incidentEdgeIdxs G.edges v) j hjv; omega
  have h1 := monUB_or (monUB_var (G.n + j)) (monUB_and (monUB_orList lu (by simp [lu])) (monUB_orList lv (by simp [lv])))
  have hcl_eq : ∀ (w : Nat) (hjw : j ∈ incidentEdgeIdxs G.edges w) (env : Nat → Bool),
      (env (G.n + j) || (w :: ((incidentEdgeIdxs G.edges w).erase j).map (fun k => G.n + k)).any env) =
      evalClause (protectedClause G w) env := by
    intro w hjw env; apply Bool.eq_iff_iff.mpr
    simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map, List.any_eq_true, Function.comp_def]
    constructor
    · rintro (hej | hw | ⟨k, hker, hke⟩)
      · exact Or.inr ⟨j, hjw, hej⟩
      · exact Or.inl hw
      · exact Or.inr ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mp hker).1, hke⟩
    · rintro (hw | ⟨k, hk, hke⟩)
      · exact Or.inr (Or.inl hw)
      · by_cases hkj : k = j
        · subst hkj; exact Or.inl hke
        · exact Or.inr (Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mpr ⟨hk, hkj⟩, hke⟩)
  apply monUB_mono (monUB_eq h1 (fun env => ?_))
  · change 0 + ((lu.length - 1) + (lv.length - 1) + 1) + 1 ≤ G.deg u + G.deg v
    rw [hlu_len, hlv_len]; omega
  · show (env (G.n + j) || (lu.any env && lv.any env)) = _
    rw [← hcl_eq u hju env, ← hcl_eq v hjv env]
    cases env (G.n + j) <;> cases lu.any env <;> cases lv.any env <;> rfl

theorem monUB_unmatched_vertex (G : FinGraph) (v : Nat) :
    MonUB (fun env => evalClause (protectedClause G v) env) (G.deg v) :=
  monUB_mono (monUB_orList (protectedClause G v) (by simp [protectedClause])) (by simp [protectedClause, FinGraph.deg])

def matchingVerts (G : FinGraph) (M : List Nat) : List Nat :=
  M.flatMap (fun j => if h : j < G.edges.length then [G.edges[j].1, G.edges[j].2] else [])

theorem list_sum_perm_eq {l1 l2 : List Nat} (f : Nat → Nat) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : (l1.map f).sum = (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil).elim
  | cons a r ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have hnd_er : (l2.erase a).Nodup := h2.erase a
    have hiff' : ∀ x, x ∈ r ↔ x ∈ l2.erase a := by
      intro x; rw [mem_erase_iff_of_nodup l2 a x h2, ← hiff x, List.mem_cons]
      exact ⟨fun hxr => ⟨Or.inr hxr, fun h => h1.1 (h ▸ hxr)⟩, fun ⟨h, hne⟩ => by rcases h with rfl | hr; exact (hne rfl).elim; exact hr⟩
    have hsum_er : ∀ (xs : List Nat), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
      intro xs; induction xs with
      | nil => intro hm; simp at hm
      | cons b t iht =>
        intro hm; by_cases hba : b = a
        · subst hba; simp
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          have hat : a ∈ t := by rcases List.mem_cons.mp hm with rfl | h; exact (hba rfl).elim; exact h
          simp only [List.erase, hbeq, List.map_cons, List.sum_cons, iht hat]; omega
    rw [List.map_cons, List.sum_cons, ih h1.2 hnd_er hiff', hsum_er l2 ha2]

/-- **Universal Matching-Factorization Monotone Upper Bound:**
    For every `G` with `|V| ≥ 1` and every matching `M` of `G`,
    `MonUB (protectedFn G) (2|E| + |V| - 1 - |M|)`! -/
theorem protectedFn_monUB_of_matching {G : FinGraph} (hn : 1 ≤ G.n)
    {M : List Nat} (hM : G.IsMatching M) :
    MonUB (protectedFn G) (2 * G.edges.length + G.n - 1 - M.length) := by
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  let pairFactors : List (BoolFn Nat × Nat) :=
    M.map (fun j =>
      if h : j < G.edges.length then
        (fun env => evalClause (protectedClause G G.edges[j].1) env &&
                    evalClause (protectedClause G G.edges[j].2) env,
         G.deg G.edges[j].1 + G.deg G.edges[j].2)
      else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) :=
    unmatched.map (fun v => (fun env => evalClause (protectedClause G v) env, G.deg v))
  let allFactors := pairFactors ++ singleFactors
  have hgetD_eq : ∀ j (hj : j < G.edges.length), G.edges.getD j (0, 0) = G.edges[j] := by
    intro j hj; simp [List.getD, hj]
  have hmv_nd : mv.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j < G.edges.length) →
        (∀ j1 ∈ L, ∀ j2 ∈ L, j1 ≠ j2 →
          let e1 := G.edges.getD j1 (0, 0); let e2 := G.edges.getD j2 (0, 0)
          e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
        (matchingVerts G L).Nodup := by
      intro L; induction L with
      | nil => intro _ _ _; exact List.nodup_nil
      | cons j rest ih =>
        intro hnd hlt hdisj; rw [List.nodup_cons] at hnd
        have hj := hlt j (List.mem_cons_self ..)
        have hwfj := G.wf G.edges[j] (List.getElem_mem hj)
        have hrest := ih hnd.2 (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
          (fun a ha b hb hab => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)
        have hno : ∀ v, (v = G.edges[j].1 ∨ v = G.edges[j].2) → v ∉ matchingVerts G rest := by
          intro v hv hmem; simp only [matchingVerts, List.mem_flatMap] at hmem
          rcases hmem with ⟨k, hkr, hvk⟩
          have hk := hlt k (List.mem_cons_of_mem _ hkr)
          simp only [hk, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hvk
          have hjk : j ≠ k := fun e => hnd.1 (e ▸ hkr)
          have hd := hdisj j (List.mem_cons_self ..) k (List.mem_cons_of_mem _ hkr) hjk
          rw [hgetD_eq j hj, hgetD_eq k hk] at hd
          rcases hv with rfl | rfl <;> rcases hvk with h | h
          · exact hd.1 h
          · exact hd.2.1 h
          · exact hd.2.2.1 h
          · exact hd.2.2.2 h
        simp only [matchingVerts, List.flatMap_cons, hj, dite_true, List.cons_append, List.nil_append]
        exact List.nodup_cons.mpr ⟨fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hwfj.2.2 h1
            · exact hno _ (Or.inl rfl) h2,
          List.nodup_cons.mpr ⟨hno _ (Or.inr rfl), hrest⟩⟩
    exact haux M hM.1 hM.2.1 hM.2.2
  have hmv_len : mv.length = 2 * M.length := by
    have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) → (matchingVerts G L).length = 2 * L.length := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons j rest ih =>
        intro hlt; have hj := hlt j (List.mem_cons_self ..)
        have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        simp only [matchingVerts] at hih ⊢
        simp only [List.flatMap_cons, hj, dite_true, List.length_append, List.length_cons, List.length_nil]
        omega
    exact haux M hM.2.1
  have hmv_sub : ∀ v ∈ mv, v < G.n := by
    intro v hv; simp only [mv, matchingVerts, List.mem_flatMap] at hv
    rcases hv with ⟨j, hjm, hvj⟩; have hj := hM.2.1 j hjm
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hvj
    rcases hvj with rfl | rfl
    · exact (G.wf G.edges[j] (List.getElem_mem hj)).1
    · exact (G.wf G.edges[j] (List.getElem_mem hj)).2.1
  have hunm_nd : unmatched.Nodup := List.nodup_range.filter _
  have hpart_mem : ∀ v, v ∈ mv ++ unmatched ↔ v ∈ List.range G.n := by
    intro v; simp only [List.mem_append, unmatched, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro (h | ⟨h, _⟩); exact hmv_sub v h; exact h
    · intro hv; by_cases hvm : v ∈ mv
      · exact Or.inl hvm
      · right; refine ⟨hv, ?_⟩
        cases hc : mv.contains v; rfl; exact (hvm (List.contains_iff_mem.mp hc)).elim
  have hpart_nd : (mv ++ unmatched).Nodup := by
    rw [List.nodup_append]; refine ⟨hmv_nd, hunm_nd, fun a ha b hb hab => ?_⟩
    subst hab; have hnb := (List.mem_filter.mp hb).2
    simp only [Bool.not_eq_true'] at hnb; rw [List.contains_iff_mem.mpr ha] at hnb; cases hnb
  have hlen_part : mv.length + unmatched.length = G.n := by
    have h1 := list_sum_perm_eq (fun _ => 1) hpart_nd List.nodup_range hpart_mem
    have hones : ∀ l : List Nat, (l.map (fun _ => 1)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    rw [hones, hones, List.length_append, List.length_range] at h1; exact h1
  have hall_len : allFactors.length = G.n - M.length := by
    simp only [allFactors, List.length_append, pairFactors, singleFactors, List.length_map]; omega
  have hall_ne : allFactors ≠ [] := by
    intro h; have : allFactors.length = 0 := by rw [h]; rfl
    omega
  have hall_ub : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp; simp only [allFactors, List.mem_append, pairFactors, singleFactors, List.mem_map] at hp
    rcases hp with ⟨j, hjm, rfl⟩ | ⟨v, _, rfl⟩
    · have hj := hM.2.1 j hjm; simp only [hj, dite_true]; exact monUB_matched_edge G hj
    · exact monUB_unmatched_vertex G v
  have hpair_sum : (pairFactors.map Prod.snd).sum = (mv.map G.deg).sum := by
    have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j => if h : j < G.edges.length then G.deg G.edges[j].1 + G.deg G.edges[j].2 else 0)).sum) =
        ((matchingVerts G L).map G.deg).sum := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons j rest ih =>
        intro hlt; have hj := hlt j (List.mem_cons_self ..)
        have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        simp only [matchingVerts] at hih ⊢
        simp only [List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append, hj, dite_true, hih, List.map_nil, List.sum_nil]
        omega
    have h1 : pairFactors.map Prod.snd = M.map (fun j => if h : j < G.edges.length then G.deg G.edges[j].1 + G.deg G.edges[j].2 else 0) := by
      simp only [pairFactors, List.map_map]; congr 1; funext j; by_cases hj : j < G.edges.length <;> simp [hj]
    rw [h1]; exact haux M hM.2.1
  have hall_sum : (allFactors.map Prod.snd).sum = 2 * G.edges.length := by
    simp only [allFactors, List.map_append, List.sum_append, hpair_sum]
    have hs : singleFactors.map Prod.snd = unmatched.map G.deg := by simp [singleFactors, List.map_map, Function.comp_def]
    rw [hs, ← List.sum_append, ← List.map_append, list_sum_perm_eq G.deg hpart_nd List.nodup_range hpart_mem, sum_range_deg]
  have hcomb := monUB_andList allFactors hall_ne hall_ub
  apply monUB_mono (monUB_eq hcomb (fun env => ?_))
  · rw [hall_sum, hall_len]; omega
  · apply Bool.eq_iff_iff.mpr
    simp only [protectedFn, evalCNF_iff, protectedCNF, List.mem_map, List.all_eq_true, allFactors, List.mem_append, pairFactors, singleFactors]
    constructor
    · rintro h c ⟨v, hv_r, rfl⟩
      have hv_p := (hpart_mem v).mpr hv_r
      rcases List.mem_append.mp hv_p with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hjm, hvj⟩; have hj := hM.2.1 j hjm
        have hp := h _ (Or.inl ⟨j, hjm, rfl⟩); simp only [hj, dite_true, Bool.and_eq_true] at hp
        simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hvj
        rcases hvj with rfl | rfl; exact hp.1; exact hp.2
      · exact h _ (Or.inr ⟨v, hvu, rfl⟩)
    · rintro h p (⟨j, hjm, rfl⟩ | ⟨v, hvu, rfl⟩)
      · have hj := hM.2.1 j hjm; simp only [hj, dite_true, Bool.and_eq_true]
        have hwfj := G.wf G.edges[j] (List.getElem_mem hj)
        exact ⟨h _ ⟨G.edges[j].1, List.mem_range.mpr hwfj.1, rfl⟩,
               h _ ⟨G.edges[j].2, List.mem_range.mpr hwfj.2.1, rfl⟩⟩
      · have hv_r := (List.mem_filter.mp hvu).1
        exact h _ ⟨v, hv_r, rfl⟩

/-! ### Explicit Finite Circuit Upper-Bound Checker (Monotone & Free-Complement `FC`) -/

structure SimpleCircuit where
  gates : List (Gate Nat)
  out : Lit Nat
deriving DecidableEq, Repr

def SimpleCircuit.toCircuit (sc : SimpleCircuit) : Circuit Nat where
  size := sc.gates.length
  gate i := sc.gates.getD i ⟨.and, Lit.const false, Lit.const false⟩
  out := sc.out

def checkWireLt (n : Nat) : Wire Nat → Bool
  | .const _ => true
  | .var _   => true
  | .gate j  => decide (j < n)

def checkSimpleCircuitWfAux (idx : Nat) : List (Gate Nat) → Bool
  | [] => true
  | g :: rest => checkWireLt idx g.lhs.wire && checkWireLt idx g.rhs.wire && checkSimpleCircuitWfAux (idx + 1) rest

def checkSimpleCircuitWf (sc : SimpleCircuit) : Bool :=
  checkSimpleCircuitWfAux 0 sc.gates && checkWireLt sc.gates.length sc.out.wire

def checkSimpleCircuitMon (sc : SimpleCircuit) : Bool :=
  sc.gates.all (fun g => !g.lhs.neg && !g.rhs.neg) && !sc.out.neg

def envOfMask (mask : Nat) : Nat → Bool := fun v => ((mask >>> v) &&& 1) == 1

def evalSimpleCircuitFast (sc : SimpleCircuit) (env : Nat → Bool) : Bool :=
  let vals := sc.gates.foldl (fun (acc : Array Bool) g =>
    let evL (l : Lit Nat) : Bool :=
      let wv := match l.wire with
        | .const b => b
        | .var x => env x
        | .gate j => acc.getD j false
      xor wv l.neg
    acc.push (g.op.eval (evL g.lhs) (evL g.rhs))) #[]
  let wv := match sc.out.wire with
    | .const b => b
    | .var x => env x
    | .gate j => vals.getD j false
  xor wv sc.out.neg

/-- Exhaustive truth-table equivalence check on `nvars` variables (for small concrete circuits & falsification). -/
def checkCircuitMatchesCNF (f : CNF) (sc : SimpleCircuit) (nvars : Nat) : Bool :=
  checkSimpleCircuitWf sc &&
  (List.range (1 <<< nvars)).all (fun mask =>
    let env := envOfMask mask
    evalSimpleCircuitFast sc env == evalCNF f env)

/-! ============================================================================
    PART 4: SYMMETRY-QUOTIENTED COMPRESSED DAG LOWER-BOUND CERTIFICATE CHECKER
    ============================================================================ -/

structure ChildRef where
  cid : Nat
  perm : Option (List Nat) := none
deriving DecidableEq, Repr

inductive Fo2Kill where
  | nctrl2 (c : ChildRef)
  | p3 (c : ChildRef)
  | p4 (cNc cC : ChildRef)
deriving DecidableEq, Repr

structure VarKill where
  var : Nat
  ctrlFalse : Option ChildRef := none
  ctrlTrue  : Option ChildRef := none
  fo2CtrlFalse : Option Fo2Kill := none
  fo2CtrlTrue  : Option Fo2Kill := none
deriving DecidableEq, Repr

inductive DagRule where
  | triv
  | ess (vars : List Nat)
  | noCherry (vars : List Nat)
  | pin1 (v : Nat) (val : Bool) (child : ChildRef)
  | split2 (v : Nat) (c0 c1 : ChildRef)
  | firstGate (kills : List VarKill)
deriving DecidableEq, Repr

structure DagNode where
  cnf  : CNF
  need : Nat
  rule : DagRule
deriving DecidableEq, Repr

structure DagCert where
  nodes  : List DagNode
  root   : CNF
  target : Nat
deriving DecidableEq, Repr

def checkChildRef (verified : List (CNF × Nat)) (targetCNF : CNF) (targetNeed : Nat) (ref : ChildRef) : Bool :=
  match verified[ref.cid]? with
  | none => false
  | some (cCNF, cNeed) =>
    Nat.ble targetNeed cNeed &&
    match ref.perm with
    | none => cnfEquiv targetCNF cCNF
    | some p => cnfEquiv (relabelCNF p targetCNF) cCNF

theorem checkChildRef_sound {verified : List (CNF × Nat)}
    (hinv : ∀ (i : Nat) (h : i < verified.length), FcLB (evalCNF verified[i].1) verified[i].2)
    {targetCNF : CNF} {targetNeed : Nat} {ref : ChildRef}
    (h : checkChildRef verified targetCNF targetNeed ref = true) :
    FcLB (evalCNF targetCNF) targetNeed := by
  unfold checkChildRef at h
  cases hget : verified[ref.cid]? with
  | none => rw [hget] at h; cases h
  | some pair =>
    rw [hget] at h
    rcases pair with ⟨cCNF, cNeed⟩
    simp only [Bool.and_eq_true] at h
    have hle : targetNeed ≤ cNeed := Nat.le_of_ble_eq_true h.1
    have hlt : ref.cid < verified.length := by
      by_cases hlt' : ref.cid < verified.length
      · exact hlt'
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt')] at hget; cases hget
    have hpair_eq : verified[ref.cid] = (cCNF, cNeed) := by
      rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
    have hlb_c : FcLB (evalCNF cCNF) cNeed := by
      have := hinv ref.cid hlt; rw [hpair_eq] at this; exact this
    have hlb_c' : FcLB (evalCNF cCNF) targetNeed := fcLB_mono hlb_c hle
    cases hp : ref.perm with
    | none =>
      rw [hp] at h; exact fcLB_of_cnfEquiv h.2 hlb_c'
    | some p =>
      rw [hp] at h; exact fcLB_of_relabel_equiv h.2 hlb_c'

def cnfP2Neq (r_xa r_xna : CNF) (y : Nat) (b : Bool) : Bool :=
  let f_a0 := restrictCNF r_xa y false
  let f_a1 := restrictCNF r_xa y true
  let f_ab := if b then f_a1 else f_a0
  let f_nab := restrictCNF r_xna y b
  cnfNeq f_a0 f_a1 || cnfNeq f_ab f_nab

theorem cnfP2Neq_sound {f : CNF} {x y : Nat} {a b : Bool}
    (h : cnfP2Neq (restrictCNF f x a) (restrictCNF f x (!a)) y b = true) :
    ¬ (restrictFn (restrictFn (evalCNF f) x a) y false = restrictFn (restrictFn (evalCNF f) x a) y true ∧
       restrictFn (restrictFn (evalCNF f) x a) y b = restrictFn (restrictFn (evalCNF f) x (!a)) y b) := by
  simp only [cnfP2Neq, Bool.or_eq_true] at h
  rintro ⟨h1, h2⟩
  rcases h with hneq1 | hneq2
  · apply cnfNeq_sound hneq1
    rw [← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF]
    exact h1
  · apply cnfNeq_sound hneq2
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF]
      exact h2
    · simp only [ite_true]
      rw [← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF, ← restrictFn_evalCNF]
      exact h2

def checkNoCherryPairs (f : CNF) (vars : List Nat) : Bool :=
  vars.all (fun x =>
    let rx0 := restrictCNF f x false
    let rx1 := restrictCNF f x true
    vars.all (fun y =>
      if x < y then
        cnfP2Neq rx0 rx1 y false && cnfP2Neq rx0 rx1 y true &&
        cnfP2Neq rx1 rx0 y false && cnfP2Neq rx1 rx0 y true
      else true))

theorem checkNoCherryPairs_sound {f : CNF} {vars : List Nat}
    (h : checkNoCherryPairs f vars = true) :
    ∀ p ∈ vars, ∀ q ∈ vars, p ≠ q → ∀ a b : Bool,
      ¬ (restrictFn (restrictFn (evalCNF f) p a) q false = restrictFn (restrictFn (evalCNF f) p a) q true ∧
         restrictFn (restrictFn (evalCNF f) p a) q b = restrictFn (restrictFn (evalCNF f) p (!a)) q b) := by
  simp only [checkNoCherryPairs, List.all_eq_true] at h
  intro p hp q hq hpq a b ⟨h1, h2⟩
  have hlt_or : p < q ∨ q < p := by omega
  rcases hlt_or with hlt | hgt
  · have hxy := h p hp q hq; simp only [hlt, ite_true, Bool.and_eq_true] at hxy
    cases a <;> cases b
    · exact cnfP2Neq_sound hxy.1.1.1 ⟨h1, h2⟩
    · exact cnfP2Neq_sound hxy.1.1.2 ⟨h1, h2⟩
    · exact cnfP2Neq_sound hxy.1.2 ⟨h1, h2⟩
    · exact cnfP2Neq_sound hxy.2 ⟨h1, h2⟩
  · have hxy := h q hq p hp; simp only [hgt, ite_true, Bool.and_eq_true] at hxy
    -- Swap (p, a) <-> (q, b) via `restrictFn_comm`!
    have hsw : restrictFn (restrictFn (evalCNF f) q b) p false = restrictFn (restrictFn (evalCNF f) q b) p true ∧
               restrictFn (restrictFn (evalCNF f) q b) p a = restrictFn (restrictFn (evalCNF f) q (!b)) p a := by
      have hcomm : ∀ u v, restrictFn (restrictFn (evalCNF f) q v) p u = restrictFn (restrictFn (evalCNF f) p u) q v :=
        fun u v => restrictFn_comm (evalCNF f) (Ne.symm hpq) v u
      rw [hcomm false b, hcomm true b, hcomm a b, hcomm a (!b)]
      cases a <;> cases b
      · exact ⟨h2, h1⟩
      · exact ⟨h2, h1.symm⟩
      · exact ⟨h2.symm, h1⟩
      · exact ⟨h2.symm, h1.symm⟩
    cases b <;> cases a
    · exact cnfP2Neq_sound hxy.1.1.1 hsw
    · exact cnfP2Neq_sound hxy.1.1.2 hsw
    · exact cnfP2Neq_sound hxy.1.2 hsw
    · exact cnfP2Neq_sound hxy.2 hsw

def checkFo2Kill (verified : List (CNF × Nat)) (r_c r_nc : CNF) (need : Nat) : Fo2Kill → Bool
  | .nctrl2 c => cnfNonConst r_nc && checkChildRef verified r_nc (need - 2) c
  | .p3 c => cnfNonConst r_c && checkChildRef verified r_c (need - 3) c
  | .p4 cNc cC =>
    cnfNonConst r_nc && checkChildRef verified r_nc (need - 3) cNc &&
    cnfNonConst r_c && checkChildRef verified r_c (need - 4) cC

theorem checkFo2Kill_sound {verified : List (CNF × Nat)}
    (hinv : ∀ (i : Nat) (h : i < verified.length), FcLB (evalCNF verified[i].1) verified[i].2)
    {C : Circuit Nat} {f : CNF} (hmin : IsMinCircuit C (evalCNF f))
    {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : Nat} (hxy : x ≠ y) {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a) (hfo2 : 2 ≤ fanout C (.var x))
    {fk : Fo2Kill}
    (hk : checkFo2Kill verified (restrictCNF f x a) (restrictCNF f x (!a)) need fk = true) :
    False := by
  cases fk with
  | nctrl2 c =>
    simp only [checkFo2Kill, Bool.and_eq_true] at hk
    have hnc : NonConst (restrictFn (evalCNF f) x (!a)) := by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hk.1
    have hlb : FcLB (restrictFn (evalCNF f) x (!a)) (need - 2) := by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hk.2
    exact no_fo2_of_restrict_N_sub_2 hmin hsz hnc hlb hfo2
  | p3 c =>
    simp only [checkFo2Kill, Bool.and_eq_true] at hk
    have hnc : NonConst (restrictFn (evalCNF f) x a) := by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hk.1
    have hlb : FcLB (restrictFn (evalCNF f) x a) (need - 3) := by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hk.2
    have := lemma_P3 hmin hpos huse_x hctrl_x hfo2 hnc hlb; omega
  | p4 cNc cC =>
    simp only [checkFo2Kill, Bool.and_eq_true] at hk
    have hnc_nc : NonConst (restrictFn (evalCNF f) x (!a)) := by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hk.1.1.1
    have hlb_nc : FcLB (restrictFn (evalCNF f) x (!a)) (need - 3) := by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hk.1.1.2
    have hnc_c : NonConst (restrictFn (evalCNF f) x a) := by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hk.1.2
    have hlb_c : FcLB (restrictFn (evalCNF f) x a) (need - 4) := by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hk.2
    exact lemma_P4 hmin hsz hpos hxy huse_x huse_y hctrl_x hfo2 hnc_c hlb_c hnc_nc hlb_nc

def checkVarKillEntry (verified : List (CNF × Nat)) (f : CNF) (need : Nat) (vk : VarKill) : Bool :=
  let r0 := restrictCNF f vk.var false
  let r1 := restrictCNF f vk.var true
  (match vk.ctrlFalse with | none => true | some c => cnfNonConst r0 && checkChildRef verified r0 (need - 2) c) &&
  (match vk.ctrlTrue  with | none => true | some c => cnfNonConst r1 && checkChildRef verified r1 (need - 2) c) &&
  (match vk.fo2CtrlFalse with | none => true | some fk => checkFo2Kill verified r0 r1 need fk) &&
  (match vk.fo2CtrlTrue  with | none => true | some fk => checkFo2Kill verified r1 r0 need fk)

def varHasCtrl (vk : VarKill) (a : Bool) : Bool :=
  if a then vk.ctrlTrue.isSome else vk.ctrlFalse.isSome

def varHasFo2 (vk : VarKill) (a : Bool) : Bool :=
  if a then vk.fo2CtrlTrue.isSome else vk.fo2CtrlFalse.isSome

def checkFGQuad (f : CNF) (vx vy : VarKill) (a b : Bool) : Bool :=
  varHasCtrl vx a || varHasCtrl vy b ||
  (varHasFo2 vx a && varHasFo2 vy b &&
   cnfP2Neq (restrictCNF f vx.var a) (restrictCNF f vx.var (!a)) vy.var b)

def checkDagNode (verified : List (CNF × Nat)) (nd : DagNode) : Bool :=
  let f := nd.cnf
  let need := nd.need
  match nd.rule with
  | .triv => need == 0
  | .ess vars =>
    checkNodup vars && vars.all (cnfDependsOn f) && Nat.ble need (vars.length - 1)
  | .noCherry vars =>
    checkNodup vars && Nat.ble 2 vars.length &&
    vars.all (cnfDependsOn f) && allVarsIn f vars &&
    checkNoCherryPairs f vars && Nat.ble need vars.length
  | .pin1 v val child =>
    let fv := restrictCNF f v val
    cnfDependsOn f v && cnfNonConst fv && checkChildRef verified fv (need - 1) child
  | .split2 v c0 c1 =>
    let f0 := restrictCNF f v false
    let f1 := restrictCNF f v true
    cnfDependsOn f v && cnfNonConst f0 && cnfNonConst f1 &&
    checkChildRef verified f0 (need - 2) c0 && checkChildRef verified f1 (need - 2) c1
  | .firstGate kills =>
    let vars := kills.map VarKill.var
    checkNodup vars && Nat.ble 2 vars.length &&
    allVarsIn f vars &&
    (match vars with | v1 :: v2 :: _ => cnfDependsOn f v1 && cnfDependsOn f v2 | _ => false) &&
    kills.all (checkVarKillEntry verified f need) &&
    kills.all (fun vx =>
      kills.all (fun vy =>
        if vx.var < vy.var then
          checkFGQuad f vx vy false false && checkFGQuad f vx vy false true &&
          checkFGQuad f vx vy true false && checkFGQuad f vx vy true true
        else true))

theorem checkDagNode_sound {verified : List (CNF × Nat)}
    (hinv : ∀ (i : Nat) (h : i < verified.length), FcLB (evalCNF verified[i].1) verified[i].2)
    {nd : DagNode} (h : checkDagNode verified nd = true) :
    FcLB (evalCNF nd.cnf) nd.need := by
  unfold checkDagNode at h
  cases hr : nd.rule with
  | triv =>
    rw [hr] at h; simp only [beq_iff_eq] at h; rw [h]; exact fcLB_zero _
  | ess vars =>
    rw [hr] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact fcLB_mono (ess_rule (nodup_of_checkNodup h.1.1) (fun x hx => cnfDependsOn_sound (h.1.2 x hx)))
      (Nat.le_of_ble_eq_true h.2)
  | noCherry vars =>
    rw [hr] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact fcLB_mono
      (no_cherry_rule (nodup_of_checkNodup h.1.1.1.1.1) (Nat.le_of_ble_eq_true h.1.1.1.1.2)
        (fun x hx => cnfDependsOn_sound (h.1.1.1.2 x hx))
        (fun x hdx => dependsOn_mem_of_allVarsIn h.1.1.2 hdx)
        (checkNoCherryPairs_sound h.1.2))
      (Nat.le_of_ble_eq_true h.2)
  | pin1 v val child =>
    rw [hr] at h; simp only [Bool.and_eq_true] at h
    exact pin1_rule (cnfDependsOn_sound h.1.1)
      (by rw [restrictFn_evalCNF]; exact cnfNonConst_sound h.1.2)
      (by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv h.2)
  | split2 v c0 c1 =>
    rw [hr] at h; simp only [Bool.and_eq_true] at h
    exact split2_rule (cnfDependsOn_sound h.1.1.1.1)
      (by rw [restrictFn_evalCNF]; exact cnfNonConst_sound h.1.1.1.2)
      (by rw [restrictFn_evalCNF]; exact cnfNonConst_sound h.1.1.2)
      (by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv h.1.2)
      (by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv h.2)
  | firstGate kills =>
    rw [hr] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hnd_v, hge2⟩, hall_v⟩, h2ess⟩, hvk_all⟩, hquads⟩
    apply Classical.byContradiction; intro hnot
    rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
    have hpos : 0 < C.size := by
      cases hvs : kills.map VarKill.var with
      | nil => rw [hvs] at h2ess; cases h2ess
      | cons v1 rest =>
        cases rest with
        | nil => rw [hvs] at h2ess; cases h2ess
        | cons v2 _ =>
          rw [hvs] at h2ess hnd_v
          simp only [Bool.and_eq_true] at h2ess
          have hnd := nodup_of_checkNodup hnd_v
          rw [List.nodup_cons] at hnd
          have hne : v1 ≠ v2 := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
          exact size_pos_of_two_ess hmin hne (cnfDependsOn_sound h2ess.1) (cnfDependsOn_sound h2ess.2)
    rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
    have hp_mem : p ∈ kills.map VarKill.var :=
      dependsOn_mem_of_allVarsIn hall_v (min_var_in_gate_essential hmin hpos (Or.inl hlp))
    have hq_mem : q ∈ kills.map VarKill.var :=
      dependsOn_mem_of_allVarsIn hall_v (min_var_in_gate_essential hmin hpos (Or.inr hrq))
    rcases List.mem_map.mp hp_mem with ⟨vp, hvp_in, hvp_eq⟩
    rcases List.mem_map.mp hq_mem with ⟨vq, hvq_in, hvq_eq⟩
    have hctrl_kill : ∀ (vk : VarKill) (hvk : vk ∈ kills) (a : Bool),
        (C.gate 0).usesWire (.var vk.var) → (C.gate 0).ctrlOfWire (.var vk.var) = a →
        varHasCtrl vk a = true → False := by
      intro vk hvk a huse hctrl hvc
      have hent := hvk_all vk hvk; simp only [checkVarKillEntry, Bool.and_eq_true] at hent
      have hfo : 1 ≤ fanout C (.var vk.var) := fanout_pos_of_uses hpos huse
      cases a
      · simp only [varHasCtrl, Bool.false_eq_true, ite_false] at hvc
        cases hc : vk.ctrlFalse with
        | none => rw [hc] at hvc; cases hvc
        | some ref =>
          rw [hc] at hent; simp only [Bool.and_eq_true] at hent
          have := gate0_ctrl_elim hmin hpos huse hctrl
            (by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hent.1.1.1.1)
            (by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hent.1.1.1.2)
          omega
      · simp only [varHasCtrl, ite_true] at hvc
        cases hc : vk.ctrlTrue with
        | none => rw [hc] at hvc; cases hvc
        | some ref =>
          rw [hc] at hent; simp only [Bool.and_eq_true] at hent
          have := gate0_ctrl_elim hmin hpos huse hctrl
            (by rw [restrictFn_evalCNF]; exact cnfNonConst_sound hent.1.1.2.1)
            (by rw [restrictFn_evalCNF]; exact checkChildRef_sound hinv hent.1.1.2.2)
          omega
    have hfo2_kill : ∀ (vk : VarKill) (hvk : vk ∈ kills) (u : Nat) (a : Bool),
        vk.var ≠ u → (C.gate 0).usesWire (.var vk.var) → (C.gate 0).usesWire (.var u) →
        (C.gate 0).ctrlOfWire (.var vk.var) = a → 2 ≤ fanout C (.var vk.var) →
        varHasFo2 vk a = true → False := by
      intro vk hvk u a hne hux huy hctrl hfo2 hvf
      have hent := hvk_all vk hvk; simp only [checkVarKillEntry, Bool.and_eq_true] at hent
      cases a
      · simp only [varHasFo2, Bool.false_eq_true, ite_false] at hvf
        cases hfk : vk.fo2CtrlFalse with
        | none => rw [hfk] at hvf; cases hvf
        | some fk =>
          rw [hfk] at hent
          exact checkFo2Kill_sound hinv hmin hsz hpos hne hux huy hctrl hfo2 hent.1.2
      · simp only [varHasFo2, ite_true] at hvf
        cases hfk : vk.fo2CtrlTrue with
        | none => rw [hfk] at hvf; cases hvf
        | some fk =>
          rw [hfk] at hent
          exact checkFo2Kill_sound hinv hmin hsz hpos hne hux huy hctrl hfo2 hent.2
    have hkill_pair : ∀ (vx vy : VarKill), vx ∈ kills → vy ∈ kills → vx.var < vy.var →
        (C.gate 0).usesWire (.var vx.var) → (C.gate 0).usesWire (.var vy.var) → False := by
      intro vx vy hvx hvy hlt hux huy
      have hxy : vx.var ≠ vy.var := Nat.ne_of_lt hlt
      let a := (C.gate 0).ctrlOfWire (.var vx.var)
      let b := (C.gate 0).ctrlOfWire (.var vy.var)
      have hq := hquads vx hvx vy hvy; simp only [hlt, ite_true, Bool.and_eq_true] at hq
      have hqab : checkFGQuad nd.cnf vx vy a b = true := by
        cases ha : a <;> cases hb : b
        · exact hq.1.1.1
        · exact hq.1.1.2
        · exact hq.1.2
        · exact hq.2
      simp only [checkFGQuad, Bool.or_eq_true, Bool.and_eq_true] at hqab
      rcases hqab with (hcx | hcy) | ⟨⟨hfx, hfy⟩, hp2⟩
      · exact hctrl_kill vx hvx a hux rfl hcx
      · exact hctrl_kill vy hvy b huy rfl hcy
      · have hfo := lemma_P2_quad hmin hpos hxy hux huy rfl rfl (cnfP2Neq_sound hp2)
        rcases hfo with hfo_x | hfo_y
        · exact hfo2_kill vx hvx vy.var a hxy hux huy rfl hfo_x hfx
        · exact hfo2_kill vy hvy vx.var b (Ne.symm hxy) huy hux rfl hfo_y hfy
    have hlt_or : vp.var < vq.var ∨ vq.var < vp.var := by rw [hvp_eq, hvq_eq]; omega
    rcases hlt_or with hlt | hgt
    · exact hkill_pair vp vq hvp_in hvq_in hlt (by rw [hvp_eq]; exact Or.inl hlp) (by rw [hvq_eq]; exact Or.inr hrq)
    · exact hkill_pair vq vp hvq_in hvp_in hgt (by rw [hvq_eq]; exact Or.inr hrq) (by rw [hvp_eq]; exact Or.inl hlp)

def checkDagNodesAux (verified : List (CNF × Nat)) : List DagNode → Option (List (CNF × Nat))
  | [] => some verified
  | nd :: rest =>
    if checkDagNode verified nd then
      checkDagNodesAux (verified ++ [(nd.cnf, nd.need)]) rest
    else none

theorem checkDagNodesAux_sound :
    ∀ (rem : List DagNode) (verified final : List (CNF × Nat)),
      (∀ (i : Nat) (h : i < verified.length), FcLB (evalCNF verified[i].1) verified[i].2) →
      checkDagNodesAux verified rem = some final →
      ∀ (i : Nat) (h : i < final.length), FcLB (evalCNF final[i].1) final[i].2 := by
  intro rem; induction rem with
  | nil =>
    intro verified final hinv h; simp only [checkDagNodesAux] at h
    rcases Option.some.inj h with rfl; exact hinv
  | cons nd rest ih =>
    intro verified final hinv h; simp only [checkDagNodesAux] at h
    cases hchk : checkDagNode verified nd
    · rw [hchk] at h; simp at h
    · rw [hchk] at h; simp only [ite_true] at h
      have hnd_lb := checkDagNode_sound hinv hchk
      refine ih (verified ++ [(nd.cnf, nd.need)]) final ?_ h
      intro i hi
      by_cases hlt : i < verified.length
      · have heq : (verified ++ [(nd.cnf, nd.need)])[i] = verified[i] := List.getElem_append_left hlt
        rw [heq]; exact hinv i hlt
      · simp only [List.length_append, List.length_cons, List.length_nil] at hi
        have hieq : i = verified.length := by omega
        subst hieq
        have heq : (verified ++ [(nd.cnf, nd.need)])[verified.length] = (nd.cnf, nd.need) := by
          simp
        rw [heq]; exact hnd_lb

def checkDagCert (cert : DagCert) : Bool :=
  match checkDagNodesAux [] cert.nodes with
  | none => false
  | some verified =>
    match verified.getLast? with
    | none => false
    | some (rCNF, rNeed) => Nat.ble cert.target rNeed && cnfEquiv cert.root rCNF

/-- **Master Soundness Theorem for Symmetry-Quotiented Compressed DAG Certificates:**
    Any certificate accepted by `checkDagCert` proves `FcLB (evalCNF cert.root) cert.target`
    using ONLY Lean 4's trusted kernel! -/
theorem checkDagCert_sound {cert : DagCert} (h : checkDagCert cert = true) :
    FcLB (evalCNF cert.root) cert.target := by
  unfold checkDagCert at h
  cases hrun : checkDagNodesAux [] cert.nodes with
  | none => rw [hrun] at h; cases h
  | some verified =>
    rw [hrun] at h
    have hall := checkDagNodesAux_sound cert.nodes [] verified (fun _ hi => absurd hi (Nat.not_lt_zero _)) hrun
    cases hlast : verified.getLast? with
    | none => simp only [hlast] at h; cases h
    | some pair =>
      simp only [hlast] at h; rcases pair with ⟨rCNF, rNeed⟩
      simp only [Bool.and_eq_true] at h
      have hne : verified ≠ [] := by intro he; rw [he] at hlast; simp at hlast
      have hpos : 0 < verified.length := by cases verified with | nil => exact (hne rfl).elim | cons _ _ => simp
      have hidx : verified.length - 1 < verified.length := by omega
      have hlast_eq : verified[verified.length - 1] = (rCNF, rNeed) := by
        rw [List.getLast?_eq_getElem?] at hlast
        rw [List.getElem?_eq_getElem hidx] at hlast
        exact Option.some.inj hlast
      have hlb_r : FcLB (evalCNF rCNF) rNeed := by
        have := hall (verified.length - 1) hidx; rw [hlast_eq] at this; exact this
      exact fcLB_of_cnfEquiv h.2 (fcLB_mono hlb_r (Nat.le_of_ble_eq_true h.1))

/-! ============================================================================
    PART 5: FINITE RAMSEY & SCHUR COMBINATORICS VERIFIER (PROVEN SOUND)
    ============================================================================ -/

def IsMonoClique (n : Nat) (c : Fin n → Fin n → Bool) (color : Bool) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = color

def RamseyHolds (n s t : Nat) : Prop :=
  ∀ c : Fin n → Fin n → Bool, (∀ i j, c i j = c j i) →
    (∃ S : List (Fin n), S.length = s ∧ IsMonoClique n c true S) ∨
    (∃ S : List (Fin n), S.length = t ∧ IsMonoClique n c false S)

def matGet (mat : List (List Bool)) (i j : Nat) : Bool :=
  (mat.getD i []).getD j false

def checkMatSym (n : Nat) (mat : List (List Bool)) : Bool :=
  (mat.length == n) &&
  mat.all (fun row => row.length == n) &&
  (List.range n).all (fun i => (List.range n).all (fun j => matGet mat i j == matGet mat j i))

def hasMonoCliqueAux (n : Nat) (mat : List (List Bool)) (color : Bool) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k + 1, start, chosen =>
    (List.range (n - start)).any (fun d =>
      let v := start + d
      chosen.all (fun u => matGet mat u v == color) &&
      hasMonoCliqueAux n mat color k (v + 1) (v :: chosen))

def checkRamseyWitness (n s t : Nat) (mat : List (List Bool)) : Bool :=
  checkMatSym n mat &&
  !hasMonoCliqueAux n mat true s 0 [] &&
  !hasMonoCliqueAux n mat false t 0 []

def sortNatInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: rest => if x ≤ y then x :: y :: rest else y :: sortNatInsert x rest

def sortNat : List Nat → List Nat
  | [] => []
  | x :: rest => sortNatInsert x (sortNat rest)

theorem sortNatInsert_mem (x : Nat) (xs : List Nat) (z : Nat) :
    z ∈ sortNatInsert x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [sortNatInsert]
  | cons y rest ih =>
    simp only [sortNatInsert]; split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | hr; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr),
             fun h => by rcases h with rfl | rfl | hr; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hr)⟩

theorem sortNat_mem (xs : List Nat) (z : Nat) : z ∈ sortNat xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x rest ih => simp only [sortNat, sortNatInsert_mem, List.mem_cons, ih]

theorem sortNatInsert_len (x : Nat) (xs : List Nat) : (sortNatInsert x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y rest ih => simp only [sortNatInsert]; split <;> simp [ih]

theorem sortNat_len (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sortNat, sortNatInsert_len, ih]

theorem sortNatInsert_pairwise_lt {x : Nat} {xs : List Nat}
    (hp : xs.Pairwise (· < ·)) (hnot : x ∉ xs) :
    (sortNatInsert x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortNatInsert]
  | cons y rest ih =>
    rw [List.pairwise_cons] at hp
    have hxy : x ≠ y := fun e => hnot (e ▸ List.mem_cons_self ..)
    have hnr : x ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
    simp only [sortNatInsert]
    by_cases hle : x ≤ y
    · simp only [hle, ite_true]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · omega
      · exact Nat.lt_trans (by omega) (hp.1 z hzr)
    · simp only [hle, ite_false]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hp.2 hnr⟩
      rcases (sortNatInsert_mem x rest z).mp hz with rfl | hzr
      · omega
      · exact hp.1 z hzr

theorem sortNat_pairwise_lt {xs : List Nat} (hnd : xs.Nodup) : (sortNat xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortNat]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    exact sortNatInsert_pairwise_lt (ih hnd.2) (by rw [sortNat_mem]; exact hnd.1)

theorem hasMonoCliqueAux_complete {n : Nat} {mat : List (List Bool)} {color : Bool} :
    ∀ (k start : Nat) (chosen rem : List Nat),
      rem.length = k →
      rem.Pairwise (· < ·) →
      (∀ v ∈ rem, start ≤ v ∧ v < n) →
      (∀ u ∈ chosen, ∀ v ∈ rem, matGet mat u v = color) →
      (∀ u ∈ rem, ∀ v ∈ rem, u < v → matGet mat u v = color) →
      hasMonoCliqueAux n mat color k start chosen = true := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro start chosen rem hlen hpw hbd hch hrem
    cases rem with
    | nil => simp at hlen
    | cons v rest =>
      rw [List.pairwise_cons] at hpw
      have hv_bd := hbd v (List.mem_cons_self ..)
      simp only [hasMonoCliqueAux, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
      refine ⟨v - start, by omega, ?_, ?_⟩
      · intro u hu; have hveq : start + (v - start) = v := by omega
        rw [hveq]; exact hch u hu v (List.mem_cons_self ..)
      · have hveq : start + (v - start) = v := by omega
        rw [hveq]
        refine ih (v + 1) (v :: chosen) rest (by simp at hlen; exact hlen) hpw.2 ?_ ?_ ?_
        · intro w hw; have hw_bd := hbd w (List.mem_cons_of_mem _ hw); have hvw := hpw.1 w hw; exact ⟨by omega, hw_bd.2⟩
        · intro u hu w hw
          rcases List.mem_cons.mp hu with rfl | huc
          · exact hrem u (List.mem_cons_self ..) w (List.mem_cons_of_mem _ hw) (hpw.1 w hw)
          · exact hch u huc w (List.mem_cons_of_mem _ hw)
        · intro u hu w hw huw
          exact hrem u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw) huw

/-- **Soundness of Finite Ramsey Lower-Bound Witness Checker:**
    `checkRamseyWitness n s t mat = true → ¬ RamseyHolds n s t` (proves `R(s, t) > n`)! -/
theorem ramsey_lb_of_check {n s t : Nat} {mat : List (List Bool)}
    (h : checkRamseyWitness n s t mat = true) : ¬ RamseyHolds n s t := by
  simp only [checkRamseyWitness, checkMatSym, Bool.and_eq_true, Bool.not_eq_true',
             List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨_, _⟩, hsym⟩, hnoRed⟩, hnoBlue⟩
  intro hram
  let c : Fin n → Fin n → Bool := fun i j => matGet mat i.val j.val
  have hcsym : ∀ i j, c i j = c j i := fun i j => hsym i.val i.isLt j.val j.isLt
  have hcontra : ∀ (k : Nat) (col : Bool) (S : List (Fin n)),
      S.length = k → IsMonoClique n c col S → hasMonoCliqueAux n mat col k 0 [] = false → False := by
    intro k col S hlen hcl hfalse
    let ns := S.map Fin.val
    have hns_nd : ns.Nodup := by
      have haux : ∀ L : List (Fin n), L.Nodup → (L.map Fin.val).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm with ⟨b, hbr, hba⟩
          exact hnd.1 (Fin.ext hba.symm ▸ hbr)
      exact haux S hcl.1
    let rem := sortNat ns
    have htrue : hasMonoCliqueAux n mat col k 0 [] = true := by
      refine hasMonoCliqueAux_complete k 0 [] rem (by rw [sortNat_len]; simp [ns, hlen]) (sortNat_pairwise_lt hns_nd) ?_ (fun _ h => nomatch h) ?_
      · intro v hv
        rcases List.mem_map.mp ((sortNat_mem ns v).mp hv) with ⟨x, _, rfl⟩
        exact ⟨Nat.zero_le _, x.isLt⟩
      · intro u hu v hv huv
        rcases List.mem_map.mp ((sortNat_mem ns u).mp hu) with ⟨x, hxs, rfl⟩
        rcases List.mem_map.mp ((sortNat_mem ns v).mp hv) with ⟨y, hys, rfl⟩
        exact hcl.2 x hxs y hys (fun e => Nat.ne_of_lt huv (congrArg Fin.val e))
    rw [htrue] at hfalse; cases hfalse
  rcases hram c hcsym with ⟨S, hlen, hcl⟩ | ⟨S, hlen, hcl⟩
  · exact hcontra s true S hlen hcl hnoRed
  · exact hcontra t false S hlen hcl hnoBlue

/-- **Universal Ramsey Upper Bound `R(3, 3) ≤ 6`:**
    Every symmetric 2-coloring of `K_6` contains a monochromatic triangle! -/
theorem ramsey_3_3_le_6 : RamseyHolds 6 3 3 := by
  intro c hsym
  have htri : ∀ (col : Bool) (i j k : Fin 6),
      i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → i ≠ k → j ≠ k →
      c 0 i = col → c 0 j = col → c 0 k = col →
      (∃ S : List (Fin 6), S.length = 3 ∧ IsMonoClique 6 c true S) ∨
      (∃ S : List (Fin 6), S.length = 3 ∧ IsMonoClique 6 c false S) := by
    intro col i j k hi0 hj0 hk0 hij hik hjk hci hcj hck
    have mkTri : ∀ (a b d : Fin 6) (cl : Bool), a ≠ b → a ≠ d → b ≠ d →
        c a b = cl → c a d = cl → c b d = cl →
        (∃ S : List (Fin 6), S.length = 3 ∧ IsMonoClique 6 c true S) ∨
        (∃ S : List (Fin 6), S.length = 3 ∧ IsMonoClique 6 c false S) := by
      intro a b d cl hab had hbd h1 h2 h3
      have hcl : IsMonoClique 6 c cl [a, b, d] := by
        refine ⟨by simp [hab, had, hbd], fun u hu v hv huv => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact h1
        · exact h2
        · rw [hsym]; exact h1
        · exact (huv rfl).elim
        · exact h3
        · rw [hsym]; exact h2
        · rw [hsym]; exact h3
        · exact (huv rfl).elim
      cases cl
      · exact Or.inr ⟨[a, b, d], rfl, hcl⟩
      · exact Or.inl ⟨[a, b, d], rfl, hcl⟩
    by_cases h1 : c i j = col
    · exact mkTri 0 i j col (Ne.symm hi0) (Ne.symm hj0) hij hci hcj h1
    · by_cases h2 : c i k = col
      · exact mkTri 0 i k col (Ne.symm hi0) (Ne.symm hk0) hik hci hck h2
      · by_cases h3 : c j k = col
        · exact mkTri 0 j k col (Ne.symm hj0) (Ne.symm hk0) hjk hcj hck h3
        · have h1' : c i j = !col := by cases hv : c i j <;> cases col <;> simp_all
          have h2' : c i k = !col := by cases hv : c i k <;> cases col <;> simp_all
          have h3' : c j k = !col := by cases hv : c j k <;> cases col <;> simp_all
          exact mkTri i j k (!col) hij hik hjk h1' h2' h3'
  cases h1 : c 0 1 <;> cases h2 : c 0 2 <;> cases h3 : c 0 3 <;> cases h4 : c 0 4 <;> cases h5 : c 0 5
  · exact htri false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri false 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri false 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4
  · exact htri false 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4
  · exact htri false 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h5
  · exact htri true  3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4 h5
  · exact htri false 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4
  · exact htri false 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4
  · exact htri false 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h5
  · exact htri true  2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h4 h5
  · exact htri false 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h4 h5
  · exact htri true  2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h5
  · exact htri true  2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4
  · exact htri true  2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4
  · exact htri false 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4
  · exact htri false 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h4
  · exact htri false 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3 h5
  · exact htri true  1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h4 h5
  · exact htri false 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2 h4 h5
  · exact htri true  1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h5
  · exact htri true  1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4
  · exact htri true  1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h3 h4
  · exact htri false 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4 h5
  · exact htri true  1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h5
  · exact htri true  1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4
  · exact htri true  1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4
  · exact htri true  1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri true  1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri true  1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  · exact htri true  1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3

/-- `SchurHolds n k`: every `k`-coloring of `{1, ..., n}` (0-indexed as `Fin n`) contains
    a monochromatic Schur triple `x + y = z` (`(a + 1) + (b + 1) = (a + b + 1) + 1`). -/
def SchurHolds (n k : Nat) : Prop :=
  ∀ c : Fin n → Fin k,
    ∃ (a b : Nat) (ha : a < n) (hb : b < n) (hab : a + b + 1 < n),
      c ⟨a, ha⟩ = c ⟨b, hb⟩ ∧ c ⟨a, ha⟩ = c ⟨a + b + 1, hab⟩

def checkSchurWitness (n k : Nat) (w : List Nat) : Bool :=
  (w.length == n) &&
  w.all (fun col => decide (col < k)) &&
  (List.range n).all (fun a =>
    (List.range n).all (fun b =>
      if a + b + 1 < n then
        !(w.getD a 0 == w.getD b 0 && w.getD a 0 == w.getD (a + b + 1) 0)
      else true))

/-- **Soundness of Finite Schur Lower-Bound Witness Checker:**
    `checkSchurWitness n k w = true → ¬ SchurHolds n k` (proves `S(k) ≥ n`)! -/
theorem schur_lb_of_check {n k : Nat} {w : List Nat}
    (h : checkSchurWitness n k w = true) : ¬ SchurHolds n k := by
  simp only [checkSchurWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
             decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨hlen, hcol⟩, hno⟩
  intro hsch
  have hlt_all : ∀ i (hi : i < n), w.getD i 0 < k := by
    intro i hi
    have hi' : i < w.length := by omega
    have heq : w.getD i 0 = w[i] := by simp [List.getD, hi']
    rw [heq]; exact hcol w[i] (List.getElem_mem hi')
  let c : Fin n → Fin k := fun i => ⟨w.getD i.val 0, hlt_all i.val i.isLt⟩
  rcases hsch c with ⟨a, b, ha, hb, hab, h1, h2⟩
  have hchk := hno a ha b hb
  simp only [hab, ite_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hchk
  have hv1 : w.getD a 0 = w.getD b 0 := congrArg Fin.val h1
  have hv2 : w.getD a 0 = w.getD (a + b + 1) 0 := congrArg Fin.val h2
  rcases hchk with hn1 | hn2
  · exact hn1 hv1
  · exact hn2 hv2

/-- **Universal Schur Upper Bound `S(2) < 5` (so `S(2) ≤ 4`):**
    Every 2-coloring of `{1, 2, 3, 4, 5}` contains a monochromatic `x + y = z`! -/
theorem schur_2_holds_5 : SchurHolds 5 2 := by
  intro c
  by_cases h01 : c 0 = c 1
  · exact ⟨0, 0, by omega, by omega, by omega, rfl, h01⟩
  · by_cases h13 : c 1 = c 3
    · exact ⟨1, 1, by omega, by omega, by omega, rfl, h13⟩
    · have h03 : c 0 = c 3 := by
        have hv0 := (c 0).isLt; have hv1 := (c 1).isLt; have hv3 := (c 3).isLt
        apply Fin.ext
        have hn01 : (c 0).val ≠ (c 1).val := fun e => h01 (Fin.ext e)
        have hn13 : (c 1).val ≠ (c 3).val := fun e => h13 (Fin.ext e)
        omega
      by_cases h02 : c 0 = c 2
      · exact ⟨0, 2, by omega, by omega, by omega, h02, h03⟩
      · have h12 : c 1 = c 2 := by
          have hv0 := (c 0).isLt; have hv1 := (c 1).isLt; have hv2 := (c 2).isLt
          apply Fin.ext
          have hn01 : (c 0).val ≠ (c 1).val := fun e => h01 (Fin.ext e)
          have hn02 : (c 0).val ≠ (c 2).val := fun e => h02 (Fin.ext e)
          omega
        by_cases h04 : c 0 = c 4
        · exact ⟨0, 3, by omega, by omega, by omega, h03, h04⟩
        · have h14 : c 1 = c 4 := by
            have hv0 := (c 0).isLt; have hv1 := (c 1).isLt; have hv4 := (c 4).isLt
            apply Fin.ext
            have hn01 : (c 0).val ≠ (c 1).val := fun e => h01 (Fin.ext e)
            have hn04 : (c 0).val ≠ (c 4).val := fun e => h04 (Fin.ext e)
            omega
          exact ⟨1, 2, by omega, by omega, by omega, h12, h14⟩

/-! ### Theorem 5B (`+2` Amplification Metatheorem via `LEMMA_P2` + `LEMMA_P4`) -/

/-- **`THM_5B` (`+2` Amplification Metatheorem, Full `FC`):**
    If every edge deletion gives `B(f|_{e_j=0}) ≥ N - 2`, and every switch `u` gives
    `B(f|_{x_u=0}) ≥ N - 3` (from `COVER(G)`) and `B(f|_{x_u=1}) ≥ N - 4` (from `G - u`),
    then `FcLB (protectedFn G) N`! -/
theorem theorem_5B_amplification {G : FinGraph} {N : Nat}
    (hall_vars : allVarsIn (protectedCNF G) (List.range (G.n + G.edges.length)) = true)
    (hno3 : checkNoCherryPairs (protectedCNF G) (List.range (G.n + G.edges.length)) = true)
    (hess0 : DependsOn (protectedFn G) 0) (hess1 : DependsOn (protectedFn G) 1)
    (hnc : ∀ x < G.n + G.edges.length, ∀ b : Bool, NonConst (restrictFn (protectedFn G) x b))
    (hedge : ∀ j < G.edges.length, FcLB (restrictFn (protectedFn G) (G.n + j) false) (N - 2))
    (hswitch_0 : ∀ u < G.n, FcLB (restrictFn (protectedFn G) u false) (N - 3))
    (hswitch_1 : ∀ u < G.n, FcLB (restrictFn (protectedFn G) u true) (N - 4)) :
    FcLB (protectedFn G) N := by
  apply Classical.byContradiction; intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := size_pos_of_two_ess hmin (by decide) hess0 hess1
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hp_lt : p < G.n + G.edges.length :=
    List.mem_range.mp (dependsOn_mem_of_allVarsIn hall_vars (min_var_in_gate_essential hmin hpos (Or.inl hlp)))
  have hq_lt : q < G.n + G.edges.length :=
    List.mem_range.mp (dependsOn_mem_of_allVarsIn hall_vars (min_var_in_gate_essential hmin hpos (Or.inr hrq)))
  have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq)
    (checkNoCherryPairs_sound hno3 p (List.mem_range.mpr hp_lt) q (List.mem_range.mpr hq_lt) hpq)
  have hkill : ∀ x y : Nat, x ≠ y → x < G.n + G.edges.length →
      (C.gate 0).usesWire (.var x) → (C.gate 0).usesWire (.var y) → 2 ≤ fanout C (.var x) → False := by
    intro x y hxy hx_lt hux huy hfo2
    by_cases hxn : x < G.n
    · exact lemma_P4_both hmin hsz hpos hxy hux huy hfo2
        (hnc x hx_lt false) (hnc x hx_lt true) (Or.inl ⟨hswitch_0 x hxn, hswitch_1 x hxn⟩)
    · have hj : x - G.n < G.edges.length := by omega
      have hxj : G.n + (x - G.n) = x := by omega
      have hlb := hedge (x - G.n) hj; rw [hxj] at hlb
      exact no_fo2_of_restrict_N_sub_2 hmin hsz (hnc x hx_lt false) hlb hfo2
  rcases hfo with hfop | hfoq
  · exact hkill p q hpq hp_lt (Or.inl hlp) (Or.inr hrq) hfop
  · exact hkill q p (Ne.symm hpq) hq_lt (Or.inr hrq) (Or.inl hlp) hfoq

/-! ### Self-Tests for Historical Defect Refutations (from `docs/AUDIT_REPORT.md`) -/

def graph_K2_residual : FinGraph := mkFinGraph 2 [(0, 1)] rfl
def graph_K34_ref : FinGraph := mkFinGraph 7 [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)] rfl
def graph_K24_ref : FinGraph := mkFinGraph 6 [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)] rfl

/-- Historical Defect 1 (`K24_p >= 18` vs `Phi(K_{2,4}) = 19`): fails Theorem 5B (`4 + 18 = 22 < 23 = 27 - 4`). -/
theorem defect1_k24_phi_eq_19 : graph_K24_ref.phi = 19 := rfl
theorem defect1_k34_thm5b_rejects_18 : checkThm5BVertexBound graph_K34_ref 0 18 = false := rfl
theorem defect1_k34_thm5b_accepts_19 : checkThm5BVertexBound graph_K34_ref 0 19 = true := rfl

/-- Historical Defect 3 (Two-Hub Triangle invalid pin on residual `K_2`):
    `isValidPinnedSet K2 [0] = false` and explicit 0-gate circuit gives `MonUB (pinnedFn K2 [0]) 0 < 1`. -/
theorem defect3_k2_invalid_pin : isValidPinnedSet graph_K2_residual [0] = false := rfl
theorem defect3_k2_pinned_ub_zero : MonUB (pinnedFn graph_K2_residual [0]) 0 := by
  have hcnf : pinnedCNF graph_K2_residual [0] = [[2], [1, 2]] := rfl
  refine monUB_eq (monUB_var 2) (fun env => ?_)
  unfold pinnedFn; rw [hcnf]; simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil]
  cases env 2 <;> cases env 1 <;> rfl

end GateKernel
