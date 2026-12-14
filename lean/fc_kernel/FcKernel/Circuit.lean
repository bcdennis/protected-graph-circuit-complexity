/-
  FcKernel/Circuit.lean
  Formalization of Free-Complement De Morgan (FC / U_2), Counted De Morgan (C),
  and Monotone (B_mon) Boolean circuits over an arbitrary variable type α.
  Zero sorry, zero extra axioms.
-/

namespace FcKernel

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

def IsConst {α : Type} (f : BoolFn α) : Prop :=
  ∃ b : Bool, ∀ env, f env = b

def NonConst {α : Type} (f : BoolFn α) : Prop :=
  ∃ env₁ env₂, f env₁ ≠ f env₂

theorem update_same {α : Type} [DecidableEq α] (env : α → Bool) (x : α) (b : Bool) :
    update env x b x = b := by
  simp [update]

theorem update_other {α : Type} [DecidableEq α] (env : α → Bool) {x y : α} (h : y ≠ x) (b : Bool) :
    update env x b y = env y := by
  simp [update, h]

theorem update_idem {α : Type} [DecidableEq α] (env : α → Bool) (x : α) (b₁ b₂ : Bool) :
    update (update env x b₁) x b₂ = update env x b₂ := by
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

theorem update_self {α : Type} [DecidableEq α] (env : α → Bool) (x : α) :
    update env x (env x) = env := by
  funext y
  by_cases h : y = x <;> simp [update, h]

theorem restrictFn_comm {α : Type} [DecidableEq α] (f : BoolFn α) {x y : α} (h : x ≠ y) (a b : Bool) :
    restrictFn (restrictFn f x a) y b = restrictFn (restrictFn f y b) x a := by
  funext env
  simp only [restrictFn, update_comm env h]

theorem dependsOn_nonConst {α : Type} [DecidableEq α] {f : BoolFn α} {x : α}
    (h : DependsOn f x) : NonConst f := by
  rcases h with ⟨env, hne⟩
  exact ⟨update env x false, update env x true, hne⟩

theorem nonConst_iff_not_isConst {α : Type} {f : BoolFn α} :
    NonConst f ↔ ¬ IsConst f := by
  constructor
  · rintro ⟨e1, e2, hne⟩ ⟨b, hb⟩
    exact hne (by rw [hb e1, hb e2])
  · intro h
    apply Classical.byContradiction
    intro h0
    apply h
    have e0 : α → Bool := fun _ => false
    refine ⟨f e0, fun e => ?_⟩
    exact Classical.byContradiction fun hne => h0 ⟨e, e0, hne⟩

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

/-- Well-ordering on `Nat` (pure Lean 4, no Mathlib needed). -/
theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      exact Classical.byContradiction fun hgt =>
        hlt ⟨k, Nat.lt_of_not_le hgt, hk⟩

/-! ### Circuit Definitions -/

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

def Lit.flip {α : Type} (l : Lit α) (neg : Bool) : Lit α :=
  ⟨l.wire, xor l.neg neg⟩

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

theorem GateOp.eval_nonctrl_left (op : GateOp) (b : Bool) :
    op.eval (!op.ctrlVal) b = b := by
  cases op <;> cases b <;> rfl

theorem GateOp.eval_nonctrl_right (op : GateOp) (a : Bool) :
    op.eval a (!op.ctrlVal) = a := by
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

instance {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Decidable (g.usesWire w) :=
  inferInstanceAs (Decidable (g.lhs.wire = w ∨ g.rhs.wire = w))

/-- Controlling value of literal `l` as an input to gate with operator `op`. -/
def ctrlOfLit {α : Type} (op : GateOp) (l : Lit α) : Bool :=
  xor op.ctrlVal l.neg

theorem evalLit_ctrlOfLit {α : Type} (op : GateOp) (l : Lit α) :
    xor (ctrlOfLit op l) l.neg = op.ctrlVal := by
  unfold ctrlOfLit
  cases op <;> cases l.neg <;> rfl

theorem evalLit_nonCtrlOfLit {α : Type} (op : GateOp) (l : Lit α) :
    xor (!(ctrlOfLit op l)) l.neg = !op.ctrlVal := by
  unfold ctrlOfLit
  cases op <;> cases l.neg <;> rfl

/-- Free-complement De Morgan circuit (FC / U_2 basis):
    `size` topologically ordered 2-input AND/OR gates with free input/output negations. -/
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
       | .gate j => if _h : j < i then C.evalGate env j else false) = C.evalWire env w := by
    intro w hlt
    cases w with
    | const b => rfl
    | var x => rfl
    | gate j =>
      have hj : j < i := hlt
      simp [hj, Circuit.evalWire]
  simp only [Circuit.evalLit]
  rw [haux _ hl, haux _ hr]

/-! ### Complexity Predicates & Counted De Morgan Basis C -/

/-- `FcLB f n` means every well-formed FC (U_2) circuit computing `f` has at least `n` gates. -/
def FcLB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ C : Circuit α, C.WellFormed → C.eval = f → n ≤ C.size

def FcUB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∃ C : Circuit α, C.WellFormed ∧ C.eval = f ∧ C.size ≤ n

def MonUB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size ≤ n

/-- Counted De Morgan basis `C`: every gate is 2-input AND, 2-input OR, or 1-input NOT,
    each costing 1 gate (no free negations). -/
inductive DMGate (α : Type) where
  | and (l r : Wire α)
  | or  (l r : Wire α)
  | not (w : Wire α)
deriving DecidableEq, Repr

structure DMCircuit (α : Type) where
  size : Nat
  gate : Nat → DMGate α
  out  : Wire α

def DMGate.lt {α : Type} : DMGate α → Nat → Prop
  | .and l r, n => l.lt n ∧ r.lt n
  | .or  l r, n => l.lt n ∧ r.lt n
  | .not w,   n => w.lt n

def DMCircuit.WellFormed {α : Type} (D : DMCircuit α) : Prop :=
  (∀ i < D.size, (D.gate i).lt i) ∧ D.out.lt D.size

def DMCircuit.evalGate {α : Type} (D : DMCircuit α) (env : α → Bool) (i : Nat) : Bool :=
  match D.gate i with
  | .and l r =>
    (match l with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGate env j else false) &&
    (match r with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGate env j else false)
  | .or  l r =>
    (match l with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGate env j else false) ||
    (match r with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGate env j else false)
  | .not w   =>
    !(match w with | .const b => b | .var x => env x | .gate j => if _h : j < i then D.evalGate env j else false)
termination_by i

def DMCircuit.evalWire {α : Type} (D : DMCircuit α) (env : α → Bool) : Wire α → Bool
  | .const b => b
  | .var x => env x
  | .gate j => D.evalGate env j

def DMCircuit.eval {α : Type} (D : DMCircuit α) : BoolFn α :=
  fun env => D.evalWire env D.out

theorem DMCircuit.evalGate_eq {α : Type} {D : DMCircuit α} (hwf : D.WellFormed)
    (env : α → Bool) {i : Nat} (hi : i < D.size) :
    D.evalGate env i =
      match D.gate i with
      | .and l r => D.evalWire env l && D.evalWire env r
      | .or  l r => D.evalWire env l || D.evalWire env r
      | .not w   => !(D.evalWire env w) := by
  rw [DMCircuit.evalGate]
  have hlt := hwf.1 i hi
  have haux : ∀ (w : Wire α), w.lt i →
      (match w with
       | .const b => b
       | .var x => env x
       | .gate j => if _h : j < i then D.evalGate env j else false) = D.evalWire env w := by
    intro w hw
    cases w with
    | const b => rfl
    | var x => rfl
    | gate j =>
      have hj : j < i := hw
      simp [hj, DMCircuit.evalWire]
  cases hg : D.gate i <;> rw [hg] at hlt
  · simp only [haux _ hlt.1, haux _ hlt.2]
  · simp only [haux _ hlt.1, haux _ hlt.2]
  · simp only [haux _ hlt]

def DmLB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ D : DMCircuit α, D.WellFormed → D.eval = f → n ≤ D.size

def DmUB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∃ D : DMCircuit α, D.WellFormed ∧ D.eval = f ∧ D.size ≤ n

/-- Exact simultaneous complexity `B(f) = C(f) = B_mon(f) = n`. -/
def ExactComplexity {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  FcLB f n ∧ FcUB f n ∧ DmLB f n ∧ DmUB f n ∧ MonUB f n

theorem monUB_implies_fcUB {α : Type} {f : BoolFn α} {n : Nat} (h : MonUB f n) : FcUB f n := by
  rcases h with ⟨C, hwf, _, hev, hsz⟩
  exact ⟨C, hwf, hev, hsz⟩

theorem monUB_implies_dmUB {α : Type} {f : BoolFn α} {n : Nat} (h : MonUB f n) : DmUB f n := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩
  let D : DMCircuit α := {
    size := C.size
    gate := fun i =>
      let g := C.gate i
      match g.op with
      | .and => .and g.lhs.wire g.rhs.wire
      | .or  => .or  g.lhs.wire g.rhs.wire
    out := C.out.wire
  }
  have hDwf : D.WellFormed := by
    refine ⟨fun i hi => ?_, hwf.2⟩
    have ⟨hl, hr⟩ := hwf.1 i hi
    show (match (C.gate i).op with
      | .and => DMGate.and (C.gate i).lhs.wire (C.gate i).rhs.wire
      | .or  => DMGate.or  (C.gate i).lhs.wire (C.gate i).rhs.wire).lt i
    cases (C.gate i).op <;> exact ⟨hl, hr⟩
  have hDgate : ∀ env i, i < C.size → D.evalGate env i = C.evalGate env i := by
    intro env i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rw [DMCircuit.evalGate_eq hDwf env hi, Circuit.evalGate_eq hwf env hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have ⟨hln, hrn⟩ := hmon.1 i hi
      have hW : ∀ (w : Wire α), w.lt i → D.evalWire env w = C.evalWire env w := by
        intro w hw
        cases w with
        | const b => rfl
        | var x => rfl
        | gate j => exact ih j hw (Nat.lt_trans hw hi)
      have hDg : D.gate i = match (C.gate i).op with
        | .and => .and (C.gate i).lhs.wire (C.gate i).rhs.wire
        | .or  => .or  (C.gate i).lhs.wire (C.gate i).rhs.wire := rfl
      rw [hDg]
      simp only [Circuit.evalLit, hln, hrn, Bool.xor_false]
      cases hop : (C.gate i).op <;> simp [GateOp.eval, hW _ hl, hW _ hr]
  have hDev : D.eval = f := by
    funext env
    rw [← hev]
    simp only [DMCircuit.eval, Circuit.eval, Circuit.evalLit, hmon.2, Bool.xor_false]
    have hDo : D.out = C.out.wire := rfl
    rw [hDo]
    have hwf2 := hwf.2
    cases hw : C.out.wire with
    | const b => rfl
    | var x => rfl
    | gate j =>
      rw [hw] at hwf2
      exact hDgate env j hwf2
  exact ⟨D, hDwf, hDev, hsz⟩

theorem fcLB_implies_dmLB {α : Type} {f : BoolFn α} {n : Nat} (h : FcLB f n) : DmLB f n := by
  intro D hDwf hDev
  let C : Circuit α := {
    size := D.size
    gate := fun i =>
      match D.gate i with
      | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
      | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
      | .not w   => ⟨.and, ⟨w, true⟩,  ⟨w, true⟩⟩
    out := ⟨D.out, false⟩
  }
  have hCwf : C.WellFormed := by
    refine ⟨fun i hi => ?_, hDwf.2⟩
    have hlt := hDwf.1 i hi
    show (match D.gate i with
      | .and l r => Gate.mk .and ⟨l, false⟩ ⟨r, false⟩
      | .or  l r => Gate.mk .or  ⟨l, false⟩ ⟨r, false⟩
      | .not w   => Gate.mk .and ⟨w, true⟩  ⟨w, true⟩).lt i
    cases hg : D.gate i <;> rw [hg] at hlt
    · exact hlt
    · exact hlt
    · exact ⟨hlt, hlt⟩
  have hCgate : ∀ env i, i < D.size → C.evalGate env i = D.evalGate env i := by
    intro env i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rw [Circuit.evalGate_eq hCwf env hi, DMCircuit.evalGate_eq hDwf env hi]
      have hlt := hDwf.1 i hi
      have hW : ∀ (w : Wire α), w.lt i → C.evalWire env w = D.evalWire env w := by
        intro w hw
        cases w with
        | const b => rfl
        | var x => rfl
        | gate j => exact ih j hw (Nat.lt_trans hw hi)
      have hCg : C.gate i = match D.gate i with
        | .and l r => ⟨.and, ⟨l, false⟩, ⟨r, false⟩⟩
        | .or  l r => ⟨.or,  ⟨l, false⟩, ⟨r, false⟩⟩
        | .not w   => ⟨.and, ⟨w, true⟩,  ⟨w, true⟩⟩ := rfl
      rw [hCg]
      cases hg : D.gate i <;> rw [hg] at hlt
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt.1, hW _ hlt.2]
      · simp [Circuit.evalLit, GateOp.eval, hW _ hlt]
  have hCev : C.eval = f := by
    funext env
    rw [← hDev]
    simp only [Circuit.eval, Circuit.evalLit, DMCircuit.eval]
    have hCo : C.out = ⟨D.out, false⟩ := rfl
    rw [hCo]
    simp only [Bool.xor_false]
    have hwf2 := hDwf.2
    cases hw : D.out with
    | const b => rfl
    | var x => rfl
    | gate j =>
      rw [hw] at hwf2
      exact hCgate env j hwf2
  exact h C hCwf hCev

theorem exactComplexity_of_bounds {α : Type} {f : BoolFn α} {n : Nat}
    (hlb : FcLB f n) (hub : MonUB f n) : ExactComplexity f n :=
  ⟨hlb, monUB_implies_fcUB hub, fcLB_implies_dmLB hlb, monUB_implies_dmUB hub, hub⟩

theorem fcLB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : FcLB f n) (hmn : m ≤ n) : FcLB f m :=
  fun C hwf hev => Nat.le_trans hmn (h C hwf hev)

theorem fcLB_zero {α : Type} (f : BoolFn α) : FcLB f 0 :=
  fun _ _ _ => Nat.zero_le _

/-- Variable-renaming invariance of `FcLB`. -/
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
    (φ : β → α) (hfg : ∀ env : α → Bool, g (fun x => env (φ x)) = f env)
    (h : FcLB f n) : FcLB g n := by
  intro C hwf hev
  have hCwf := C.mapVars_wf φ hwf
  have hCev : (C.mapVars φ).eval = f := by
    funext env
    rw [C.mapVars_eval φ hwf env, hev, hfg env]
  exact h (C.mapVars φ) hCwf hCev

/-! ### Partial Substitution in Circuits -/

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
        (C.substPartial σ).evalLit env (l.substPartial σ) =
        C.evalLit (applyPartial σ env) l := by
      intro l hlt
      simp only [Circuit.evalLit, Lit.substPartial]
      cases hw : l.wire with
      | const b => rfl
      | var x =>
        simp only [Wire.substPartial, Circuit.evalWire, applyPartial]
        cases σ x <;> rfl
      | gate j =>
        rw [hw] at hlt
        simp only [Wire.substPartial, Circuit.evalWire]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    have hSg : (C.substPartial σ).gate i = (C.gate i).substPartial σ := rfl
    rw [hSg]
    simp only [Gate.substPartial]
    rw [hL _ hl, hL _ hr]

theorem Circuit.substPartial_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (σ : α → Option Bool) : (C.substPartial σ).eval = restrictPartial C.eval σ := by
  funext env
  simp only [Circuit.eval, Circuit.evalLit, restrictPartial]
  have hSo : (C.substPartial σ).out = C.out.substPartial σ := rfl
  rw [hSo]
  simp only [Lit.substPartial]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => rfl
  | var x =>
    simp only [Wire.substPartial, Circuit.evalWire, applyPartial]
    cases σ x <;> rfl
  | gate j =>
    rw [hw] at hwf2
    simp only [Wire.substPartial, Circuit.evalWire]
    rw [C.substPartial_evalGate hwf σ env j hwf2]

/-! ### Single-Gate Inlining and Deletion (`inlineGate`) -/

def shiftDown (k j : Nat) : Nat :=
  if j < k then j else j - 1

def shiftUp (k i : Nat) : Nat :=
  if i < k then i else i + 1

theorem shiftUp_shiftDown {k j : Nat} (h : j ≠ k) : shiftUp k (shiftDown k j) = j := by
  unfold shiftUp shiftDown
  by_cases hlt : j < k
  · simp [hlt]
  · have hge : ¬ (j - 1 < k) := by omega
    simp [hlt, hge]
    omega

theorem shiftDown_lt_of_lt_shiftUp {k j i : Nat} (hjk : j ≠ k) (hlt : j < shiftUp k i) :
    shiftDown k j < i := by
  unfold shiftDown; unfold shiftUp at hlt
  by_cases h1 : i < k
  · simp only [h1, ite_true] at hlt
    have h2 : j < k := Nat.lt_trans hlt h1
    simp only [h2, ite_true]; exact hlt
  · simp only [h1, ite_false] at hlt
    by_cases h2 : j < k
    · simp only [h2, ite_true]; omega
    · simp only [h2, ite_false]; omega

theorem shiftDown_lt_pred {k j n : Nat} (hk : k < n) (hjk : j ≠ k) (hj : j < n) :
    shiftDown k j < n - 1 := by
  unfold shiftDown
  by_cases h : j < k
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]; omega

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
    out  := inlineLit k r C.out }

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
    · rcases hjk with rfl
      simp only [ite_true, Lit.flip]
      have hki : j ≤ i := by
        simp only [shiftUp, Wire.lt] at hl
        split at hl <;> omega
      exact Wire.lt_mono hr hki
    · simp only [hjk, ite_false, Wire.lt]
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
    · rcases hjk with rfl
      simp only [ite_true, Lit.flip]
      exact Wire.lt_mono hr (by omega)
    · simp only [hjk, ite_false, Wire.lt]
      exact shiftDown_lt_pred hk hjk hl

theorem inlineGate_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k) :
    (inlineGate C k r).WellFormed := by
  refine ⟨fun i hi => ?_, inlineLit_lt_size hk hr hwf.2⟩
  have hsu : shiftUp k i < C.size := by
    simp only [inlineGate] at hi
    simp only [shiftUp]; split <;> omega
  have ⟨hl, hr'⟩ := hwf.1 (shiftUp k i) hsu
  exact ⟨inlineLit_lt hr hl, inlineLit_lt hr hr'⟩

theorem inlineGate_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (env : α → Bool) (heq : C.evalGate env k = C.evalLit env r)
    (i : Nat) (hi : i < C.size - 1) :
    (inlineGate C k r).evalGate env i = C.evalGate env (shiftUp k i) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have hsu : shiftUp k i < C.size := by simp only [shiftUp]; split <;> omega
    rw [Circuit.evalGate_eq (inlineGate_wf hwf hk hr) env hi, Circuit.evalGate_eq hwf env hsu]
    have ⟨hl, hr'⟩ := hwf.1 (shiftUp k i) hsu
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
          simp only [ite_true]
          rw [Circuit.evalLit_flip]
          simp only [Circuit.evalLit, Circuit.evalWire, hw]
          rw [heq]
          have hr' := hr
          cases hwr : r.wire with
          | const b => simp [Circuit.evalLit, Circuit.evalWire, hwr]
          | var x => simp [Circuit.evalLit, Circuit.evalWire, hwr]
          | gate m =>
            rw [hwr] at hr'
            have hmk : m < j := hr'
            have hmi : m < i := by simp only [shiftUp, Wire.lt] at hlt; split at hlt <;> omega
            have hmsu : shiftUp j m = m := by simp [shiftUp, hmk]
            simp only [Circuit.evalLit, Circuit.evalWire, hwr]
            rw [ih m hmi (by omega), hmsu]
        · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
          have hsd_lt : shiftDown k j < i := shiftDown_lt_of_lt_shiftUp hjk hlt
          rw [ih (shiftDown k j) hsd_lt (by omega), shiftUp_shiftDown hjk]
    have hIg : (inlineGate C k r).gate i =
        ⟨(C.gate (shiftUp k i)).op,
         inlineLit k r (C.gate (shiftUp k i)).lhs,
         inlineLit k r (C.gate (shiftUp k i)).rhs⟩ := rfl
    rw [hIg, hL _ hl, hL _ hr']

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
    have hj : j < C.size := hwf2
    simp only [inlineLit, hw]
    by_cases hjk : j = k
    · rcases hjk with rfl
      simp only [ite_true]
      rw [Circuit.evalLit_flip]
      simp only [Circuit.evalLit, Circuit.evalWire, hw]
      rw [heq env]
      have hr' := hr
      cases hwr : r.wire with
      | const b => simp [Circuit.evalLit, Circuit.evalWire, hwr]
      | var x => simp [Circuit.evalLit, Circuit.evalWire, hwr]
      | gate m =>
        rw [hwr] at hr'
        have hmk : m < j := hr'
        have hmsu : shiftUp j m = m := by simp [shiftUp, hmk]
        simp only [Circuit.evalLit, Circuit.evalWire, hwr]
        rw [inlineGate_evalGate hwf hk hr env (heq env) m (by omega), hmsu]
    · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
      have hsd_lt : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hj
      rw [inlineGate_evalGate hwf hk hr env (heq env) (shiftDown k j) hsd_lt, shiftUp_shiftDown hjk]

/-- Deleting an UNUSED gate `k` preserves `eval` without needing `evalGate k = const false`. -/
theorem inlineGate_evalGate_unused {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size)
    (hunused : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k))
    (env : α → Bool) (i : Nat) (hi : i < C.size - 1) :
    (inlineGate C k (Lit.const false)).evalGate env i = C.evalGate env (shiftUp k i) := by
  have hr : (Lit.const (α := α) false).wire.lt k := trivial
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have hsu : shiftUp k i < C.size := by simp only [shiftUp]; split <;> omega
    rw [Circuit.evalGate_eq (inlineGate_wf hwf hk hr) env hi, Circuit.evalGate_eq hwf env hsu]
    have ⟨hl, hr'⟩ := hwf.1 (shiftUp k i) hsu
    have hnu := hunused (shiftUp k i) hsu
    have hnl : (C.gate (shiftUp k i)).lhs.wire ≠ .gate k := fun h => hnu (Or.inl h)
    have hnr : (C.gate (shiftUp k i)).rhs.wire ≠ .gate k := fun h => hnu (Or.inr h)
    have hL : ∀ (l : Lit α), l.wire.lt (shiftUp k i) → l.wire ≠ .gate k →
        (inlineGate C k (Lit.const false)).evalLit env (inlineLit k (Lit.const false) l) =
        C.evalLit env l := by
      intro l hlt hne
      cases hw : l.wire with
      | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt hne
        have hjk : j ≠ k := fun h => hne (by rw [h])
        simp only [inlineLit, hw, hjk, ite_false, Circuit.evalLit, Circuit.evalWire]
        have hsd_lt : shiftDown k j < i := shiftDown_lt_of_lt_shiftUp hjk hlt
        rw [ih (shiftDown k j) hsd_lt (by omega), shiftUp_shiftDown hjk]
    have hIg : (inlineGate C k (Lit.const false)).gate i =
        ⟨(C.gate (shiftUp k i)).op,
         inlineLit k (Lit.const false) (C.gate (shiftUp k i)).lhs,
         inlineLit k (Lit.const false) (C.gate (shiftUp k i)).rhs⟩ := rfl
    rw [hIg, hL _ hl hnl, hL _ hr' hnr]

theorem inlineGate_eval_unused {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size)
    (hunused_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.gate k))
    (hunused_o : C.out.wire ≠ .gate k) :
    (inlineGate C k (Lit.const false)).eval = C.eval := by
  funext env
  simp only [Circuit.eval]
  have hIo : (inlineGate C k (Lit.const false)).out = inlineLit k (Lit.const false) C.out := rfl
  rw [hIo]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
  | gate j =>
    rw [hw] at hwf2
    have hjk : j ≠ k := fun h => hunused_o (by rw [hw, h])
    simp only [inlineLit, hw, hjk, ite_false, Circuit.evalLit, Circuit.evalWire]
    have hsd_lt : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hwf2
    rw [inlineGate_evalGate_unused hwf hk hunused_g env (shiftDown k j) hsd_lt, shiftUp_shiftDown hjk]

/-! ### Batch Gate Compression (`compress_of_reducible`) -/

def countTrue (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue P n + if P n then 1 else 0

theorem countTrue_le (P : Nat → Bool) (n : Nat) : countTrue P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue]
    split <;> omega

theorem countTrue_mono {P Q : Nat → Bool} (h : ∀ i < n, P i = true → Q i = true) :
    countTrue P n ≤ countTrue Q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    cases hP : P n <;> cases hQ : Q n <;> simp_all <;> omega

theorem countTrue_pos_of_true {P : Nat → Bool} {n k : Nat} (hk : k < n) (hPk : P k = true) :
    1 ≤ countTrue P n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countTrue]
    by_cases hkm : k = m
    · subst hkm; simp [hPk]
    · have := ih (by omega); split <;> omega

theorem exists_min_true {P : Nat → Bool} {n : Nat} (h : 0 < countTrue P n) :
    ∃ k < n, P k = true ∧ ∀ j < k, P j = false := by
  induction n with
  | zero => simp [countTrue] at h
  | succ n ih =>
    by_cases h0 : 0 < countTrue P n
    · rcases ih h0 with ⟨k, hk, hPk, hmin⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hPk, hmin⟩
    · have hzero : countTrue P n = 0 := by omega
      have hPn : P n = true := by
        simp only [countTrue, hzero] at h
        cases hPn : P n <;> simp [hPn] at h
        rfl
      have hfalse : ∀ j < n, P j = false := by
        intro j hj
        cases hPj : P j
        · rfl
        · have := countTrue_pos_of_true hj hPj; omega
      exact ⟨n, Nat.lt_succ_self n, hPn, hfalse⟩

theorem countTrue_shift_min {P : Nat → Bool} {n k : Nat} (hk : k < n)
    (hPk : P k = true) (hmin : ∀ j < k, P j = false) :
    countTrue (fun i => if i < k then false else P (i + 1)) (n - 1) = countTrue P n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [Nat.add_sub_cancel]
    by_cases hkm : k = m
    · subst hkm
      have hL : countTrue (fun i => if i < k then false else P (i + 1)) k = 0 := by
        have : ∀ t ≤ k, countTrue (fun i => if i < k then false else P (i + 1)) t = 0 := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            simp only [countTrue]
            have hlt : t < k := by omega
            simp only [hlt, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
        exact this k (Nat.le_refl k)
      have hR : countTrue P k = 0 := by
        have : ∀ t ≤ k, countTrue P t = 0 := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            simp only [countTrue, hmin t (by omega), Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
        exact this k (Nat.le_refl k)
      simp only [countTrue, hL, hR, hPk, ite_true]
    · have hklt : k < m := by omega
      have ih' := ih hklt
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.add_sub_cancel] at ih' ⊢
        simp only [countTrue]
        have hnotlt : ¬ (m' < k) := by omega
        simp only [hnotlt, ite_false]
        rw [ih']
        have hpos : 1 ≤ countTrue P (m' + 1) := countTrue_pos_of_true hklt hPk
        simp only [countTrue] at hpos ⊢
        cases P (m' + 1) <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- Core compression theorem: if `R` marks reducible gates in `C` (each evaluating to some
    earlier `Lit`), then `C` compresses to an equivalent circuit of size `C.size - countTrue R C.size`. -/
theorem compress_of_reducible {α : Type} :
    ∀ (m : Nat) (C : Circuit α) (R : Nat → Bool),
      C.WellFormed →
      countTrue R C.size = m →
      (∀ i < C.size, R i = true →
        ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C.evalGate env i = C.evalLit env r) →
      ∃ C' : Circuit α, C'.WellFormed ∧ C'.eval = C.eval ∧ C'.size = C.size - m := by
  intro m
  induction m with
  | zero =>
    intro C R hwf _ _
    exact ⟨C, hwf, rfl, by omega⟩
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
      simp only [C1, inlineGate, R1]
      rw [countTrue_shift_min hk hRk hmin, hcnt]
      omega
    have hC1red : ∀ i < C1.size, R1 i = true →
        ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C1.evalGate env i = C1.evalLit env r := by
      intro i hi hR1i
      simp only [R1] at hR1i
      have hge : ¬ (i < k) := fun hlt => by simp [hlt] at hR1i
      simp only [hge, ite_false] at hR1i
      have hsu : shiftUp k i = i + 1 := by simp [shiftUp, hge]
      have hi1 : i + 1 < C.size := by simp only [C1, inlineGate] at hi; omega
      rcases hred (i + 1) hi1 hR1i with ⟨ri, hri_lt, hri_eq⟩
      refine ⟨inlineLit k rk ri, ?_, ?_⟩
      · exact inlineLit_lt hrk_lt (by rw [hsu]; exact hri_lt)
      · intro env
        rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) i hi, hsu, hri_eq env]
        cases hw : ri.wire with
        | const b => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | var x => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | gate j =>
          rw [hw] at hri_lt
          simp only [inlineLit, hw]
          by_cases hjk : j = k
          · rcases hjk with rfl
            simp only [ite_true]
            rw [Circuit.evalLit_flip]
            simp only [Circuit.evalLit, Circuit.evalWire, hw]
            rw [hrk_eq env]
            have hrk' := hrk_lt
            cases hwr : rk.wire with
            | const b => simp [Circuit.evalLit, Circuit.evalWire, hwr]
            | var x => simp [Circuit.evalLit, Circuit.evalWire, hwr]
            | gate p =>
              rw [hwr] at hrk'
              have hpk : p < j := hrk'
              have hpsu : shiftUp j p = p := by simp [shiftUp, hpk]
              simp only [Circuit.evalLit, Circuit.evalWire, hwr]
              rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) p (by omega), hpsu]
          · simp only [hjk, ite_false, Circuit.evalLit, Circuit.evalWire, hw]
            have hj_lt : j < C.size := Nat.lt_trans hri_lt hi1
            have hsd_lt : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hj_lt
            rw [inlineGate_evalGate hwf hk hrk_lt env (hrk_eq env) (shiftDown k j) hsd_lt, shiftUp_shiftDown hjk]
    rcases ih C1 R1 hC1wf hC1cnt hC1red with ⟨C', hC'wf, hC'ev, hC'sz⟩
    refine ⟨C', hC'wf, by rw [hC'ev, hC1ev], ?_⟩
    simp only [C1, inlineGate] at hC'sz
    omega

/-! ### Minimum-Size Circuits & Structural Minimality Properties -/

def IsMinCircuit {α : Type} (C : Circuit α) (f : BoolFn α) : Prop :=
  C.WellFormed ∧ C.eval = f ∧ ∀ C' : Circuit α, C'.WellFormed → C'.eval = f → C.size ≤ C'.size

theorem exists_min_circuit {α : Type} {f : BoolFn α} {n : Nat}
    (h : ¬ FcLB f n) : ∃ C : Circuit α, IsMinCircuit C f ∧ C.size < n := by
  have hex : ∃ s, ∃ C : Circuit α, C.WellFormed ∧ C.eval = f ∧ C.size = s :=
    Classical.byContradiction fun hall =>
      h (fun C hwf hev => (hall ⟨C.size, C, hwf, hev, rfl⟩).elim)
  rcases exists_min_nat hex with ⟨s, ⟨C, hwf, hev, hsz⟩, hmin_s⟩
  have hmin : IsMinCircuit C f := by
    refine ⟨hwf, hev, fun C' hwf' hev' => ?_⟩
    rw [hsz]
    exact hmin_s C'.size ⟨C', hwf', hev', rfl⟩
  have hlt : C.size < n :=
    Classical.byContradiction fun hge =>
      h (fun C' hwf' hev' => by have := hmin.2.2 C' hwf' hev'; omega)
  exact ⟨C, hmin, hlt⟩

/-- In a minimum circuit, no gate evaluates to an earlier literal (including constants). -/
theorem min_no_reducible_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) {r : Lit α} (hr : r.wire.lt k)
    (heq : ∀ env, C.evalGate env k = C.evalLit env r) : False := by
  let C' := inlineGate C k r
  have hwf' := inlineGate_wf hmin.1 hk hr
  have hev' : C'.eval = f := by rw [inlineGate_eval hmin.1 hk hr heq, hmin.2.1]
  have hle := hmin.2.2 C' hwf' hev'
  simp only [C', inlineGate] at hle
  omega

/-- In a minimum circuit, no gate has a constant input wire. -/
theorem min_no_const_lhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).lhs.wire ≠ .const b := by
  intro h
  have ⟨_, hr⟩ := hmin.1.1 k hk
  cases hctrl : (xor b (C.gate k).lhs.neg == (C.gate k).op.ctrlVal)
  · apply min_no_reducible_gate hmin hk hr
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]
    simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]
    simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hln : (C.gate k).lhs.neg <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]

theorem min_no_const_rhs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) (b : Bool) :
    (C.gate k).rhs.wire ≠ .const b := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  cases hctrl : (xor b (C.gate k).rhs.neg == (C.gate k).op.ctrlVal)
  · apply min_no_reducible_gate hmin hk hl
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]
    simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]
    simp only [Circuit.evalLit, Circuit.evalWire, h]
    cases hop : (C.gate k).op <;> cases b <;> cases hrn : (C.gate k).rhs.neg <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]

/-- In a minimum circuit, every gate has distinct input wires `lhs.wire ≠ rhs.wire`. -/
theorem min_distinct_inputs {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {k : Nat} (hk : k < C.size) :
    (C.gate k).lhs.wire ≠ (C.gate k).rhs.wire := by
  intro h
  have ⟨hl, _⟩ := hmin.1.1 k hk
  by_cases hneg : (C.gate k).lhs.neg = (C.gate k).rhs.neg
  · apply min_no_reducible_gate hmin hk hl
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk]
    simp only [Circuit.evalLit, h, hneg]
    cases (C.gate k).op <;> cases xor (C.evalWire env (C.gate k).rhs.wire) (C.gate k).rhs.neg <;> rfl
  · apply min_no_reducible_gate hmin hk (r := Lit.const (C.gate k).op.ctrlVal) trivial
    intro env
    rw [Circuit.evalGate_eq hmin.1 env hk, Circuit.evalLit_const]
    simp only [Circuit.evalLit, h]
    cases (C.gate k).op <;> cases hln : (C.gate k).lhs.neg <;> cases hrn : (C.gate k).rhs.neg <;>
      cases C.evalWire env (C.gate k).rhs.wire <;> simp_all [GateOp.eval, GateOp.ctrlVal]

/-- In a minimum circuit, every gate `k` is live: either `C.out.wire = .gate k` or
    some gate `j > k` uses `gate k`. -/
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
  have hwf' := inlineGate_wf hmin.1 hk (r := Lit.const false) trivial
  have hev' : C'.eval = f := by
    rw [inlineGate_eval_unused hmin.1 hk hno_g hno_out, hmin.2.1]
  have hle := hmin.2.2 C' hwf' hev'
  simp only [C', inlineGate] at hle
  omega

/-- In a minimum circuit, no two distinct gates `i < j` compute equal or complementary functions. -/
theorem min_no_dup_gate {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i j : Nat} (hij : i < j) (hj : j < C.size)
    (neg : Bool) (heq : ∀ env, C.evalGate env j = xor (C.evalGate env i) neg) : False := by
  exact min_no_reducible_gate hmin hj (r := Lit.gate i neg) hij heq

/-- Replace a single gate `j`'s definition with `gNew` (preserving well-formedness). -/
def replaceGate {α : Type} (C : Circuit α) (j : Nat) (gNew : Gate α) : Circuit α :=
  { size := C.size
    gate := fun i => if i = j then gNew else C.gate i
    out  := C.out }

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
      | gate m =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih m hlt (Nat.lt_trans hlt hi)]
    have hRg : (replaceGate C j gNew).gate i = if i = j then gNew else C.gate i := rfl
    rw [hRg]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [hL _ hg.1, hL _ hg.2, heq]
    · simp only [hij, ite_false]
      rw [Circuit.evalGate_eq hwf env hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      rw [hL _ hl, hL _ hr]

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
  | gate m =>
    rw [hw] at hwf2
    simp only [Circuit.evalWire]
    rw [replaceGate_evalGate hwf hg env (heq env) m hwf2]

/-- Every Boolean function `h : Bool → Bool → Bool` that is constant when its first argument
    equals `c` is computable by a single 2-input De Morgan gate (or is constant / literal). -/
theorem two_var_dm_synth (h : Bool → Bool → Bool) (c : Bool)
    (hconst : h c false = h c true) :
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

/-- **2-Variable Collapse Lemma (Minimum Circuits):**
    If gate `i` feeds ONLY gate `j` (not `out` and no other gate `k ≠ j`), and gate `j`'s
    two inputs are `gate i` and some wire `w` that is ALSO an input wire of gate `i`,
    then `C` is NOT minimum! -/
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
                  (xor a (C.gate j).rhs.neg), c, ?_, ?_⟩
        · simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_left]
        · intro env
          rw [Circuit.evalGate_eq hmin.1 env hj]
          simp only [Circuit.evalLit, hjl, hjr]
          change (C.gate j).op.eval (xor (C.evalGate env i) (C.gate j).lhs.neg) (xor (C.evalWire env w) (C.gate j).rhs.neg) = _
          rw [Circuit.evalGate_eq hmin.1 env hi]
          simp only [Circuit.evalLit, hil, hir]
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor a (C.gate j).lhs.neg)
                  (xor ((C.gate i).op.eval (xor a (C.gate i).lhs.neg) (xor b (C.gate i).rhs.neg)) (C.gate j).rhs.neg), c, ?_, ?_⟩
        · simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_left]
        · intro env
          rw [Circuit.evalGate_eq hmin.1 env hj]
          simp only [Circuit.evalLit, hjl, hjr]
          change (C.gate j).op.eval (xor (C.evalWire env w) (C.gate j).lhs.neg) (xor (C.evalGate env i) (C.gate j).rhs.neg) = _
          rw [Circuit.evalGate_eq hmin.1 env hi]
          simp only [Circuit.evalLit, hil, hir]
    · let c := ctrlOfLit (C.gate i).op (C.gate i).rhs
      rcases hj_wires with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor ((C.gate i).op.eval (xor b (C.gate i).lhs.neg) (xor a (C.gate i).rhs.neg)) (C.gate j).lhs.neg)
                  (xor a (C.gate j).rhs.neg), c, ?_, ?_⟩
        · simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_right]
        · intro env
          rw [Circuit.evalGate_eq hmin.1 env hj]
          simp only [Circuit.evalLit, hjl, hjr]
          change (C.gate j).op.eval (xor (C.evalGate env i) (C.gate j).lhs.neg) (xor (C.evalWire env w) (C.gate j).rhs.neg) = _
          rw [Circuit.evalGate_eq hmin.1 env hi]
          simp only [Circuit.evalLit, hil, hir]
      · refine ⟨fun a b => (C.gate j).op.eval
                  (xor a (C.gate j).lhs.neg)
                  (xor ((C.gate i).op.eval (xor b (C.gate i).lhs.neg) (xor a (C.gate i).rhs.neg)) (C.gate j).rhs.neg), c, ?_, ?_⟩
        · simp [c, evalLit_ctrlOfLit, GateOp.eval_ctrl_right]
        · intro env
          rw [Circuit.evalGate_eq hmin.1 env hj]
          simp only [Circuit.evalLit, hjl, hjr]
          change (C.gate j).op.eval (xor (C.evalWire env w) (C.gate j).lhs.neg) (xor (C.evalGate env i) (C.gate j).rhs.neg) = _
          rw [Circuit.evalGate_eq hmin.1 env hi]
          simp only [Circuit.evalLit, hil, hir]
  rcases hfunc with ⟨h, c, hconst, hjeval⟩
  rcases two_var_dm_synth h c hconst with ⟨b, hb⟩ | ⟨neg, hneg⟩ | ⟨op, na, nx, hop⟩
  · exact min_no_reducible_gate hmin hj (r := Lit.const b) trivial
      (fun env => by rw [hjeval env, hb, Circuit.evalLit_const])
  · exact min_no_reducible_gate hmin hj (r := ⟨w, neg⟩) (Wire.lt_mono hw_lt (Nat.le_of_lt hij))
      (fun env => by rw [hjeval env, hneg]; rfl)
  · let gNew : Gate α := ⟨op, ⟨w, na⟩, ⟨u, nx⟩⟩
    have hgNew_lt : gNew.lt j :=
      ⟨Wire.lt_mono hw_lt (Nat.le_of_lt hij), Wire.lt_mono hu_lt (Nat.le_of_lt hij)⟩
    let C1 := replaceGate C j gNew
    have hC1wf : C1.WellFormed := replaceGate_wf hmin.1 hgNew_lt
    have hC1ev : C1.eval = f := by
      rw [replaceGate_eval hmin.1 hgNew_lt, hmin.2.1]
      intro env
      rw [hjeval env, hop]
      rfl
    have hno_g1 : ∀ k < C1.size, ¬ (C1.gate k).usesWire (.gate i) := by
      intro k hk huse
      simp only [C1, replaceGate] at hk huse
      by_cases hkj : k = j
      · subst hkj
        simp only [ite_true, gNew, Gate.usesWire] at huse
        rcases huse with h1 | h2
        · rw [h1] at hw_lt; exact Nat.lt_irrefl i hw_lt
        · rw [h2] at hu_lt; exact Nat.lt_irrefl i hu_lt
      · simp only [hkj, ite_false] at huse
        exact honly_j k hk hkj huse
    let C2 := inlineGate C1 i (Lit.const false)
    have hC2wf := inlineGate_wf hC1wf hi (r := Lit.const false) trivial
    have hC2ev : C2.eval = f := by
      rw [inlineGate_eval_unused hC1wf hi hno_g1 hno_out, hC1ev]
    have hle := hmin.2.2 C2 hC2wf hC2ev
    simp only [C2, C1, inlineGate, replaceGate] at hle
    omega

/-- In a minimum circuit of size ≥ 1, gate 0 takes two distinct variables `x ≠ y`. -/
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
    | var y =>
      have hxy : x ≠ y := fun h => hdis (by rw [hwl, hwr, h])
      exact ⟨x, y, hxy, rfl, rfl⟩

/-- If variable `x` never appears in any gate or in `out`, `C.eval` does not depend on `x`. -/
theorem evalGate_indep_of_not_used {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} (hno : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x))
    (env : α → Bool) (b : Bool) (i : Nat) (hi : i < C.size) :
    C.evalGate (update env x b) i = C.evalGate env i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq hwf _ hi, Circuit.evalGate_eq hwf _ hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hnu := hno i hi
    have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var x →
        C.evalLit (update env x b) l = C.evalLit env l := by
      intro l hlt hne
      cases hw : l.wire with
      | const c => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var y =>
        have hyx : y ≠ x := fun h => hne (by rw [hw, h])
        simp [Circuit.evalLit, Circuit.evalWire, hw, update_other env hyx b]
      | gate j =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    rw [hL _ hl (fun h => hnu (Or.inl h)), hL _ hr (fun h => hnu (Or.inr h))]

theorem not_dependsOn_of_not_used {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} (hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x))
    (hno_o : C.out.wire ≠ .var x) : ¬ DependsOn C.eval x := by
  rintro ⟨env, hne⟩
  apply hne
  simp only [Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const c => rfl
  | var y =>
    have hyx : y ≠ x := fun h => hno_o (by rw [hw, h])
    simp [Circuit.evalWire, update_other env hyx]
  | gate j =>
    rw [hw] at hwf2
    simp only [Circuit.evalWire]
    rw [evalGate_indep_of_not_used hwf hno_g env false j hwf2,
        evalGate_indep_of_not_used hwf hno_g env true j hwf2]

/-- In a minimum circuit, every variable occurring in any gate is essential in `f`. -/
theorem min_var_in_gate_essential {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x)) : DependsOn f x := by
  apply Classical.byContradiction
  intro hnd
  let σ : α → Option Bool := fun y => if y = x then some false else none
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hmin.1 σ
  have hDev : D.eval = f := by
    funext env
    rw [C.substPartial_eval hmin.1 σ]
    simp only [restrictPartial]
    have hupd : applyPartial σ env = update env x false := by
      funext y
      by_cases hy : y = x <;> simp [applyPartial, σ, update, hy]
    rw [hupd, hmin.2.1, not_dependsOn_eq hnd env false]
  have hred : ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    have ⟨hl, hr⟩ := hDwf.1 i hi
    rcases huse with hlw | hrw
    · have hcl : (D.gate i).lhs.wire = .const false := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, hlw, Wire.substPartial, σ]
      cases hctrl : (xor false (D.gate i).lhs.neg == (D.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).rhs, hr, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi]
        simp only [Circuit.evalLit, Circuit.evalWire, hcl]
        cases hop : (D.gate i).op <;> cases hln : (D.gate i).lhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (D.gate i).op.ctrlVal, trivial, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, Circuit.evalWire, hcl]
        cases hop : (D.gate i).op <;> cases hln : (D.gate i).lhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
    · have hcr : (D.gate i).rhs.wire = .const false := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, hrw, Wire.substPartial, σ]
      cases hctrl : (xor false (D.gate i).rhs.neg == (D.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).lhs, hl, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi]
        simp only [Circuit.evalLit, Circuit.evalWire, hcr]
        cases hop : (D.gate i).op <;> cases hrn : (D.gate i).rhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (D.gate i).op.ctrlVal, trivial, fun env => ?_⟩
        rw [Circuit.evalGate_eq hDwf env hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, Circuit.evalWire, hcr]
        cases hop : (D.gate i).op <;> cases hrn : (D.gate i).rhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
  rcases hred with ⟨r, hrl, hreq⟩
  let D' := inlineGate D i r
  have hD'wf := inlineGate_wf hDwf hi hrl
  have hD'ev : D'.eval = f := by rw [inlineGate_eval hDwf hi hrl hreq, hDev]
  have hle := hmin.2.2 D' hD'wf hD'ev
  simp only [D', D, inlineGate, Circuit.substPartial] at hle
  omega

/-- If a variable `x` is essential in `f` and some restriction `f|_{x=a}` is non-constant,
    then `x` MUST appear in at least one gate of `C`. -/
theorem essential_var_in_gate {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) {x : α} (hdep : DependsOn f x)
    (hnc : ∃ a : Bool, NonConst (restrictFn f x a)) :
    ∃ i < C.size, (C.gate i).usesWire (.var x) := by
  apply Classical.byContradiction
  intro hno
  have hno_g : ∀ j < C.size, ¬ (C.gate j).usesWire (.var x) := fun j hj hu => hno ⟨j, hj, hu⟩
  by_cases ho : C.out.wire = .var x
  · rcases hnc with ⟨a, e1, e2, hne⟩
    apply hne
    simp only [restrictFn, ← hev, Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_same]
  · exact not_dependsOn_of_not_used hwf hno_g ho (by rw [hev]; exact hdep)

end FcKernel
