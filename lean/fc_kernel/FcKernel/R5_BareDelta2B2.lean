/-
  FcKernel/R5_BareDelta2B2.lean
  Formalization of the Round-5 Sharp Bare `δ(G) ≥ 2` Ratio Theorems (including Full-`B_2`
  with XOR/XNOR!):
    1. Full binary basis `B_2` circuits (`B2Gate`, `B2Circuit`, `B2LB`, `IsMinB2Circuit`,
       `b2Fanout`, `b2Fanout1Count`, `NoDeadB2Gates`, `b2LB_implies_fcLB`).
    2. Universal `B_2` Fanout-1 Bound (`bare_delta2_b2_fanout1_bound`:
       `2 * |E| - 1 - |F_1(C)| ≤ C.size` for any dead-gate-free / minimal `B_2` circuit)
       and Universal `B_2` Essential-Variable Barrier (`bare_delta2_b2_lb`: `B2LB (coverFn G) (|E| - 1)`).
    3. Read-Once `B_2` Tree Extraction (`b2_tree_of_size_sub_one`) + Unate `B_2`-to-`DMFormula`
       Elimination of XOR/XNOR (`dmFormula_of_unate_b2Tree`).
    4. **`C_4` Uniqueness (`c4_unique_connected_delta2_read_once` & `c4_unique_connected_delta2_b2`):**
       Among all connected simple graphs `G` with `δ(G) ≥ 2`, `coverFn G` is read-once
       (equivalently, has a `B_2` circuit of size `≤ |E| - 1`) **if and only if** `G ≅ C_4`!
       Corollary: `G ≇ C_4 → B2LB (coverFn G) |E|`.
    5. **Strict `> 1/2` Full-`B_2` Barrier (`bare_delta2_b2_ratio_gt_half`):**
       For EVERY simple graph `G` with `3 ≤ G.n` and `δ(G) ≥ 2`, every well-formed `B_2` circuit
       computing `coverFn G` satisfies `bareMatchingUB G < 2 * C.size` (strict ratio `> 1/2`!).
    6. **Clique Coronas `δ = 1` Collapse (`clique_corona_exact`):**
       For every `n ≥ 2`, `ExactComplexity (coverFn (cliqueCoronaGraph n)) (n - 1)`, while
       `bareMatchingUB (cliqueCoronaGraph n) = n * n - 1` (ratio `1 / (n + 1) → 0`).
  Pure Lean 4.36.0 (`Init`/`Std` only): ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`.
-/

import FcKernel.R5_BareTrees

namespace FcKernel

open Classical

/-! ## Section 1: Full Binary Basis `B_2` Circuits (All 16 Binary Gates, incl. XOR/XNOR) -/

/-- An arbitrary 2-input Boolean gate over the full binary basis `B_2` (including `XOR`/`XNOR`). -/
structure B2Gate (α : Type) where
  op  : Bool → Bool → Bool
  lhs : Wire α
  rhs : Wire α

/-- A straight-line DAG circuit over the full binary basis `B_2`. -/
structure B2Circuit (α : Type) where
  size   : Nat
  gate   : Nat → B2Gate α
  out    : Wire α
  outNeg : Bool

def B2Circuit.WellFormed {α : Type} (C : B2Circuit α) : Prop :=
  (∀ i < C.size, (C.gate i).lhs.lt i ∧ (C.gate i).rhs.lt i) ∧ C.out.lt C.size

def B2Circuit.evalGateAux {α : Type} (C : B2Circuit α) (env : α → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    let g := C.gate i
    let lv := match g.lhs with
      | .const b => b
      | .var x   => env x
      | .gate j  => C.evalGateAux env fuel j
    let rv := match g.rhs with
      | .const b => b
      | .var x   => env x
      | .gate j  => C.evalGateAux env fuel j
    g.op lv rv

def B2Circuit.evalGate {α : Type} (C : B2Circuit α) (env : α → Bool) (i : Nat) : Bool :=
  C.evalGateAux env (i + 1) i

def B2Circuit.evalWire {α : Type} (C : B2Circuit α) (env : α → Bool) : Wire α → Bool
  | .const b => b
  | .var x   => env x
  | .gate j  => C.evalGate env j

def B2Circuit.eval {α : Type} (C : B2Circuit α) : BoolFn α :=
  fun env => xor (C.evalWire env C.out) C.outNeg

theorem B2Circuit.evalGateAux_congr {α : Type} {C : B2Circuit α} (hwf : C.WellFormed)
    (env : α → Bool) :
    ∀ f1 f2 i, i < C.size → i < f1 → i < f2 →
      C.evalGateAux env f1 i = C.evalGateAux env f2 i := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h; omega
  | succ f1 ih =>
    intro f2 i hi h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [B2Circuit.evalGateAux]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have hL : (match (C.gate i).lhs with
          | .const b => b | .var x => env x | .gate j => C.evalGateAux env f1 j) =
          (match (C.gate i).lhs with
          | .const b => b | .var x => env x | .gate j => C.evalGateAux env f2 j) := by
        cases hw : (C.gate i).lhs with
        | const _ => rfl
        | var _ => rfl
        | gate j =>
          rw [hw] at hl
          have hj : j < i := hl
          exact ih f2 j (Nat.lt_trans hj hi) (by omega) (by omega)
      have hR : (match (C.gate i).rhs with
          | .const b => b | .var x => env x | .gate j => C.evalGateAux env f1 j) =
          (match (C.gate i).rhs with
          | .const b => b | .var x => env x | .gate j => C.evalGateAux env f2 j) := by
        cases hw : (C.gate i).rhs with
        | const _ => rfl
        | var _ => rfl
        | gate j =>
          rw [hw] at hr
          have hj : j < i := hr
          exact ih f2 j (Nat.lt_trans hj hi) (by omega) (by omega)
      rw [hL, hR]

theorem B2Circuit.evalGate_eq {α : Type} {C : B2Circuit α} (hwf : C.WellFormed)
    (env : α → Bool) {i : Nat} (hi : i < C.size) :
    C.evalGate env i = (C.gate i).op (C.evalWire env (C.gate i).lhs) (C.evalWire env (C.gate i).rhs) := by
  unfold B2Circuit.evalGate
  simp only [B2Circuit.evalGateAux]
  have ⟨hl, hr⟩ := hwf.1 i hi
  have hL : (match (C.gate i).lhs with
      | .const b => b | .var x => env x | .gate j => C.evalGateAux env i j) =
      C.evalWire env (C.gate i).lhs := by
    cases hw : (C.gate i).lhs with
    | const _ => rfl
    | var _ => rfl
    | gate j =>
      rw [hw] at hl
      exact B2Circuit.evalGateAux_congr hwf env i (j + 1) j (Nat.lt_trans hl hi) hl (Nat.lt_succ_self j)
  have hR : (match (C.gate i).rhs with
      | .const b => b | .var x => env x | .gate j => C.evalGateAux env i j) =
      C.evalWire env (C.gate i).rhs := by
    cases hw : (C.gate i).rhs with
    | const _ => rfl
    | var _ => rfl
    | gate j =>
      rw [hw] at hr
      exact B2Circuit.evalGateAux_congr hwf env i (j + 1) j (Nat.lt_trans hr hi) hr (Nat.lt_succ_self j)
  rw [hL, hR]

/-- Full-`B_2` circuit lower bound `B_{B_2}(f) ≥ n`. -/
def B2LB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ C : B2Circuit α, C.WellFormed → C.eval = f → n ≤ C.size

/-- Minimum-size `B_2` circuit computing `f`. -/
def IsMinB2Circuit {α : Type} (C : B2Circuit α) (f : BoolFn α) : Prop :=
  C.WellFormed ∧ C.eval = f ∧ ∀ C' : B2Circuit α, C'.WellFormed → C'.eval = f → C.size ≤ C'.size

theorem b2LB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : B2LB f m) (hle : n ≤ m) :
    B2LB f n :=
  fun C hwf hev => Nat.le_trans hle (h C hwf hev)

/-- Every FC `Circuit` converts directly to an equivalent `B2Circuit` of identical size. -/
def Circuit.toB2 {α : Type} (C : Circuit α) : B2Circuit α where
  size := C.size
  gate i :=
    let g := C.gate i
    ⟨fun a b => g.op.eval (xor a g.lhs.neg) (xor b g.rhs.neg), g.lhs.wire, g.rhs.wire⟩
  out := C.out.wire
  outNeg := C.out.neg

theorem Circuit.toB2_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed) :
    C.toB2.WellFormed :=
  hwf

theorem Circuit.toB2_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed) (env : α → Bool) :
    ∀ i < C.size, C.toB2.evalGate env i = C.evalGate env i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rw [B2Circuit.evalGate_eq (C.toB2_wf hwf) env hi, Circuit.evalGate_eq hwf env hi]
    have hg : C.toB2.gate i =
        ⟨fun a b => (C.gate i).op.eval (xor a (C.gate i).lhs.neg) (xor b (C.gate i).rhs.neg),
         (C.gate i).lhs.wire, (C.gate i).rhs.wire⟩ := rfl
    rw [hg]
    have hW : ∀ w : Wire α, w.lt i → C.toB2.evalWire env w = C.evalWire env w := by
      intro w hw
      cases w with
      | const _ => rfl
      | var _ => rfl
      | gate j => exact ih j hw (Nat.lt_trans hw hi)
    have ⟨hl, hr⟩ := hwf.1 i hi
    simp only [Circuit.evalLit, hW _ hl, hW _ hr]

theorem Circuit.toB2_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed) :
    C.toB2.eval = C.eval := by
  funext env
  simp only [B2Circuit.eval, Circuit.eval, Circuit.evalLit]
  change xor (C.toB2.evalWire env C.out.wire) C.out.neg = xor (C.evalWire env C.out.wire) C.out.neg
  cases hw : C.out.wire with
  | const _ => rfl
  | var _ => rfl
  | gate j =>
    have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
    simp only [B2Circuit.evalWire, Circuit.evalWire]
    exact congrArg (fun v => xor v C.out.neg) (C.toB2_evalGate hwf env j hj)

theorem b2LB_implies_fcLB {α : Type} {f : BoolFn α} {n : Nat} (h : B2LB f n) : FcLB f n :=
  fun C hwf hev => h C.toB2 (C.toB2_wf hwf) (by rw [C.toB2_eval hwf, hev])

/-! ## Section 2: `B_2` Wire Fanout, Dead-Gate Elimination, and Universal Fanout-1 Bound -/

def b2SlotUses {α : Type} [DecidableEq α] (g : B2Gate α) (w : Wire α) : Nat :=
  (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)

def b2Fanout {α : Type} [DecidableEq α] (C : B2Circuit α) (w : Wire α) : Nat :=
  sumNat (fun i => b2SlotUses (C.gate i) w) C.size

/-- Number of essential variables in `vars` with fanout exactly `1` in `C`. -/
def b2Fanout1Count {α : Type} [DecidableEq α] (C : B2Circuit α) (vars : List α) : Nat :=
  (vars.filter (fun x => b2Fanout C (.var x) == 1)).length

/-- A `B_2` circuit has no dead gates if every internal gate either is `C.out` or feeds another gate. -/
def NoDeadB2Gates {α : Type} [DecidableEq α] (C : B2Circuit α) : Prop :=
  ∀ g < C.size, C.out = .gate g ∨ 1 ≤ b2Fanout C (.gate g)

def b2RemoveWire {α : Type} (k : Nat) : Wire α → Wire α
  | .const b => .const b
  | .var x   => .var x
  | .gate j  => .gate (shiftDown k j)

def b2RemoveGate {α : Type} (C : B2Circuit α) (k : Nat) : B2Circuit α where
  size := C.size - 1
  gate i :=
    let g := C.gate (shiftUp k i)
    ⟨g.op, b2RemoveWire k g.lhs, b2RemoveWire k g.rhs⟩
  out := b2RemoveWire k C.out
  outNeg := C.outNeg

theorem b2RemoveGate_wf {α : Type} {C : B2Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size)
    (hno_g : ∀ i < C.size, (C.gate i).lhs ≠ .gate k ∧ (C.gate i).rhs ≠ .gate k)
    (hno_out : C.out ≠ .gate k) :
    (b2RemoveGate C k).WellFormed := by
  have hlt_wire : ∀ {w : Wire α} {i : Nat}, w.lt i → w ≠ .gate k → i ≠ k →
      (b2RemoveWire k w).lt (shiftDown k i) := by
    intro w i hw hne hik
    cases w with
    | const _ => trivial
    | var _ => trivial
    | gate j =>
      have hjk : j ≠ k := fun e => hne (by rw [e])
      have hji : j < i := hw
      show shiftDown k j < shiftDown k i
      simp only [shiftDown]; split <;> split <;> omega
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : i < C.size - 1 := hi
    have hsu : shiftUp k i < C.size := by simp only [shiftUp]; split <;> omega
    have hsu_ne : shiftUp k i ≠ k := by simp only [shiftUp]; split <;> omega
    have ⟨hl, hr⟩ := hwf.1 (shiftUp k i) hsu
    have ⟨hnl, hnr⟩ := hno_g (shiftUp k i) hsu
    have hsd : shiftDown k (shiftUp k i) = i := by
      by_cases hik : i < k
      · simp [shiftUp, shiftDown, hik]
      · simp [shiftUp, shiftDown, hik, show ¬ (i + 1 < k) by omega]
    refine ⟨?_, ?_⟩
    · have := hlt_wire hl hnl hsu_ne; rw [hsd] at this; exact this
    · have := hlt_wire hr hnr hsu_ne; rw [hsd] at this; exact this
  · simp only [b2RemoveGate]
    cases hw : C.out with
    | const _ => trivial
    | var _ => trivial
    | gate j =>
      have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
      have hjk : j ≠ k := fun e => hno_out (by rw [hw, e])
      exact shiftDown_lt_pred hk hjk hj

theorem b2RemoveGate_eval {α : Type} {C : B2Circuit α} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.size)
    (hno_g : ∀ i < C.size, (C.gate i).lhs ≠ .gate k ∧ (C.gate i).rhs ≠ .gate k)
    (hno_out : C.out ≠ .gate k) :
    (b2RemoveGate C k).eval = C.eval := by
  have hwf' := b2RemoveGate_wf hwf hk hno_g hno_out
  funext env
  have hgate : ∀ i < C.size - 1, (b2RemoveGate C k).evalGate env i = C.evalGate env (shiftUp k i) := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      have hsu : shiftUp k i < C.size := by simp only [shiftUp]; split <;> omega
      rw [B2Circuit.evalGate_eq hwf' env hi, B2Circuit.evalGate_eq hwf env hsu]
      have hg : (b2RemoveGate C k).gate i =
          ⟨(C.gate (shiftUp k i)).op, b2RemoveWire k (C.gate (shiftUp k i)).lhs,
           b2RemoveWire k (C.gate (shiftUp k i)).rhs⟩ := rfl
      rw [hg]
      have hW : ∀ w : Wire α, w.lt (shiftUp k i) → w ≠ .gate k →
          (b2RemoveGate C k).evalWire env (b2RemoveWire k w) = C.evalWire env w := by
        intro w hw hnw
        cases w with
        | const _ => rfl
        | var _ => rfl
        | gate j =>
          have hjk : j ≠ k := fun e => hnw (by rw [e])
          have hji : j < shiftUp k i := hw
          have hsd_lt : shiftDown k j < i := by
            simp only [shiftDown, shiftUp] at hji ⊢; split at hji <;> split <;> omega
          have hsd_sz : shiftDown k j < C.size - 1 := Nat.lt_trans hsd_lt hi
          simp only [b2RemoveWire, B2Circuit.evalWire]
          rw [ih (shiftDown k j) hsd_lt hsd_sz, shiftUp_shiftDown hjk]
      have ⟨hl, hr⟩ := hwf.1 (shiftUp k i) hsu
      have ⟨hnl, hnr⟩ := hno_g (shiftUp k i) hsu
      rw [hW _ hl hnl, hW _ hr hnr]
  simp only [B2Circuit.eval]
  change xor ((b2RemoveGate C k).evalWire env (b2RemoveWire k C.out)) C.outNeg =
         xor (C.evalWire env C.out) C.outNeg
  cases hw : C.out with
  | const _ => rfl
  | var _ => rfl
  | gate j =>
    have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
    have hjk : j ≠ k := fun e => hno_out (by rw [hw, e])
    have hsd : shiftDown k j < C.size - 1 := shiftDown_lt_pred hk hjk hj
    simp only [b2RemoveWire, B2Circuit.evalWire]
    rw [hgate (shiftDown k j) hsd, shiftUp_shiftDown hjk]

theorem b2_exists_min_circuit {α : Type} {f : BoolFn α} (C : B2Circuit α)
    (hwf : C.WellFormed) (hev : C.eval = f) :
    ∃ C' : B2Circuit α, IsMinB2Circuit C' f ∧ C'.size ≤ C.size := by
  have hex : ∃ s, ∃ D : B2Circuit α, D.WellFormed ∧ D.eval = f ∧ D.size = s :=
    ⟨C.size, C, hwf, hev, rfl⟩
  rcases exists_min_nat hex with ⟨s, ⟨D, hDwf, hDev, hDsz⟩, hmin⟩
  refine ⟨D, ⟨hDwf, hDev, fun D' hwf' hev' => ?_⟩, ?_⟩
  · rw [hDsz]; exact hmin D'.size ⟨D', hwf', hev', rfl⟩
  · rw [hDsz]; exact hmin C.size ⟨C, hwf, hev, rfl⟩

theorem b2_min_no_dead_gates {α : Type} [DecidableEq α] {C : B2Circuit α} {f : BoolFn α}
    (hmin : IsMinB2Circuit C f) : NoDeadB2Gates C := by
  intro k hk
  apply Classical.byContradiction
  intro hnot
  have hno_out : C.out ≠ .gate k := fun ho => hnot (Or.inl ho)
  have hfo0 : b2Fanout C (.gate k) = 0 := by
    have h1 : ¬ (1 ≤ b2Fanout C (.gate k)) := fun h => hnot (Or.inr h)
    omega
  have hno_g : ∀ i < C.size, (C.gate i).lhs ≠ .gate k ∧ (C.gate i).rhs ≠ .gate k := by
    intro i hi
    have h0 := (sumNat_eq_zero_iff (fun i => b2SlotUses (C.gate i) (.gate k)) C.size).mp hfo0 i hi
    unfold b2SlotUses at h0
    constructor <;> intro heq <;> simp [heq] at h0
  let C' := b2RemoveGate C k
  have hwf' := b2RemoveGate_wf hmin.1 hk hno_g hno_out
  have hev' : C'.eval = f := by rw [b2RemoveGate_eval hmin.1 hk hno_g hno_out, hmin.2.1]
  have hle := hmin.2.2 C' hwf' hev'
  simp only [C', b2RemoveGate] at hle
  omega

/-- If `x` has fanout `0` in `C` and `C.out ≠ .var x`, then `C.eval` does not depend on `x`. -/
theorem b2_not_dependsOn_of_fo0 {α : Type} [DecidableEq α] {C : B2Circuit α} (hwf : C.WellFormed)
    {x : α} (hfo : b2Fanout C (.var x) = 0) (hout : C.out ≠ .var x) :
    ¬ DependsOn C.eval x := by
  have hno_g : ∀ i < C.size, (C.gate i).lhs ≠ .var x ∧ (C.gate i).rhs ≠ .var x := by
    intro i hi
    have h0 := (sumNat_eq_zero_iff (fun i => b2SlotUses (C.gate i) (.var x)) C.size).mp hfo i hi
    unfold b2SlotUses at h0
    constructor <;> intro heq <;> simp [heq] at h0
  rintro ⟨env, hne⟩
  have hgate : ∀ i < C.size, C.evalGate (update env x false) i = C.evalGate (update env x true) i := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rw [B2Circuit.evalGate_eq hwf _ hi, B2Circuit.evalGate_eq hwf _ hi]
      have hW : ∀ w : Wire α, w.lt i → w ≠ .var x →
          C.evalWire (update env x false) w = C.evalWire (update env x true) w := by
        intro w hw hnw
        cases w with
        | const _ => rfl
        | var y =>
          have hyx : y ≠ x := fun e => hnw (by rw [e])
          simp [B2Circuit.evalWire, update, hyx]
        | gate j => exact ih j hw (Nat.lt_trans hw hi)
      have ⟨hl, hr⟩ := hwf.1 i hi
      have ⟨hnl, hnr⟩ := hno_g i hi
      rw [hW _ hl hnl, hW _ hr hnr]
  apply hne
  simp only [B2Circuit.eval]
  cases hw : C.out with
  | const _ => rfl
  | var y =>
    have hyx : y ≠ x := fun e => hout (by rw [hw, e])
    simp [B2Circuit.evalWire, update, hyx]
  | gate j =>
    have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
    simp only [B2Circuit.evalWire]
    rw [hgate j hj]

theorem b2_dependsOn_fo_pos {α : Type} [DecidableEq α] {C : B2Circuit α} (hwf : C.WellFormed)
    {vars : List α} (hnd : vars.Nodup) (h2 : 2 ≤ vars.length)
    (hess : ∀ x ∈ vars, DependsOn C.eval x) :
    (∃ gOut < C.size, C.out = .gate gOut) ∧ ∀ x ∈ vars, 1 ≤ b2Fanout C (.var x) := by
  have hout_gate : ∃ gOut < C.size, C.out = .gate gOut := by
    cases hw : C.out with
    | const b =>
      cases hv : vars with
      | nil => rw [hv] at h2; simp at h2
      | cons x _ =>
        rcases hess x (by rw [hv]; exact List.mem_cons_self ..) with ⟨env, hne⟩
        simp [B2Circuit.eval, hw, B2Circuit.evalWire] at hne
    | var y =>
      cases hv : vars with
      | nil => rw [hv] at h2; simp at h2
      | cons x1 rest =>
        cases rest with
        | nil => rw [hv] at h2; simp at h2
        | cons x2 _ =>
          rw [hv, List.nodup_cons] at hnd
          have h12 : x1 ≠ x2 := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
          have hother : ∃ x ∈ vars, x ≠ y := by
            by_cases h1y : x1 = y
            · exact ⟨x2, by rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), fun h => h12 (h1y.trans h.symm)⟩
            · exact ⟨x1, by rw [hv]; exact List.mem_cons_self .., h1y⟩
          rcases hother with ⟨x, hxv, hxy⟩
          rcases hess x hxv with ⟨env, hne⟩
          simp [B2Circuit.eval, hw, B2Circuit.evalWire, update, Ne.symm hxy] at hne
    | gate j =>
      have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
      exact ⟨j, hj, rfl⟩
  refine ⟨hout_gate, fun x hx => ?_⟩
  rcases hout_gate with ⟨gOut, _, hgOut⟩
  have hne_out : C.out ≠ .var x := by rw [hgOut]; simp
  by_cases h0 : b2Fanout C (.var x) = 0
  · exact (b2_not_dependsOn_of_fo0 hwf h0 hne_out (hess x hx)).elim
  · omega

/-- Slot indicator bound for a single wire `w` across nodup `vars` and gates `0 .. m - 1`. -/
theorem b2_wire_indicator_le_one {α : Type} [DecidableEq α] (vars : List α) (hnd : vars.Nodup)
    (m : Nat) (w : Wire α) :
    (vars.map (fun x => if w = .var x then 1 else 0)).sum +
    sumNat (fun g => if w = .gate g then 1 else 0) m ≤ 1 := by
  have hvar_sum : ∀ (L : List α), L.Nodup → (L.map (fun x => if w = .var x then 1 else 0)).sum =
      match w with | .var y => if y ∈ L then 1 else 0 | _ => 0 := by
    intro L; induction L with
    | nil => intro _; cases w <;> simp
    | cons a r ih =>
      intro h; rw [List.nodup_cons] at h
      simp only [List.map_cons, List.sum_cons, ih h.2]
      cases w with
      | const _ => simp
      | gate _ => simp
      | var y =>
        by_cases hya : y = a
        · subst hya; simp [h.1]
        · simp [hya]
  have hgate_sum : ∀ k, sumNat (fun g => if w = .gate g then 1 else 0) k =
      match w with | .gate j => if j < k then 1 else 0 | _ => 0 := by
    intro k; induction k with
    | zero => cases w <;> simp [sumNat]
    | succ k ih =>
      simp only [sumNat, ih]
      cases w with
      | const _ => simp
      | var _ => simp
      | gate j =>
        by_cases hjk : j = k
        · subst hjk; simp
        · by_cases hlt : j < k
          · have hlt' : j < k + 1 := by omega
            simp [hjk, hlt, hlt']
          · have hlt' : ¬ (j < k + 1) := by omega
            simp [hjk, hlt, hlt']
  rw [hvar_sum vars hnd, hgate_sum m]
  cases w with
  | const _ => simp
  | var y => by_cases hy : y ∈ vars <;> simp [hy]
  | gate j => by_cases hj : j < m <;> simp [hj]

/-- Fundamental double-counting identity/inequality for `B_2` circuits:
    `∑_{x ∈ vars} fo(x) + ∑_{g < size} fo(g) ≤ 2 * C.size`. -/
theorem b2_total_fanout_le_two_size {α : Type} [DecidableEq α] (C : B2Circuit α)
    (vars : List α) (hnd : vars.Nodup) :
    (vars.map (fun x => b2Fanout C (.var x))).sum +
    sumNat (fun g => b2Fanout C (.gate g)) C.size ≤ 2 * C.size := by
  unfold b2Fanout
  rw [list_sum_map_sumNat, sumNat_swap (fun g i => b2SlotUses (C.gate i) (.gate g)) C.size C.size,
      ← sumNat_add]
  have htwo : 2 * C.size = sumNat (fun _ => 2) C.size := by
    have haux : ∀ k, sumNat (fun _ => 2) k = 2 * k := by
      intro k; induction k with
      | zero => rfl
      | succ m ih => simp [sumNat, ih]; omega
    exact (haux C.size).symm
  rw [htwo]
  apply sumNat_le
  intro i _
  have hL : (vars.map (fun x => b2SlotUses (C.gate i) (.var x))).sum =
      (vars.map (fun x => if (C.gate i).lhs = .var x then 1 else 0)).sum +
      (vars.map (fun x => if (C.gate i).rhs = .var x then 1 else 0)).sum :=
    list_sum_map_add vars _ _
  have hG : sumNat (fun g => b2SlotUses (C.gate i) (.gate g)) C.size =
      sumNat (fun g => if (C.gate i).lhs = .gate g then 1 else 0) C.size +
      sumNat (fun g => if (C.gate i).rhs = .gate g then 1 else 0) C.size := by
    rw [← sumNat_add]; rfl
  rw [hL, hG]
  have h1 := b2_wire_indicator_le_one vars hnd C.size (C.gate i).lhs
  have h2 := b2_wire_indicator_le_one vars hnd C.size (C.gate i).rhs
  omega

/-- **Universal Full-`B_2` Fanout-1 Lower Bound:**
    For ANY dead-gate-free (in particular, minimum-size) `B_2` circuit `C` computing `f` with
    `vars` (`Nodup`, `2 ≤ vars.length`) all essential:
      `2 * vars.length - 1 - b2Fanout1Count C vars ≤ C.size`. -/
theorem b2_fanout1_bound {α : Type} [DecidableEq α] {C : B2Circuit α}
    (hwf : C.WellFormed) (hnd_g : NoDeadB2Gates C)
    {vars : List α} (hnd : vars.Nodup) (h2 : 2 ≤ vars.length)
    (hess : ∀ x ∈ vars, DependsOn C.eval x) :
    2 * vars.length - 1 - b2Fanout1Count C vars ≤ C.size := by
  have ⟨⟨gOut, hgOut_lt, hgOut_eq⟩, hfo_var⟩ := b2_dependsOn_fo_pos hwf hnd h2 hess
  have htot := b2_total_fanout_le_two_size C vars hnd
  -- Gate fanout sum ≥ `C.size - 1` since every `g ≠ gOut` has `b2Fanout C (.gate g) ≥ 1`.
  have hgate_ge : C.size - 1 ≤ sumNat (fun g => b2Fanout C (.gate g)) C.size := by
    have haux : ∀ k, k ≤ C.size →
        (if gOut < k then k - 1 else k) ≤ sumNat (fun g => b2Fanout C (.gate g)) k := by
      intro k
      induction k with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        simp only [sumNat]
        by_cases hgm : gOut = m
        · subst hgm; simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true] at hih ⊢; omega
        · have hne : C.out ≠ .gate m := by rw [hgOut_eq]; intro h; exact hgm (Wire.gate.inj h)
          have h1 : 1 ≤ b2Fanout C (.gate m) := (hnd_g m (by omega)).resolve_left hne
          by_cases hlt : gOut < m
          · have hlt' : gOut < m + 1 := by omega
            simp only [hlt, hlt', ite_true] at hih ⊢; omega
          · have hlt' : ¬ (gOut < m + 1) := by omega
            simp only [hlt, hlt', ite_false] at hih ⊢; omega
    simpa [hgOut_lt] using haux C.size (Nat.le_refl _)
  -- Variable fanout sum + `b2Fanout1Count` ≥ `2 * vars.length`.
  have hvar_ge : 2 * vars.length ≤ (vars.map (fun x => b2Fanout C (.var x))).sum + b2Fanout1Count C vars := by
    unfold b2Fanout1Count
    have haux : ∀ L : List α, (∀ x ∈ L, 1 ≤ b2Fanout C (.var x)) →
        2 * L.length ≤ (L.map (fun x => b2Fanout C (.var x))).sum +
                       (L.filter (fun x => b2Fanout C (.var x) == 1)).length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a r ih =>
        intro h1
        have ha := h1 a (List.mem_cons_self ..)
        have hih := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hfa : b2Fanout C (.var a) = 1
        · simp [hfa]; omega
        · have hbf : (b2Fanout C (.var a) == 1) = false := beq_false_of_ne hfa
          simp [hbf]; omega
    exact haux vars hfo_var
  omega

/-- **Universal Full-`B_2` Essential-Variable Lower Bound:**
    For ANY function `f` with `vars` (`Nodup`) all essential, `B2LB f (vars.length - 1)`. -/
theorem b2_ess_rule {α : Type} [DecidableEq α] {f : BoolFn α}
    {vars : List α} (hnd : vars.Nodup) (hess : ∀ x ∈ vars, DependsOn f x) :
    B2LB f (vars.length - 1) := by
  intro C hwf hev
  by_cases h2 : 2 ≤ vars.length
  · rcases b2_exists_min_circuit C hwf hev with ⟨C', hmin, hle⟩
    have hnd_g := b2_min_no_dead_gates hmin
    have hfb := b2_fanout1_bound hmin.1 hnd_g hnd h2 (by rw [hmin.2.1]; exact hess)
    have hf1_le : b2Fanout1Count C' vars ≤ vars.length := List.length_filter_le ..
    omega
  · omega

/-! ## Section 3: Read-Once `B_2` Trees and Elimination of XOR/XNOR on Monotone Functions -/

/-- A binary formula tree over the full binary basis `B_2`. -/
inductive B2Tree (α : Type) where
  | leaf (x : α)
  | node (op : Bool → Bool → Bool) (l r : B2Tree α)

def B2Tree.eval {α : Type} : B2Tree α → (α → Bool) → Bool
  | .leaf x, env => env x
  | .node op l r, env => op (l.eval env) (r.eval env)

def B2Tree.vars {α : Type} : B2Tree α → List α
  | .leaf x => [x]
  | .node _ l r => l.vars ++ r.vars

theorem B2Tree.eval_congr {α : Type} (T : B2Tree α) {e1 e2 : α → Bool}
    (hag : ∀ x ∈ T.vars, e1 x = e2 x) : T.eval e1 = T.eval e2 := by
  induction T with
  | leaf x => exact hag x (List.mem_cons_self ..)
  | node op l r ihl ihr =>
    simp only [B2Tree.eval]
    rw [ihl (fun x hx => hag x (List.mem_append_left _ hx)),
        ihr (fun x hx => hag x (List.mem_append_right _ hx))]

theorem B2Tree.vars_nonempty {α : Type} (T : B2Tree α) : T.vars ≠ [] := by
  induction T with
  | leaf _ => simp [B2Tree.vars]
  | node _ l _ ihl _ =>
    simp only [B2Tree.vars]
    intro h; exact ihl (List.append_eq_nil_iff.mp h).1

def IsMonotoneFn {α : Type} (f : BoolFn α) : Prop :=
  ∀ e1 e2 : α → Bool, (∀ z, e1 z = true → e2 z = true) → f e1 = true → f e2 = true

def IsAntitoneFn {α : Type} (f : BoolFn α) : Prop :=
  ∀ e1 e2 : α → Bool, (∀ z, e1 z = true → e2 z = true) → f e2 = true → f e1 = true

/-- **Unate Read-Once `B_2` Tree Elimination of XOR/XNOR:**
    Every read-once `B_2` tree whose leaves are all essential and whose semantics is monotone
    (or antitone) can be converted into an equivalent read-once De Morgan formula `DMFormula`
    over `{AND, OR, NOT}` with the exact same leaf list! -/
theorem dmFormula_of_unate_b2Tree {α : Type} [DecidableEq α] (T : B2Tree α)
    (hnd : T.vars.Nodup) (hess : ∀ x ∈ T.vars, DependsOn T.eval x)
    (hunate : IsMonotoneFn T.eval ∨ IsAntitoneFn T.eval) :
    ∃ φ : DMFormula α, φ.vars = T.vars ∧ ∀ env, φ.eval env = T.eval env := by
  induction T with
  | leaf x =>
    exact ⟨.var x false, rfl, fun env => by simp [DMFormula.eval, B2Tree.eval]⟩
  | node op l r ihl ihr =>
    simp only [B2Tree.vars, List.nodup_append] at hnd
    have hdisj : ∀ x ∈ l.vars, x ∉ r.vars := fun x hxl hxr => hnd.2.2 x hxl x hxr rfl
    -- Helper: splice two environments along `l.vars` vs complement.
    let splice : (α → Bool) → (α → Bool) → (α → Bool) :=
      fun eL eR z => if z ∈ l.vars then eL z else eR z
    have hspl_l : ∀ eL eR, l.eval (splice eL eR) = l.eval eL := fun eL eR =>
      B2Tree.eval_congr l (fun x hx => by simp [splice, hx])
    have hspl_r : ∀ eL eR, r.eval (splice eL eR) = r.eval eR := fun eL eR =>
      B2Tree.eval_congr r (fun x hx => by
        have hnl : x ∉ l.vars := fun hl => hdisj x hl hx
        simp [splice, hnl])
    -- Every `x ∈ l.vars` is essential in `l.eval`, and every `y ∈ r.vars` is essential in `r.eval`.
    have hl_ess : ∀ x ∈ l.vars, DependsOn l.eval x := by
      intro x hxl
      rcases hess x (List.mem_append_left _ hxl) with ⟨env, hne⟩
      refine ⟨env, fun heq => hne ?_⟩
      have hxr : x ∉ r.vars := hdisj x hxl
      have hr_eq : r.eval (update env x false) = r.eval (update env x true) :=
        B2Tree.eval_congr r (fun z hz => by
          have hzx : z ≠ x := fun e => hxr (e ▸ hz)
          simp [update, hzx])
      simp only [B2Tree.eval, heq, hr_eq]
    have hr_ess : ∀ y ∈ r.vars, DependsOn r.eval y := by
      intro y hyr
      rcases hess y (List.mem_append_right _ hyr) with ⟨env, hne⟩
      refine ⟨env, fun heq => hne ?_⟩
      have hyl : y ∉ l.vars := fun hl => hdisj y hl hyr
      have hl_eq : l.eval (update env y false) = l.eval (update env y true) :=
        B2Tree.eval_congr l (fun z hz => by
          have hzy : z ≠ y := fun e => hyl (e ▸ hz)
          simp [update, hzy])
      simp only [B2Tree.eval, hl_eq, heq]
    -- Both `l.eval` and `r.eval` take both values `false` and `true`!
    have hl_vals : ∃ eL0 eL1, l.eval eL0 = false ∧ l.eval eL1 = true := by
      cases hlv : l.vars with
      | nil => exact (l.vars_nonempty hlv).elim
      | cons x _ =>
        rcases hl_ess x (by rw [hlv]; exact List.mem_cons_self ..) with ⟨env, hne⟩
        cases h0 : l.eval (update env x false) <;> cases h1 : l.eval (update env x true)
        · exact (hne (by rw [h0, h1])).elim
        · exact ⟨update env x false, update env x true, h0, h1⟩
        · exact ⟨update env x true, update env x false, h1, h0⟩
        · exact (hne (by rw [h0, h1])).elim
    have hr_vals : ∃ eR0 eR1, r.eval eR0 = false ∧ r.eval eR1 = true := by
      cases hrv : r.vars with
      | nil => exact (r.vars_nonempty hrv).elim
      | cons y _ =>
        rcases hr_ess y (by rw [hrv]; exact List.mem_cons_self ..) with ⟨env, hne⟩
        cases h0 : r.eval (update env y false) <;> cases h1 : r.eval (update env y true)
        · exact (hne (by rw [h0, h1])).elim
        · exact ⟨update env y false, update env y true, h0, h1⟩
        · exact ⟨update env y true, update env y false, h1, h0⟩
        · exact (hne (by rw [h0, h1])).elim
    rcases hl_vals with ⟨eL0, eL1, hL0, hL1⟩
    rcases hr_vals with ⟨eR0, eR1, hR0, hR1⟩
    -- Pick a witness variable `x0 ∈ l.vars` for ruling out constant/projection/XOR/XNOR!
    have hx0_ex : ∃ x0 ∈ l.vars, ∃ eLx, l.eval (update eLx x0 false) ≠ l.eval (update eLx x0 true) := by
      cases hlv : l.vars with
      | nil => exact (l.vars_nonempty hlv).elim
      | cons x _ =>
        rcases hl_ess x (by rw [hlv]; exact List.mem_cons_self ..) with ⟨eLx, hne⟩
        exact ⟨x, List.mem_cons_self .., eLx, hne⟩
    have hy0_ex : ∃ y0 ∈ r.vars, ∃ eRy, r.eval (update eRy y0 false) ≠ r.eval (update eRy y0 true) := by
      cases hrv : r.vars with
      | nil => exact (r.vars_nonempty hrv).elim
      | cons y _ =>
        rcases hr_ess y (by rw [hrv]; exact List.mem_cons_self ..) with ⟨eRy, hne⟩
        exact ⟨y, List.mem_cons_self .., eRy, hne⟩
    rcases hx0_ex with ⟨x0, hx0, eLx, hne_x0⟩
    rcases hy0_ex with ⟨y0, hy0, eRy, hne_y0⟩
    -- Helper: `op` cannot ignore its first or second argument.
    have hop_dep_l : ¬ (op false false = op true false ∧ op false true = op true true) := by
      rintro ⟨h0, h1⟩
      rcases hess x0 (List.mem_append_left _ hx0) with ⟨env, hne⟩
      apply hne
      have hxr : x0 ∉ r.vars := hdisj x0 hx0
      have hreq : r.eval (update env x0 false) = r.eval (update env x0 true) :=
        B2Tree.eval_congr r (fun z hz => by simp [update, show z ≠ x0 from fun e => hxr (e ▸ hz)])
      simp only [B2Tree.eval, hreq]
      cases r.eval (update env x0 true) <;> cases l.eval (update env x0 false) <;>
        cases l.eval (update env x0 true) <;> simp_all
    have hop_dep_r : ¬ (op false false = op false true ∧ op true false = op true true) := by
      rintro ⟨h0, h1⟩
      rcases hess y0 (List.mem_append_right _ hy0) with ⟨env, hne⟩
      apply hne
      have hyl : y0 ∉ l.vars := fun hl => hdisj y0 hl hy0
      have hleq : l.eval (update env y0 false) = l.eval (update env y0 true) :=
        B2Tree.eval_congr l (fun z hz => by simp [update, show z ≠ y0 from fun e => hyl (e ▸ hz)])
      simp only [B2Tree.eval, hleq]
      cases l.eval (update env y0 true) <;> cases r.eval (update env y0 false) <;>
        cases r.eval (update env y0 true) <;> simp_all
    -- Helper: `op` cannot be XOR (`false, true, true, false`) or XNOR (`true, false, false, true`)!
    have hop_not_parity : ¬ (op false false = op true true ∧ op false true = op true false ∧ op false false ≠ op false true) := by
      rintro ⟨h00_11, h01_10, hne_p⟩
      have hflip : ∀ bR eR, r.eval eR = bR →
          (B2Tree.node op l r).eval (update (splice eLx eR) x0 false) = op (l.eval (update eLx x0 false)) bR ∧
          (B2Tree.node op l r).eval (update (splice eLx eR) x0 true) = op (l.eval (update eLx x0 true)) bR := by
        intro bR eR hbR
        have hupd : ∀ b, update (splice eLx eR) x0 b = splice (update eLx x0 b) eR := by
          intro b; funext z; by_cases hzx : z = x0
          · subst hzx; simp [update, splice, hx0]
          · simp [update, splice, hzx]
        simp only [hupd, B2Tree.eval, hspl_l, hspl_r, hbR]
        exact ⟨trivial, trivial⟩
      have ⟨h0f, h0t⟩ := hflip false eR0 hR0
      have ⟨h1f, h1t⟩ := hflip true eR1 hR1
      have hle_upd : ∀ e : α → Bool, ∀ z, update e x0 false z = true → update e x0 true z = true := by
        intro e z hz; by_cases hzx : z = x0
        · subst hzx; simp [update]
        · simpa [update, hzx] using hz
      rcases hunate with hmon | hant
      · have hm0 := hmon _ _ (hle_upd (splice eLx eR0))
        have hm1 := hmon _ _ (hle_upd (splice eLx eR1))
        rw [h0f, h0t] at hm0; rw [h1f, h1t] at hm1
        cases hl0 : l.eval (update eLx x0 false) <;> cases hl1 : l.eval (update eLx x0 true) <;>
          cases h00 : op false false <;> cases h01 : op false true <;> simp_all
      · have ha0 := hant _ _ (hle_upd (splice eLx eR0))
        have ha1 := hant _ _ (hle_upd (splice eLx eR1))
        rw [h0f, h0t] at ha0; rw [h1f, h1t] at ha1
        cases hl0 : l.eval (update eLx x0 false) <;> cases hl1 : l.eval (update eLx x0 true) <;>
          cases h00 : op false false <;> cases h01 : op false true <;> simp_all
    -- Helper: if `op · bR` is `id` (resp. `not`), `l.eval` inherits unateness; symmetrically for `r.eval`.
    have hl_unate_of : ∀ bR (eR : α → Bool), r.eval eR = bR → op false bR ≠ op true bR →
        IsMonotoneFn l.eval ∨ IsAntitoneFn l.eval := by
      intro bR eR hbR hdiff
      have hle_spl : ∀ e1 e2 : α → Bool, (∀ z, e1 z = true → e2 z = true) →
          ∀ z, splice e1 eR z = true → splice e2 eR z = true := by
        intro e1 e2 hle z hz
        simp only [splice] at hz ⊢
        by_cases hzl : z ∈ l.vars
        · simp only [hzl, ite_true] at hz ⊢; exact hle z hz
        · simp only [hzl, ite_false] at hz ⊢; exact hz
      cases hfb : op false bR <;> cases htb : op true bR
      · exact (hdiff (by rw [hfb, htb])).elim
      · rcases hunate with hmon | hant
        · left; intro e1 e2 hle h1
          have hm := hmon _ _ (hle_spl e1 e2 hle)
          simp only [B2Tree.eval, hspl_l, hspl_r, hbR, h1, htb] at hm
          cases h2 : l.eval e2
          · rw [h2, hfb] at hm; cases hm trivial
          · rfl
        · right; intro e1 e2 hle h2
          have ha := hant _ _ (hle_spl e1 e2 hle)
          simp only [B2Tree.eval, hspl_l, hspl_r, hbR, h2, htb] at ha
          cases h1 : l.eval e1
          · rw [h1, hfb] at ha; cases ha trivial
          · rfl
      · rcases hunate with hmon | hant
        · right; intro e1 e2 hle h2
          have hm := hmon _ _ (hle_spl e1 e2 hle)
          cases h1 : l.eval e1
          · simp only [B2Tree.eval, hspl_l, hspl_r, hbR, h1, h2, hfb, htb] at hm
            cases hm trivial
          · rfl
        · left; intro e1 e2 hle h1
          have ha := hant _ _ (hle_spl e1 e2 hle)
          cases h2 : l.eval e2
          · simp only [B2Tree.eval, hspl_l, hspl_r, hbR, h1, h2, hfb, htb] at ha
            cases ha trivial
          · rfl
      · exact (hdiff (by rw [hfb, htb])).elim
    have hr_unate_of : ∀ bL (eL : α → Bool), l.eval eL = bL → op bL false ≠ op bL true →
        IsMonotoneFn r.eval ∨ IsAntitoneFn r.eval := by
      intro bL eL hbL hdiff
      have hle_spl : ∀ e1 e2 : α → Bool, (∀ z, e1 z = true → e2 z = true) →
          ∀ z, splice eL e1 z = true → splice eL e2 z = true := by
        intro e1 e2 hle z hz
        simp only [splice] at hz ⊢
        by_cases hzl : z ∈ l.vars
        · simp only [hzl, ite_true] at hz ⊢; exact hz
        · simp only [hzl, ite_false] at hz ⊢; exact hle z hz
      cases hbf : op bL false <;> cases hbt : op bL true
      · exact (hdiff (by rw [hbf, hbt])).elim
      · rcases hunate with hmon | hant
        · left; intro e1 e2 hle h1
          have hm := hmon _ _ (hle_spl e1 e2 hle)
          simp only [B2Tree.eval, hspl_l, hspl_r, hbL, h1, hbt] at hm
          cases h2 : r.eval e2
          · rw [h2, hbf] at hm; cases hm trivial
          · rfl
        · right; intro e1 e2 hle h2
          have ha := hant _ _ (hle_spl e1 e2 hle)
          simp only [B2Tree.eval, hspl_l, hspl_r, hbL, h2, hbt] at ha
          cases h1 : r.eval e1
          · rw [h1, hbf] at ha; cases ha trivial
          · rfl
      · rcases hunate with hmon | hant
        · right; intro e1 e2 hle h2
          have hm := hmon _ _ (hle_spl e1 e2 hle)
          cases h1 : r.eval e1
          · simp only [B2Tree.eval, hspl_l, hspl_r, hbL, h1, h2, hbf, hbt] at hm
            cases hm trivial
          · rfl
        · left; intro e1 e2 hle h1
          have ha := hant _ _ (hle_spl e1 e2 hle)
          cases h2 : r.eval e2
          · simp only [B2Tree.eval, hspl_l, hspl_r, hbL, h1, h2, hbf, hbt] at ha
            cases ha trivial
          · rfl
      · exact (hdiff (by rw [hbf, hbt])).elim
    -- Now case-split on all 16 truth tables of `op`: 8 impossible, 8 are exact De Morgan gates!
    have hl_unate : IsMonotoneFn l.eval ∨ IsAntitoneFn l.eval := by
      by_cases h0 : op false false ≠ op true false
      · exact hl_unate_of false eR0 hR0 h0
      · have h1 : op false true ≠ op true true := by
          intro heq; exact hop_dep_l ⟨Classical.byContradiction h0, heq⟩
        exact hl_unate_of true eR1 hR1 h1
    have hr_unate : IsMonotoneFn r.eval ∨ IsAntitoneFn r.eval := by
      by_cases h0 : op false false ≠ op false true
      · exact hr_unate_of false eL0 hL0 h0
      · have h1 : op true false ≠ op true true := by
          intro heq; exact hop_dep_r ⟨Classical.byContradiction h0, heq⟩
        exact hr_unate_of true eL1 hL1 h1
    rcases ihl hnd.1 hl_ess hl_unate with ⟨φl, hvl, hevl⟩
    rcases ihr hnd.2.1 hr_ess hr_unate with ⟨φr, hvr, hevr⟩
    -- Express `op` as `(g.eval (a ^^ na) (b ^^ nb)) ^^ nout` for all 8 surviving truth tables!
    have hdm_op : ∃ (g : GateOp) (na nb nout : Bool),
        ∀ a b, xor (g.eval (xor a na) (xor b nb)) nout = op a b := by
      cases h00 : op false false <;> cases h01 : op false true <;>
      cases h10 : op true false <;> cases h11 : op true true
      · exact (hop_dep_l ⟨by rw [h00, h10], by rw [h01, h11]⟩).elim
      · exact ⟨.and, false, false, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact ⟨.and, false, true, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact (hop_dep_r ⟨by rw [h00, h01], by rw [h10, h11]⟩).elim
      · exact ⟨.and, true, false, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact (hop_dep_l ⟨by rw [h00, h10], by rw [h01, h11]⟩).elim
      · exact (hop_not_parity ⟨by rw [h00, h11], by rw [h01, h10], by rw [h00, h01]; simp⟩).elim
      · exact ⟨.or, false, false, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact ⟨.and, true, true, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact (hop_not_parity ⟨by rw [h00, h11], by rw [h01, h10], by rw [h00, h01]; simp⟩).elim
      · exact (hop_dep_l ⟨by rw [h00, h10], by rw [h01, h11]⟩).elim
      · exact ⟨.or, false, true, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact (hop_dep_r ⟨by rw [h00, h01], by rw [h10, h11]⟩).elim
      · exact ⟨.or, true, false, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact ⟨.or, true, true, false, fun a b => by cases a <;> cases b <;> simp_all [GateOp.eval]⟩
      · exact (hop_dep_l ⟨by rw [h00, h10], by rw [h01, h11]⟩).elim
    rcases hdm_op with ⟨g, na, nb, nout, hgate_eq⟩
    refine ⟨.op g (φl.flip na) (φr.flip nb) nout, ?_, fun env => ?_⟩
    · simp [DMFormula.vars, DMFormula.vars_flip, hvl, hvr, B2Tree.vars]
    · simp only [DMFormula.eval, DMFormula.eval_flip, hevl, hevr, B2Tree.eval]
      exact hgate_eq (l.eval env) (r.eval env)

/-! ## Section 4: Extracting a Read-Once `B2Tree` from a Size `≤ |vars| - 1` `B_2` Circuit -/

/-- Unfold a `B2Circuit` from wire `w` with recursion fuel `bound` into a `B2Tree`. -/
def b2WireToTree {α : Type} (dflt : α) (C : B2Circuit α) : Nat → Wire α → B2Tree α
  | _, .const _ => .leaf dflt
  | _, .var x   => .leaf x
  | 0, .gate _  => .leaf dflt
  | bound + 1, .gate j =>
    let g := C.gate j
    .node g.op (b2WireToTree dflt C bound g.lhs) (b2WireToTree dflt C bound g.rhs)

/-- All wires reachable from `w` in `C` (with recursion fuel `bound`). -/
def b2ReachWires {α : Type} (C : B2Circuit α) : Nat → Wire α → List (Wire α)
  | _, .const b => [.const b]
  | _, .var x   => [.var x]
  | 0, .gate j  => [.gate j]
  | bound + 1, .gate j =>
    let g := C.gate j
    .gate j :: (b2ReachWires C bound g.lhs ++ b2ReachWires C bound g.rhs)

theorem b2ReachWires_self {α : Type} (C : B2Circuit α) (bound : Nat) (w : Wire α) :
    w ∈ b2ReachWires C bound w := by
  cases w with
  | const _ => simp [b2ReachWires]
  | var _ => simp [b2ReachWires]
  | gate j => cases bound <;> simp [b2ReachWires]

theorem b2ReachWires_congr {α : Type} {C : B2Circuit α} (hwf : C.WellFormed) :
    ∀ b1 b2 (w : Wire α), w.lt C.size → w.lt b1 → w.lt b2 →
      b2ReachWires C b1 w = b2ReachWires C b2 w := by
  intro b1
  induction b1 with
  | zero =>
    intro b2 w _ h1 _
    cases w with
    | const _ => cases b2 <;> rfl
    | var _ => cases b2 <;> rfl
    | gate j => exact (Nat.not_lt_zero j h1).elim
  | succ b1 ih =>
    intro b2 w hw h1 h2
    cases w with
    | const _ => cases b2 <;> rfl
    | var _ => cases b2 <;> rfl
    | gate j =>
      cases b2 with
      | zero => exact (Nat.not_lt_zero j h2).elim
      | succ b2 =>
        have hj : j < C.size := hw
        have ⟨hl, hr⟩ := hwf.1 j hj
        have h1' : j < b1 + 1 := h1
        have h2' : j < b2 + 1 := h2
        simp only [b2ReachWires]
        congr 2
        · exact ih b2 _ (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega))
        · exact ih b2 _ (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega))

theorem b2ReachWires_lt {α : Type} {C : B2Circuit α} (hwf : C.WellFormed) :
    ∀ b (w u : Wire α), w.lt C.size → w.lt b → u ∈ b2ReachWires C b w →
      u = w ∨ ∃ p < C.size, .gate p ∈ b2ReachWires C b w ∧
        ((C.gate p).lhs = u ∨ (C.gate p).rhs = u) ∧ (match w with | .gate j => p ≤ j | _ => False) := by
  intro b
  induction b with
  | zero =>
    intro w u _ hlt hu
    cases w with
    | const _ => simp [b2ReachWires] at hu; exact Or.inl hu
    | var _ => simp [b2ReachWires] at hu; exact Or.inl hu
    | gate j => exact (Nat.not_lt_zero j hlt).elim
  | succ b ih =>
    intro w u hw hlt hu
    cases w with
    | const _ => simp [b2ReachWires] at hu; exact Or.inl hu
    | var _ => simp [b2ReachWires] at hu; exact Or.inl hu
    | gate j =>
      have hj : j < C.size := hw
      have hjb : j < b + 1 := hlt
      simp only [b2ReachWires, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hul | hur
      · exact Or.inl rfl
      · have ⟨hl, _⟩ := hwf.1 j hj
        rcases ih (C.gate j).lhs u (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) hul with
          rfl | ⟨p, hp, hpmem, hpuse, hple⟩
        · exact Or.inr ⟨j, hj, List.mem_cons_self .., Or.inl rfl, Nat.le_refl j⟩
        · refine Or.inr ⟨p, hp, List.mem_cons_of_mem _ (List.mem_append_left _ hpmem), hpuse, ?_⟩
          cases hwl : (C.gate j).lhs with
          | const _ => rw [hwl] at hple; exact hple.elim
          | var _ => rw [hwl] at hple; exact hple.elim
          | gate q => rw [hwl] at hple hl; exact Nat.le_of_lt (Nat.lt_of_le_of_lt hple hl)
      · have ⟨_, hr⟩ := hwf.1 j hj
        rcases ih (C.gate j).rhs u (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) hur with
          rfl | ⟨p, hp, hpmem, hpuse, hple⟩
        · exact Or.inr ⟨j, hj, List.mem_cons_self .., Or.inr rfl, Nat.le_refl j⟩
        · refine Or.inr ⟨p, hp, List.mem_cons_of_mem _ (List.mem_append_right _ hpmem), hpuse, ?_⟩
          cases hwr : (C.gate j).rhs with
          | const _ => rw [hwr] at hple; exact hple.elim
          | var _ => rw [hwr] at hple; exact hple.elim
          | gate q => rw [hwr] at hple hr; exact Nat.le_of_lt (Nat.lt_of_le_of_lt hple hr)

theorem b2WireToTree_var_mem_reach {α : Type} (dflt : α) {C : B2Circuit α}
    (hwf : C.WellFormed)
    (hno_c : ∀ i < C.size, (∀ b, (C.gate i).lhs ≠ .const b) ∧ (∀ b, (C.gate i).rhs ≠ .const b)) :
    ∀ b (w : Wire α), w.lt C.size → w.lt b → (∀ c, w ≠ .const c) →
      ∀ x ∈ (b2WireToTree dflt C b w).vars, .var x ∈ b2ReachWires C b w := by
  intro b
  induction b with
  | zero =>
    intro w _ hb hnc x hx
    cases w with
    | const c => exact (hnc c rfl).elim
    | var y =>
      simp only [b2WireToTree, B2Tree.vars, List.mem_singleton] at hx
      subst hx; simp [b2ReachWires]
    | gate j => exact (Nat.not_lt_zero j hb).elim
  | succ b ih =>
    intro w hw hb hnc x hx
    cases w with
    | const c => exact (hnc c rfl).elim
    | var y =>
      simp only [b2WireToTree, B2Tree.vars, List.mem_singleton] at hx
      subst hx; simp [b2ReachWires]
    | gate j =>
      have hj : j < C.size := hw
      have hjb : j < b + 1 := hb
      have ⟨hl, hr⟩ := hwf.1 j hj
      have ⟨hnl, hnr⟩ := hno_c j hj
      simp only [b2WireToTree, B2Tree.vars, List.mem_append] at hx
      simp only [b2ReachWires, List.mem_cons, List.mem_append]
      rcases hx with hxl | hxr
      · right; left
        exact ih _ (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) hnl x hxl
      · right; right
        exact ih _ (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) hnr x hxr

theorem b2WireToTree_eval {α : Type} (dflt : α) {C : B2Circuit α}
    (hwf : C.WellFormed)
    (hno_c : ∀ i < C.size, (∀ b, (C.gate i).lhs ≠ .const b) ∧ (∀ b, (C.gate i).rhs ≠ .const b))
    (env : α → Bool) :
    ∀ b (w : Wire α), w.lt C.size → w.lt b → (∀ c, w ≠ .const c) →
      (b2WireToTree dflt C b w).eval env = C.evalWire env w := by
  intro b
  induction b with
  | zero =>
    intro w _ hb hnc
    cases w with
    | const c => exact (hnc c rfl).elim
    | var y => rfl
    | gate j => exact (Nat.not_lt_zero j hb).elim
  | succ b ih =>
    intro w hw hb hnc
    cases w with
    | const c => exact (hnc c rfl).elim
    | var y => rfl
    | gate j =>
      have hj : j < C.size := hw
      have hjb : j < b + 1 := hb
      have ⟨hl, hr⟩ := hwf.1 j hj
      have ⟨hnl, hnr⟩ := hno_c j hj
      simp only [b2WireToTree, B2Tree.eval, B2Circuit.evalWire]
      rw [B2Circuit.evalGate_eq hwf env hj,
          ih _ (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) hnl,
          ih _ (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) hnr]

def wireRank {α : Type} : Wire α → Nat
  | .const _ => 0
  | .var _   => 0
  | .gate j  => j + 1

theorem wireRank_le_of_lt {α : Type} {w : Wire α} {k : Nat} (hw : w.lt k) : wireRank w ≤ k := by
  cases w with
  | const _ => exact Nat.zero_le k
  | var _ => exact Nat.zero_le k
  | gate j => exact hw

/-- If every wire in `C` has fanout `≤ 1`, two distinct wires sharing a reachable wire
    must be ancestor/descendant of one another. -/
theorem b2ReachWires_ancestor_of_fo1 {α : Type} [DecidableEq α] {C : B2Circuit α}
    (hwf : C.WellFormed) (hfo1 : ∀ w : Wire α, b2Fanout C w ≤ 1) :
    ∀ m (w1 w2 : Wire α), w1.lt C.size → w2.lt C.size →
      wireRank w1 + wireRank w2 ≤ m →
      w1 ≠ w2 → (∃ u, u ∈ b2ReachWires C C.size w1 ∧ u ∈ b2ReachWires C C.size w2) →
      w1 ∈ b2ReachWires C C.size w2 ∨ w2 ∈ b2ReachWires C C.size w1 := by
  -- Helper: unique gate consumer for any wire `u`.
  have huniq_gate : ∀ u (p1 p2 : Nat), p1 < C.size → p2 < C.size →
      ((C.gate p1).lhs = u ∨ (C.gate p1).rhs = u) →
      ((C.gate p2).lhs = u ∨ (C.gate p2).rhs = u) → p1 = p2 := by
    intro u p1 p2 hp1 hp2 hu1 hu2
    apply Classical.byContradiction
    intro hne
    have hs1 : 1 ≤ b2SlotUses (C.gate p1) u := by unfold b2SlotUses; rcases hu1 with h | h <;> simp [h]
    have hs2 : 1 ≤ b2SlotUses (C.gate p2) u := by unfold b2SlotUses; rcases hu2 with h | h <;> simp [h]
    have hsum : b2SlotUses (C.gate p1) u + b2SlotUses (C.gate p2) u ≤ b2Fanout C u := by
      unfold b2Fanout
      have haux : ∀ k, p1 < k → p2 < k → p1 ≠ p2 →
          b2SlotUses (C.gate p1) u + b2SlotUses (C.gate p2) u ≤ sumNat (fun i => b2SlotUses (C.gate i) u) k := by
        intro k; induction k with
        | zero => intro h; omega
        | succ n ih =>
          intro h1 h2 hne'
          simp only [sumNat]
          by_cases h1n : p1 = n
          · subst h1n
            have := sumNat_ge_of_elem (f := fun i => b2SlotUses (C.gate i) u) (by omega : p2 < p1)
            omega
          · by_cases h2n : p2 = n
            · subst h2n
              have := sumNat_ge_of_elem (f := fun i => b2SlotUses (C.gate i) u) (by omega : p1 < p2)
              omega
            · have := ih (by omega) (by omega) hne'; omega
      exact haux C.size hp1 hp2 hne
    have := hfo1 u; omega
  intro m
  induction m with
  | zero =>
    intro w1 w2 hw1 hw2 hmeas hne ⟨u, hu1, hu2⟩
    have h1 := b2ReachWires_lt hwf C.size w1 u hw1 hw1 hu1
    have h2 := b2ReachWires_lt hwf C.size w2 u hw2 hw2 hu2
    cases w1 <;> cases w2 <;> simp [wireRank] at hmeas
    · rcases h1 with rfl | ⟨_, _, _, _, hf⟩
      · rcases h2 with h2' | ⟨_, _, _, _, hf2⟩
        · exact (hne h2').elim
        · exact hf2.elim
      · exact hf.elim
    · rcases h1 with rfl | ⟨_, _, _, _, hf⟩
      · rcases h2 with h2' | ⟨_, _, _, _, hf2⟩
        · exact (hne h2').elim
        · exact hf2.elim
      · exact hf.elim
    · rcases h1 with rfl | ⟨_, _, _, _, hf⟩
      · rcases h2 with h2' | ⟨_, _, _, _, hf2⟩
        · exact (hne h2').elim
        · exact hf2.elim
      · exact hf.elim
    · rcases h1 with rfl | ⟨_, _, _, _, hf⟩
      · rcases h2 with h2' | ⟨_, _, _, _, hf2⟩
        · exact (hne h2').elim
        · exact hf2.elim
      · exact hf.elim
  | succ m ih =>
    intro w1 w2 hw1 hw2 hmeas hne ⟨u, hu1, hu2⟩
    by_cases hu_w1 : u = w1
    · subst hu_w1; exact Or.inl hu2
    · by_cases hu_w2 : u = w2
      · subst hu_w2; exact Or.inr hu1
      · rcases b2ReachWires_lt hwf C.size w1 u hw1 hw1 hu1 with rfl | ⟨_, _, _, _, hle1⟩
        · exact (hu_w1 rfl).elim
        rcases b2ReachWires_lt hwf C.size w2 u hw2 hw2 hu2 with rfl | ⟨_, _, _, _, hle2⟩
        · exact (hu_w2 rfl).elim
        cases w1 with
        | const _ => exact hle1.elim
        | var _ => exact hle1.elim
        | gate g1 =>
          cases w2 with
          | const _ => exact hle2.elim
          | var _ => exact hle2.elim
          | gate g2 =>
            have hg1 : g1 < C.size := hw1
            have hg2 : g2 < C.size := hw2
            have hgne : g1 ≠ g2 := fun e => hne (by rw [e])
            -- Handle symmetry via a local helper for `a < b`:
            have hstep : ∀ a b, a < C.size → b < C.size → a < b → (a + 1) + (b + 1) ≤ m + 1 →
                u ∈ b2ReachWires C C.size (.gate a) → u ∈ b2ReachWires C C.size (.gate b) →
                Wire.gate a ∈ b2ReachWires C C.size (.gate b) ∨ Wire.gate b ∈ b2ReachWires C C.size (.gate a) := by
              intro a b ha hb hab hm' hua hub
              have hrb : b2ReachWires C C.size (.gate b) = b2ReachWires C (b + 1) (.gate b) :=
                b2ReachWires_congr hwf C.size (b + 1) (.gate b) hb hb (Nat.lt_succ_self b)
              have hub' := hub
              rw [hrb] at hub'
              simp only [b2ReachWires, List.mem_cons, List.mem_append] at hub'
              rcases hub' with hgb | hul | hur
              · exact Or.inr (hgb ▸ hua)
              · have ⟨hlb, _⟩ := hwf.1 b hb
                let c := (C.gate b).lhs
                have hc_lt : c.lt b := hlb
                have hc_sz : c.lt C.size := wire_lt_mono hlb (by omega)
                have huc : u ∈ b2ReachWires C C.size c := by
                  rwa [b2ReachWires_congr hwf C.size b c hc_sz hc_sz hc_lt]
                have hcb_mem : ∀ z ∈ b2ReachWires C C.size c, z ∈ b2ReachWires C C.size (.gate b) := by
                  intro z hz
                  rw [hrb]; simp only [b2ReachWires, List.mem_cons, List.mem_append]
                  right; left
                  rwa [← b2ReachWires_congr hwf C.size b c hc_sz hc_sz hc_lt]
                by_cases hca : c = .gate a
                · left; exact hcb_mem (.gate a) (hca ▸ b2ReachWires_self C C.size c)
                · have hcm : wireRank c ≤ b := wireRank_le_of_lt hc_lt
                  have hmeas' : wireRank (.gate a : Wire α) + wireRank c ≤ m := by
                    change (a + 1) + wireRank c ≤ m; omega
                  rcases ih (.gate a) c ha hc_sz hmeas' (Ne.symm hca) ⟨u, hua, huc⟩ with ha_in_c | hc_in_a
                  · exact Or.inl (hcb_mem (.gate a) ha_in_c)
                  · exfalso
                    rcases b2ReachWires_lt hwf C.size (.gate a) c ha ha hc_in_a with hce | ⟨p, hp, _, hpuse, hpa⟩
                    · exact hca hce
                    · have hpb : p = b := huniq_gate c p b hp hb hpuse (Or.inl rfl)
                      omega
              · have ⟨_, hrb_lt⟩ := hwf.1 b hb
                let c := (C.gate b).rhs
                have hc_lt : c.lt b := hrb_lt
                have hc_sz : c.lt C.size := wire_lt_mono hrb_lt (by omega)
                have huc : u ∈ b2ReachWires C C.size c := by
                  rwa [b2ReachWires_congr hwf C.size b c hc_sz hc_sz hc_lt]
                have hcb_mem : ∀ z ∈ b2ReachWires C C.size c, z ∈ b2ReachWires C C.size (.gate b) := by
                  intro z hz
                  rw [hrb]; simp only [b2ReachWires, List.mem_cons, List.mem_append]
                  right; right
                  rwa [← b2ReachWires_congr hwf C.size b c hc_sz hc_sz hc_lt]
                by_cases hca : c = .gate a
                · left; exact hcb_mem (.gate a) (hca ▸ b2ReachWires_self C C.size c)
                · have hcm : wireRank c ≤ b := wireRank_le_of_lt hc_lt
                  have hmeas' : wireRank (.gate a : Wire α) + wireRank c ≤ m := by
                    change (a + 1) + wireRank c ≤ m; omega
                  rcases ih (.gate a) c ha hc_sz hmeas' (Ne.symm hca) ⟨u, hua, huc⟩ with ha_in_c | hc_in_a
                  · exact Or.inl (hcb_mem (.gate a) ha_in_c)
                  · exfalso
                    rcases b2ReachWires_lt hwf C.size (.gate a) c ha ha hc_in_a with hce | ⟨p, hp, _, hpuse, hpa⟩
                    · exact hca hce
                    · have hpb : p = b := huniq_gate c p b hp hb hpuse (Or.inr rfl)
                      omega
            by_cases hlt : g1 < g2
            · exact hstep g1 g2 hg1 hg2 hlt (by simp only [wireRank] at hmeas; omega) hu1 hu2
            · have hgt : g2 < g1 := by omega
              rcases hstep g2 g1 hg2 hg1 hgt (by simp only [wireRank] at hmeas; omega) hu2 hu1 with h | h
              · exact Or.inr h
              · exact Or.inl h

theorem b2WireToTree_nodup_of_fo1 {α : Type} [DecidableEq α] (dflt : α) {C : B2Circuit α}
    (hwf : C.WellFormed) (hfo1 : ∀ w : Wire α, b2Fanout C w ≤ 1)
    (hno_c : ∀ i < C.size, (∀ b, (C.gate i).lhs ≠ .const b) ∧ (∀ b, (C.gate i).rhs ≠ .const b)) :
    ∀ b (w : Wire α), w.lt C.size → w.lt b → (∀ c, w ≠ .const c) →
      (b2WireToTree dflt C b w).vars.Nodup := by
  have huniq_gate : ∀ u (p1 p2 : Nat), p1 < C.size → p2 < C.size →
      ((C.gate p1).lhs = u ∨ (C.gate p1).rhs = u) →
      ((C.gate p2).lhs = u ∨ (C.gate p2).rhs = u) → p1 = p2 := by
    intro u p1 p2 hp1 hp2 hu1 hu2
    apply Classical.byContradiction
    intro hne
    have hs1 : 1 ≤ b2SlotUses (C.gate p1) u := by unfold b2SlotUses; rcases hu1 with h | h <;> simp [h]
    have hs2 : 1 ≤ b2SlotUses (C.gate p2) u := by unfold b2SlotUses; rcases hu2 with h | h <;> simp [h]
    have hsum : b2SlotUses (C.gate p1) u + b2SlotUses (C.gate p2) u ≤ b2Fanout C u := by
      unfold b2Fanout
      have haux : ∀ k, p1 < k → p2 < k → p1 ≠ p2 →
          b2SlotUses (C.gate p1) u + b2SlotUses (C.gate p2) u ≤ sumNat (fun i => b2SlotUses (C.gate i) u) k := by
        intro k; induction k with
        | zero => intro h; omega
        | succ n ih =>
          intro h1 h2 hne'
          simp only [sumNat]
          by_cases h1n : p1 = n
          · subst h1n
            have := sumNat_ge_of_elem (f := fun i => b2SlotUses (C.gate i) u) (by omega : p2 < p1)
            omega
          · by_cases h2n : p2 = n
            · subst h2n
              have := sumNat_ge_of_elem (f := fun i => b2SlotUses (C.gate i) u) (by omega : p1 < p2)
              omega
            · have := ih (by omega) (by omega) hne'; omega
      exact haux C.size hp1 hp2 hne
    have := hfo1 u; omega
  intro b
  induction b with
  | zero =>
    intro w _ hb hnc
    cases w with
    | const c => exact (hnc c rfl).elim
    | var _ => simp [b2WireToTree, B2Tree.vars]
    | gate j => exact (Nat.not_lt_zero j hb).elim
  | succ b ih =>
    intro w hw hb hnc
    cases w with
    | const c => exact (hnc c rfl).elim
    | var _ => simp [b2WireToTree, B2Tree.vars]
    | gate j =>
      have hj : j < C.size := hw
      have hjb : j < b + 1 := hb
      have ⟨hl, hr⟩ := hwf.1 j hj
      have ⟨hnl, hnr⟩ := hno_c j hj
      simp only [b2WireToTree, B2Tree.vars, List.nodup_append]
      refine ⟨ih _ (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) hnl,
              ih _ (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) hnr,
              fun x hxl y hyr hxy => ?_⟩
      subst hxy
      have hne_lr : (C.gate j).lhs ≠ (C.gate j).rhs := by
        intro heq
        have h2 : 2 ≤ b2SlotUses (C.gate j) (C.gate j).lhs := by unfold b2SlotUses; simp [heq]
        have hle := sumNat_ge_of_elem (f := fun i => b2SlotUses (C.gate i) (C.gate j).lhs) hj
        have h1 := hfo1 (C.gate j).lhs
        unfold b2Fanout at h1; omega
      have hxl_r : .var x ∈ b2ReachWires C C.size (C.gate j).lhs := by
        have hl_sz : (C.gate j).lhs.lt C.size := wire_lt_mono hl (by omega)
        have hl_b : (C.gate j).lhs.lt b := wire_lt_mono hl (by omega)
        rw [b2ReachWires_congr hwf C.size b (C.gate j).lhs hl_sz hl_sz hl_b]
        exact b2WireToTree_var_mem_reach dflt hwf hno_c b (C.gate j).lhs hl_sz hl_b hnl x hxl
      have hxr_r : .var x ∈ b2ReachWires C C.size (C.gate j).rhs := by
        have hr_sz : (C.gate j).rhs.lt C.size := wire_lt_mono hr (by omega)
        have hr_b : (C.gate j).rhs.lt b := wire_lt_mono hr (by omega)
        rw [b2ReachWires_congr hwf C.size b (C.gate j).rhs hr_sz hr_sz hr_b]
        exact b2WireToTree_var_mem_reach dflt hwf hno_c b (C.gate j).rhs hr_sz hr_b hnr x hyr
      rcases b2ReachWires_ancestor_of_fo1 hwf hfo1 (2 * C.size + 2) _ _
          (wire_lt_mono hl (by omega)) (wire_lt_mono hr (by omega))
          (by
            have hm1 : wireRank (C.gate j).lhs ≤ C.size := wireRank_le_of_lt (wire_lt_mono hl (by omega))
            have hm2 : wireRank (C.gate j).rhs ≤ C.size := wireRank_le_of_lt (wire_lt_mono hr (by omega))
            omega)
          hne_lr ⟨.var x, hxl_r, hxr_r⟩ with hl_in_r | hr_in_l
      · rcases b2ReachWires_lt hwf C.size _ _ (wire_lt_mono hr (by omega)) (wire_lt_mono hr (by omega)) hl_in_r with
          heq | ⟨p, hp, _, hpuse, hple⟩
        · exact hne_lr heq
        · have hpj : p = j := huniq_gate _ p j hp hj hpuse (Or.inl rfl)
          cases hwr : (C.gate j).rhs with
          | const _ => rw [hwr] at hple; exact hple.elim
          | var _ => rw [hwr] at hple; exact hple.elim
          | gate q => rw [hwr] at hple hr; have : q < j := hr; omega
      · rcases b2ReachWires_lt hwf C.size _ _ (wire_lt_mono hl (by omega)) (wire_lt_mono hl (by omega)) hr_in_l with
          heq | ⟨p, hp, _, hpuse, hple⟩
        · exact hne_lr heq.symm
        · have hpj : p = j := huniq_gate _ p j hp hj hpuse (Or.inr rfl)
          cases hwl : (C.gate j).lhs with
          | const _ => rw [hwl] at hple; exact hple.elim
          | var _ => rw [hwl] at hple; exact hple.elim
          | gate q => rw [hwl] at hple hl; have : q < j := hl; omega

/-- **Full-`B_2` Tight-Size Read-Once Theorem:**
    If a monotone function `f` depends on all variables in `vars` (`Nodup`, `2 ≤ vars.length`)
    and has a `B_2` circuit (even with XOR/XNOR!) of size `≤ vars.length - 1`, then `f` is
    **De Morgan read-once** (`IsReadOnce f vars`)! -/
theorem isReadOnce_of_b2_size_sub_one {α : Type} [DecidableEq α] (dflt : α) {f : BoolFn α}
    {vars : List α} (hnd : vars.Nodup) (h2 : 2 ≤ vars.length)
    (hess : ∀ x ∈ vars, DependsOn f x) (hmon : IsMonotoneFn f)
    {C : B2Circuit α} (hwf : C.WellFormed) (hev : C.eval = f) (hsz : C.size ≤ vars.length - 1) :
    IsReadOnce f vars := by
  rcases b2_exists_min_circuit C hwf hev with ⟨C', hmin, hle_sz⟩
  have hnd_g := b2_min_no_dead_gates hmin
  have hwf' := hmin.1
  have hev' := hmin.2.1
  have hsz' : C'.size ≤ vars.length - 1 := Nat.le_trans hle_sz hsz
  have ⟨⟨gOut, hgOut_lt, hgOut_eq⟩, hfo_var⟩ := b2_dependsOn_fo_pos hwf' hnd h2 (by rw [hev']; exact hess)
  have htot := b2_total_fanout_le_two_size C' vars hnd
  have hfb := b2_fanout1_bound hwf' hnd_g hnd h2 (by rw [hev']; exact hess)
  have hf1_le : b2Fanout1Count C' vars ≤ vars.length := List.length_filter_le ..
  have hsz_eq : C'.size = vars.length - 1 := by omega
  have hf1_eq : b2Fanout1Count C' vars = vars.length := by omega
  -- Every `x ∈ vars` has fanout `= 1`, and every `g ≠ gOut` has fanout `= 1`, and `fo(gOut) = 0`.
  have hvar_fo1 : ∀ x ∈ vars, b2Fanout C' (.var x) = 1 := by
    have hfilt_len : (vars.filter (fun x => b2Fanout C' (.var x) == 1)).length = vars.length := hf1_eq
    have haux : ∀ (L : List α) (p : α → Bool), (L.filter p).length = L.length → ∀ x ∈ L, p x = true := by
      intro L p
      induction L with
      | nil => intro _ _ hx; simp at hx
      | cons a r ih =>
        intro hl x hx
        have hle_r := List.length_filter_le p r
        simp only [List.filter_cons, List.length_cons] at hl
        cases hpa : p a
        · simp [hpa] at hl; omega
        · simp only [hpa, ite_true, List.length_cons] at hl
          rw [List.mem_cons] at hx
          rcases hx with rfl | hr
          · exact hpa
          · exact ih (by omega) x hr
    intro x hx
    exact beq_iff_eq.mp (haux vars _ hfilt_len x hx)
  have hvar_sum_eq : (vars.map (fun x => b2Fanout C' (.var x))).sum = vars.length := by
    have haux : ∀ L : List α, (∀ x ∈ L, b2Fanout C' (.var x) = 1) →
        (L.map (fun x => b2Fanout C' (.var x))).sum = L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a r ih =>
        intro h; simp [h a (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]; omega
    exact haux vars hvar_fo1
  have hgate_ge : ∀ g < C'.size, g ≠ gOut → 1 ≤ b2Fanout C' (.gate g) := by
    intro g hg hne
    exact (hnd_g g hg).resolve_left (by rw [hgOut_eq]; intro h; exact hne (Wire.gate.inj h).symm)
  have hgate_sum_ge : C'.size - 1 ≤ sumNat (fun g => b2Fanout C' (.gate g)) C'.size := by
    have haux : ∀ k, k ≤ C'.size →
        (if gOut < k then k - 1 else k) ≤ sumNat (fun g => b2Fanout C' (.gate g)) k := by
      intro k; induction k with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm; have hih := ih (by omega); simp only [sumNat]
        by_cases hgm : gOut = m
        · subst hgm; simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true] at hih ⊢; omega
        · have h1 := hgate_ge m (by omega) (Ne.symm hgm)
          by_cases hlt : gOut < m
          · have hlt' : gOut < m + 1 := by omega
            simp only [hlt, hlt', ite_true] at hih ⊢; omega
          · have hlt' : ¬ (gOut < m + 1) := by omega
            simp only [hlt, hlt', ite_false] at hih ⊢; omega
    simpa [hgOut_lt] using haux C'.size (Nat.le_refl _)
  have hgate_sum_eq : sumNat (fun g => b2Fanout C' (.gate g)) C'.size = C'.size - 1 := by omega
  have htot_eq : (vars.map (fun x => b2Fanout C' (.var x))).sum +
      sumNat (fun g => b2Fanout C' (.gate g)) C'.size = 2 * C'.size := by omega
  -- Every gate `g < C'.size` has fanout `≤ 1` (indeed `0` for `gOut` and `1` for `g ≠ gOut`).
  have hgate_fo1 : ∀ g < C'.size, b2Fanout C' (.gate g) ≤ 1 := by
    intro g hg
    apply Classical.byContradiction
    intro hgt
    have h2g : 2 ≤ b2Fanout C' (.gate g) := by omega
    have haux : ∀ k, k ≤ C'.size →
        (if gOut < k then k - 1 else k) + (if g < k then (if g = gOut then 2 else 1) else 0) ≤
        sumNat (fun i => b2Fanout C' (.gate i)) k := by
      intro k; induction k with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm; have hih := ih (by omega); simp only [sumNat]
        by_cases hgm : g = m
        · subst hgm
          by_cases hgO : g = gOut
          · subst hgO; simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true] at hih ⊢; omega
          · by_cases hlt : gOut < g
            · have hlt' : gOut < g + 1 := by omega
              simp only [hlt, hlt', Nat.lt_irrefl, Nat.lt_succ_self, hgO, ite_true, ite_false] at hih ⊢; omega
            · have hlt' : ¬ (gOut < g + 1) := by omega
              simp only [hlt, hlt', Nat.lt_irrefl, Nat.lt_succ_self, hgO, ite_true, ite_false] at hih ⊢; omega
        · by_cases hmO : gOut = m
          · subst hmO
            by_cases hglt : g < gOut
            · have hglt' : g < gOut + 1 := by omega
              simp only [Nat.lt_irrefl, Nat.lt_succ_self, hglt, hglt', ite_true, ite_false] at hih ⊢; omega
            · have hglt' : ¬ (g < gOut + 1) := by omega
              simp only [Nat.lt_irrefl, Nat.lt_succ_self, hglt, hglt', ite_true, ite_false] at hih ⊢; omega
          · have h1 := hgate_ge m (by omega) (Ne.symm hmO)
            by_cases hlt1 : gOut < m <;> by_cases hlt2 : g < m
            · simp only [hlt1, hlt2, show gOut < m + 1 by omega, show g < m + 1 by omega, ite_true] at hih ⊢; omega
            · simp only [hlt1, hlt2, show gOut < m + 1 by omega, show ¬ (g < m + 1) by omega, ite_true, ite_false] at hih ⊢; omega
            · simp only [hlt1, hlt2, show ¬ (gOut < m + 1) by omega, show g < m + 1 by omega, ite_true, ite_false] at hih ⊢; omega
            · simp only [hlt1, hlt2, show ¬ (gOut < m + 1) by omega, show ¬ (g < m + 1) by omega, ite_false] at hih ⊢; omega
    have hcontra := haux C'.size (Nat.le_refl _)
    simp only [hgOut_lt, hg, ite_true] at hcontra
    split at hcontra <;> omega
  -- Every gate slot in `C'` MUST be either `.var x` (`x ∈ vars`) or `.gate j` (`j < C'.size`)!
  have hslot_in : ∀ i < C'.size,
      ((∃ x ∈ vars, (C'.gate i).lhs = .var x) ∨ (∃ j < C'.size, (C'.gate i).lhs = .gate j)) ∧
      ((∃ x ∈ vars, (C'.gate i).rhs = .var x) ∨ (∃ j < C'.size, (C'.gate i).rhs = .gate j)) := by
    have hind_one : ∀ w : Wire α,
        (vars.map (fun x => if w = .var x then 1 else 0)).sum +
        sumNat (fun g => if w = .gate g then 1 else 0) C'.size = 1 →
        (∃ x ∈ vars, w = .var x) ∨ (∃ j < C'.size, w = .gate j) := by
      intro w h1
      cases w with
      | const b =>
        have hv0 : (vars.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)).sum = 0 := by
          have haux : ∀ L : List α, (L.map (fun x => if (Wire.const b : Wire α) = .var x then 1 else 0)).sum = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
          exact haux vars
        have hg0 : sumNat (fun g => if (Wire.const b : Wire α) = .gate g then 1 else 0) C'.size = 0 := by
          have haux : ∀ k, sumNat (fun g => if (Wire.const b : Wire α) = .gate g then 1 else 0) k = 0 := by
            intro k; induction k with | zero => rfl | succ _ ih => simp only [sumNat, ih]; rfl
          exact haux C'.size
        omega
      | var y =>
        left
        refine ⟨y, ?_, rfl⟩
        apply Classical.byContradiction
        intro hny
        have hv0 : (vars.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)).sum = 0 := by
          have haux : ∀ L : List α, y ∉ L → (L.map (fun x => if (Wire.var y : Wire α) = .var x then 1 else 0)).sum = 0 := by
            intro L; induction L with
            | nil => intro _; rfl
            | cons a r ih =>
              intro h; simp only [List.mem_cons, not_or] at h
              have hne_w : (Wire.var y : Wire α) ≠ .var a := fun e => h.1 (Wire.var.inj e)
              simp only [List.map_cons, List.sum_cons, hne_w, ite_false, ih h.2]
          exact haux vars hny
        have hg0 : sumNat (fun g => if (Wire.var y : Wire α) = .gate g then 1 else 0) C'.size = 0 := by
          have haux : ∀ k, sumNat (fun g => if (Wire.var y : Wire α) = .gate g then 1 else 0) k = 0 := by
            intro k; induction k with | zero => rfl | succ _ ih => simp only [sumNat, ih]; rfl
          exact haux C'.size
        omega
      | gate j =>
        right
        refine ⟨j, ?_, rfl⟩
        apply Classical.byContradiction
        intro hge
        have hv0 : (vars.map (fun x => if (Wire.gate j : Wire α) = .var x then 1 else 0)).sum = 0 := by
          have haux : ∀ L : List α, (L.map (fun x => if (Wire.gate j : Wire α) = .var x then 1 else 0)).sum = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
          exact haux vars
        have hg0 : sumNat (fun g => if (Wire.gate j : Wire α) = .gate g then 1 else 0) C'.size = 0 := by
          have haux : ∀ k, k ≤ j → sumNat (fun g => if (Wire.gate j : Wire α) = .gate g then 1 else 0) k = 0 := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ n ih =>
              intro h
              have hne_w : (Wire.gate j : Wire α) ≠ .gate n := fun e => by have := Wire.gate.inj e; omega
              simp only [sumNat, hne_w, ite_false, ih (by omega)]
          exact haux C'.size (by omega)
        omega
    -- Since the total sum equals `2 * C'.size` and every gate contributes `≤ 2`, EVERY gate contributes `= 2`!
    let slotCov : Nat → Nat := fun i =>
      ((vars.map (fun x => if (C'.gate i).lhs = .var x then 1 else 0)).sum +
       sumNat (fun g => if (C'.gate i).lhs = .gate g then 1 else 0) C'.size) +
      ((vars.map (fun x => if (C'.gate i).rhs = .var x then 1 else 0)).sum +
       sumNat (fun g => if (C'.gate i).rhs = .gate g then 1 else 0) C'.size)
    have hcov_sum : sumNat slotCov C'.size = 2 * C'.size := by
      have hrew : sumNat slotCov C'.size =
          (vars.map (fun x => b2Fanout C' (.var x))).sum +
          sumNat (fun g => b2Fanout C' (.gate g)) C'.size := by
        unfold b2Fanout
        rw [list_sum_map_sumNat, sumNat_swap (fun g i => b2SlotUses (C'.gate i) (.gate g)) C'.size C'.size,
            ← sumNat_add]
        congr 1; funext i
        have hL : (vars.map (fun x => b2SlotUses (C'.gate i) (.var x))).sum =
            (vars.map (fun x => if (C'.gate i).lhs = .var x then 1 else 0)).sum +
            (vars.map (fun x => if (C'.gate i).rhs = .var x then 1 else 0)).sum :=
          list_sum_map_add vars _ _
        have hG : sumNat (fun g => b2SlotUses (C'.gate i) (.gate g)) C'.size =
            sumNat (fun g => if (C'.gate i).lhs = .gate g then 1 else 0) C'.size +
            sumNat (fun g => if (C'.gate i).rhs = .gate g then 1 else 0) C'.size := by
          rw [← sumNat_add]; rfl
        rw [hL, hG]
        dsimp only [slotCov]; omega
      rw [hrew, htot_eq]
    have hcov_le : ∀ i, slotCov i ≤ 2 := fun i => by
      have h1 := b2_wire_indicator_le_one vars hnd C'.size (C'.gate i).lhs
      have h2 := b2_wire_indicator_le_one vars hnd C'.size (C'.gate i).rhs
      dsimp only [slotCov]; omega
    have hcov_eq2 : ∀ i < C'.size, slotCov i = 2 := by
      have haux : ∀ k, (∀ i, slotCov i ≤ 2) → sumNat slotCov k = 2 * k → ∀ i < k, slotCov i = 2 := by
        intro k; induction k with
        | zero => intro _ _ _ h; omega
        | succ m ih =>
          intro hle hsum i hi
          have hsm : sumNat slotCov m ≤ 2 * m := by
            have h2m : 2 * m = sumNat (fun _ => 2) m := by
              have h0 : ∀ n, sumNat (fun _ => 2) n = 2 * n := by
                intro n; induction n with | zero => rfl | succ p ihp => simp [sumNat, ihp]; omega
              exact (h0 m).symm
            rw [h2m]; exact sumNat_le (fun j _ => hle j)
          have hlm : slotCov m ≤ 2 := hle m
          simp only [sumNat] at hsum
          have hm2 : slotCov m = 2 := by omega
          have hsum_m : sumNat slotCov m = 2 * m := by omega
          by_cases him : i = m
          · subst him; exact hm2
          · exact ih hle hsum_m i (by omega)
      exact haux C'.size hcov_le hcov_sum
    intro i hi
    have h1 := b2_wire_indicator_le_one vars hnd C'.size (C'.gate i).lhs
    have h2 := b2_wire_indicator_le_one vars hnd C'.size (C'.gate i).rhs
    have h2eq := hcov_eq2 i hi
    dsimp only [slotCov] at h2eq
    exact ⟨hind_one _ (by omega), hind_one _ (by omega)⟩
  -- Hence EVERY wire `w` has `b2Fanout C' w ≤ 1` and no gate uses `.const`!
  have hno_c : ∀ i < C'.size, (∀ b, (C'.gate i).lhs ≠ .const b) ∧ (∀ b, (C'.gate i).rhs ≠ .const b) := by
    intro i hi
    have ⟨hl, hr⟩ := hslot_in i hi
    constructor
    · intro b heq; rcases hl with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [heq] at h <;> cases h
    · intro b heq; rcases hr with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [heq] at h <;> cases h
  have hfo1_all : ∀ w : Wire α, b2Fanout C' w ≤ 1 := by
    intro w
    cases w with
    | const b =>
      have h0 : b2Fanout C' (.const b) = 0 := by
        rw [b2Fanout, sumNat_eq_zero_iff]
        intro i hi
        have ⟨hnl, hnr⟩ := hno_c i hi
        unfold b2SlotUses; simp [hnl b, hnr b]
      omega
    | var y =>
      by_cases hyv : y ∈ vars
      · rw [hvar_fo1 y hyv]; exact Nat.le_refl 1
      · have h0 : b2Fanout C' (.var y) = 0 := by
          rw [b2Fanout, sumNat_eq_zero_iff]
          intro i hi
          have ⟨hl, hr⟩ := hslot_in i hi
          have hnl : (C'.gate i).lhs ≠ .var y := by
            intro h; rcases hl with ⟨x, hx, he⟩ | ⟨_, _, he⟩
            · rw [h] at he; exact hyv (Wire.var.inj he ▸ hx)
            · rw [h] at he; cases he
          have hnr : (C'.gate i).rhs ≠ .var y := by
            intro h; rcases hr with ⟨x, hx, he⟩ | ⟨_, _, he⟩
            · rw [h] at he; exact hyv (Wire.var.inj he ▸ hx)
            · rw [h] at he; cases he
          unfold b2SlotUses; simp [hnl, hnr]
        omega
    | gate j =>
      by_cases hj : j < C'.size
      · exact hgate_fo1 j hj
      · have h0 : b2Fanout C' (.gate j) = 0 := by
          rw [b2Fanout, sumNat_eq_zero_iff]
          intro i hi
          have ⟨hl, hr⟩ := hwf'.1 i hi
          have hnl : (C'.gate i).lhs ≠ .gate j := by intro h; rw [h] at hl; have : j < i := hl; omega
          have hnr : (C'.gate i).rhs ≠ .gate j := by intro h; rw [h] at hr; have : j < i := hr; omega
          unfold b2SlotUses; simp [hnl, hnr]
        omega
  -- Extract the read-once `B2Tree` `T` for `C'.evalWire · C'.out`!
  let T := b2WireToTree dflt C' C'.size C'.out
  have hnc_out : ∀ c, C'.out ≠ .const c := by intro c h; rw [hgOut_eq] at h; cases h
  have hT_nd : T.vars.Nodup := b2WireToTree_nodup_of_fo1 dflt hwf' hfo1_all hno_c C'.size C'.out hwf'.2 hwf'.2 hnc_out
  have hT_ev : ∀ env, xor (T.eval env) C'.outNeg = f env := by
    intro env
    rw [← hev']
    simp only [B2Circuit.eval]
    rw [b2WireToTree_eval dflt hwf' hno_c env C'.size C'.out hwf'.2 hwf'.2 hnc_out]
  have hT_sub : ∀ x ∈ T.vars, x ∈ vars := by
    intro x hx
    have hreach := b2WireToTree_var_mem_reach dflt hwf' hno_c C'.size C'.out hwf'.2 hwf'.2 hnc_out x hx
    rcases b2ReachWires_lt hwf' C'.size C'.out (.var x) hwf'.2 hwf'.2 hreach with hxeq | ⟨p, hp, _, hpuse, _⟩
    · rw [hgOut_eq] at hxeq; cases hxeq
    · have ⟨hl, hr⟩ := hslot_in p hp
      rcases hpuse with hl' | hr'
      · rcases hl with ⟨z, hz, he⟩ | ⟨_, _, he⟩
        · rw [hl'] at he; exact Wire.var.inj he ▸ hz
        · rw [hl'] at he; cases he
      · rcases hr with ⟨z, hz, he⟩ | ⟨_, _, he⟩
        · rw [hr'] at he; exact Wire.var.inj he ▸ hz
        · rw [hr'] at he; cases he
  have hT_ess : ∀ x ∈ T.vars, DependsOn T.eval x := by
    intro x hx
    rcases hess x (hT_sub x hx) with ⟨env, hne⟩
    refine ⟨env, fun heq => hne ?_⟩
    rw [← hT_ev, ← hT_ev, heq]
  have hT_unate : IsMonotoneFn T.eval ∨ IsAntitoneFn T.eval := by
    cases hneg : C'.outNeg
    · left; intro e1 e2 hle h1
      have h1' : f e1 = true := by rw [← hT_ev, hneg, Bool.xor_false]; exact h1
      have h2' := hmon e1 e2 hle h1'
      rwa [← hT_ev, hneg, Bool.xor_false] at h2'
    · right; intro e1 e2 hle h2
      cases h1 : T.eval e1
      · exfalso
        have h1' : f e1 = true := by rw [← hT_ev, hneg, h1]; rfl
        have h2' := hmon e1 e2 hle h1'
        rw [← hT_ev, hneg, h2] at h2'; cases h2'
      · rfl
  rcases dmFormula_of_unate_b2Tree T hT_nd hT_ess hT_unate with ⟨φ, hφv, hφev⟩
  refine ⟨φ.flip C'.outNeg, fun env => ?_, ?_, ?_⟩
  · rw [DMFormula.eval_flip, hφev env, hT_ev env]
  · rw [DMFormula.vars_flip, hφv]; exact hT_nd
  · rw [DMFormula.vars_flip, hφv]; exact hT_sub

/-! ## Section 5: Bare `δ(G) ≥ 2` Essentiality, Fanout-1 Bound, and `B_2` Lower Bound -/

/-- Every edge of a simple graph with `δ(G) ≥ 2` is essential in `coverFn G`. -/
theorem coverFn_dependsOn_edge_of_delta2 {G : FinGraph}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) {j : Nat} (hj : j < G.edges.length) :
    DependsOn (coverFn G) j := by
  let u := (G.edges[j]'hj).1
  have hu : u < G.n := (G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)).1
  -- Set all edges incident to `u` to `false`, and all non-incident edges to `true`!
  let env : Nat → Bool := fun k =>
    if hk : k < G.edges.length then !edgeIncident (G.edges[k]'hk) u else false
  refine ⟨env, ?_⟩
  have hf : coverFn G (update env j false) = false := by
    cases h : coverFn G (update env j false)
    · rfl
    · exfalso
      rcases (coverFn_iff G _).mp h u hu with ⟨k, hk, hinc, hke⟩
      by_cases hkj : k = j
      · subst hkj; simp [update] at hke
      · simp [update, hkj, env, hk, hinc] at hke
  have ht : coverFn G (update env j true) = true := by
    apply (coverFn_iff G _).mpr
    intro w hw
    by_cases hwu : w = u
    · subst hwu; exact ⟨j, hj, by simp [edgeIncident, u], by simp [update]⟩
    · rcases exists_incident_not_to (G := G) (v := w) (w := u) (Ne.symm hwu) (hdeg w hw) with
        ⟨k, hk, hinc_w, hnot_u⟩
      refine ⟨k, hk, hinc_w, ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [update]
      · simp [update, hkj, env, hk, hnot_u]
  rw [hf, ht]; simp

theorem edges_ge_three_of_delta2 {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) : 3 ≤ G.n ∧ 3 ≤ G.edges.length := by
  have hd0 := hdeg 0 (by omega)
  have hn_len : 2 ≤ (G.neighbors 0).length := by rw [neighbors_length]; exact hd0
  have hnd := neighbors_nodup G 0
  cases h : G.neighbors 0 with
  | nil => rw [h] at hn_len; simp at hn_len
  | cons a r =>
    cases r with
    | nil => rw [h] at hn_len; simp at hn_len
    | cons b _ =>
      rw [h, List.nodup_cons] at hnd
      have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
      have ha_adj := (mem_neighbors_iff G 0 a).mp (by rw [h]; exact List.mem_cons_self ..)
      have hb_adj := (mem_neighbors_iff G 0 b).mp (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ha_lt := (adj_lt ha_adj).2
      have hb_lt := (adj_lt hb_adj).2
      have ha0 : 0 ≠ a := adj_ne ha_adj
      have hb0 : 0 ≠ b := adj_ne hb_adj
      have hn3 : 3 ≤ G.n := by
        have hnd3 : [0, a, b].Nodup := by simp [ha0, hb0, hab]
        have hsub3 : ∀ x ∈ [0, a, b], x ∈ List.range G.n := by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [List.mem_range]; rcases hx with rfl | rfl | rfl <;> omega
        have hle := nodup_length_le_of_subset hnd3 hsub3
        simp at hle; omega
      have hsum := sum_deg_eq_two_edges G
      have h2n : 2 * G.n ≤ ((List.range G.n).map G.deg).sum := by
        have haux : ∀ k, k ≤ G.n → 2 * k ≤ ((List.range k).map G.deg).sum := by
          intro k; induction k with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            have := ih (by omega)
            have := hdeg m (by omega)
            omega
        exact haux G.n (Nat.le_refl _)
      exact ⟨hn3, by omega⟩

/-- **Round 5 Theorem 2 (Part 3 — Universal Full-`B_2` Fanout-1 Bound for `δ(G) ≥ 2`):**
    For every simple graph `G` with `1 ≤ G.n` and `δ(G) ≥ 2`, and every dead-gate-free
    (in particular, minimum-size) `B_2` circuit `C` computing `coverFn G`:
      `2 * G.edges.length - 1 - b2Fanout1Count C (List.range G.edges.length) ≤ C.size`. -/
theorem bare_delta2_b2_fanout1_bound {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) {C : B2Circuit Nat}
    (hwf : C.WellFormed) (hnd_g : NoDeadB2Gates C) (hev : C.eval = coverFn G) :
    2 * G.edges.length - 1 - b2Fanout1Count C (List.range G.edges.length) ≤ C.size := by
  have ⟨_, he3⟩ := edges_ge_three_of_delta2 hn hdeg
  have h := b2_fanout1_bound hwf hnd_g (vars := List.range G.edges.length) List.nodup_range
    (by rw [List.length_range]; omega)
    (fun j hj => by rw [hev]; exact coverFn_dependsOn_edge_of_delta2 hdeg (List.mem_range.mp hj))
  simpa [List.length_range] using h

/-- **Round 5 Theorem 2 (Part 2 — Universal Full-`B_2` Barrier `|E| - 1`):**
    For every simple graph `G` with `3 ≤ G.n` and `δ(G) ≥ 2`, `B2LB (coverFn G) (G.edges.length - 1)`. -/
theorem bare_delta2_b2_lb {G : FinGraph} (_hn : 3 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) :
    B2LB (coverFn G) (G.edges.length - 1) := by
  have h := b2_ess_rule (f := coverFn G) (vars := List.range G.edges.length)
    List.nodup_range (fun j hj => coverFn_dependsOn_edge_of_delta2 hdeg (List.mem_range.mp hj))
  simpa [List.length_range] using h

/-! ## Section 6: `C_4` Uniqueness (Read-Once AND Full-`B_2`) & Strict `> 1/2` Barrier -/

/-- `coverFn (cycleGraph 4)` is read-once and computed by a 3-gate `B_2` (monotone) circuit! -/
theorem coverFn_cycleGraph4_eq (env : Nat → Bool) :
    coverFn (cycleGraph 4) env = ((env 0 && env 2) || (env 1 && env 3)) := by
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff]
  have h4 : (cycleGraph 4).edges = [(0, 1), (1, 2), (2, 3), (3, 0)] := rfl
  constructor
  · intro h
    have hv0 := h 0 (by simp [cycleGraph])
    have hv1 := h 1 (by simp [cycleGraph])
    have hv2 := h 2 (by simp [cycleGraph])
    have hv3 := h 3 (by simp [cycleGraph])
    rcases hv0 with ⟨j0, hj0, hi0, he0⟩
    rcases hv1 with ⟨j1, hj1, hi1, he1⟩
    rcases hv2 with ⟨j2, hj2, hi2, he2⟩
    rcases hv3 with ⟨j3, hj3, hi3, he3⟩
    have he_len : (cycleGraph 4).edges.length = 4 := rfl
    rw [he_len] at hj0 hj1 hj2 hj3
    have hcase : ∀ v j (hj : j < 4),
        edgeIncident ((cycleGraph 4).edges[j]'(by rw [he_len]; exact hj)) v = true →
        (v = 0 → j = 0 ∨ j = 3) ∧ (v = 1 → j = 0 ∨ j = 1) ∧
        (v = 2 → j = 1 ∨ j = 2) ∧ (v = 3 → j = 2 ∨ j = 3) := by
      intro v j hj hinc
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [cycleGraph, edgeIncident] at hinc <;> omega
    have c0 := (hcase 0 j0 hj0 hi0).1 rfl
    have c1 := (hcase 1 j1 hj1 hi1).2.1 rfl
    have c2 := (hcase 2 j2 hj2 hi2).2.2.1 rfl
    have c3 := (hcase 3 j3 hj3 hi3).2.2.2 rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rcases c0 with rfl | rfl <;> rcases c1 with rfl | rfl <;>
      rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> simp_all
  · intro h v hv
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    have hv4 : v < 4 := hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases h with ⟨h0, h2⟩ | ⟨h1, h3⟩
    · rcases this with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide, h0⟩
      · exact ⟨0, by decide, by decide, h0⟩
      · exact ⟨2, by decide, by decide, h2⟩
      · exact ⟨2, by decide, by decide, h2⟩
    · rcases this with rfl | rfl | rfl | rfl
      · exact ⟨3, by decide, by decide, h3⟩
      · exact ⟨1, by decide, by decide, h1⟩
      · exact ⟨1, by decide, by decide, h1⟩
      · exact ⟨3, by decide, by decide, h3⟩

theorem coverFn_graphIso_eval {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (env : Nat → Bool) :
    coverFn G1 env = coverFn G2 (fun j2 => env (iso.ebwd j2)) := by
  apply Bool.eq_iff_iff.mpr
  rw [coverFn_iff, coverFn_iff]
  constructor
  · intro h1 v2 hv2
    have hv1 : iso.vbwd v2 < G1.n := iso.vbwd_lt v2 hv2
    rcases h1 (iso.vbwd v2) hv1 with ⟨j1, hj1, hinc1, he1⟩
    let j2 := iso.efwd j1
    have hj2 : j2 < G2.edges.length := iso.efwd_lt j1 hj1
    have hinc2 : edgeIncident (G2.edges[j2]'hj2) v2 = true := by
      have h0 := iso.inc_iff j1 hj1 (iso.vbwd v2) hv1
      rw [iso.v_right v2 hv2] at h0; rw [← h0]; exact hinc1
    exact ⟨j2, hj2, hinc2, by simp only [j2, iso.e_left j1 hj1]; exact he1⟩
  · intro h2 v1 hv1
    have hv2 : iso.vfwd v1 < G2.n := iso.vfwd_lt v1 hv1
    rcases h2 (iso.vfwd v1) hv2 with ⟨j2, hj2, hinc2, he2⟩
    let j1 := iso.ebwd j2
    have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
    have hinc1 : edgeIncident (G1.edges[j1]'hj1) v1 = true := by
      have h0 := iso.inc_iff j1 hj1 v1 hv1
      have h1 : iso.efwd j1 = j2 := iso.e_right j2 hj2
      simp only [h1] at h0; rw [h0]; exact hinc2
    exact ⟨j1, hj1, hinc1, he2⟩

/-- `incidentEdgeIdxs G.edges v` is already strictly sorted in ascending edge-index order! -/
theorem incidentEdgeIdxsAux_sorted (es : List (Nat × Nat)) (idx v : Nat) :
    isStrictlySorted (incidentEdgeIdxsAux es idx v) = true ∧
    ∀ x ∈ incidentEdgeIdxsAux es idx v, idx ≤ x := by
  induction es generalizing idx with
  | nil => exact ⟨rfl, fun _ h => by simp [incidentEdgeIdxsAux] at h⟩
  | cons e rest ih =>
    have ⟨hsort, hge⟩ := ih (idx + 1)
    simp only [incidentEdgeIdxsAux]
    cases edgeIncident e v
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨hsort, fun x hx => Nat.le_of_succ_le (hge x hx)⟩
    · simp only [ite_true]
      refine ⟨?_, fun x hx => ?_⟩
      · cases hr : incidentEdgeIdxsAux rest (idx + 1) v with
        | nil => rfl
        | cons y ys =>
          have hy : idx + 1 ≤ y := hge y (by rw [hr]; exact List.mem_cons_self ..)
          rw [hr] at hsort
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, hsort⟩
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (hge x hx')

theorem incidentEdgeIdxs_sorted (G : FinGraph) (v : Nat) :
    isStrictlySorted (incidentEdgeIdxs G.edges v) = true :=
  (incidentEdgeIdxsAux_sorted G.edges 0 v).1

/-- **Round 5 Theorem 3 (Read-Once Form):**
    Among all connected simple graphs `G` with `1 ≤ G.n` and `δ(G) ≥ 2`,
    `coverFn G` is read-once (`IsReadOnce (coverFn G) (List.range G.edges.length)`)
    **if and only if** `G ≅ cycleGraph 4`! -/
theorem c4_unique_connected_delta2_read_once {G : FinGraph}
    (hn : 1 ≤ G.n) (hconn : IsConnected G) (hdeg : ∀ v < G.n, 2 ≤ G.deg v) :
    IsReadOnce (coverFn G) (List.range G.edges.length) ↔ Nonempty (GraphIso G (cycleGraph 4)) := by
  constructor
  · -- Forward: Read-once `→ G ≅ C_4`!
    intro hro
    have ⟨hn3, _⟩ := edges_ge_three_of_delta2 hn hdeg
    -- Step 1: Convert `IsReadOnce` to positive `MonRO` `M`!
    rcases hro with ⟨T, hTev, hTnd, hTsub⟩
    let S := T.toNNF false
    have hSev : ∀ env, S.eval env = coverFn G env := fun env => by
      rw [DMFormula.toNNF_eval, Bool.xor_false, hTev env]
    have hSnd : S.vars.Nodup := by rw [DMFormula.toNNF_vars]; exact hTnd
    have hSsub : ∀ x ∈ S.vars, x < G.edges.length := fun x hx =>
      List.mem_range.mp (hTsub x (by rw [← DMFormula.toNNF_vars]; exact hx))
    have hno_neg : ¬ S.hasNeg := by
      intro hneg
      rcases NNF.antitone_of_neg hSnd hneg with ⟨x, hxS, hant⟩
      have hdep := coverFn_dependsOn_edge_of_delta2 hdeg (hSsub x hxS)
      rcases hdep with ⟨env, hne⟩
      have hmon : coverFn G (update env x false) = true → coverFn G (update env x true) = true :=
        evalCNF_monotone (coverCNF G) (fun z hz => by
          by_cases hzx : z = x
          · subst hzx; exact update_same env z true
          · rw [update_other env hzx] at hz ⊢; exact hz)
      have hant' : coverFn G (update env x true) = true → coverFn G (update env x false) = true := by
        rw [← hSev, ← hSev]; exact hant env
      cases h0 : coverFn G (update env x false) <;> cases h1 : coverFn G (update env x true)
      · exact hne (by rw [h0, h1])
      · have := hant' h1; simp_all
      · have := hmon h0; simp_all
      · exact hne (by rw [h0, h1])
    let M : MonRO := S.toMonRO
    have hMev : ∀ env, M.eval env = coverFn G env := fun env => by
      rw [NNF.toMonRO_eval hno_neg, hSev]
    have hMnd : M.vars.Nodup := by rw [NNF.toMonRO_vars]; exact hSnd
    -- Step 2: Compare `M.clauses` with the irredundant sorted vertex clauses `vClauses` of `G`!
    let vClause : Nat → Clause := fun v => incidentEdgeIdxs G.edges v
    let vClauses : CNF := (List.range G.n).map vClause
    have hvClause_mem : ∀ v j, j ∈ vClause v ↔ ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) v = true := by
      intro v j; exact mem_incidentEdgeIdxs_iff G.edges v j
    have hvClauses_sorted : ∀ c ∈ vClauses, isStrictlySorted c = true := by
      intro c hc; rcases List.mem_map.mp hc with ⟨v, _, rfl⟩; exact incidentEdgeIdxs_sorted G v
    have hvClause_inj : ∀ u < G.n, ∀ v < G.n, (∀ j ∈ vClause u, j ∈ vClause v) → u = v := by
      intro u hu v _ hsub
      apply Classical.byContradiction
      intro huv
      rcases exists_incident_not_to (G := G) (v := u) (w := v) (Ne.symm huv) (hdeg u hu) with
        ⟨j, hj, hiu, hnv⟩
      have hju : j ∈ vClause u := (hvClause_mem u j).mpr ⟨hj, hiu⟩
      rcases (hvClause_mem v j).mp (hsub j hju) with ⟨_, hiv⟩
      rw [hnv] at hiv; cases hiv
    have hvClauses_irr : ∀ c1 ∈ vClauses, ∀ c2 ∈ vClauses, (∀ x ∈ c1, x ∈ c2) → c1 = c2 := by
      intro c1 h1 c2 h2 hsub
      rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
      rw [hvClause_inj u (List.mem_range.mp hu) v (List.mem_range.mp hv) hsub]
    have hvClauses_eval : ∀ env, evalCNF vClauses env = coverFn G env := by
      intro env
      apply Bool.eq_iff_iff.mpr
      rw [evalCNF_iff, coverFn_iff]
      constructor
      · intro h v hv
        have hc := h (vClause v) (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
        rcases (evalClause_iff _ env).mp hc with ⟨j, hjv, hje⟩
        rcases (hvClause_mem v j).mp hjv with ⟨hj, hinc⟩
        exact ⟨j, hj, hinc, hje⟩
      · intro h c hc
        rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
        rcases h v (List.mem_range.mp hv) with ⟨j, hj, hinc, hje⟩
        exact (evalClause_iff _ env).mpr ⟨j, (hvClause_mem v j).mpr ⟨hj, hinc⟩, hje⟩
    have ⟨hM_ne, hM_p, _, hM_irr⟩ := M.clauses_props hMnd
    have hM_sorted : ∀ c ∈ M.clauses, isStrictlySorted c = true := fun c hc => (hM_p c hc).2.1
    have hsame : ∀ c, c ∈ M.clauses ↔ c ∈ vClauses :=
      irredundant_cnf_same_clauses hM_sorted hvClauses_sorted hM_irr hvClauses_irr
        (fun env => by rw [M.clauses_eval, hMev, hvClauses_eval])
    -- Step 3: Case split on `M`!
    cases hM_eq : M with
    | var x =>
      -- Only 1 clause in `M.clauses`, impossible since `G.n ≥ 3`!
      have hc0 : vClause 0 ∈ M.clauses := (hsame _).mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
      have hc1 : vClause 1 ∈ M.clauses := (hsame _).mpr (List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), rfl⟩)
      rw [hM_eq] at hc0 hc1
      simp only [MonRO.clauses, List.mem_singleton] at hc0 hc1
      have h01 : (0 : Nat) = 1 := hvClause_inj 0 (by omega) 1 (by omega) (fun j hj => by rw [hc0, ← hc1] at hj; exact hj)
      omega
    | and l r =>
      -- Disconnected clause sets contradict `IsConnected G`!
      exfalso
      have hMnd' : (l.vars ++ r.vars).Nodup := by rw [hM_eq] at hMnd; exact hMnd
      rw [List.nodup_append] at hMnd'
      have hsame' : ∀ c, c ∈ l.clauses ++ r.clauses ↔ c ∈ vClauses := by
        rw [hM_eq] at hsame; exact hsame
      have ⟨hl_ne, hl_p, _, _⟩ := l.clauses_props hMnd'.1
      have ⟨hr_ne, hr_p, _, _⟩ := r.clauses_props hMnd'.2.1
      cases hlc : l.clauses with
      | nil => exact hl_ne hlc
      | cons cL _ =>
        cases hrc : r.clauses with
        | nil => exact hr_ne hrc
        | cons cR _ =>
          have hcL_in : cL ∈ vClauses := (hsame' cL).mp (List.mem_append_left _ (by rw [hlc]; exact List.mem_cons_self ..))
          have hcR_in : cR ∈ vClauses := (hsame' cR).mp (List.mem_append_right _ (by rw [hrc]; exact List.mem_cons_self ..))
          rcases List.mem_map.mp hcL_in with ⟨u, hu, hcu⟩
          rcases List.mem_map.mp hcR_in with ⟨v, hv, hcv⟩
          rcases hconn u v (List.mem_range.mp hu) (List.mem_range.mp hv) with ⟨ps, ⟨_, hplt, hwalk⟩, hhead, hlast⟩
          have hcross : ∀ (L : List Nat), (∀ w ∈ L, w < G.n) → IsWalk G L →
              ∀ a b, L.head? = some a → L.getLast? = some b →
              vClause a ∈ l.clauses → vClause b ∈ r.clauses →
              ∃ x y, G.adj x y ∧ vClause x ∈ l.clauses ∧ vClause y ∈ r.clauses := by
            intro L; induction L with
            | nil => intro _ _ _ _ hh; simp at hh
            | cons x rest ih =>
              intro hlt hw a b hh hl ha hb
              simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
              cases rest with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
                have hne_c : vClause x ≠ [] := (hl_p _ ha).1
                cases hcx : vClause x with
                | nil => exact (hne_c hcx).elim
                | cons j _ =>
                  have hj1 : j ∈ l.vars := (hl_p _ ha).2.2 j (by rw [hcx]; exact List.mem_cons_self ..)
                  have hj2 : j ∈ r.vars := (hr_p _ hb).2.2 j (by rw [hcx]; exact List.mem_cons_self ..)
                  exact (hMnd'.2.2 j hj1 j hj2 rfl).elim
              | cons y tail =>
                have hxy : G.adj x y := hw.1
                have hy_lt : y < G.n := hlt y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hy_in : vClause y ∈ l.clauses ∨ vClause y ∈ r.clauses := by
                  have := (hsame' (vClause y)).mpr (List.mem_map.mpr ⟨y, List.mem_range.mpr hy_lt, rfl⟩)
                  exact List.mem_append.mp this
                rcases hy_in with hyl | hyr
                · exact ih (fun w hw' => hlt w (List.mem_cons_of_mem _ hw')) hw.2 y b rfl
                    (by simpa [List.getLast?_cons_cons] using hl) hyl hb
                · exact ⟨x, y, hxy, ha, hyr⟩
          rcases hcross ps hplt hwalk u v hhead hlast
              (by rw [hcu, hlc]; exact List.mem_cons_self ..)
              (by rw [hcv, hrc]; exact List.mem_cons_self ..) with ⟨x, y, hxy, hxL, hyR⟩
          rcases adj_iff_exists_edge.mp hxy with ⟨j, hj, he⟩
          have hjx : j ∈ vClause x := (hvClause_mem x j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
          have hjy : j ∈ vClause y := (hvClause_mem y j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
          exact hMnd'.2.2 j ((hl_p _ hxL).2.2 j hjx) j ((hr_p _ hyR).2.2 j hjy) rfl
    | or l r =>
      -- `M.clauses = l.clauses ×_merge r.clauses`!
      have hMnd' : (l.vars ++ r.vars).Nodup := by rw [hM_eq] at hMnd; exact hMnd
      rw [List.nodup_append] at hMnd'
      have hsame' : ∀ c, c ∈ l.clauses.flatMap (fun c1 => r.clauses.map (fun c2 => mergeClause c1 c2)) ↔ c ∈ vClauses := by
        rw [hM_eq] at hsame; exact hsame
      have ⟨hl_ne, hl_p, _, hl_irr⟩ := l.clauses_props hMnd'.1
      have ⟨hr_ne, hr_p, _, hr_irr⟩ := r.clauses_props hMnd'.2.1
      have hmerge_inj : ∀ a1 ∈ l.clauses, ∀ a2 ∈ r.clauses, ∀ b1 ∈ l.clauses, ∀ b2 ∈ r.clauses,
          mergeClause a1 a2 = mergeClause b1 b2 → a1 = b1 ∧ a2 = b2 := by
        intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 heq
        have h1 : ∀ x ∈ a1, x ∈ b1 := by
          intro x hx
          have hm : x ∈ mergeClause b1 b2 := heq ▸ (mem_mergeClause_iff a1 a2 x).mpr (Or.inl hx)
          rcases (mem_mergeClause_iff b1 b2 x).mp hm with h | h
          · exact h
          · exact (hMnd'.2.2 x ((hl_p a1 ha1).2.2 x hx) x ((hr_p b2 hb2).2.2 x h) rfl).elim
        have h2 : ∀ x ∈ a2, x ∈ b2 := by
          intro x hx
          have hm : x ∈ mergeClause b1 b2 := heq ▸ (mem_mergeClause_iff a1 a2 x).mpr (Or.inr hx)
          rcases (mem_mergeClause_iff b1 b2 x).mp hm with h | h
          · exact (hMnd'.2.2 x ((hl_p b1 hb1).2.2 x h) x ((hr_p a2 ha2).2.2 x hx) rfl).elim
          · exact h
        exact ⟨hl_irr a1 ha1 b1 hb1 h1, hr_irr a2 ha2 b2 hb2 h2⟩
      have hatmost2_edge : ∀ j, ∀ c1 c2 c3 : Clause,
          c1 ∈ vClauses → c2 ∈ vClauses → c3 ∈ vClauses →
          j ∈ c1 → j ∈ c2 → j ∈ c3 → c1 = c2 ∨ c1 = c3 ∨ c2 = c3 := by
        intro j c1 c2 c3 h1 h2 h3 hj1 hj2 hj3
        rcases List.mem_map.mp h1 with ⟨v1, _, rfl⟩
        rcases List.mem_map.mp h2 with ⟨v2, _, rfl⟩
        rcases List.mem_map.mp h3 with ⟨v3, _, rfl⟩
        rcases (hvClause_mem v1 j).mp hj1 with ⟨hj, hi1⟩
        rcases (hvClause_mem v2 j).mp hj2 with ⟨_, hi2⟩
        rcases (hvClause_mem v3 j).mp hj3 with ⟨_, hi3⟩
        rw [edgeIncident_iff] at hi1 hi2 hi3
        rcases hi1 with a1 | a1 <;> rcases hi2 with a2 | a2 <;> rcases hi3 with a3 | a3
        · left; rw [a1.symm.trans a2]
        · left; rw [a1.symm.trans a2]
        · right; left; rw [a1.symm.trans a3]
        · right; right; rw [a2.symm.trans a3]
        · right; right; rw [a2.symm.trans a3]
        · right; left; rw [a1.symm.trans a3]
        · left; rw [a1.symm.trans a2]
        · left; rw [a1.symm.trans a2]
      have hl_le2 : ∀ a1 ∈ l.clauses, ∀ a2 ∈ l.clauses, ∀ a3 ∈ l.clauses, a1 = a2 ∨ a1 = a3 ∨ a2 = a3 := by
        intro a1 ha1 a2 ha2 a3 ha3
        cases hrc : r.clauses with
        | nil => exact (hr_ne hrc).elim
        | cons b0 _ =>
          have hb0 : b0 ∈ r.clauses := by rw [hrc]; exact List.mem_cons_self ..
          cases hb0c : b0 with
          | nil => exact ((hr_p b0 hb0).1 hb0c).elim
          | cons j _ =>
            have hjb : j ∈ b0 := by rw [hb0c]; exact List.mem_cons_self ..
            have hm1 : mergeClause a1 b0 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a1, ha1, List.mem_map_of_mem hb0⟩)
            have hm2 : mergeClause a2 b0 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a2, ha2, List.mem_map_of_mem hb0⟩)
            have hm3 : mergeClause a3 b0 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a3, ha3, List.mem_map_of_mem hb0⟩)
            rcases hatmost2_edge j _ _ _ hm1 hm2 hm3
                ((mem_mergeClause_iff a1 b0 j).mpr (Or.inr hjb))
                ((mem_mergeClause_iff a2 b0 j).mpr (Or.inr hjb))
                ((mem_mergeClause_iff a3 b0 j).mpr (Or.inr hjb)) with h | h | h
            · exact Or.inl (hmerge_inj a1 ha1 b0 hb0 a2 ha2 b0 hb0 h).1
            · exact Or.inr (Or.inl (hmerge_inj a1 ha1 b0 hb0 a3 ha3 b0 hb0 h).1)
            · exact Or.inr (Or.inr (hmerge_inj a2 ha2 b0 hb0 a3 ha3 b0 hb0 h).1)
      have hr_le2 : ∀ b1 ∈ r.clauses, ∀ b2 ∈ r.clauses, ∀ b3 ∈ r.clauses, b1 = b2 ∨ b1 = b3 ∨ b2 = b3 := by
        intro b1 hb1 b2 hb2 b3 hb3
        cases hlc : l.clauses with
        | nil => exact (hl_ne hlc).elim
        | cons a0 _ =>
          have ha0 : a0 ∈ l.clauses := by rw [hlc]; exact List.mem_cons_self ..
          cases ha0c : a0 with
          | nil => exact ((hl_p a0 ha0).1 ha0c).elim
          | cons j _ =>
            have hja : j ∈ a0 := by rw [ha0c]; exact List.mem_cons_self ..
            have hm1 : mergeClause a0 b1 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a0, ha0, List.mem_map_of_mem hb1⟩)
            have hm2 : mergeClause a0 b2 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a0, ha0, List.mem_map_of_mem hb2⟩)
            have hm3 : mergeClause a0 b3 ∈ vClauses := (hsame' _).mp (List.mem_flatMap.mpr ⟨a0, ha0, List.mem_map_of_mem hb3⟩)
            rcases hatmost2_edge j _ _ _ hm1 hm2 hm3
                ((mem_mergeClause_iff a0 b1 j).mpr (Or.inl hja))
                ((mem_mergeClause_iff a0 b2 j).mpr (Or.inl hja))
                ((mem_mergeClause_iff a0 b3 j).mpr (Or.inl hja)) with h | h | h
            · exact Or.inl (hmerge_inj a0 ha0 b1 hb1 a0 ha0 b2 hb2 h).2
            · exact Or.inr (Or.inl (hmerge_inj a0 ha0 b1 hb1 a0 ha0 b3 hb3 h).2)
            · exact Or.inr (Or.inr (hmerge_inj a0 ha0 b2 hb2 a0 ha0 b3 hb3 h).2)
      have hl_ge2 : ∃ a0 ∈ l.clauses, ∃ a1 ∈ l.clauses, a0 ≠ a1 := by
        cases hlc : l.clauses with
        | nil => exact (hl_ne hlc).elim
        | cons a0 _ =>
          have ha0 : a0 ∈ l.clauses := by rw [hlc]; exact List.mem_cons_self ..
          apply Classical.byContradiction
          intro hno
          have hall_a0 : ∀ a ∈ l.clauses, a = a0 := fun a ha =>
            Classical.byContradiction fun hne => hno (by rw [← hlc]; exact ⟨a0, ha0, a, ha, Ne.symm hne⟩)
          have hc_of : ∀ v < G.n, ∃ b ∈ r.clauses, vClause v = mergeClause a0 b := by
            intro v hv
            have hm := (hsame' (vClause v)).mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
            rcases List.mem_flatMap.mp hm with ⟨a, ha, hm'⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hmeq⟩
            rw [hall_a0 a ha] at hmeq
            exact ⟨b, hb, hmeq.symm⟩
          rcases hc_of 0 (by omega) with ⟨b0, hb0, hv0⟩
          rcases hc_of 1 (by omega) with ⟨b1, hb1, hv1⟩
          rcases hc_of 2 (by omega) with ⟨b2, hb2, hv2⟩
          rcases hr_le2 b0 hb0 b1 hb1 b2 hb2 with heq | heq | heq
          · have : (0 : Nat) = 1 := hvClause_inj 0 (by omega) 1 (by omega) (fun j hj => by rw [hv0, heq, ← hv1] at hj; exact hj); omega
          · have : (0 : Nat) = 2 := hvClause_inj 0 (by omega) 2 (by omega) (fun j hj => by rw [hv0, heq, ← hv2] at hj; exact hj); omega
          · have : (1 : Nat) = 2 := hvClause_inj 1 (by omega) 2 (by omega) (fun j hj => by rw [hv1, heq, ← hv2] at hj; exact hj); omega
      have hr_ge2 : ∃ b0 ∈ r.clauses, ∃ b1 ∈ r.clauses, b0 ≠ b1 := by
        cases hrc : r.clauses with
        | nil => exact (hr_ne hrc).elim
        | cons b0 _ =>
          have hb0 : b0 ∈ r.clauses := by rw [hrc]; exact List.mem_cons_self ..
          apply Classical.byContradiction
          intro hno
          have hall_b0 : ∀ b ∈ r.clauses, b = b0 := fun b hb =>
            Classical.byContradiction fun hne => hno (by rw [← hrc]; exact ⟨b0, hb0, b, hb, Ne.symm hne⟩)
          have hc_of : ∀ v < G.n, ∃ a ∈ l.clauses, vClause v = mergeClause a b0 := by
            intro v hv
            have hm := (hsame' (vClause v)).mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
            rcases List.mem_flatMap.mp hm with ⟨a, ha, hm'⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hmeq⟩
            rw [hall_b0 b hb] at hmeq
            exact ⟨a, ha, hmeq.symm⟩
          rcases hc_of 0 (by omega) with ⟨a0, ha0, hv0⟩
          rcases hc_of 1 (by omega) with ⟨a1, ha1, hv1⟩
          rcases hc_of 2 (by omega) with ⟨a2, ha2, hv2⟩
          rcases hl_le2 a0 ha0 a1 ha1 a2 ha2 with heq | heq | heq
          · have : (0 : Nat) = 1 := hvClause_inj 0 (by omega) 1 (by omega) (fun j hj => by rw [hv0, heq, ← hv1] at hj; exact hj); omega
          · have : (0 : Nat) = 2 := hvClause_inj 0 (by omega) 2 (by omega) (fun j hj => by rw [hv0, heq, ← hv2] at hj; exact hj); omega
          · have : (1 : Nat) = 2 := hvClause_inj 1 (by omega) 2 (by omega) (fun j hj => by rw [hv1, heq, ← hv2] at hj; exact hj); omega
      rcases hl_ge2 with ⟨a0, ha0, a1, ha1, ha01⟩
      rcases hr_ge2 with ⟨b0, hb0, b1, hb1, hb01⟩
      have hl_only : ∀ a ∈ l.clauses, a = a0 ∨ a = a1 := fun a ha => by
        rcases hl_le2 a0 ha0 a1 ha1 a ha with h | h | h
        · exact (ha01 h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hr_only : ∀ b ∈ r.clauses, b = b0 ∨ b = b1 := fun b hb => by
        rcases hr_le2 b0 hb0 b1 hb1 b hb with h | h | h
        · exact (hb01 h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hv_of : ∀ a ∈ l.clauses, ∀ b ∈ r.clauses, ∃ v < G.n, vClause v = mergeClause a b := by
        intro a ha b hb
        have hm := (hsame' (mergeClause a b)).mp (List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩)
        rcases List.mem_map.mp hm with ⟨v, hv, heq⟩
        exact ⟨v, List.mem_range.mp hv, heq⟩
      rcases hv_of a0 ha0 b0 hb0 with ⟨v0, hv0_lt, hv0_eq⟩
      rcases hv_of a1 ha1 b0 hb0 with ⟨v1, hv1_lt, hv1_eq⟩
      rcases hv_of a1 ha1 b1 hb1 with ⟨v2, hv2_lt, hv2_eq⟩
      rcases hv_of a0 ha0 b1 hb1 with ⟨v3, hv3_lt, hv3_eq⟩
      have h01 : v0 ≠ v1 := fun e => ha01 (hmerge_inj a0 ha0 b0 hb0 a1 ha1 b0 hb0 (by rw [← hv0_eq, e, hv1_eq])).1
      have h02 : v0 ≠ v2 := fun e => ha01 (hmerge_inj a0 ha0 b0 hb0 a1 ha1 b1 hb1 (by rw [← hv0_eq, e, hv2_eq])).1
      have h03 : v0 ≠ v3 := fun e => hb01 (hmerge_inj a0 ha0 b0 hb0 a0 ha0 b1 hb1 (by rw [← hv0_eq, e, hv3_eq])).2
      have h12 : v1 ≠ v2 := fun e => hb01 (hmerge_inj a1 ha1 b0 hb0 a1 ha1 b1 hb1 (by rw [← hv1_eq, e, hv2_eq])).2
      have h13 : v1 ≠ v3 := fun e => ha01 (hmerge_inj a1 ha1 b0 hb0 a0 ha0 b1 hb1 (by rw [← hv1_eq, e, hv3_eq])).1.symm
      have h23 : v2 ≠ v3 := fun e => ha01 (hmerge_inj a1 ha1 b1 hb1 a0 ha0 b1 hb1 (by rw [← hv2_eq, e, hv3_eq])).1.symm
      have hv_all : ∀ v < G.n, v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by
        intro v hv
        have hm := (hsame' (vClause v)).mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
        rcases List.mem_flatMap.mp hm with ⟨a, ha, hm'⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hmeq⟩
        rcases hl_only a ha with rfl | rfl <;> rcases hr_only b hb with rfl | rfl
        · left; exact hvClause_inj v hv v0 hv0_lt (fun j hj => by rw [← hmeq, ← hv0_eq] at hj; exact hj)
        · right; right; right; exact hvClause_inj v hv v3 hv3_lt (fun j hj => by rw [← hmeq, ← hv3_eq] at hj; exact hj)
        · right; left; exact hvClause_inj v hv v1 hv1_lt (fun j hj => by rw [← hmeq, ← hv1_eq] at hj; exact hj)
        · right; right; left; exact hvClause_inj v hv v2 hv2_lt (fun j hj => by rw [← hmeq, ← hv2_eq] at hj; exact hj)
      have hGn4 : G.n = 4 := by
        have hnd4 : [v0, v1, v2, v3].Nodup := by simp [h01, h02, h03, h12, h13, h23]
        have hiff4 : ∀ v, v ∈ [v0, v1, v2, v3] ↔ v ∈ List.range G.n := by
          intro v; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> assumption
          · exact hv_all v
        have := nodup_length_eq hnd4 List.nodup_range hiff4
        simpa using this.symm
      have hno_a0a1 : ∀ j, ¬ (j ∈ a0 ∧ j ∈ a1) := by
        rintro j ⟨hja0, hja1⟩
        have hm0 : vClause v0 ∈ vClauses := List.mem_map.mpr ⟨v0, List.mem_range.mpr hv0_lt, rfl⟩
        have hm1 : vClause v1 ∈ vClauses := List.mem_map.mpr ⟨v1, List.mem_range.mpr hv1_lt, rfl⟩
        have hm2 : vClause v2 ∈ vClauses := List.mem_map.mpr ⟨v2, List.mem_range.mpr hv2_lt, rfl⟩
        rcases hatmost2_edge j _ _ _ hm0 hm1 hm2
            (by rw [hv0_eq]; exact (mem_mergeClause_iff a0 b0 j).mpr (Or.inl hja0))
            (by rw [hv1_eq]; exact (mem_mergeClause_iff a1 b0 j).mpr (Or.inl hja1))
            (by rw [hv2_eq]; exact (mem_mergeClause_iff a1 b1 j).mpr (Or.inl hja1)) with h | h | h
        · exact h01 (hvClause_inj v0 hv0_lt v1 hv1_lt (fun x hx => h ▸ hx))
        · exact h02 (hvClause_inj v0 hv0_lt v2 hv2_lt (fun x hx => h ▸ hx))
        · exact h12 (hvClause_inj v1 hv1_lt v2 hv2_lt (fun x hx => h ▸ hx))
      have hno_b0b1 : ∀ j, ¬ (j ∈ b0 ∧ j ∈ b1) := by
        rintro j ⟨hjb0, hjb1⟩
        have hm0 : vClause v0 ∈ vClauses := List.mem_map.mpr ⟨v0, List.mem_range.mpr hv0_lt, rfl⟩
        have hm2 : vClause v2 ∈ vClauses := List.mem_map.mpr ⟨v2, List.mem_range.mpr hv2_lt, rfl⟩
        have hm3 : vClause v3 ∈ vClauses := List.mem_map.mpr ⟨v3, List.mem_range.mpr hv3_lt, rfl⟩
        rcases hatmost2_edge j _ _ _ hm0 hm2 hm3
            (by rw [hv0_eq]; exact (mem_mergeClause_iff a0 b0 j).mpr (Or.inr hjb0))
            (by rw [hv2_eq]; exact (mem_mergeClause_iff a1 b1 j).mpr (Or.inr hjb1))
            (by rw [hv3_eq]; exact (mem_mergeClause_iff a0 b1 j).mpr (Or.inr hjb1)) with h | h | h
        · exact h02 (hvClause_inj v0 hv0_lt v2 hv2_lt (fun x hx => h ▸ hx))
        · exact h03 (hvClause_inj v0 hv0_lt v3 hv3_lt (fun x hx => h ▸ hx))
        · exact h23 (hvClause_inj v2 hv2_lt v3 hv3_lt (fun x hx => h ▸ hx))
      have hna02 : ¬ G.adj v0 v2 := by
        intro hadj
        rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he⟩
        have hj0 : j ∈ mergeClause a0 b0 := hv0_eq ▸ (hvClause_mem v0 j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
        have hj2 : j ∈ mergeClause a1 b1 := hv2_eq ▸ (hvClause_mem v2 j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
        rcases (mem_mergeClause_iff a0 b0 j).mp hj0 with h1 | h1 <;>
          rcases (mem_mergeClause_iff a1 b1 j).mp hj2 with h2 | h2
        · exact hno_a0a1 j ⟨h1, h2⟩
        · exact hMnd'.2.2 j ((hl_p a0 ha0).2.2 j h1) j ((hr_p b1 hb1).2.2 j h2) rfl
        · exact hMnd'.2.2 j ((hl_p a1 ha1).2.2 j h2) j ((hr_p b0 hb0).2.2 j h1) rfl
        · exact hno_b0b1 j ⟨h1, h2⟩
      have hna13 : ¬ G.adj v1 v3 := by
        intro hadj
        rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he⟩
        have hj1 : j ∈ mergeClause a1 b0 := hv1_eq ▸ (hvClause_mem v1 j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
        have hj3 : j ∈ mergeClause a0 b1 := hv3_eq ▸ (hvClause_mem v3 j).mpr ⟨hj, by rcases he with h | h <;> rw [h] <;> simp [edgeIncident]⟩
        rcases (mem_mergeClause_iff a1 b0 j).mp hj1 with h1 | h1 <;>
          rcases (mem_mergeClause_iff a0 b1 j).mp hj3 with h2 | h2
        · exact hno_a0a1 j ⟨h2, h1⟩
        · exact hMnd'.2.2 j ((hl_p a1 ha1).2.2 j h1) j ((hr_p b1 hb1).2.2 j h2) rfl
        · exact hMnd'.2.2 j ((hl_p a0 ha0).2.2 j h2) j ((hr_p b0 hb0).2.2 j h1) rfl
        · exact hno_b0b1 j ⟨h1, h2⟩
      have hforce_two : ∀ x y z w, x < G.n → ¬ G.adj x w →
          (∀ u < G.n, u = x ∨ u = y ∨ u = z ∨ u = w) → G.adj x y ∧ G.adj x z := by
        intro x y z w hx hna hall
        have hlen : 2 ≤ (G.neighbors x).length := by rw [neighbors_length]; exact hdeg x hx
        have hndN := neighbors_nodup G x
        cases hnN : G.neighbors x with
        | nil => rw [hnN] at hlen; simp at hlen
        | cons p rest =>
          cases rest with
          | nil => rw [hnN] at hlen; simp at hlen
          | cons q _ =>
            rw [hnN, List.nodup_cons] at hndN
            have hpq : p ≠ q := fun e => hndN.1 (e ▸ List.mem_cons_self ..)
            have hxp : G.adj x p := (mem_neighbors_iff G x p).mp (by rw [hnN]; exact List.mem_cons_self ..)
            have hxq : G.adj x q := (mem_neighbors_iff G x q).mp (by rw [hnN]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hp_in : p = y ∨ p = z := by
              rcases hall p (adj_lt hxp).2 with rfl | rfl | rfl | rfl
              · exact (adj_ne hxp rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hna hxp).elim
            have hq_in : q = y ∨ q = z := by
              rcases hall q (adj_lt hxq).2 with rfl | rfl | rfl | rfl
              · exact (adj_ne hxq rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hna hxq).elim
            rcases hp_in with rfl | rfl <;> rcases hq_in with rfl | rfl
            · exact (hpq rfl).elim
            · exact ⟨hxp, hxq⟩
            · exact ⟨hxq, hxp⟩
            · exact (hpq rfl).elim
      have ⟨ha01_adj, ha03_adj⟩ := hforce_two v0 v1 v3 v2 hv0_lt hna02 (fun u hu => by
        rcases hv_all u hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl)))
      have ⟨ha21_adj, ha23_adj⟩ := hforce_two v2 v1 v3 v0 hv2_lt (fun h => hna02 (adj_symm h)) (fun u hu => by
        rcases hv_all u hu with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl)))
      -- Build the explicit `GraphIso G (cycleGraph 4)` sending `v0 ↦ 0, v1 ↦ 1, v2 ↦ 2, v3 ↦ 3`!
      let vfwd : Nat → Nat := fun v => if v = v0 then 0 else if v = v1 then 1 else if v = v2 then 2 else 3
      let vbwd : Nat → Nat := fun i => if i = 0 then v0 else if i = 1 then v1 else if i = 2 then v2 else v3
      refine ⟨graphIso_of_vertBij hGn4 vfwd vbwd ?_ ?_ ?_ ?_ ?_⟩
      · intro v _; simp only [vfwd, cycleGraph_n]
        split
        · omega
        · split
          · omega
          · split <;> omega
      · intro i _; simp only [vbwd]
        split
        · exact hv0_lt
        · split
          · exact hv1_lt
          · split
            · exact hv2_lt
            · exact hv3_lt
      · intro v hv
        rcases hv_all v hv with rfl | rfl | rfl | rfl <;>
          simp [vfwd, vbwd, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [cycleGraph_n] at hi; omega
        rcases this with rfl | rfl | rfl | rfl <;>
          simp [vfwd, vbwd, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      · intro u w hu hw
        have hc4_edges : (cycleGraph 4).edges = [(0, 1), (1, 2), (2, 3), (3, 0)] := rfl
        have hc4_adj : ∀ a b, a < 4 → b < 4 →
            ((cycleGraph 4).adj a b ↔ (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
              (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 2 ∨ b = 0))) := by
          intro a b ha hb
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
            simp [FinGraph.adj, hc4_edges]
        rcases hv_all u hu with rfl | rfl | rfl | rfl <;>
          rcases hv_all w hw with rfl | rfl | rfl | rfl <;>
          simp only [vfwd, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, ite_true, ite_false] <;>
          rw [hc4_adj _ _ (by omega) (by omega)]
        · exact ⟨fun h => (adj_ne h rfl).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => ha01_adj⟩
        · exact ⟨fun h => (hna02 h).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => ha03_adj⟩
        · exact ⟨fun _ => by omega, fun _ => adj_symm ha01_adj⟩
        · exact ⟨fun h => (adj_ne h rfl).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => adj_symm ha21_adj⟩
        · exact ⟨fun h => (hna13 h).elim, by omega⟩
        · exact ⟨fun h => (hna02 (adj_symm h)).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => ha21_adj⟩
        · exact ⟨fun h => (adj_ne h rfl).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => ha23_adj⟩
        · exact ⟨fun _ => by omega, fun _ => adj_symm ha03_adj⟩
        · exact ⟨fun h => (hna13 (adj_symm h)).elim, by omega⟩
        · exact ⟨fun _ => by omega, fun _ => adj_symm ha23_adj⟩
        · exact ⟨fun h => (adj_ne h rfl).elim, by omega⟩
  · -- Backward: `G ≅ C_4 → IsReadOnce (coverFn G) (List.range G.edges.length)`!
    rintro ⟨iso⟩
    let φ : DMFormula Nat :=
      .op .or (.op .and (.var (iso.ebwd 0) false) (.var (iso.ebwd 2) false) false)
              (.op .and (.var (iso.ebwd 1) false) (.var (iso.ebwd 3) false) false) false
    have h4e : (cycleGraph 4).edges.length = 4 := rfl
    have he_inj : ∀ a b, a < 4 → b < 4 → iso.ebwd a = iso.ebwd b → a = b := by
      intro a b ha hb h
      have := congrArg iso.efwd h
      rw [iso.e_right a (by rw [h4e]; exact ha), iso.e_right b (by rw [h4e]; exact hb)] at this
      exact this
    refine ⟨φ, fun env => ?_, ?_, ?_⟩
    · rw [coverFn_graphIso_eval iso env, coverFn_cycleGraph4_eq]
      simp [φ, DMFormula.eval, GateOp.eval]
    · simp only [φ, DMFormula.vars, List.cons_append, List.nil_append, List.nodup_cons,
                 List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨fun h => by have := he_inj 0 2 (by omega) (by omega) h; omega,
               fun h => by have := he_inj 0 1 (by omega) (by omega) h; omega,
               fun h => by have := he_inj 0 3 (by omega) (by omega) h; omega⟩,
              ⟨fun h => by have := he_inj 2 1 (by omega) (by omega) h; omega,
               fun h => by have := he_inj 2 3 (by omega) (by omega) h; omega⟩,
              fun h => by have := he_inj 1 3 (by omega) (by omega) h; omega,
              ⟨fun h => h, List.nodup_nil⟩⟩
    · intro x hx
      simp only [φ, DMFormula.vars, List.cons_append, List.nil_append, List.mem_cons,
                 List.not_mem_nil, or_false] at hx
      rw [List.mem_range]
      rcases hx with rfl | rfl | rfl | rfl
      · exact iso.ebwd_lt 0 (by rw [h4e]; omega)
      · exact iso.ebwd_lt 2 (by rw [h4e]; omega)
      · exact iso.ebwd_lt 1 (by rw [h4e]; omega)
      · exact iso.ebwd_lt 3 (by rw [h4e]; omega)

/-- **Round 5 Theorem 3 (Full-`B_2` Form):**
    Among all connected simple graphs `G` with `1 ≤ G.n` and `δ(G) ≥ 2`, `coverFn G` admits a
    full-`B_2` circuit (even with XOR/XNOR!) of size `≤ |E| - 1` **if and only if** `G ≅ C_4`! -/
theorem c4_unique_connected_delta2_b2 {G : FinGraph}
    (hn : 1 ≤ G.n) (hconn : IsConnected G) (hdeg : ∀ v < G.n, 2 ≤ G.deg v) :
    (∃ C : B2Circuit Nat, C.WellFormed ∧ C.eval = coverFn G ∧ C.size ≤ G.edges.length - 1) ↔
      Nonempty (GraphIso G (cycleGraph 4)) := by
  have ⟨_, he3⟩ := edges_ge_three_of_delta2 hn hdeg
  constructor
  · rintro ⟨C, hwf, hev, hsz⟩
    have hro : IsReadOnce (coverFn G) (List.range G.edges.length) :=
      isReadOnce_of_b2_size_sub_one 0 List.nodup_range (by simp; omega)
        (fun j hj => coverFn_dependsOn_edge_of_delta2 hdeg (List.mem_range.mp hj))
        (fun e1 e2 hle h1 => evalCNF_monotone (coverCNF G) hle h1)
        hwf hev (by simpa [List.length_range] using hsz)
    exact (c4_unique_connected_delta2_read_once hn hconn hdeg).mp hro
  · rintro ⟨iso⟩
    have h4e : (cycleGraph 4).edges.length = 4 := rfl
    have hGe : G.edges.length = 4 := by rw [iso.en, h4e]
    let C : B2Circuit Nat := {
      size := 3
      gate := fun i =>
        if i = 0 then ⟨and, .var (iso.ebwd 0), .var (iso.ebwd 2)⟩
        else if i = 1 then ⟨and, .var (iso.ebwd 1), .var (iso.ebwd 3)⟩
        else ⟨or, .gate 0, .gate 1⟩
      out := .gate 2
      outNeg := false
    }
    have hwf : C.WellFormed := by
      refine ⟨fun i hi => ?_, by show 2 < 3; omega⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [C] at hi; omega
      rcases this with rfl | rfl | rfl
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact ⟨by show 0 < 2; omega, by show 1 < 2; omega⟩
    refine ⟨C, hwf, ?_, by rw [hGe]; show 3 ≤ 4 - 1; omega⟩
    funext env
    rw [coverFn_graphIso_eval iso env, coverFn_cycleGraph4_eq]
    have hg0 : C.evalGate env 0 = (env (iso.ebwd 0) && env (iso.ebwd 2)) := by
      rw [B2Circuit.evalGate_eq hwf env (show 0 < 3 by omega)]; rfl
    have hg1 : C.evalGate env 1 = (env (iso.ebwd 1) && env (iso.ebwd 3)) := by
      rw [B2Circuit.evalGate_eq hwf env (show 1 < 3 by omega)]; rfl
    have hg2 : C.evalGate env 2 = (C.evalGate env 0 || C.evalGate env 1) := by
      rw [B2Circuit.evalGate_eq hwf env (show 2 < 3 by omega)]; rfl
    change xor (C.evalGate env 2) false = _
    rw [Bool.xor_false, hg2, hg0, hg1]

/-- Corollary: Every connected simple `δ(G) ≥ 2` graph `G ≇ C_4` has `B_{B_2}(coverFn G) ≥ |E|`. -/
theorem bare_delta2_b2_ge_edges_of_ne_c4 {G : FinGraph}
    (hn : 1 ≤ G.n) (hconn : IsConnected G) (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    (hne : ¬ Nonempty (GraphIso G (cycleGraph 4))) :
    B2LB (coverFn G) G.edges.length := by
  intro C hwf hev
  apply Classical.byContradiction
  intro hlt
  have hle : C.size ≤ G.edges.length - 1 := by omega
  exact hne ((c4_unique_connected_delta2_b2 hn hconn hdeg).mp ⟨C, hwf, hev, hle⟩)

/-- Helper: every simple graph with `4 ≤ G.n` and `δ(G) ≥ 2` has `2 ≤ G.nu`. -/
theorem nu_ge_two_of_delta2_n4 {G : FinGraph} (hn : 4 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) : 2 ≤ G.nu := by
  have ⟨_, he3⟩ := edges_ge_three_of_delta2 (by omega) hdeg
  have h0_lt : 0 < G.edges.length := by omega
  let u := (G.edges[0]'h0_lt).1
  let v := (G.edges[0]'h0_lt).2
  have huv_wf := G.wf_lt (G.edges[0]'h0_lt) (List.getElem_mem h0_lt)
  by_cases hdisj : ∃ j, ∃ (hj : j < G.edges.length),
      (G.edges[j]'hj).1 ≠ u ∧ (G.edges[j]'hj).1 ≠ v ∧ (G.edges[j]'hj).2 ≠ u ∧ (G.edges[j]'hj).2 ≠ v
  · rcases hdisj with ⟨j, hj, h1, h2, h3, h4⟩
    have hj0 : 0 ≠ j := fun e => by subst e; exact h1 rfl
    have hM : G.IsMatching [0, j] := by
      refine ⟨by simp [hj0], fun k hk => by simp at hk; rcases hk with rfl | rfl <;> assumption, ?_⟩
      intro j1 h1m j2 h2m hne hj1 hj2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m h2m
      rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨Ne.symm h1, Ne.symm h3, Ne.symm h2, Ne.symm h4⟩
      · exact ⟨h1, h2, h3, h4⟩
      · exact (hne rfl).elim
    have := matching_le_nu hM
    simpa using this
  · -- Every edge hits `{u, v}`! Pick two distinct vertices `w1, w2 < G.n` outside `{u, v}`.
    have hw_ex : ∃ w1 w2, w1 < G.n ∧ w2 < G.n ∧ w1 ≠ w2 ∧ w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v := by
      let rem := (List.range G.n).filter (fun x => x != u && x != v)
      have hrem_nd : rem.Nodup := nodup_filter _ List.nodup_range
      have hpart : ∀ x, x ∈ u :: v :: rem ↔ x ∈ List.range G.n := by
        intro x; simp only [rem, List.mem_cons, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne]
        constructor
        · rintro (rfl | rfl | ⟨hx, _, _⟩); exact huv_wf.1; exact huv_wf.2.1; exact hx
        · intro hx
          by_cases hxu : x = u; exact Or.inl hxu
          by_cases hxv : x = v; exact Or.inr (Or.inl hxv)
          exact Or.inr (Or.inr ⟨hx, hxu, hxv⟩)
      have hnd_all : (u :: v :: rem).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, rem, List.mem_filter, bne_iff_ne, Bool.and_eq_true]
        refine ⟨by intro h; rcases h with h | ⟨_, h, _⟩; exact huv_wf.2.2 h; exact h rfl,
                by intro h; exact h.2.2 rfl, hrem_nd⟩
      have hlen := nodup_length_eq hnd_all List.nodup_range hpart
      simp only [List.length_cons, List.length_range] at hlen
      cases hrc : rem with
      | nil => rw [hrc] at hlen; simp at hlen; omega
      | cons w1 rest =>
        cases rest with
        | nil => rw [hrc] at hlen; simp at hlen; omega
        | cons w2 _ =>
          rw [hrc, List.nodup_cons] at hrem_nd
          have hw12 : w1 ≠ w2 := fun e => hrem_nd.1 (e ▸ List.mem_cons_self ..)
          have hw1m : w1 ∈ rem := by rw [hrc]; exact List.mem_cons_self ..
          have hw2m : w2 ∈ rem := by rw [hrc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          simp only [rem, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hw1m hw2m
          exact ⟨w1, w2, hw1m.1, hw2m.1, hw12, hw1m.2.1, hw1m.2.2, hw2m.2.1, hw2m.2.2⟩
    rcases hw_ex with ⟨w1, w2, hw1, hw2, hw12, hw1u, hw1v, hw2u, hw2v⟩
    -- Every neighbor of `w1` (and `w2`) must be in `{u, v}` (otherwise we get an edge disjoint from `{u, v}`)!
    have hadj_to_uv : ∀ w < G.n, w ≠ u → w ≠ v → G.adj w u ∧ G.adj w v := by
      intro w hw hwu hwv
      have hne_other : ∀ z, G.adj w z → z = u ∨ z = v := by
        intro z hwz
        apply Classical.byContradiction
        intro hno
        have hzu : z ≠ u := fun e => hno (Or.inl e)
        have hzv : z ≠ v := fun e => hno (Or.inr e)
        rcases adj_iff_exists_edge.mp hwz with ⟨j, hj, he | he⟩
        · exact hdisj ⟨j, hj, by rw [he]; exact hwu, by rw [he]; exact hwv, by rw [he]; exact hzu, by rw [he]; exact hzv⟩
        · exact hdisj ⟨j, hj, by rw [he]; exact hzu, by rw [he]; exact hzv, by rw [he]; exact hwu, by rw [he]; exact hwv⟩
      have hlen : 2 ≤ (G.neighbors w).length := by rw [neighbors_length]; exact hdeg w hw
      have hndN := neighbors_nodup G w
      cases hN : G.neighbors w with
      | nil => rw [hN] at hlen; simp at hlen
      | cons a r =>
        cases r with
        | nil => rw [hN] at hlen; simp at hlen
        | cons b _ =>
          rw [hN, List.nodup_cons] at hndN
          have hab : a ≠ b := fun e => hndN.1 (e ▸ List.mem_cons_self ..)
          have hwa := (mem_neighbors_iff G w a).mp (by rw [hN]; exact List.mem_cons_self ..)
          have hwb := (mem_neighbors_iff G w b).mp (by rw [hN]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rcases hne_other a hwa with rfl | rfl <;> rcases hne_other b hwb with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨hwa, hwb⟩
          · exact ⟨hwb, hwa⟩
          · exact (hab rfl).elim
    have h1u : G.adj w1 u := (hadj_to_uv w1 hw1 hw1u hw1v).1
    have h2v : G.adj w2 v := (hadj_to_uv w2 hw2 hw2u hw2v).2
    rcases adj_iff_exists_edge.mp h1u with ⟨j1, hj1, he1⟩
    rcases adj_iff_exists_edge.mp h2v with ⟨j2, hj2, he2⟩
    have hj12 : j1 ≠ j2 := by
      intro e; subst e
      rcases he1 with a | a <;> rcases he2 with b | b <;>
        have heq := a.symm.trans b
      · exact hw12 (congrArg Prod.fst heq)
      · exact hw1v (congrArg Prod.fst heq)
      · exact hw2u (congrArg Prod.fst heq).symm
      · exact huv_wf.2.2 (congrArg Prod.fst heq)
    have hM : G.IsMatching [j1, j2] := by
      refine ⟨by simp [hj12], fun k hk => by simp at hk; rcases hk with rfl | rfl <;> assumption, ?_⟩
      intro a ha b hb hne ha' hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · rcases he1 with e1 | e1 <;> rcases he2 with e2 | e2 <;> rw [e1, e2] <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
      · rcases he1 with e1 | e1 <;> rcases he2 with e2 | e2 <;> rw [e1, e2] <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
      · exact (hne rfl).elim
    have := matching_le_nu hM
    simpa using this

/-- **Round 5 Theorem 2 (Strict `> 1/2` Full-`B_2` Ratio Barrier):**
    For EVERY simple graph `G` with `3 ≤ G.n` and `δ(G) ≥ 2`, EVERY well-formed `B_2` circuit
    (even using XOR/XNOR!) computing `coverFn G` satisfies
      `bareMatchingUB G < 2 * C.size`  (i.e. `C.size / UB_match(G) > 1 / 2`)! -/
theorem bare_delta2_b2_ratio_gt_half {G : FinGraph} (hn : 3 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) {C : B2Circuit Nat}
    (hwf : C.WellFormed) (hev : C.eval = coverFn G) :
    bareMatchingUB G < 2 * C.size := by
  have ⟨_, he3⟩ := edges_ge_three_of_delta2 (by omega) hdeg
  by_cases hn4 : 4 ≤ G.n
  · have hlb := bare_delta2_b2_lb hn hdeg C hwf hev
    have hnu := nu_ge_two_of_delta2_n4 hn4 hdeg
    unfold bareMatchingUB
    omega
  · -- `G.n = 3` and `δ(G) ≥ 2` → `G ≅ K_3` is connected and `G ≇ C_4`, so `C.size ≥ |E| = 3` and `UB = 4 < 6`!
    have hGn3 : G.n = 3 := by omega
    have hconn : IsConnected G := by
      intro u v hu hv
      by_cases huv : u = v
      · subst huv; exact ⟨[u], ⟨by simp, fun x hx => by simp at hx; omega, trivial⟩, rfl, rfl⟩
      · -- Every vertex in a 3-vertex simple graph with `deg ≥ 2` is adjacent to BOTH other vertices!
        have hadj_uv : G.adj u v := by
          have hlen : 2 ≤ (G.neighbors u).length := by rw [neighbors_length]; exact hdeg u hu
          have hndN := neighbors_nodup G u
          cases hN : G.neighbors u with
          | nil => rw [hN] at hlen; simp at hlen
          | cons a r =>
            cases r with
            | nil => rw [hN] at hlen; simp at hlen
            | cons b _ =>
              rw [hN, List.nodup_cons] at hndN
              have hab : a ≠ b := fun e => hndN.1 (e ▸ List.mem_cons_self ..)
              have hua := (mem_neighbors_iff G u a).mp (by rw [hN]; exact List.mem_cons_self ..)
              have hub := (mem_neighbors_iff G u b).mp (by rw [hN]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have ha_lt := (adj_lt hua).2; have hb_lt := (adj_lt hub).2
              have ha_ne := adj_ne hua; have hb_ne := adj_ne hub
              by_cases hav : a = v
              · rwa [hav] at hua
              · have hbv : b = v := by omega
                rwa [hbv] at hub
        exact ⟨[u, v], ⟨by simp [huv], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, ⟨hadj_uv, trivial⟩⟩, rfl, rfl⟩
    have hne_c4 : ¬ Nonempty (GraphIso G (cycleGraph 4)) := by
      rintro ⟨iso⟩; have := iso.vn; rw [cycleGraph_n] at this; omega
    have hlb := bare_delta2_b2_ge_edges_of_ne_c4 (by omega) hconn hdeg hne_c4 C hwf hev
    have hnu1 : 1 ≤ G.nu := by
      have hM : G.IsMatching [0] := ⟨by simp, fun k hk => by simp at hk; subst hk; omega,
        fun a ha b hb hne => by simp at ha hb; subst ha; subst hb; exact (hne rfl).elim⟩
      simpa using matching_le_nu hM
    unfold bareMatchingUB
    omega

/-! ## Section 7: `δ = 1` Collapses to Ratio `0` — Clique Coronas `K_n ∘ K_1` -/

/-- All clique edge pairs `(i, j)` with `0 ≤ i < j < n`. -/
def cliquePairs : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => cliquePairs m ++ (List.range m).map (fun i => (i, m))

theorem cliquePairs_length (n : Nat) : (cliquePairs n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [cliquePairs, List.length_append, List.length_map, List.length_range, ih]
    cases m with
    | zero => rfl
    | succ k =>
      have hdiv : ∀ a, 2 * (a * (a + 1) / 2) = a * (a + 1) := by
        intro a; induction a with
        | zero => rfl
        | succ b ihb =>
          have heq : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by
            rw [Nat.mul_add, Nat.mul_comm (b + 1) b, Nat.mul_comm (b + 1) 2]
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ihb]
      have h1 := hdiv k
      have h2 := hdiv (k + 1)
      have hcomm1 : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
      have hcomm2 : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1 + 1) := Nat.mul_comm _ _
      have hstep : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        have hk2 : k + 1 + 1 = k + 2 := rfl
        rw [hk2, Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      simp only [Nat.add_sub_cancel]
      rw [hcomm1, hcomm2]
      omega

theorem mem_cliquePairs_iff (n : Nat) (e : Nat × Nat) :
    e ∈ cliquePairs n ↔ e.1 < e.2 ∧ e.2 < n := by
  induction n with
  | zero => simp [cliquePairs]
  | succ m ih =>
    simp only [cliquePairs, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨hi, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases hm : e.2 = m
      · right; exact ⟨e.1, by omega, Prod.ext rfl hm.symm⟩
      · left; exact ⟨h1, by omega⟩

theorem cliquePairs_nodup (n : Nat) : (cliquePairs n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ m ih =>
    simp only [cliquePairs, List.nodup_append]
    refine ⟨ih, ?_, fun a ha b hb hab => ?_⟩
    · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, m))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x r ihr =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihr h.2⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hp⟩
          have hyx : y = x := congrArg Prod.fst hp
          exact h.1 (hyx ▸ hy)
      exact haux _ List.nodup_range
    · subst hab
      have h1 := (mem_cliquePairs_iff m a).mp ha
      rcases List.mem_map.mp hb with ⟨_, _, heq⟩
      have := congrArg Prod.snd heq; omega

/-- Clique Corona `K_n ∘ K_1`: clique vertices `0 .. n - 1`, pendant leaves `n .. 2n - 1`;
    edges `0 .. n - 1` are leaf edges `(i, n + i)`, followed by the `n(n-1)/2` clique edges `(i, j)`. -/
def cliqueCoronaGraph (n : Nat) : FinGraph where
  n := 2 * n
  edges := (List.range n).map (fun i => (i, n + i)) ++ cliquePairs n
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact ⟨by omega, by omega, by omega⟩
    · rcases (mem_cliquePairs_iff n e).mp he with ⟨h1, h2⟩
      exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨?_, cliquePairs_nodup n, fun a ha b hb hab => ?_⟩
    · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, n + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x r ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hp⟩
          have hyx : y = x := congrArg Prod.fst hp
          exact h.1 (hyx ▸ hy)
      exact haux _ List.nodup_range
    · subst hab
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      have h2 := (mem_cliquePairs_iff n (i, n + i)).mp hb
      omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with he | he <;> rcases hrev with hr | hr
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj
      have := congrArg Prod.fst hp; omega
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      have h2 := (mem_cliquePairs_iff n (n + i, i)).mp hr; omega
    · rcases (mem_cliquePairs_iff n e).mp he with ⟨h1, h2⟩
      rcases List.mem_map.mp hr with ⟨j, _, hp⟩
      have := congrArg Prod.snd hp; omega
    · rcases (mem_cliquePairs_iff n e).mp he with ⟨h1, _⟩
      rcases (mem_cliquePairs_iff n (e.2, e.1)).mp hr with ⟨h3, _⟩
      omega

theorem cliqueCoronaGraph_edges_length (n : Nat) :
    (cliqueCoronaGraph n).edges.length = n + n * (n - 1) / 2 := by
  simp [cliqueCoronaGraph, cliquePairs_length]

theorem cliqueCoronaGraph_edge_leaf {n i : Nat} (hi : i < n)
    (hj : i < (cliqueCoronaGraph n).edges.length) :
    (cliqueCoronaGraph n).edges[i]'hj = (i, n + i) := by
  simp only [cliqueCoronaGraph]
  rw [List.getElem_append_left (by simp [hi])]
  simp

theorem cliqueCoronaGraph_nu (n : Nat) : (cliqueCoronaGraph n).nu = n := by
  let M := List.range n
  have hM : (cliqueCoronaGraph n).IsMatching M := by
    refine ⟨List.nodup_range, ?_, ?_⟩
    · intro j hj; rw [List.mem_range] at hj; rw [cliqueCoronaGraph_edges_length]; omega
    · intro j1 hj1 j2 hj2 hne h1 h2
      rw [List.mem_range] at hj1 hj2
      rw [cliqueCoronaGraph_edge_leaf hj1 h1, cliqueCoronaGraph_edge_leaf hj2 h2]
      exact ⟨hne, by omega, by omega, by omega⟩
  have h := nu_eq_of_half hM (by simp [M, cliqueCoronaGraph])
  simpa [M] using h

theorem cliqueCoronaGraph_matching_ub {n : Nat} (hn : 1 ≤ n) :
    bareMatchingUB (cliqueCoronaGraph n) = n * n - 1 := by
  unfold bareMatchingUB
  rw [cliqueCoronaGraph_edges_length, cliqueCoronaGraph_nu]
  have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hdiv : ∀ a, 2 * (a * (a + 1) / 2) = a * (a + 1) := by
        intro a; induction a with
        | zero => rfl
        | succ b ihb =>
          have heq : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by
            rw [Nat.mul_add, Nat.mul_comm (b + 1) b, Nat.mul_comm (b + 1) 2]
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ihb]
      rw [Nat.mul_comm (k + 1) k]
      exact hdiv k
  have hsq : n * n = n * (n - 1) + n := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one]
  omega

theorem cliqueCoronaGraph_coverFn_iff (n : Nat) (env : Nat → Bool) :
    coverFn (cliqueCoronaGraph n) env = true ↔ ∀ i < n, env i = true := by
  rw [coverFn_iff]
  constructor
  · intro h i hi
    rcases h (n + i) (by simp [cliqueCoronaGraph]; omega) with ⟨j, hj, hinc, hje⟩
    by_cases hjn : j < n
    · rw [cliqueCoronaGraph_edge_leaf hjn hj, edgeIncident_iff] at hinc
      have hji : j = i := by omega
      rwa [← hji]
    · exfalso
      have hmem : (cliqueCoronaGraph n).edges[j]'hj ∈ cliquePairs n := by
        have hm := List.getElem_mem hj
        simp only [cliqueCoronaGraph] at hj ⊢
        have hlen : ((List.range n).map (fun i => (i, n + i))).length = n := by simp
        have hget : (((List.range n).map (fun i => (i, n + i)) ++ cliquePairs n)[j]'hj) =
            (cliquePairs n)[j - n]'(by simp only [List.length_append, hlen] at hj; omega) := by
          rw [List.getElem_append_right (by rw [hlen]; omega)]; simp [hlen]
        rw [hget]
        exact List.getElem_mem _
      have hlt := (mem_cliquePairs_iff n _).mp hmem
      rw [edgeIncident_iff] at hinc
      omega
  · intro hall v hv
    simp only [cliqueCoronaGraph] at hv
    by_cases hvn : v < n
    · refine ⟨v, by rw [cliqueCoronaGraph_edges_length]; omega, ?_, hall v hvn⟩
      rw [cliqueCoronaGraph_edge_leaf hvn]; simp [edgeIncident]
    · let i := v - n
      have hi : i < n := by omega
      refine ⟨i, by rw [cliqueCoronaGraph_edges_length]; omega, ?_, hall i hi⟩
      rw [cliqueCoronaGraph_edge_leaf hi]; simp only [edgeIncident_iff]; right; omega

/-- **Round 5 Theorem 1 (`δ = 1` Collapses to Ratio `0` via Clique Coronas `K_n ∘ K_1`):**
    For every `n ≥ 2`, `ExactComplexity (coverFn (cliqueCoronaGraph n)) (n - 1)`,
    while `bareMatchingUB (cliqueCoronaGraph n) = n * n - 1` (exact ratio `1 / (n + 1) → 0`). -/
theorem clique_corona_exact {n : Nat} (hn : 2 ≤ n) :
    ExactComplexity (coverFn (cliqueCoronaGraph n)) (n - 1) := by
  apply exactComplexity_of_bounds
  · have hess : ∀ x ∈ List.range n, DependsOn (coverFn (cliqueCoronaGraph n)) x := by
      intro x hx; rw [List.mem_range] at hx
      refine ⟨fun _ => true, ?_⟩
      have hf : coverFn (cliqueCoronaGraph n) (update (fun _ => true) x false) = false := by
        cases h : coverFn (cliqueCoronaGraph n) (update (fun _ => true) x false)
        · rfl
        · exfalso
          have := (cliqueCoronaGraph_coverFn_iff n _).mp h x hx
          simp [update] at this
      have ht : coverFn (cliqueCoronaGraph n) (update (fun _ => true) x true) = true := by
        apply (cliqueCoronaGraph_coverFn_iff n _).mpr
        intro i _; by_cases hix : i = x
        · subst hix; simp [update]
        · simp [update, hix]
      rw [hf, ht]; simp
    have hlb := ess_rule List.nodup_range hess
    simpa [List.length_range] using hlb
  · let pairs : List (BoolFn Nat × Nat) := (List.range n).map (fun i => (fun env => env i, 0))
    have hne : pairs ≠ [] := by
      cases n with | zero => omega | succ k => simp [pairs, List.range_succ]
    have heach : ∀ p ∈ pairs, MonUB p.1 p.2 := by
      intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact monUB_var i
    have hcomb := monUB_andPairs pairs hne heach
    have hsum : (pairs.map Prod.snd).sum = 0 := by
      have haux : ∀ L : List Nat, ((L.map (fun i => (fun env : Nat → Bool => env i, 0))).map Prod.snd).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
      exact haux (List.range n)
    have hlen : pairs.length = n := by simp [pairs]
    rw [hsum, hlen] at hcomb
    apply monUB_mono (monUB_eq hcomb _) (by omega)
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [cliqueCoronaGraph_coverFn_iff, List.all_eq_true]
    constructor
    · intro hall i hi
      exact hall (fun e => e i, 0) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    · intro hall p hp
      rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      exact hall i (List.mem_range.mp hi)

end FcKernel


