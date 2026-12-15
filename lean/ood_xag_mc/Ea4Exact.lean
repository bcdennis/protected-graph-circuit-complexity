import Xag

/-!
# Kernel-Certified Exact Multiplicative Complexity of All 8 Canonical EA(4) Classes (`Ea4Exact`)

Defines the 8 canonical Extended-Affine (`EA(4)`) equivalence class representatives of
4-variable Boolean functions and proves exact multiplicative complexity (`McExact`, matching
`McLB` and `McUB`) for every representative in the pure Lean 4 kernel:

| Class | Canonical Representative | ANF Degree | Exact MC |
|---|---|---|---|
| 0 | `0` | 0 | 0 |
| 1 | `x0*x1` | 2 | 1 |
| 2 | `x0*x1 ⊕ x2*x3` | 2 | 2 |
| 3 | `x0*x1*x2` | 3 | 2 |
| 4 | `x0*x1*x2 ⊕ x0*x3` | 3 | 2 |
| 5 | `x0*x1*x2*x3` | 4 | 3 |
| 6 | `x0*x1*x2*x3 ⊕ x0*x1` | 4 | 3 |
| 7 | `x0*x1*x2*x3 ⊕ x0*x1 ⊕ x2*x3` | 4 | 3 |
-/

namespace Xag

/-! ## Helpers for 4-Variable Vectors and Affine Forms -/

def vec4 (b0 b1 b2 b3 : Bool) : Vec 4 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3

theorem vec4_eta (x : Vec 4) : vec4 (x 0) (x 1) (x 2) (x 3) = x := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem forall_vec4 {P : Vec 4 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P (vec4 b0 b1 b2 b3)) : ∀ x : Vec 4, P x := by
  intro x
  rw [← vec4_eta x]
  exact h (x 0) (x 1) (x 2) (x 3)

def aff4 (b0 b1 b2 b3 : Bool) (gs : List Bool := []) (bias : Bool := false) : AffForm 4 where
  inCoeff := vec4 b0 b1 b2 b3
  gateCoeff := gs
  bias := bias

private def x0Aff : AffForm 4 := aff4 true false false false
private def x1Aff : AffForm 4 := aff4 false true false false
private def x2Aff : AffForm 4 := aff4 false false true false
private def x3Aff : AffForm 4 := aff4 false false false true
private def zeroAff : AffForm 4 := aff4 false false false false

/-! ## The 8 Canonical EA(4) Representatives -/

def ea4Rep0 : BoolFun 4 := fun _ => false
def ea4Rep1 : BoolFun 4 := fun x => x 0 && x 1
def ea4Rep2 : BoolFun 4 := bent4
def ea4Rep3 : BoolFun 4 := fun x => x 0 && x 1 && x 2
def ea4Rep4 : BoolFun 4 := fun x => xor (x 0 && x 1 && x 2) (x 0 && x 3)
def ea4Rep5 : BoolFun 4 := fun x => x 0 && x 1 && x 2 && x 3
def ea4Rep6 : BoolFun 4 := fun x => xor (x 0 && x 1 && x 2 && x 3) (x 0 && x 1)
def ea4Rep7 : BoolFun 4 := fun x => xor (xor (x 0 && x 1 && x 2 && x 3) (x 0 && x 1)) (x 2 && x 3)

def canonRep (cid : Fin 8) : BoolFun 4 :=
  match cid with
  | ⟨0, _⟩ => ea4Rep0
  | ⟨1, _⟩ => ea4Rep1
  | ⟨2, _⟩ => ea4Rep2
  | ⟨3, _⟩ => ea4Rep3
  | ⟨4, _⟩ => ea4Rep4
  | ⟨5, _⟩ => ea4Rep5
  | ⟨6, _⟩ => ea4Rep6
  | ⟨7, _⟩ => ea4Rep7

def canonMc (cid : Fin 8) : Nat :=
  match cid with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 3

theorem canonMc_le_three (cid : Fin 8) : canonMc cid ≤ 3 := by
  rcases cid with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [canonMc]
  | 1, _ => simp [canonMc]
  | 2, _ => simp [canonMc]
  | 3, _ => simp [canonMc]
  | 4, _ => simp [canonMc]
  | 5, _ => simp [canonMc]
  | 6, _ => simp [canonMc]
  | 7, _ => simp [canonMc]

/-! ## Explicit Optimal XAG Circuits for All 8 Classes -/

/-- 0-AND circuit computing `0`. -/
def circClass0 : XagCircuit 4 where
  gates := []
  out := zeroAff

/-- 1-AND circuit computing `x0*x1`. -/
def circClass1 : XagCircuit 4 where
  gates := [{ left := x0Aff, right := x1Aff }]
  out := aff4 false false false false [true] false

/-- 2-AND circuit computing `x0*x1 ⊕ x2*x3`. -/
def circClass2 : XagCircuit 4 where
  gates :=
    [ { left := x0Aff, right := x1Aff }
    , { left := x2Aff, right := x3Aff } ]
  out := aff4 false false false false [true, true] false

/-- 2-AND circuit computing `x0*x1*x2 = (x0*x1)*x2`. -/
def circClass3 : XagCircuit 4 where
  gates :=
    [ { left := x0Aff, right := x1Aff }
    , { left := aff4 false false false false [true] false, right := x2Aff } ]
  out := aff4 false false false false [false, true] false

/-- 2-AND circuit computing `x0*x1*x2 ⊕ x0*x3 = x0 * ((x1*x2) ⊕ x3)`. -/
def circClass4 : XagCircuit 4 where
  gates :=
    [ { left := x1Aff, right := x2Aff }
    , { left := x0Aff, right := aff4 false false false true [true] false } ]
  out := aff4 false false false false [false, true] false

/-- 3-AND circuit computing `x0*x1*x2*x3 = (x0*x1)*(x2*x3)`. -/
def circClass5 : XagCircuit 4 where
  gates :=
    [ { left := x0Aff, right := x1Aff }
    , { left := x2Aff, right := x3Aff }
    , { left := aff4 false false false false [true, false] false
        right := aff4 false false false false [false, true] false } ]
  out := aff4 false false false false [false, false, true] false

/-- 3-AND circuit computing `x0*x1*x2*x3 ⊕ x0*x1 = (x0*x1) * ((x2*x3) ⊕ 1)`. -/
def circClass6 : XagCircuit 4 where
  gates :=
    [ { left := x0Aff, right := x1Aff }
    , { left := x2Aff, right := x3Aff }
    , { left := aff4 false false false false [true, false] false
        right := aff4 false false false false [false, true] true } ]
  out := aff4 false false false false [false, false, true] false

/-- 3-AND circuit computing `x0*x1*x2*x3 ⊕ x0*x1 ⊕ x2*x3`. -/
def circClass7 : XagCircuit 4 where
  gates :=
    [ { left := x0Aff, right := x1Aff }
    , { left := x2Aff, right := x3Aff }
    , { left := aff4 false false false false [true, false] false
        right := aff4 false false false false [false, true] false } ]
  out := aff4 false false false false [true, true, true] false

/-! ## Lower-Bound Helper from a Single Nonzero ANF Monomial -/

private theorem mcLB_of_anfCoeff {n : Nat} {f : BoolFun n} {S : Vec n} {k : Nat}
    (hcoeff : anfCoeff f S = true) (hpop : k + 1 ≤ popcount S) : McLB f k := by
  have hdeg : k + 1 ≤ anfDegree f := Nat.le_trans hpop (anfCoeff_true_le_anfDegree hcoeff)
  have hsub : k ≤ anfDegree f - 1 := by omega
  intro C hev
  exact Nat.le_trans hsub (mc_ge_anf_deg_sub_one f C hev)

/-! ## Kernel-Certified `McExact` Proofs for All 8 Canonical EA(4) Classes -/

theorem ea4_class0_exact : McExact (canonRep 0) 0 := by
  refine ⟨fun _ _ => Nat.zero_le _, ⟨circClass0, Nat.le_refl 0, ?_⟩⟩
  apply forall_vec4
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class1_exact : McExact (canonRep 1) 1 := by
  refine ⟨?_, ⟨circClass1, Nat.le_refl 1, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true false false) rfl (Nat.le_refl 2)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class2_exact : McExact (canonRep 2) 2 := by
  refine ⟨mc_bent4_ge_2, ⟨circClass2, Nat.le_refl 2, ?_⟩⟩
  apply forall_vec4
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class3_exact : McExact (canonRep 3) 2 := by
  refine ⟨?_, ⟨circClass3, Nat.le_refl 2, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true true false) rfl (Nat.le_refl 3)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class4_exact : McExact (canonRep 4) 2 := by
  refine ⟨?_, ⟨circClass4, Nat.le_refl 2, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true true false) rfl (Nat.le_refl 3)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class5_exact : McExact (canonRep 5) 3 := by
  refine ⟨?_, ⟨circClass5, Nat.le_refl 3, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true true true) rfl (Nat.le_refl 4)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class6_exact : McExact (canonRep 6) 3 := by
  refine ⟨?_, ⟨circClass6, Nat.le_refl 3, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true true true) rfl (Nat.le_refl 4)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_class7_exact : McExact (canonRep 7) 3 := by
  refine ⟨?_, ⟨circClass7, Nat.le_refl 3, ?_⟩⟩
  · exact mcLB_of_anfCoeff (S := vec4 true true true true) rfl (Nat.le_refl 4)
  · apply forall_vec4
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem ea4_canon_exact (cid : Fin 8) : McExact (canonRep cid) (canonMc cid) := by
  rcases cid with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ea4_class0_exact
  | 1, _ => exact ea4_class1_exact
  | 2, _ => exact ea4_class2_exact
  | 3, _ => exact ea4_class3_exact
  | 4, _ => exact ea4_class4_exact
  | 5, _ => exact ea4_class5_exact
  | 6, _ => exact ea4_class6_exact
  | 7, _ => exact ea4_class7_exact

end Xag
