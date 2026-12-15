/-!
# Single-Output XAG Circuits, Extended-Affine Invariance, and Multiplicative Complexity (`Xag`)

Pure Lean 4 (`Init` only, zero Mathlib, zero unproven placeholders, zero compiler-trust reduction, zero custom axioms).

Formalizes:
- `F_2` linear algebra over `Vec n = Fin n → Bool` and `Mat n = Fin n → Fin n → Bool`.
- Single-output XOR-AND-NOT (XAG) circuits (`AffForm`, `XagGate`, `XagCircuit`, `andCount`, `evalXag`)
  and multiplicative complexity bounds (`McUB`, `McLB`, `McExact`).
- Extended-Affine (EA) transformations (`EATransform`, `applyEA`) and full invariance of
  multiplicative complexity (`mc_ea_invariant`).
- Algebraic Normal Form (ANF) via Möbius transform (`anfCoeff`, `anfDegree`) and the
  Schnorr / Boyar–Peralta degree lower bound (`mc_ge_anf_deg_sub_one`).
- Exact lower bound `mc_bent4_ge_2` for the 4-variable quadratic bent function `x0*x1 ⊕ x2*x3`
  via the alternating bilinear Pfaffian identity.
-/

namespace Xag

/-! ## Section 1: `F_2` Vector and Matrix Algebra -/

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Mat (n : Nat) := Fin n → Fin n → Bool
abbrev BoolFun (n : Nat) := Vec n → Bool

def vecCons {n : Nat} (b : Bool) (x : Vec n) : Vec (n + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem vecCons_zero {n : Nat} (b : Bool) (x : Vec n) : vecCons b x 0 = b := rfl

theorem vecCons_succ {n : Nat} (b : Bool) (x : Vec n) (i : Fin n) :
    vecCons b x i.succ = x i := rfl

theorem vecCons_eta {n : Nat} (x : Vec (n + 1)) :
    vecCons (x 0) (fun i => x i.succ) = x := by
  funext ⟨k, h⟩
  cases k with
  | zero => rfl
  | succ m => rfl

def xorFold : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f 0) (xorFold (fun i => f i.succ))

theorem xorFold_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFold f = xorFold g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [xorFold, h 0]
    rw [ih (fun i => h i.succ)]

theorem xorFold_false (n : Nat) : xorFold (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ m ih => simp [xorFold, ih]

theorem xorFold_xor {n : Nat} (f g : Fin n → Bool) :
    xorFold (fun i => xor (f i) (g i)) = xor (xorFold f) (xorFold g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [xorFold]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> cases xorFold (fun i => f i.succ) <;>
      cases xorFold (fun i => g i.succ) <;> rfl

theorem xorFold_and_left {n : Nat} (b : Bool) (f : Fin n → Bool) :
    xorFold (fun i => b && f i) = (b && xorFold f) := by
  induction n with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [xorFold]
    rw [ih (fun i => f i.succ)]
    cases b <;> cases f 0 <;> cases xorFold (fun i => f i.succ) <;> rfl

theorem xorFold_and_right {n : Nat} (f : Fin n → Bool) (b : Bool) :
    xorFold (fun i => f i && b) = (xorFold f && b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [xorFold]
    rw [ih (fun i => f i.succ)]
    cases b <;> cases f 0 <;> cases xorFold (fun i => f i.succ) <;> rfl

theorem xorFold_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorFold (fun i => xorFold (fun j => f i j)) =
    xorFold (fun j => xorFold (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [xorFold]
    symm
    exact xorFold_false n
  | succ m' ih =>
    simp only [xorFold]
    rw [ih (fun i j => f i.succ j)]
    rw [← xorFold_xor]

theorem fin_zero_beq_succ {n : Nat} (k : Fin n) : ((0 : Fin (n + 1)) == k.succ) = false := by
  cases k; simp [BEq.beq]

theorem fin_succ_beq_zero {n : Nat} (k : Fin n) : (k.succ == (0 : Fin (n + 1))) = false := by
  cases k; simp [BEq.beq]

theorem fin_succ_beq_succ {n : Nat} (i k : Fin n) : (i.succ == k.succ) = (i == k) := by
  cases i; cases k; simp [BEq.beq]

theorem xorFold_ite_eq {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFold (fun i => if i == k then f i else false) = f k := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        simp only [xorFold]
        have h0 : ((0 : Fin (m + 1)) == ⟨0, hk⟩) = true := rfl
        rw [h0]
        simp only [↓reduceIte]
        have hrest : xorFold (fun i : Fin m => if i.succ == (⟨0, hk⟩ : Fin (m + 1)) then f i.succ else false) = false := by
          have hzero : ∀ i : Fin m, (if i.succ == (⟨0, hk⟩ : Fin (m + 1)) then f i.succ else false) = false := by
            intro i
            have hne : (i.succ == (⟨0, hk⟩ : Fin (m + 1))) = false := by cases i; simp [BEq.beq]
            rw [hne]; rfl
          exact (xorFold_congr hzero).trans (xorFold_false m)
        rw [hrest, Bool.xor_false]
        rfl
      | succ k' =>
        simp only [xorFold]
        have h0 : ((0 : Fin (m + 1)) == ⟨k' + 1, hk⟩) = false := by simp [BEq.beq]
        rw [h0]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        have hcongr :
            xorFold (fun i : Fin m => if i.succ == (⟨k' + 1, hk⟩ : Fin (m + 1)) then f i.succ else false) =
            xorFold (fun i : Fin m => if i == (⟨k', Nat.lt_of_succ_lt_succ hk⟩ : Fin m) then f i.succ else false) := by
          apply xorFold_congr
          intro i
          have : (i.succ == (⟨k' + 1, hk⟩ : Fin (m + 1))) = (i == ⟨k', Nat.lt_of_succ_lt_succ hk⟩) := by
            cases i; simp [BEq.beq]
          rw [this]
        rw [hcongr]
        exact ih ⟨k', Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)

theorem xorFold_ite_eq_rev {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFold (fun i => if k == i then f i else false) = f k := by
  rw [xorFold_congr (g := fun i => if i == k then f i else false) (fun i => by
    have : (k == i) = (i == k) := by
      cases k; cases i; simp [BEq.beq, eq_comm]
    rw [this])]
  exact xorFold_ite_eq k f

theorem xorFold_split_at {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFold f = xor (f k) (xorFold (fun i => if i == k then false else f i)) := by
  have hpoint : ∀ i : Fin n,
      f i = xor (if i == k then f i else false) (if i == k then false else f i) := by
    intro i
    cases h : (i == k) <;> simp
  rw [xorFold_congr hpoint, xorFold_xor, xorFold_ite_eq]

def dot {n : Nat} (a x : Vec n) : Bool :=
  xorFold (fun i => a i && x i)

def matVecMul {n : Nat} (A : Mat n) (x : Vec n) : Vec n :=
  fun i => xorFold (fun j => A i j && x j)

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => xorFold (fun k => A i k && B k j)

def matId {n : Nat} : Mat n :=
  fun i j => i == j

def matTranspose {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

def vecXor {n : Nat} (u v : Vec n) : Vec n :=
  fun i => xor (u i) (v i)

theorem vecXor_self {n : Nat} (u : Vec n) : vecXor u u = fun _ => false := by
  funext i; exact Bool.xor_self (u i)

theorem vecXor_assoc {n : Nat} (u v w : Vec n) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem vecXor_false_right {n : Nat} (u : Vec n) :
    vecXor u (fun _ => false) = u := by
  funext i; exact Bool.xor_false (u i)

theorem dot_false_left {n : Nat} (x : Vec n) : dot (fun _ => false) x = false := by
  unfold dot
  exact (xorFold_congr (g := fun _ => false) (fun _ => rfl)).trans (xorFold_false n)

theorem dot_false_right {n : Nat} (a : Vec n) : dot a (fun _ => false) = false := by
  unfold dot
  exact (xorFold_congr (g := fun _ => false) (fun i => Bool.and_false (a i))).trans (xorFold_false n)

theorem dot_xor_right {n : Nat} (a x y : Vec n) :
    dot a (vecXor x y) = xor (dot a x) (dot a y) := by
  unfold dot vecXor
  rw [← xorFold_xor]
  apply xorFold_congr
  intro i
  cases a i <;> cases x i <;> cases y i <;> rfl

theorem dot_xor_left {n : Nat} (a b x : Vec n) :
    dot (vecXor a b) x = xor (dot a x) (dot b x) := by
  unfold dot vecXor
  rw [← xorFold_xor]
  apply xorFold_congr
  intro i
  cases a i <;> cases b i <;> cases x i <;> rfl

theorem dot_matVecMul {n : Nat} (a : Vec n) (A : Mat n) (x : Vec n) :
    dot a (matVecMul A x) = dot (matVecMul (matTranspose A) a) x := by
  unfold dot matVecMul matTranspose
  have h1 : xorFold (fun i => a i && xorFold (fun j => A i j && x j)) =
            xorFold (fun i => xorFold (fun j => a i && (A i j && x j))) := by
    apply xorFold_congr; intro i; rw [← xorFold_and_left]
  rw [h1, xorFold_swap]
  apply xorFold_congr
  intro j
  rw [← xorFold_and_right]
  apply xorFold_congr
  intro i
  cases a i <;> cases A i j <;> cases x j <;> rfl

theorem matVecMul_xor {n : Nat} (A : Mat n) (x y : Vec n) :
    matVecMul A (vecXor x y) = vecXor (matVecMul A x) (matVecMul A y) := by
  funext i
  exact dot_xor_right (A i) x y

theorem matVecMul_assoc {n : Nat} (A B : Mat n) (x : Vec n) :
    matVecMul (matMul A B) x = matVecMul A (matVecMul B x) := by
  funext i
  unfold matVecMul matMul
  have h1 : xorFold (fun j => xorFold (fun k => A i k && B k j) && x j) =
            xorFold (fun j => xorFold (fun k => (A i k && B k j) && x j)) := by
    apply xorFold_congr; intro j; rw [← xorFold_and_right]
  rw [h1, xorFold_swap]
  apply xorFold_congr
  intro k
  rw [← xorFold_and_left]
  apply xorFold_congr
  intro j
  cases A i k <;> cases B k j <;> cases x j <;> rfl

theorem matVecMul_id {n : Nat} (x : Vec n) : matVecMul matId x = x := by
  funext i
  unfold matVecMul matId
  have h : (fun j => (i == j) && x j) = (fun j => if i == j then x j else false) := by
    funext j; cases (i == j) <;> rfl
  rw [h]
  exact xorFold_ite_eq_rev i x

/-! ## Section 2: Single-Output XAG Circuits and Multiplicative Complexity -/

structure AffForm (n : Nat) where
  inCoeff : Vec n
  gateCoeff : List Bool
  bias : Bool

structure XagGate (n : Nat) where
  left : AffForm n
  right : AffForm n

structure XagCircuit (n : Nat) where
  gates : List (XagGate n)
  out : AffForm n

def XagCircuit.andCount {n : Nat} (C : XagCircuit n) : Nat := C.gates.length

def xorDotList : List Bool → List Bool → Bool
  | c :: cs, g :: gs => xor (c && g) (xorDotList cs gs)
  | _, _ => false

def evalAff {n : Nat} (L : AffForm n) (x : Vec n) (gs : List Bool) : Bool :=
  xor (xor (dot L.inCoeff x) (xorDotList L.gateCoeff gs)) L.bias

def evalGates {n : Nat} (x : Vec n) : List (XagGate n) → List Bool → List Bool
  | [], gs => gs
  | g :: rest, gs =>
    let v := (evalAff g.left x gs) && (evalAff g.right x gs)
    evalGates x rest (gs ++ [v])

def evalXag {n : Nat} (C : XagCircuit n) (x : Vec n) : Bool :=
  evalAff C.out x (evalGates x C.gates [])

def evalPure {n : Nat} (a : Vec n) (bias : Bool) (x : Vec n) : Bool :=
  xor (dot a x) bias

theorem evalAff_nil {n : Nat} (L : AffForm n) (x : Vec n) :
    evalAff L x [] = evalPure L.inCoeff L.bias x := by
  unfold evalAff evalPure
  cases L.gateCoeff <;> simp [xorDotList]

def McUB {n : Nat} (f : BoolFun n) (k : Nat) : Prop :=
  ∃ C : XagCircuit n, C.andCount ≤ k ∧ ∀ x, evalXag C x = f x

def McLB {n : Nat} (f : BoolFun n) (k : Nat) : Prop :=
  ∀ C : XagCircuit n, (∀ x, evalXag C x = f x) → k ≤ C.andCount

def McExact {n : Nat} (f : BoolFun n) (k : Nat) : Prop :=
  McLB f k ∧ McUB f k

theorem mcUB_congr {n : Nat} {f g : BoolFun n} {k : Nat} (h : ∀ x, f x = g x) :
    McUB f k ↔ McUB g k := by
  constructor
  · rintro ⟨C, hle, hev⟩; exact ⟨C, hle, fun x => (hev x).trans (h x)⟩
  · rintro ⟨C, hle, hev⟩; exact ⟨C, hle, fun x => (hev x).trans (h x).symm⟩

theorem mcLB_congr {n : Nat} {f g : BoolFun n} {k : Nat} (h : ∀ x, f x = g x) :
    McLB f k ↔ McLB g k := by
  constructor
  · intro hlb C hev; exact hlb C (fun x => (hev x).trans (h x).symm)
  · intro hlb C hev; exact hlb C (fun x => (hev x).trans (h x))

theorem mcExact_congr {n : Nat} {f g : BoolFun n} {k : Nat} (h : ∀ x, f x = g x) :
    McExact f k ↔ McExact g k :=
  ⟨fun ⟨hlb, hub⟩ => ⟨(mcLB_congr h).mp hlb, (mcUB_congr h).mp hub⟩,
   fun ⟨hlb, hub⟩ => ⟨(mcLB_congr h).mpr hlb, (mcUB_congr h).mpr hub⟩⟩

theorem mcExact_unique {n : Nat} {f : BoolFun n} {k1 k2 : Nat}
    (h1 : McExact f k1) (h2 : McExact f k2) : k1 = k2 := by
  rcases h1 with ⟨hlb1, ⟨C1, hle1, hev1⟩⟩
  rcases h2 with ⟨hlb2, ⟨C2, hle2, hev2⟩⟩
  exact Nat.le_antisymm (Nat.le_trans (hlb1 C2 hev2) hle2) (Nat.le_trans (hlb2 C1 hev1) hle1)

/-! ## Section 3: Affine Precomposition and Extended-Affine (EA) Invariance -/

def affMap {n : Nat} (A : Mat n) (b : Vec n) (x : Vec n) : Vec n :=
  vecXor (matVecMul A x) b

def precompAff {n : Nat} (A : Mat n) (b : Vec n) (L : AffForm n) : AffForm n where
  inCoeff := matVecMul (matTranspose A) L.inCoeff
  gateCoeff := L.gateCoeff
  bias := xor (dot L.inCoeff b) L.bias

def precompGate {n : Nat} (A : Mat n) (b : Vec n) (g : XagGate n) : XagGate n where
  left := precompAff A b g.left
  right := precompAff A b g.right

def addOutAff {n : Nat} (c : Vec n) (d : Bool) (L : AffForm n) : AffForm n where
  inCoeff := vecXor L.inCoeff c
  gateCoeff := L.gateCoeff
  bias := xor L.bias d

def precompCircuit {n : Nat} (A : Mat n) (b : Vec n) (C : XagCircuit n) : XagCircuit n where
  gates := C.gates.map (precompGate A b)
  out := precompAff A b C.out

theorem evalAff_precomp {n : Nat} (A : Mat n) (b : Vec n) (L : AffForm n)
    (x : Vec n) (gs : List Bool) :
    evalAff (precompAff A b L) x gs = evalAff L (affMap A b x) gs := by
  unfold evalAff precompAff affMap
  rw [dot_xor_right, dot_matVecMul]
  cases dot (matVecMul (matTranspose A) L.inCoeff) x <;>
    cases dot L.inCoeff b <;> cases xorDotList L.gateCoeff gs <;> cases L.bias <;> rfl

theorem evalAff_addOut {n : Nat} (c : Vec n) (d : Bool) (L : AffForm n)
    (x : Vec n) (gs : List Bool) :
    evalAff (addOutAff c d L) x gs = xor (evalAff L x gs) (xor (dot c x) d) := by
  unfold evalAff addOutAff
  rw [dot_xor_left]
  cases dot L.inCoeff x <;> cases dot c x <;>
    cases xorDotList L.gateCoeff gs <;> cases L.bias <;> cases d <;> rfl

theorem evalGates_precomp {n : Nat} (A : Mat n) (b : Vec n) (x : Vec n)
    (gates : List (XagGate n)) (gs : List Bool) :
    evalGates x (gates.map (precompGate A b)) gs = evalGates (affMap A b x) gates gs := by
  induction gates generalizing gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map, evalGates, precompGate]
    rw [evalAff_precomp, evalAff_precomp]
    exact ih (gs ++ [evalAff g.left (affMap A b x) gs && evalAff g.right (affMap A b x) gs])

theorem evalXag_precomp {n : Nat} (A : Mat n) (b : Vec n) (C : XagCircuit n) (x : Vec n) :
    evalXag (precompCircuit A b C) x = evalXag C (affMap A b x) := by
  unfold evalXag precompCircuit
  rw [evalGates_precomp, evalAff_precomp]

structure EATransform (n : Nat) where
  A : Mat n
  Ainv : Mat n
  hAAinv : matMul A Ainv = matId
  hAinvA : matMul Ainv A = matId
  b : Vec n
  c : Vec n
  d : Bool

def applyEA {n : Nat} (T : EATransform n) (f : BoolFun n) : BoolFun n :=
  fun x => xor (f (affMap T.A T.b x)) (xor (dot T.c x) T.d)

def EATransform.inv {n : Nat} (T : EATransform n) : EATransform n where
  A := T.Ainv
  Ainv := T.A
  hAAinv := T.hAinvA
  hAinvA := T.hAAinv
  b := matVecMul T.Ainv T.b
  c := matVecMul (matTranspose T.Ainv) T.c
  d := xor (dot T.c (matVecMul T.Ainv T.b)) T.d

theorem affMap_inv_left {n : Nat} (T : EATransform n) (x : Vec n) :
    affMap T.A T.b (affMap T.inv.A T.inv.b x) = x := by
  unfold affMap EATransform.inv
  simp only
  rw [matVecMul_xor, ← matVecMul_assoc, ← matVecMul_assoc, T.hAAinv, matVecMul_id, matVecMul_id]
  rw [vecXor_assoc, vecXor_self, vecXor_false_right]

theorem applyEA_inv_left {n : Nat} (T : EATransform n) (f : BoolFun n) (x : Vec n) :
    applyEA T.inv (applyEA T f) x = f x := by
  unfold applyEA
  rw [affMap_inv_left]
  unfold EATransform.inv affMap
  simp only
  rw [dot_xor_right, dot_matVecMul]
  cases f x <;>
    cases dot (matVecMul (matTranspose T.Ainv) T.c) x <;>
    cases dot T.c (matVecMul T.Ainv T.b) <;>
    cases T.d <;> rfl

def eaTransformCircuit {n : Nat} (T : EATransform n) (C : XagCircuit n) : XagCircuit n where
  gates := C.gates.map (precompGate T.A T.b)
  out := addOutAff T.c T.d (precompAff T.A T.b C.out)

theorem eaTransformCircuit_andCount {n : Nat} (T : EATransform n) (C : XagCircuit n) :
    (eaTransformCircuit T C).andCount = C.andCount := by
  unfold eaTransformCircuit XagCircuit.andCount
  exact List.length_map _

theorem evalXag_eaTransformCircuit {n : Nat} (T : EATransform n) (C : XagCircuit n) (x : Vec n) :
    evalXag (eaTransformCircuit T C) x = applyEA T (evalXag C) x := by
  unfold evalXag eaTransformCircuit applyEA
  rw [evalGates_precomp, evalAff_addOut, evalAff_precomp]

theorem mcUB_ea_imp {n : Nat} (T : EATransform n) (f : BoolFun n) (k : Nat) :
    McUB f k → McUB (applyEA T f) k := by
  rintro ⟨C, hle, hev⟩
  refine ⟨eaTransformCircuit T C, ?_, ?_⟩
  · rw [eaTransformCircuit_andCount]; exact hle
  · intro x
    rw [evalXag_eaTransformCircuit]
    unfold applyEA
    rw [hev]

theorem mcLB_ea_imp {n : Nat} (T : EATransform n) (f : BoolFun n) (k : Nat) :
    McLB f k → McLB (applyEA T f) k := by
  intro hlb C hev
  have hinv : ∀ x, evalXag (eaTransformCircuit T.inv C) x = f x := by
    intro x
    rw [evalXag_eaTransformCircuit]
    have heq : applyEA T.inv (evalXag C) x = applyEA T.inv (applyEA T f) x := by
      change xor (evalXag C (affMap T.inv.A T.inv.b x)) (xor (dot T.inv.c x) T.inv.d) =
             xor (applyEA T f (affMap T.inv.A T.inv.b x)) (xor (dot T.inv.c x) T.inv.d)
      rw [hev]
    rw [heq, applyEA_inv_left]
  have hk := hlb (eaTransformCircuit T.inv C) hinv
  rw [eaTransformCircuit_andCount] at hk
  exact hk

theorem mc_ea_invariant {n : Nat} (T : EATransform n) (f : BoolFun n) (k : Nat) :
    (McUB (applyEA T f) k ↔ McUB f k) ∧ (McLB (applyEA T f) k ↔ McLB f k) := by
  refine ⟨⟨?_, mcUB_ea_imp T f k⟩, ⟨?_, mcLB_ea_imp T f k⟩⟩
  · intro h
    have h' := mcUB_ea_imp T.inv (applyEA T f) k h
    exact (mcUB_congr (applyEA_inv_left T f)).mp h'
  · intro h
    have h' := mcLB_ea_imp T.inv (applyEA T f) k h
    exact (mcLB_congr (applyEA_inv_left T f)).mp h'

theorem mcExact_ea_invariant {n : Nat} (T : EATransform n) (f : BoolFun n) (k : Nat) :
    McExact (applyEA T f) k ↔ McExact f k := by
  have h := mc_ea_invariant T f k
  exact ⟨fun ⟨hlb, hub⟩ => ⟨h.2.mp hlb, h.1.mp hub⟩,
         fun ⟨hlb, hub⟩ => ⟨h.2.mpr hlb, h.1.mpr hub⟩⟩

/-! ## Section 4: ANF (Möbius Transform), Degree, and Schnorr's Lower Bound -/

def popcount : {n : Nat} → Vec n → Nat
  | 0, _ => 0
  | _ + 1, S => (if S 0 then 1 else 0) + popcount (fun i => S i.succ)

def anfCoeff : {n : Nat} → BoolFun n → Vec n → Bool
  | 0, f, _ => f Fin.elim0
  | _ + 1, f, S =>
    if S 0 then
      xor (anfCoeff (fun x => f (vecCons false x)) (fun i => S i.succ))
          (anfCoeff (fun x => f (vecCons true x)) (fun i => S i.succ))
    else
      anfCoeff (fun x => f (vecCons false x)) (fun i => S i.succ)

def maxOverVec : {n : Nat} → (Vec n → Nat) → Nat
  | 0, g => g Fin.elim0
  | _ + 1, g =>
    Nat.max (maxOverVec (fun x => g (vecCons false x)))
            (maxOverVec (fun x => g (vecCons true x)))

def anfDegree {n : Nat} (f : BoolFun n) : Nat :=
  maxOverVec (fun S => if anfCoeff f S then popcount S else 0)

def HasDegLe {n : Nat} (f : BoolFun n) (d : Nat) : Prop :=
  ∀ S : Vec n, d < popcount S → anfCoeff f S = false

theorem le_maxOverVec : ∀ {n : Nat} (g : Vec n → Nat) (S : Vec n), g S ≤ maxOverVec g
  | 0, g, S => by
    have hS : S = Fin.elim0 := by funext i; exact i.elim0
    rw [hS]; exact Nat.le_refl _
  | m + 1, g, S => by
    have hS : S = vecCons (S 0) (fun i => S i.succ) := (vecCons_eta S).symm
    rw [hS]
    simp only [maxOverVec]
    cases S 0 with
    | false =>
      exact Nat.le_trans (le_maxOverVec (fun x => g (vecCons false x)) (fun i => S i.succ))
        (Nat.le_max_left _ _)
    | true =>
      exact Nat.le_trans (le_maxOverVec (fun x => g (vecCons true x)) (fun i => S i.succ))
        (Nat.le_max_right _ _)

theorem maxOverVec_le : ∀ {n : Nat} (g : Vec n → Nat) (d : Nat),
    (∀ S, g S ≤ d) → maxOverVec g ≤ d
  | 0, g, d, h => h Fin.elim0
  | m + 1, g, d, h => by
    simp only [maxOverVec]
    exact Nat.max_le.mpr
      ⟨maxOverVec_le (fun x => g (vecCons false x)) d (fun x => h (vecCons false x)),
       maxOverVec_le (fun x => g (vecCons true x)) d (fun x => h (vecCons true x))⟩

theorem hasDegLe_implies_anfDegree_le {n : Nat} {f : BoolFun n} {d : Nat}
    (h : HasDegLe f d) : anfDegree f ≤ d := by
  unfold anfDegree
  apply maxOverVec_le
  intro S
  cases hc : anfCoeff f S with
  | false => exact Nat.zero_le d
  | true =>
    simp only [↓reduceIte]
    cases Nat.lt_or_ge d (popcount S) with
    | inl hlt =>
      have := h S hlt
      rw [hc] at this
      cases this
    | inr hle => exact hle

theorem anfCoeff_true_le_anfDegree {n : Nat} {f : BoolFun n} {S : Vec n}
    (h : anfCoeff f S = true) : popcount S ≤ anfDegree f := by
  unfold anfDegree
  have hle := le_maxOverVec (fun T => if anfCoeff f T then popcount T else 0) S
  simpa [h] using hle

theorem anfCoeff_congr : ∀ {n : Nat} {f g : BoolFun n}, (∀ x, f x = g x) → ∀ S : Vec n,
    anfCoeff f S = anfCoeff g S
  | 0, _, _, h, _ => h Fin.elim0
  | _ + 1, _, _, h, S => by
    simp only [anfCoeff]
    cases S 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact anfCoeff_congr (fun x => h (vecCons false x)) (fun i => S i.succ)
    | true =>
      simp only [↓reduceIte]
      rw [anfCoeff_congr (fun x => h (vecCons false x)) (fun i => S i.succ),
          anfCoeff_congr (fun x => h (vecCons true x)) (fun i => S i.succ)]

theorem anfCoeff_false : ∀ {n : Nat} (S : Vec n), anfCoeff (fun _ => false) S = false
  | 0, _ => rfl
  | _ + 1, S => by
    simp only [anfCoeff]
    cases S 0 with
    | false => exact anfCoeff_false (fun i => S i.succ)
    | true =>
      simp only [↓reduceIte]
      rw [anfCoeff_false (fun i => S i.succ), Bool.xor_self]

theorem anfCoeff_xor : ∀ {n : Nat} (f g : BoolFun n) (S : Vec n),
    anfCoeff (fun x => xor (f x) (g x)) S = xor (anfCoeff f S) (anfCoeff g S)
  | 0, _, _, _ => rfl
  | _ + 1, f, g, S => by
    simp only [anfCoeff]
    cases S 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact anfCoeff_xor (fun x => f (vecCons false x)) (fun x => g (vecCons false x))
        (fun i => S i.succ)
    | true =>
      simp only [↓reduceIte]
      rw [anfCoeff_xor (fun x => f (vecCons false x)) (fun x => g (vecCons false x))
            (fun i => S i.succ),
          anfCoeff_xor (fun x => f (vecCons true x)) (fun x => g (vecCons true x))
            (fun i => S i.succ)]
      cases anfCoeff (fun x => f (vecCons false x)) (fun i => S i.succ) <;>
        cases anfCoeff (fun x => g (vecCons false x)) (fun i => S i.succ) <;>
        cases anfCoeff (fun x => f (vecCons true x)) (fun i => S i.succ) <;>
        cases anfCoeff (fun x => g (vecCons true x)) (fun i => S i.succ) <;> rfl

theorem anfCoeff_const : ∀ {n : Nat} (b : Bool) (S : Vec n),
    0 < popcount S → anfCoeff (fun _ => b) S = false
  | 0, _, _, h => by simp [popcount] at h
  | _ + 1, b, S, h => by
    simp only [anfCoeff]
    cases h0 : S 0 with
    | true =>
      simp only [↓reduceIte]
      exact Bool.xor_self _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < popcount (fun i => S i.succ) := by
        simp [popcount, h0] at h
        exact h
      exact anfCoeff_const b (fun i => S i.succ) hpos

theorem anfCoeff_eq_false_all_imp_zero : ∀ {n : Nat} (g : BoolFun n),
    (∀ S, anfCoeff g S = false) → ∀ x, g x = false
  | 0, g, h, x => by
    have hx : x = Fin.elim0 := by funext i; exact i.elim0
    rw [hx]
    exact h Fin.elim0
  | _ + 1, g, h, x => by
    have h0 : ∀ S', anfCoeff (fun y => g (vecCons false y)) S' = false := fun S' => by
      have := h (vecCons false S')
      simpa [anfCoeff, vecCons_zero, vecCons_succ] using this
    have h1 : ∀ S', anfCoeff (fun y => g (vecCons true y)) S' = false := fun S' => by
      have ht := h (vecCons true S')
      have hf := h0 S'
      simp only [anfCoeff, vecCons_zero, vecCons_succ, ↓reduceIte, hf, Bool.false_xor] at ht
      exact ht
    have hx : x = vecCons (x 0) (fun i => x i.succ) := (vecCons_eta x).symm
    rw [hx]
    cases x 0 with
    | false => exact anfCoeff_eq_false_all_imp_zero _ h0 _
    | true => exact anfCoeff_eq_false_all_imp_zero _ h1 _

theorem hasDegLe_congr {n : Nat} {f g : BoolFun n} {d : Nat}
    (h : ∀ x, f x = g x) (hf : HasDegLe f d) : HasDegLe g d := by
  intro S hlt
  rw [← anfCoeff_congr h S]
  exact hf S hlt

theorem hasDegLe_mono {n : Nat} {f : BoolFun n} {d1 d2 : Nat}
    (hle : d1 ≤ d2) (hf : HasDegLe f d1) : HasDegLe f d2 :=
  fun S hlt => hf S (Nat.lt_of_le_of_lt hle hlt)

theorem hasDegLe_const {n : Nat} (b : Bool) : HasDegLe (fun _ : Vec n => b) 0 :=
  fun S hlt => anfCoeff_const b S hlt

theorem hasDegLe_xor {n : Nat} {f g : BoolFun n} {d : Nat}
    (hf : HasDegLe f d) (hg : HasDegLe g d) :
    HasDegLe (fun x => xor (f x) (g x)) d := by
  intro S hlt
  rw [anfCoeff_xor, hf S hlt, hg S hlt]
  rfl

theorem hasDegLe_bool_and {n : Nat} (b : Bool) {f : BoolFun n} {d : Nat}
    (hf : HasDegLe f d) : HasDegLe (fun x => b && f x) d := by
  cases b with
  | false =>
    intro S _
    exact anfCoeff_false S
  | true =>
    exact hf

theorem hasDegLe_coord : ∀ {n : Nat} (k : Fin n), HasDegLe (fun x : Vec n => x k) 1
  | 0, k => k.elim0
  | m + 1, k => by
    intro S hlt
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        simp only [anfCoeff]
        cases h0 : S 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact anfCoeff_false (fun i => S i.succ)
        | true =>
          simp only [↓reduceIte]
          have hpos : 0 < popcount (fun i => S i.succ) := by
            simp only [popcount, h0, ↓reduceIte] at hlt
            omega
          have hfalse : anfCoeff (fun x : Vec m => (vecCons false x) ⟨0, hk⟩) (fun i => S i.succ) = false :=
            anfCoeff_false _
          have htrue : anfCoeff (fun x : Vec m => (vecCons true x) ⟨0, hk⟩) (fun i => S i.succ) = false :=
            anfCoeff_const true _ hpos
          rw [hfalse, htrue]
          rfl
      | succ k' =>
        simp only [anfCoeff]
        cases h0 : S 0 with
        | true =>
          simp only [↓reduceIte]
          have heq : (fun x : Vec m => (vecCons false x) ⟨k' + 1, hk⟩) =
                     (fun x : Vec m => (vecCons true x) ⟨k' + 1, hk⟩) := rfl
          rw [heq, Bool.xor_self]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt' : 1 < popcount (fun i => S i.succ) := by
            simp only [popcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt
            exact hlt
          exact hasDegLe_coord ⟨k', Nat.lt_of_succ_lt_succ hk⟩ (fun i => S i.succ) hlt'

theorem hasDegLe_dot : ∀ {n : Nat} (a : Vec n), HasDegLe (fun x : Vec n => dot a x) 1
  | 0, _ => hasDegLe_mono (Nat.zero_le 1) (hasDegLe_const false)
  | m + 1, a => by
    have hsplit : ∀ x : Vec (m + 1),
        dot a x = xor (a 0 && x 0) (dot (fun i => a i.succ) (fun i => x i.succ)) := fun _ => rfl
    apply hasDegLe_congr (fun x => (hsplit x).symm)
    apply hasDegLe_xor
    · exact hasDegLe_bool_and (a 0) (hasDegLe_coord 0)
    · have ih := hasDegLe_dot (fun i : Fin m => a i.succ)
      intro S hlt
      simp only [anfCoeff]
      cases h0 : S 0 with
      | true =>
        simp only [↓reduceIte]
        have heq : (fun x : Vec m => dot (fun i => a i.succ) (fun i => (vecCons false x) i.succ)) =
                   (fun x : Vec m => dot (fun i => a i.succ) (fun i => (vecCons true x) i.succ)) := rfl
        rw [heq, Bool.xor_self]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt' : 1 < popcount (fun i => S i.succ) := by
          simp only [popcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt
          exact hlt
        exact ih (fun i => S i.succ) hlt'

theorem hasDegLe_evalPure {n : Nat} (a : Vec n) (bias : Bool) :
    HasDegLe (evalPure a bias) 1 := by
  unfold evalPure
  exact hasDegLe_xor (hasDegLe_dot a) (hasDegLe_mono (Nat.zero_le 1) (hasDegLe_const bias))

theorem hasDegLe_mul_coord : ∀ {n : Nat} (k : Fin n) (f : BoolFun n) (d : Nat),
    HasDegLe f d → HasDegLe (fun x => x k && f x) (d + 1)
  | 0, k, _, _, _ => k.elim0
  | m + 1, k, f, d, hf => by
    let f0 : BoolFun m := fun x => f (vecCons false x)
    let f1 : BoolFun m := fun x => f (vecCons true x)
    let fd : BoolFun m := fun x => xor (f0 x) (f1 x)
    have hf0 : HasDegLe f0 d := fun T hlt => by
      have h := hf (vecCons false T) (by
        simp only [popcount, vecCons_zero, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, vecCons_succ]
        exact hlt)
      simpa [anfCoeff, vecCons_zero, vecCons_succ] using h
    have hfd_coeff : ∀ T : Vec m, anfCoeff fd T = anfCoeff f (vecCons true T) := fun T => by
      rw [anfCoeff_xor]
      rfl
    have hf1 : HasDegLe f1 d := fun T hlt => by
      have hfalse := hf0 T hlt
      have htrue := hf (vecCons true T) (by
        change d < 1 + popcount T
        omega)
      have hcomb : xor (anfCoeff f0 T) (anfCoeff f1 T) = anfCoeff f (vecCons true T) := rfl
      rw [hfalse, Bool.false_xor, htrue] at hcomb
      exact hcomb
    intro S hlt
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        simp only [anfCoeff]
        cases h0 : S 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hzero : (fun x : Vec m => (vecCons false x) ⟨0, hk⟩ && f (vecCons false x)) =
                       (fun _ => false) := rfl
          rw [hzero]
          exact anfCoeff_false _
        | true =>
          simp only [↓reduceIte]
          have hlt' : d < popcount (fun i => S i.succ) := by
            simp only [popcount, h0, ↓reduceIte] at hlt
            omega
          have hzero : (fun x : Vec m => (vecCons false x) ⟨0, hk⟩ && f (vecCons false x)) =
                       (fun _ => false) := rfl
          have hone : (fun x : Vec m => (vecCons true x) ⟨0, hk⟩ && f (vecCons true x)) = f1 := by
            funext x; simp [f1, vecCons]
          rw [hzero, hone, anfCoeff_false, hf1 _ hlt']
          rfl
      | succ k' =>
        let k0 : Fin m := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
        simp only [anfCoeff]
        cases h0 : S 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt' : d + 1 < popcount (fun i => S i.succ) := by
            simp only [popcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt
            exact hlt
          exact hasDegLe_mul_coord k0 f0 d hf0 (fun i => S i.succ) hlt'
        | true =>
          simp only [↓reduceIte]
          have hlt' : d < popcount (fun i => S i.succ) := by
            simp only [popcount, h0, ↓reduceIte] at hlt
            omega
          rw [← anfCoeff_xor]
          have hdist : ∀ x : Vec m,
              xor ((vecCons false x) ⟨k' + 1, hk⟩ && f (vecCons false x))
                  ((vecCons true x) ⟨k' + 1, hk⟩ && f (vecCons true x)) =
              (x k0 && fd x) := by
            intro x
            simp only [vecCons, k0, fd, f0, f1]
            cases x ⟨k', Nat.lt_of_succ_lt_succ hk⟩ <;> cases f (vecCons false x) <;>
              cases f (vecCons true x) <;> rfl
          rw [anfCoeff_congr hdist]
          cases d with
          | zero =>
            have hfd_all : ∀ T : Vec m, anfCoeff fd T = false := fun T => by
              rw [hfd_coeff]
              apply hf (vecCons true T)
              change 0 < 1 + popcount T
              omega
            have hfd_zero := anfCoeff_eq_false_all_imp_zero fd hfd_all
            rw [anfCoeff_congr (g := fun _ => false) (fun x => by simp [hfd_zero x])]
            exact anfCoeff_false _
          | succ d' =>
            have hfd : HasDegLe fd d' := fun T hltT => by
              rw [hfd_coeff]
              apply hf (vecCons true T)
              change d' + 1 < 1 + popcount T
              omega
            exact hasDegLe_mul_coord k0 fd d' hfd (fun i => S i.succ) hlt'

theorem hasDegLe_mul_dot : ∀ {n : Nat} (a : Vec n) (f : BoolFun n) (d : Nat),
    HasDegLe f d → HasDegLe (fun x => dot a x && f x) (d + 1)
  | 0, _, _, _, _ => by
    intro S _
    exact (anfCoeff_congr (g := fun _ => false) (fun _ => rfl) S).trans (anfCoeff_false S)
  | m + 1, a, f, d, hf => by
    have hsplit : ∀ x : Vec (m + 1),
        (dot a x && f x) =
        xor (a 0 && (x 0 && f x)) (dot (fun i => a i.succ) (fun i => x i.succ) && f x) := by
      intro x
      unfold dot
      simp only [xorFold]
      cases a 0 <;> cases x 0 <;> cases xorFold (fun i : Fin m => a i.succ && x i.succ) <;>
        cases f x <;> rfl
    apply hasDegLe_congr (fun x => (hsplit x).symm)
    apply hasDegLe_xor
    · exact hasDegLe_bool_and (a 0) (hasDegLe_mul_coord 0 f d hf)
    · -- Induction step for dot on tail coordinates multiplied by f
      let a' : Vec m := fun i => a i.succ
      let f0 : BoolFun m := fun x => f (vecCons false x)
      let f1 : BoolFun m := fun x => f (vecCons true x)
      let fd : BoolFun m := fun x => xor (f0 x) (f1 x)
      have hf0 : HasDegLe f0 d := fun T hlt => by
        have h := hf (vecCons false T) (by
          simp only [popcount, vecCons_zero, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, vecCons_succ]
          exact hlt)
        simpa [anfCoeff, vecCons_zero, vecCons_succ] using h
      have hfd_coeff : ∀ T : Vec m, anfCoeff fd T = anfCoeff f (vecCons true T) := fun T => by
        rw [anfCoeff_xor]; rfl
      intro S hlt
      simp only [anfCoeff]
      cases h0 : S 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt' : d + 1 < popcount (fun i => S i.succ) := by
          simp only [popcount, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt
          exact hlt
        exact hasDegLe_mul_dot a' f0 d hf0 (fun i => S i.succ) hlt'
      | true =>
        simp only [↓reduceIte]
        have hlt' : d < popcount (fun i => S i.succ) := by
          simp only [popcount, h0, ↓reduceIte] at hlt
          omega
        rw [← anfCoeff_xor]
        have hdist : ∀ x : Vec m,
            xor (dot a' (fun i => (vecCons false x) i.succ) && f (vecCons false x))
                (dot a' (fun i => (vecCons true x) i.succ) && f (vecCons true x)) =
            (dot a' x && fd x) := by
          intro x
          simp only [vecCons_succ, fd, f0, f1]
          cases dot a' x <;> cases f (vecCons false x) <;> cases f (vecCons true x) <;> rfl
        rw [anfCoeff_congr hdist]
        cases d with
        | zero =>
          have hfd_all : ∀ T : Vec m, anfCoeff fd T = false := fun T => by
            rw [hfd_coeff]
            apply hf (vecCons true T)
            change 0 < 1 + popcount T
            omega
          have hfd_zero := anfCoeff_eq_false_all_imp_zero fd hfd_all
          rw [anfCoeff_congr (g := fun _ => false) (fun x => by simp [hfd_zero x])]
          exact anfCoeff_false _
        | succ d' =>
          have hfd : HasDegLe fd d' := fun T hltT => by
            rw [hfd_coeff]
            apply hf (vecCons true T)
            change d' + 1 < 1 + popcount T
            omega
          exact hasDegLe_mul_dot a' fd d' hfd (fun i => S i.succ) hlt'

theorem hasDegLe_mul_evalPure {n : Nat} (a : Vec n) (bias : Bool) {f : BoolFun n} {d : Nat}
    (hf : HasDegLe f d) :
    HasDegLe (fun x => evalPure a bias x && f x) (d + 1) := by
  have hsplit : ∀ x : Vec n,
      (evalPure a bias x && f x) = xor (dot a x && f x) (bias && f x) := by
    intro x; unfold evalPure
    cases dot a x <;> cases bias <;> cases f x <;> rfl
  apply hasDegLe_congr (fun x => (hsplit x).symm)
  exact hasDegLe_xor (hasDegLe_mul_dot a f d hf)
    (hasDegLe_mono (Nat.le_succ d) (hasDegLe_bool_and bias hf))

/-! ### Head-Gate Elimination and Schnorr's Substitution Proof -/

def elimHeadAff {n : Nat} (a : Vec n) (bias : Bool) (L : AffForm n) : AffForm n :=
  match L.gateCoeff with
  | [] => L
  | c0 :: cs =>
    { inCoeff := fun i => xor (L.inCoeff i) (c0 && a i)
      gateCoeff := cs
      bias := xor L.bias (c0 && bias) }

def elimHeadGate {n : Nat} (a : Vec n) (bias : Bool) (g : XagGate n) : XagGate n where
  left := elimHeadAff a bias g.left
  right := elimHeadAff a bias g.right

theorem bool_and_evalPure {n : Nat} (b : Bool) (a : Vec n) (bias : Bool) (x : Vec n) :
    (b && evalPure a bias x) = evalPure (fun i => b && a i) (b && bias) x := by
  unfold evalPure dot
  have h : xorFold (fun i => (b && a i) && x i) = (b && xorFold (fun i => a i && x i)) := by
    rw [← xorFold_and_left]
    apply xorFold_congr
    intro i
    cases b <;> cases a i <;> cases x i <;> rfl
  rw [h]
  cases b <;> cases xorFold (fun i => a i && x i) <;> cases bias <;> rfl

theorem evalAff_elimHead {n : Nat} (a : Vec n) (bias : Bool) (L : AffForm n)
    (x : Vec n) (gs : List Bool) :
    evalAff (elimHeadAff a bias L) x gs = evalAff L x (evalPure a bias x :: gs) := by
  unfold elimHeadAff
  cases hgc : L.gateCoeff with
  | nil =>
    unfold evalAff
    simp [hgc, xorDotList]
  | cons c0 cs =>
    unfold evalAff evalPure
    simp only [hgc, xorDotList]
    have hdot : dot (fun i => xor (L.inCoeff i) (c0 && a i)) x =
                xor (dot L.inCoeff x) (c0 && dot a x) := by
      unfold dot
      rw [← xorFold_and_left, ← xorFold_xor]
      apply xorFold_congr
      intro i
      dsimp only
      cases L.inCoeff i <;> cases c0 <;> cases a i <;> cases x i <;> rfl
    rw [hdot]
    cases dot L.inCoeff x <;> cases c0 <;> cases dot a x <;> cases bias <;>
      cases xorDotList cs gs <;> cases L.bias <;> rfl

theorem evalGates_elimHead {n : Nat} (a : Vec n) (bias : Bool) (x : Vec n)
    (gates : List (XagGate n)) (gs : List Bool) :
    evalGates x gates (evalPure a bias x :: gs) =
    evalPure a bias x :: evalGates x (gates.map (elimHeadGate a bias)) gs := by
  induction gates generalizing gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map, evalGates, elimHeadGate]
    rw [← evalAff_elimHead, ← evalAff_elimHead]
    exact ih (gs ++ [evalAff (elimHeadAff a bias g.left) x gs &&
                     evalAff (elimHeadAff a bias g.right) x gs])

def findTrue : {n : Nat} → Vec n → Option (Fin n)
  | 0, _ => none
  | _ + 1, v =>
    if v 0 then some 0
    else (findTrue (fun i => v i.succ)).map Fin.succ

theorem findTrue_some : ∀ {n : Nat} {v : Vec n} {idx : Fin n},
    findTrue v = some idx → v idx = true
  | 0, _, _, h => by simp [findTrue] at h
  | m + 1, v, idx, h => by
    unfold findTrue at h
    cases h0 : v 0 with
    | true =>
      simp only [h0, ↓reduceIte, Option.some.injEq] at h
      rw [← h]; exact h0
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findTrue (fun i : Fin m => v i.succ) with
      | none => simp [hf] at h
      | some j =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        rw [← h]
        exact findTrue_some (v := fun i => v i.succ) hf

theorem findTrue_none : ∀ {n : Nat} {v : Vec n},
    findTrue v = none → ∀ i, v i = false
  | 0, _, _, i => i.elim0
  | m + 1, v, h, i => by
    unfold findTrue at h
    cases h0 : v 0 with
    | true => simp [h0] at h
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      have hnone : findTrue (fun j : Fin m => v j.succ) = none := by
        cases hf : findTrue (fun j : Fin m => v j.succ) with
        | none => rfl
        | some j => simp [hf] at h
      cases i with
      | mk iv hi =>
        cases iv with
        | zero => exact h0
        | succ iv' => exact findTrue_none hnone ⟨iv', Nat.lt_of_succ_lt_succ hi⟩

theorem hasDegLe_of_xag_aux {n : Nat} :
    ∀ (k : Nat) (C : XagCircuit n), C.andCount = k → HasDegLe (evalXag C) (k + 1)
  | 0, C, hk => by
    unfold XagCircuit.andCount at hk
    cases hgates : C.gates with
    | cons _ _ => simp [hgates] at hk
    | nil =>
      have hev : ∀ x, evalXag C x = evalPure C.out.inCoeff C.out.bias x := by
        intro x
        unfold evalXag
        rw [hgates]
        exact evalAff_nil C.out x
      exact hasDegLe_congr (fun x => (hev x).symm) (hasDegLe_evalPure C.out.inCoeff C.out.bias)
  | k + 1, C, hk => by
    unfold XagCircuit.andCount at hk
    cases hgates : C.gates with
    | nil => simp [hgates] at hk
    | cons g rest =>
      have hrest : rest.length = k := by simp [hgates] at hk; exact hk
      let L1 := g.left
      let L2 := g.right
      cases hfind : findTrue L1.inCoeff with
      | none =>
        have hall : ∀ i, L1.inCoeff i = false := findTrue_none hfind
        let a0 : Vec n := fun i => L1.bias && L2.inCoeff i
        let b0 : Bool := L1.bias && L2.bias
        let C' : XagCircuit n :=
          { gates := rest.map (elimHeadGate a0 b0)
            out := elimHeadAff a0 b0 C.out }
        have hlen' : C'.andCount = k := by
          unfold XagCircuit.andCount C'; simp [hrest]
        have heq' : ∀ x, evalXag C' x = evalXag C x := by
          intro x
          unfold evalXag C'
          simp only [hgates, evalGates]
          rw [evalAff_nil, evalAff_nil]
          have hL1 : evalPure L1.inCoeff L1.bias x = L1.bias := by
            unfold evalPure dot
            rw [xorFold_congr (g := fun _ => false) (fun i => by simp [hall i]), xorFold_false, Bool.false_xor]
          have hv0 : (evalPure L1.inCoeff L1.bias x && evalPure L2.inCoeff L2.bias x) =
                     evalPure a0 b0 x := by
            rw [hL1]
            exact bool_and_evalPure L1.bias L2.inCoeff L2.bias x
          rw [hv0]
          change evalAff (elimHeadAff a0 b0 C.out) x (evalGates x (rest.map (elimHeadGate a0 b0)) []) =
                 evalAff C.out x (evalGates x rest [evalPure a0 b0 x])
          rw [evalGates_elimHead a0 b0 x rest [], evalAff_elimHead]
        have hih := hasDegLe_of_xag_aux k C' hlen'
        exact hasDegLe_mono (Nat.le_succ (k + 1)) (hasDegLe_congr heq' hih)
      | some idx =>
        have hidx : L1.inCoeff idx = true := findTrue_some hfind
        let rem : Vec n := fun j => if j == idx then false else L1.inCoeff j
        let M : Mat n := fun j l => if j == idx then rem l else (j == l)
        let vb : Bool → Vec n := fun b j => if j == idx then xor L1.bias b else false
        have haff : ∀ (b : Bool) (x : Vec n) (j : Fin n),
            affMap M (vb b) x j =
            if j == idx then xor (xor (dot rem x) L1.bias) b else x j := by
          intro b x j
          unfold affMap vecXor matVecMul M vb
          cases hj : (j == idx) with
          | true =>
            simp only [↓reduceIte, dot]
            cases xorFold (fun l => rem l && x l) <;> cases L1.bias <;> cases b <;> rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
            have : (fun l => (j == l) && x l) = (fun l => if j == l then x l else false) := by
              funext l; cases (j == l) <;> rfl
            rw [this]
            exact xorFold_ite_eq_rev j x
        have hL1_split : ∀ x : Vec n,
            evalPure L1.inCoeff L1.bias x = xor (x idx) (xor (dot rem x) L1.bias) := by
          intro x
          unfold evalPure dot
          rw [xorFold_split_at idx (fun j => L1.inCoeff j && x j)]
          rw [hidx, Bool.true_and]
          have hrem : xorFold (fun j => if j == idx then false else L1.inCoeff j && x j) =
                      xorFold (fun j => rem j && x j) := by
            apply xorFold_congr; intro j; simp only [rem]; cases (j == idx) <;> rfl
          rw [hrem]
          exact Bool.xor_assoc _ _ _
        have hdot_rem_sub : ∀ (b : Bool) (x : Vec n), dot rem (affMap M (vb b) x) = dot rem x := by
          intro b x
          unfold dot
          apply xorFold_congr
          intro j
          rw [haff]
          simp only [rem]
          cases (j == idx) <;> rfl
        have hL1_sub : ∀ (b : Bool) (x : Vec n),
            evalPure L1.inCoeff L1.bias (affMap M (vb b) x) = b := by
          intro b x
          rw [hL1_split, haff, hdot_rem_sub]
          have heq : (idx == idx) = true := by simp [BEq.beq]
          rw [heq]
          simp only [↓reduceIte]
          cases dot rem x <;> cases L1.bias <;> cases b <;> rfl
        have hsub_id : ∀ x : Vec n,
            affMap M (vb (evalPure L1.inCoeff L1.bias x)) x = x := by
          intro x
          funext j
          rw [haff, hL1_split]
          cases hj : (j == idx) with
          | false => rfl
          | true =>
            have hjeq : j = idx := by
              cases j; cases idx; simp [BEq.beq] at hj; congr
            rw [hjeq]
            simp only [↓reduceIte]
            cases x idx <;> cases dot rem x <;> cases L1.bias <;> rfl
        -- For each b : Bool, build a k-AND circuit for f_b(x) = evalXag C (affMap M (vb b) x)
        have hfb : ∀ b : Bool, HasDegLe (fun x => evalXag C (affMap M (vb b) x)) (k + 1) := by
          intro b
          let L2b := precompAff M (vb b) L2
          let ab : Vec n := fun j => b && L2b.inCoeff j
          let bb : Bool := b && L2b.bias
          let Cb : XagCircuit n :=
            { gates := (rest.map (precompGate M (vb b))).map (elimHeadGate ab bb)
              out := elimHeadAff ab bb (precompAff M (vb b) C.out) }
          have hlenb : Cb.andCount = k := by
            unfold XagCircuit.andCount Cb; simp [hrest]
          have heqb : ∀ x, evalXag Cb x = evalXag C (affMap M (vb b) x) := by
            intro x
            have hp := evalXag_precomp M (vb b) C x
            rw [← hp]
            unfold evalXag precompCircuit Cb
            simp only [hgates, List.map, evalGates, precompGate]
            rw [evalAff_nil, evalAff_nil]
            have hL1b : evalPure (precompAff M (vb b) L1).inCoeff (precompAff M (vb b) L1).bias x = b := by
              have h1 := evalAff_precomp M (vb b) L1 x []
              rw [evalAff_nil, evalAff_nil] at h1
              rw [h1, hL1_sub]
            have hvb : (evalPure (precompAff M (vb b) L1).inCoeff (precompAff M (vb b) L1).bias x &&
                        evalPure L2b.inCoeff L2b.bias x) = evalPure ab bb x := by
              rw [hL1b]
              exact bool_and_evalPure b L2b.inCoeff L2b.bias x
            change evalAff (elimHeadAff ab bb (precompAff M (vb b) C.out)) x
                     (evalGates x ((rest.map (precompGate M (vb b))).map (elimHeadGate ab bb)) []) =
                   evalAff (precompAff M (vb b) C.out) x
                     (evalGates x (rest.map (precompGate M (vb b)))
                       [evalPure (precompAff M (vb b) L1).inCoeff (precompAff M (vb b) L1).bias x &&
                        evalPure L2b.inCoeff L2b.bias x])
            rw [hvb, evalGates_elimHead ab bb x (rest.map (precompGate M (vb b))) [], evalAff_elimHead]
          exact hasDegLe_congr heqb (hasDegLe_of_xag_aux k Cb hlenb)
        -- Combine f0 and f1 via f(x) = f0(x) ^ (L1(x) && (f0(x) ^ f1(x)))
        let f0 : BoolFun n := fun x => evalXag C (affMap M (vb false) x)
        let f1 : BoolFun n := fun x => evalXag C (affMap M (vb true) x)
        have hdecomp : ∀ x,
            evalXag C x = xor (f0 x) (evalPure L1.inCoeff L1.bias x && xor (f0 x) (f1 x)) := by
          intro x
          have hx := hsub_id x
          cases hval : evalPure L1.inCoeff L1.bias x with
          | false =>
            simp only [f0, Bool.false_and, Bool.xor_false]
            rw [hval] at hx
            rw [hx]
          | true =>
            simp only [f0, f1, Bool.true_and]
            have hx' : evalXag C (affMap M (vb true) x) = evalXag C x := by
              rw [hval] at hx; rw [hx]
            rw [hx']
            cases evalXag C (affMap M (vb false) x) <;>
              cases evalXag C x <;> rfl
        apply hasDegLe_congr (fun x => (hdecomp x).symm)
        exact hasDegLe_xor
          (hasDegLe_mono (Nat.le_succ (k + 1)) (hfb false))
          (hasDegLe_mul_evalPure L1.inCoeff L1.bias (hasDegLe_xor (hfb false) (hfb true)))

theorem hasDegLe_of_xag {n : Nat} (C : XagCircuit n) :
    HasDegLe (evalXag C) (C.andCount + 1) :=
  hasDegLe_of_xag_aux C.andCount C rfl

theorem anfDegree_le_of_xag {n : Nat} (C : XagCircuit n) :
    anfDegree (evalXag C) ≤ C.andCount + 1 :=
  hasDegLe_implies_anfDegree_le (hasDegLe_of_xag C)

theorem mc_ge_anf_deg_sub_one {n : Nat} (f : BoolFun n) :
    McLB f (anfDegree f - 1) := by
  intro C hev
  have hdeg : anfDegree (evalXag C) = anfDegree f := by
    have hfun : evalXag C = f := funext hev
    rw [hfun]
  have hle := anfDegree_le_of_xag C
  rw [hdeg] at hle
  omega

/-! ## Section 5: Quadratic Bent Function Lower Bound (`mc_bent4_ge_2`) -/

def bent4 : BoolFun 4 :=
  fun x => xor (x 0 && x 1) (x 2 && x 3)

def basisVec {n : Nat} (i : Fin n) : Vec n :=
  fun j => j == i

def secondDeriv {n : Nat} (f : BoolFun n) (i j : Fin n) : Bool :=
  xor (xor (f (fun _ => false)) (f (basisVec i)))
      (xor (f (basisVec j)) (f (vecXor (basisVec i) (basisVec j))))

theorem dot_basisVec {n : Nat} (a : Vec n) (i : Fin n) :
    dot a (basisVec i) = a i := by
  unfold dot basisVec
  have h : (fun j => a j && (j == i)) = (fun j => if j == i then a j else false) := by
    funext j; cases (j == i) <;> cases a j <;> rfl
  rw [h]
  exact xorFold_ite_eq i a

theorem secondDeriv_evalPure {n : Nat} (a : Vec n) (bias : Bool) (i j : Fin n) :
    secondDeriv (evalPure a bias) i j = false := by
  unfold secondDeriv evalPure
  rw [dot_false_right, dot_xor_right, dot_basisVec, dot_basisVec]
  cases a i <;> cases a j <;> cases bias <;> rfl

theorem secondDeriv_xor {n : Nat} (f g : BoolFun n) (i j : Fin n) :
    secondDeriv (fun x => xor (f x) (g x)) i j = xor (secondDeriv f i j) (secondDeriv g i j) := by
  unfold secondDeriv
  dsimp only
  cases f (fun _ => false) <;> cases g (fun _ => false) <;>
    cases f (basisVec i) <;> cases g (basisVec i) <;>
    cases f (basisVec j) <;> cases g (basisVec j) <;>
    cases f (vecXor (basisVec i) (basisVec j)) <;>
    cases g (vecXor (basisVec i) (basisVec j)) <;> rfl

theorem secondDeriv_prod_pure {n : Nat} (a b : Vec n) (da db : Bool) (i j : Fin n) :
    secondDeriv (fun x => evalPure a da x && evalPure b db x) i j =
    xor (a i && b j) (a j && b i) := by
  unfold secondDeriv evalPure
  dsimp only
  simp only [dot_false_right, dot_xor_right, dot_basisVec]
  cases a i <;> cases a j <;> cases b i <;> cases b j <;> cases da <;> cases db <;> rfl

theorem pfaffian_rank2_false (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    let m01 := xor (a0 && b1) (a1 && b0)
    let m23 := xor (a2 && b3) (a3 && b2)
    let m02 := xor (a0 && b2) (a2 && b0)
    let m13 := xor (a1 && b3) (a3 && b1)
    let m03 := xor (a0 && b3) (a3 && b0)
    let m12 := xor (a1 && b2) (a2 && b1)
    xor (xor (m01 && m23) (m02 && m13)) (m03 && m12) = false := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem mc_bent4_ge_2 : McLB bent4 2 := by
  intro C hev
  cases hgates : C.gates with
  | nil =>
    have hfun : evalXag C = evalPure C.out.inCoeff C.out.bias := by
      funext x; unfold evalXag; rw [hgates]; exact evalAff_nil C.out x
    have hsd : secondDeriv bent4 0 1 = false := by
      have h0 : secondDeriv (evalXag C) 0 1 = secondDeriv bent4 0 1 := by
        unfold secondDeriv; rw [hev, hev, hev, hev]
      rw [← h0, hfun, secondDeriv_evalPure]
    have htrue : secondDeriv bent4 0 1 = true := rfl
    rw [htrue] at hsd
    cases hsd
  | cons g0 rest =>
    cases rest with
    | cons g1 rest' =>
      unfold XagCircuit.andCount
      rw [hgates]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | nil =>
      -- C has exactly 1 AND gate g0; show contradiction via Pfaffian of second derivatives.
      exfalso
      have hform : ∀ x, evalXag C x =
          xor (evalPure C.out.inCoeff C.out.bias x)
              (match C.out.gateCoeff with
               | [] => false
               | c0 :: _ => c0 && (evalPure g0.left.inCoeff g0.left.bias x &&
                                   evalPure g0.right.inCoeff g0.right.bias x)) := by
        intro x
        unfold evalXag
        rw [hgates]
        simp only [evalGates, List.nil_append]
        rw [evalAff_nil, evalAff_nil]
        unfold evalAff evalPure
        cases C.out.gateCoeff with
        | nil => simp [xorDotList]
        | cons c0 cs =>
          simp only [xorDotList, Bool.xor_false]
          exact Bool.xor_right_comm _ _ _
      have hsd_eq : ∀ i j : Fin 4, secondDeriv bent4 i j = secondDeriv (evalXag C) i j := by
        intro i j; unfold secondDeriv; rw [hev, hev, hev, hev]
      cases hgc : C.out.gateCoeff with
      | nil =>
        have h01 : secondDeriv bent4 0 1 = false := by
          rw [hsd_eq]
          have hfun : evalXag C = evalPure C.out.inCoeff C.out.bias := by
            funext x; rw [hform x, hgc]; exact Bool.xor_false _
          rw [hfun, secondDeriv_evalPure]
        have htrue : secondDeriv bent4 0 1 = true := rfl
        rw [htrue] at h01
        cases h01
      | cons c0 cs =>
        cases c0 with
        | false =>
          have h01 : secondDeriv bent4 0 1 = false := by
            rw [hsd_eq]
            have hfun : evalXag C = evalPure C.out.inCoeff C.out.bias := by
              funext x; rw [hform x, hgc]; simp
            rw [hfun, secondDeriv_evalPure]
          have htrue : secondDeriv bent4 0 1 = true := rfl
          rw [htrue] at h01
          cases h01
        | true =>
          have hsd : ∀ i j : Fin 4,
              secondDeriv bent4 i j =
              xor (g0.left.inCoeff i && g0.right.inCoeff j)
                  (g0.left.inCoeff j && g0.right.inCoeff i) := by
            intro i j
            rw [hsd_eq]
            have hfun : evalXag C =
                fun x => xor (evalPure C.out.inCoeff C.out.bias x)
                             (evalPure g0.left.inCoeff g0.left.bias x &&
                              evalPure g0.right.inCoeff g0.right.bias x) := by
              funext x; rw [hform x, hgc]; simp
            rw [hfun, secondDeriv_xor, secondDeriv_evalPure, Bool.false_xor, secondDeriv_prod_pure]
          have hpf := pfaffian_rank2_false
            (g0.left.inCoeff 0) (g0.left.inCoeff 1) (g0.left.inCoeff 2) (g0.left.inCoeff 3)
            (g0.right.inCoeff 0) (g0.right.inCoeff 1) (g0.right.inCoeff 2) (g0.right.inCoeff 3)
          have h01 : xor (g0.left.inCoeff 0 && g0.right.inCoeff 1) (g0.left.inCoeff 1 && g0.right.inCoeff 0) = true :=
            (hsd 0 1).symm.trans (by rfl)
          have h23 : xor (g0.left.inCoeff 2 && g0.right.inCoeff 3) (g0.left.inCoeff 3 && g0.right.inCoeff 2) = true :=
            (hsd 2 3).symm.trans (by rfl)
          have h02 : xor (g0.left.inCoeff 0 && g0.right.inCoeff 2) (g0.left.inCoeff 2 && g0.right.inCoeff 0) = false :=
            (hsd 0 2).symm.trans (by rfl)
          have h13 : xor (g0.left.inCoeff 1 && g0.right.inCoeff 3) (g0.left.inCoeff 3 && g0.right.inCoeff 1) = false :=
            (hsd 1 3).symm.trans (by rfl)
          have h03 : xor (g0.left.inCoeff 0 && g0.right.inCoeff 3) (g0.left.inCoeff 3 && g0.right.inCoeff 0) = false :=
            (hsd 0 3).symm.trans (by rfl)
          have h12 : xor (g0.left.inCoeff 1 && g0.right.inCoeff 2) (g0.left.inCoeff 2 && g0.right.inCoeff 1) = false :=
            (hsd 1 2).symm.trans (by rfl)
          simp only [h01, h23, h02, h13, h03, h12] at hpf
          cases hpf

end Xag
