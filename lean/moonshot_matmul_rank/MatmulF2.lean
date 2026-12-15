/-!
# Exact Matrix Multiplication Bilinear Rank over 𝔽₂

Formalizes exact `n × n` matrix multiplication over `𝔽₂` (`Bool` with `xor` as `+`
and `&&` as `*`), bilinear tensor decompositions (`MatmulScheme n r`), the exact
equivalence between the bilinear evaluation identity (`ComputesMatmul`) and the
3-tensor equation (`TensorMatchesMatmul`), a fast kernel-checkable boolean verifier
(`checkMatmulScheme`) with soundness and completeness proofs (zero `native_decide`),
and kernel-checked upper bounds:
- Strassen (1969): `2 × 2` matrix multiplication in 7 multiplications (`HasMatmulRankLe 2 7`)
- Laderman (1976): `3 × 3` matrix multiplication in 23 multiplications (`HasMatmulRankLe 3 23`)
- Explicit wrong-scheme rejection theorems (corrupted and truncated schemes).
-/

namespace MatmulF2

/-! ## Basic 𝔽₂ Sum Algebra -/

/-- Sum over `Fin m` in `𝔽₂` (`Bool` with `xor`). -/
def xorSum : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (f ⟨0, Nat.zero_lt_succ m⟩) (xorSum m (fun i => f i.succ))

theorem xorSum_zero : (m : Nat) → xorSum m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by
    simp [xorSum, xorSum_zero m]

theorem xorSum_congr : {m : Nat} → {f g : Fin m → Bool} →
    (∀ i, f i = g i) → xorSum m f = xorSum m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [xorSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, xorSum_congr (fun i => h i.succ)]

theorem xor_assoc_comm_aux (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xorSum_xor : {m : Nat} → (f g : Fin m → Bool) →
    xorSum m (fun i => xor (f i) (g i)) = xor (xorSum m f) (xorSum m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [xorSum]
    rw [xorSum_xor (fun i => f i.succ) (fun i => g i.succ)]
    exact xor_assoc_comm_aux _ _ _ _

theorem and_xor_distrib_left (c a b : Bool) :
    (c && xor a b) = xor (c && a) (c && b) := by
  cases c <;> cases a <;> cases b <;> rfl

theorem and_xor_distrib_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xorSum_and_left : {m : Nat} → (c : Bool) → (f : Fin m → Bool) →
    xorSum m (fun i => c && f i) = (c && xorSum m f)
  | 0, c, _ => by cases c <;> rfl
  | m + 1, c, f => by
    simp only [xorSum]
    rw [xorSum_and_left c (fun i => f i.succ), ← and_xor_distrib_left]

theorem xorSum_and_right : {m : Nat} → (f : Fin m → Bool) → (c : Bool) →
    xorSum m (fun i => f i && c) = (xorSum m f && c)
  | 0, _, c => by cases c <;> rfl
  | m + 1, f, c => by
    simp only [xorSum]
    rw [xorSum_and_right (fun i => f i.succ) c, ← and_xor_distrib_right]

theorem xorSum_comm : {m k : Nat} → (f : Fin m → Fin k → Bool) →
    xorSum m (fun i => xorSum k (fun j => f i j)) =
    xorSum k (fun j => xorSum m (fun i => f i j))
  | 0, k, _ => by
    simp [xorSum, xorSum_zero k]
  | m + 1, k, f => by
    simp only [xorSum]
    rw [xorSum_comm (fun i j => f i.succ j), ← xorSum_xor]

theorem fin_beq_refl {m : Nat} (a : Fin m) : (a == a) = true := by
  simp

theorem fin_beq_symm {m : Nat} (a b : Fin m) : (a == b) = (b == a) := by
  change (a.val == b.val) = (b.val == a.val)
  cases h : (a.val == b.val)
  · have hne : a.val ≠ b.val := by simpa using h
    have hne' : b.val ≠ a.val := Ne.symm hne
    symm
    exact beq_false_of_ne hne'
  · have heq : a.val = b.val := by simpa using h
    simp [heq]

theorem fin_succ_beq_zero {m : Nat} (i : Fin m) :
    (i.succ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) = false := by
  change (i.val + 1 == 0) = false
  exact beq_false_of_ne (Nat.succ_ne_zero i.val)

theorem fin_zero_beq_succ {m : Nat} (i : Fin m) :
    ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) == i.succ) = false := by
  change (0 == i.val + 1) = false
  exact beq_false_of_ne (Ne.symm (Nat.succ_ne_zero i.val))

theorem fin_succ_beq_succ {m : Nat} (i j : Fin m) :
    (i.succ == j.succ) = (i == j) := by
  change (i.val + 1 == j.val + 1) = (i.val == j.val)
  cases h : (i.val == j.val)
  · have hne : i.val ≠ j.val := by simpa using h
    exact beq_false_of_ne (fun h' => hne (Nat.succ.inj h'))
  · have heq : i.val = j.val := by simpa using h
    simp [heq]

theorem xorSum_delta : {m : Nat} → (a : Fin m) → (f : Fin m → Bool) →
    xorSum m (fun i => (i == a) && f i) = f a
  | 0, a, _ => Fin.elim0 a
  | m + 1, a, f => by
    refine Fin.cases ?_ ?_ a
    · change xor ((⟨0, Nat.zero_lt_succ m⟩ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) && f ⟨0, Nat.zero_lt_succ m⟩)
          (xorSum m (fun i => (i.succ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) && f i.succ)) =
          f ⟨0, Nat.zero_lt_succ m⟩
      rw [fin_beq_refl, Bool.true_and]
      have htail : xorSum m (fun i => (i.succ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) && f i.succ) = false := by
        rw [xorSum_congr (fun i => by rw [fin_succ_beq_zero, Bool.false_and])]
        exact xorSum_zero m
      rw [htail]
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> rfl
    · intro a'
      simp only [xorSum, fin_zero_beq_succ, Bool.false_and]
      have htail : xorSum m (fun i => (i.succ == a'.succ) && f i.succ) = f a'.succ := by
        rw [xorSum_congr (fun i => by rw [fin_succ_beq_succ])]
        exact xorSum_delta a' (fun i => f i.succ)
      rw [htail]
      cases f a'.succ <;> rfl

/-! ## Matrices over 𝔽₂ and Bilinear Matmul Schemes -/

/-- `n × n` matrix over `𝔽₂`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Bool

/-- Zero `n × n` matrix over `𝔽₂`. -/
def matZero (n : Nat) : Mat n := fun _ _ => false

/-- Entrywise addition (XOR) of `n × n` matrices over `𝔽₂`. -/
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => xor (A i j) (B i j)

/-- Exact `n × n` matrix multiplication over `𝔽₂`. -/
def matmulF2 {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => xorSum n (fun k => A i k && B k j)

/-- Frobenius inner product `<U, A> = ∑_{i,j} U[i,j] · A[i,j]` over `𝔽₂`. -/
def matDot {n : Nat} (U A : Mat n) : Bool :=
  xorSum n (fun i => xorSum n (fun j => U i j && A i j))

/-- Standard basis matrix `E_{i,j}` with a single `true` at `(i, j)`. -/
def basisMat {n : Nat} (i j : Fin n) : Mat n :=
  fun r c => (r == i) && (c == j)

theorem matDot_basisMat {n : Nat} (U : Mat n) (i j : Fin n) :
    matDot U (basisMat i j) = U i j := by
  unfold matDot basisMat
  have h1 : ∀ r : Fin n,
      xorSum n (fun c => U r c && ((r == i) && (c == j))) = ((r == i) && U r j) := by
    intro r
    have hc : ∀ c : Fin n,
        (U r c && ((r == i) && (c == j))) = ((c == j) && ((r == i) && U r c)) := by
      intro c
      cases U r c <;> cases (r == i) <;> cases (c == j) <;> rfl
    rw [xorSum_congr hc]
    exact xorSum_delta j (fun c => (r == i) && U r c)
  rw [xorSum_congr h1]
  exact xorSum_delta i (fun r => U r j)

theorem matmulF2_basisMat {n : Nat} (i j k l p q : Fin n) :
    matmulF2 (basisMat i j) (basisMat k l) p q = ((i == p) && (j == k) && (l == q)) := by
  unfold matmulF2 basisMat
  have h1 : ∀ m : Fin n,
      (((p == i) && (m == j)) && ((m == k) && (q == l))) =
      ((m == j) && ((p == i) && (m == k) && (q == l))) := by
    intro m
    cases (p == i) <;> cases (m == j) <;> cases (m == k) <;> cases (q == l) <;> rfl
  rw [xorSum_congr h1, xorSum_delta j (fun m => (p == i) && (m == k) && (q == l))]
  rw [fin_beq_symm p i, fin_beq_symm q l]

theorem matDot_zero_right {n : Nat} (U : Mat n) : matDot U (matZero n) = false := by
  unfold matDot matZero
  have h1 : ∀ i : Fin n, xorSum n (fun j => U i j && false) = false := by
    intro i
    rw [xorSum_congr (fun j => Bool.and_false (U i j))]
    exact xorSum_zero n
  rw [xorSum_congr h1]
  exact xorSum_zero n

theorem matDot_add_right {n : Nat} (U A B : Mat n) :
    matDot U (matAdd A B) = xor (matDot U A) (matDot U B) := by
  unfold matDot matAdd
  have h1 : ∀ i : Fin n,
      xorSum n (fun j => U i j && xor (A i j) (B i j)) =
      xor (xorSum n (fun j => U i j && A i j)) (xorSum n (fun j => U i j && B i j)) := by
    intro i
    rw [xorSum_congr (fun j => and_xor_distrib_left (U i j) (A i j) (B i j))]
    exact xorSum_xor (fun j => U i j && A i j) (fun j => U i j && B i j)
  rw [xorSum_congr h1]
  exact xorSum_xor (fun i => xorSum n (fun j => U i j && A i j))
                   (fun i => xorSum n (fun j => U i j && B i j))

/-- A single rank-1 bilinear term `(U, V, W)` representing `<U, A> · <V, B> · W`. -/
structure RankOneTerm (n : Nat) where
  U : Mat n
  V : Mat n
  W : Mat n

/-- A rank-`r` bilinear scheme for `n × n` matrix multiplication over `𝔽₂`. -/
abbrev MatmulScheme (n r : Nat) := Fin r → RankOneTerm n

/-- Evaluate a rank-`r` bilinear scheme on input matrices `A, B : Mat n`. -/
def evalScheme {n r : Nat} (S : MatmulScheme n r) (A B : Mat n) : Mat n :=
  fun p q => xorSum r (fun t => matDot (S t).U A && matDot (S t).V B && (S t).W p q)

/-- Semantic predicate: `S` computes `n × n` matrix multiplication over `𝔽₂` on ALL inputs. -/
def ComputesMatmul (n r : Nat) (S : MatmulScheme n r) : Prop :=
  ∀ A B : Mat n, evalScheme S A B = matmulF2 A B

/-- Tensor predicate: the rank-`r` 3-tensor `∑_t U_t ⊗ V_t ⊗ W_t` equals the matmul tensor. -/
def TensorMatchesMatmul (n r : Nat) (S : MatmulScheme n r) : Prop :=
  ∀ i j k l p q : Fin n,
    xorSum r (fun t => (S t).U i j && (S t).V k l && (S t).W p q) =
    ((i == p) && (j == k) && (l == q))

/-- Bilinear rank upper bound: there exists a scheme of rank `≤ r` computing `n × n` matmul over `𝔽₂`. -/
def HasMatmulRankLe (n r : Nat) : Prop :=
  ∃ (k : Nat) (S : MatmulScheme n k), k ≤ r ∧ ComputesMatmul n k S

/-! ## Exact Equivalence: Tensor Identity ↔ Universal Bilinear Evaluation -/

theorem evalScheme_expand {n r : Nat} (S : MatmulScheme n r) (A B : Mat n) (p q : Fin n) :
    evalScheme S A B p q =
    xorSum n (fun i => xorSum n (fun j => xorSum n (fun k => xorSum n (fun l =>
      (A i j && B k l) && xorSum r (fun t => (S t).U i j && (S t).V k l && (S t).W p q))))) := by
  unfold evalScheme matDot
  have step1 : ∀ t : Fin r,
      ((xorSum n (fun i => xorSum n (fun j => (S t).U i j && A i j)) &&
        xorSum n (fun k => xorSum n (fun l => (S t).V k l && B k l))) &&
       (S t).W p q) =
      xorSum n (fun i => xorSum n (fun j => xorSum n (fun k => xorSum n (fun l =>
        (A i j && B k l) && ((S t).U i j && (S t).V k l && (S t).W p q))))) := by
    intro t
    rw [Bool.and_assoc]
    rw [← xorSum_and_right (fun i => xorSum n (fun j => (S t).U i j && A i j))]
    refine xorSum_congr (fun i => ?_)
    rw [← xorSum_and_right (fun j => (S t).U i j && A i j)]
    refine xorSum_congr (fun j => ?_)
    rw [← Bool.and_assoc]
    rw [← xorSum_and_left ((S t).U i j && A i j)]
    rw [← xorSum_and_right _ ((S t).W p q)]
    refine xorSum_congr (fun k => ?_)
    rw [← xorSum_and_left ((S t).U i j && A i j)]
    rw [← xorSum_and_right _ ((S t).W p q)]
    refine xorSum_congr (fun l => ?_)
    cases (S t).U i j <;> cases A i j <;> cases (S t).V k l <;> cases B k l <;> cases (S t).W p q <;> rfl
  rw [xorSum_congr step1]
  rw [xorSum_comm]
  refine xorSum_congr (fun i => ?_)
  rw [xorSum_comm]
  refine xorSum_congr (fun j => ?_)
  rw [xorSum_comm]
  refine xorSum_congr (fun k => ?_)
  rw [xorSum_comm]
  refine xorSum_congr (fun l => ?_)
  rw [xorSum_and_left]

theorem tensorMatchesMatmul_to_computesMatmul {n r : Nat} (S : MatmulScheme n r) :
    TensorMatchesMatmul n r S → ComputesMatmul n r S := by
  intro hT A B
  funext p q
  rw [evalScheme_expand]
  rw [xorSum_congr (fun i => xorSum_congr (fun j => xorSum_congr (fun k => xorSum_congr (fun l => by
    rw [hT i j k l p q]))))]
  -- Collapse l = q
  have collapse_l : ∀ i j k : Fin n,
      xorSum n (fun l => (A i j && B k l) && ((i == p) && (j == k) && (l == q))) =
      ((k == j) && ((i == p) && (A i j && B k q))) := by
    intro i j k
    have hc : ∀ l : Fin n,
        ((A i j && B k l) && ((i == p) && (j == k) && (l == q))) =
        ((l == q) && ((k == j) && ((i == p) && (A i j && B k l)))) := by
      intro l
      rw [fin_beq_symm j k]
      cases A i j <;> cases B k l <;> cases (i == p) <;> cases (k == j) <;> cases (l == q) <;> rfl
    rw [xorSum_congr hc]
    exact xorSum_delta q (fun l => (k == j) && ((i == p) && (A i j && B k l)))
  rw [xorSum_congr (fun i => xorSum_congr (fun j => xorSum_congr (fun k => collapse_l i j k)))]
  -- Collapse k = j
  have collapse_k : ∀ i j : Fin n,
      xorSum n (fun k => (k == j) && ((i == p) && (A i j && B k q))) =
      ((i == p) && (A i j && B j q)) := by
    intro i j
    exact xorSum_delta j (fun k => (i == p) && (A i j && B k q))
  rw [xorSum_congr (fun i => xorSum_congr (fun j => collapse_k i j))]
  -- Pull (i == p) out of j sum, then collapse i = p
  rw [xorSum_congr (fun i => xorSum_and_left (i == p) (fun j => A i j && B j q))]
  exact xorSum_delta p (fun i => xorSum n (fun j => A i j && B j q))

theorem computesMatmul_to_tensorMatchesMatmul {n r : Nat} (S : MatmulScheme n r) :
    ComputesMatmul n r S → TensorMatchesMatmul n r S := by
  intro hC i j k l p q
  have hEq := congrFun (congrFun (hC (basisMat i j) (basisMat k l)) p) q
  rw [matmulF2_basisMat] at hEq
  rw [← hEq]
  unfold evalScheme
  refine xorSum_congr (fun t => ?_)
  rw [matDot_basisMat, matDot_basisMat]

theorem tensorMatchesMatmul_iff_computesMatmul {n r : Nat} (S : MatmulScheme n r) :
    TensorMatchesMatmul n r S ↔ ComputesMatmul n r S :=
  ⟨tensorMatchesMatmul_to_computesMatmul S, computesMatmul_to_tensorMatchesMatmul S⟩

/-! ## Fast Kernel-Checkable Boolean Verifier (Sound & Complete, No `native_decide`) -/

/-- Check a boolean predicate on all elements of `Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ && allFin n (fun i => f i.succ)

theorem allFin_eq_true_iff : {n : Nat} → {f : Fin n → Bool} →
    allFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, f => by
    simp only [allFin, Bool.and_eq_true]
    rw [allFin_eq_true_iff]
    constructor
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases h0 (fun j => hs j) i
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun j => h j.succ⟩

/-- Convert a function on `Fin r` into a `List` structurally (fast kernel reduction). -/
def finToList {α : Type} : (r : Nat) → (Fin r → α) → List α
  | 0, _ => []
  | r + 1, f => f ⟨0, Nat.zero_lt_succ r⟩ :: finToList r (fun i => f i.succ)

/-- XOR sum over a `List`. -/
def listXor {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => xor (f x) (listXor xs f)

theorem listXor_finToList {α : Type} : (r : Nat) → (f : Fin r → α) → (g : α → Bool) →
    listXor (finToList r f) g = xorSum r (fun t => g (f t))
  | 0, _, _ => rfl
  | r + 1, f, g => by
    simp only [finToList, listXor, xorSum]
    rw [listXor_finToList r (fun i => f i.succ) g]

theorem listXor_filter {α : Type} (l : List α) (p f : α → Bool) :
    listXor (l.filter p) f = listXor l (fun x => p x && f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter, listXor]
    cases hp : p x
    · simp only [Bool.false_and, Bool.false_xor]
      exact ih
    · simp only [Bool.true_and, listXor]
      rw [ih]

/--
Two-level filtered tensor checker on a list of rank-1 terms.
Filtering by `t.U i j` and then `t.V k l` is algebraically identical to summing
`t.U i j && t.V k l && t.W p q` over all terms, while reducing kernel steps by >10x
for sparse schemes such as Laderman's 23-multiplication 3×3 algorithm.
-/
def checkMatmulTerms (n : Nat) (terms : List (RankOneTerm n)) : Bool :=
  allFin n fun i =>
    allFin n fun j =>
      let activeU := terms.filter (fun t => t.U i j)
      allFin n fun k =>
        allFin n fun l =>
          let activeUV := activeU.filter (fun t => t.V k l)
          allFin n fun p =>
            allFin n fun q =>
              listXor activeUV (fun t => t.W p q) == ((i == p) && (j == k) && (l == q))

/-- Fast decidable boolean checker for any rank-`r` `n × n` matmul scheme over `𝔽₂`. -/
def checkMatmulScheme (n : Nat) {r : Nat} (S : MatmulScheme n r) : Bool :=
  checkMatmulTerms n (finToList r S)

theorem listXor_activeUV_eq {n r : Nat} (S : MatmulScheme n r) (i j k l p q : Fin n) :
    listXor (((finToList r S).filter (fun t => t.U i j)).filter (fun t => t.V k l)) (fun t => t.W p q) =
    xorSum r (fun t => (S t).U i j && (S t).V k l && (S t).W p q) := by
  rw [listXor_filter, listXor_filter, listXor_finToList]
  refine xorSum_congr (fun t => ?_)
  cases (S t).U i j <;> cases (S t).V k l <;> cases (S t).W p q <;> rfl

theorem checkMatmulScheme_iff_tensor {n r : Nat} (S : MatmulScheme n r) :
    checkMatmulScheme n S = true ↔ TensorMatchesMatmul n r S := by
  unfold checkMatmulScheme checkMatmulTerms TensorMatchesMatmul
  simp only [allFin_eq_true_iff, beq_iff_eq]
  constructor
  · intro h i j k l p q
    have h' := h i j k l p q
    rw [listXor_activeUV_eq] at h'
    exact h'
  · intro h i j k l p q
    rw [listXor_activeUV_eq]
    exact h i j k l p q

theorem checkMatmulScheme_iff_computesMatmul {n r : Nat} (S : MatmulScheme n r) :
    checkMatmulScheme n S = true ↔ ComputesMatmul n r S :=
  (checkMatmulScheme_iff_tensor S).trans (tensorMatchesMatmul_iff_computesMatmul S)

/-- Soundness: if `checkMatmulScheme n S = true`, then `S` computes `n × n` matmul on ALL inputs. -/
theorem checkMatmulScheme_sound {n r : Nat} (S : MatmulScheme n r) :
    checkMatmulScheme n S = true → ComputesMatmul n r S :=
  (checkMatmulScheme_iff_computesMatmul S).mp

/-- Completeness (contrapositive): if `checkMatmulScheme n S = false`, then `S` does NOT compute `n × n` matmul. -/
theorem checkMatmulScheme_complete {n r : Nat} (S : MatmulScheme n r) :
    checkMatmulScheme n S = false → ¬ ComputesMatmul n r S := by
  intro hFalse hComp
  have hTrue := (checkMatmulScheme_iff_computesMatmul S).mpr hComp
  rw [hFalse] at hTrue
  cases hTrue

/-! ## Concrete Matrix & Scheme Constructors -/

/-- Construct a `2 × 2` matrix over `𝔽₂` from its 4 entries (row-major). -/
def mat2 (a00 a01 a10 a11 : Bool) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00
    | 0, 1 => a01
    | 1, 0 => a10
    | _, _ => a11

/-- Construct a `3 × 3` matrix over `𝔽₂` from its 9 entries (row-major). -/
def mat3
    (a00 a01 a02
     a10 a11 a12
     a20 a21 a22 : Bool) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00
    | 0, 1 => a01
    | 0, 2 => a02
    | 1, 0 => a10
    | 1, 1 => a11
    | 1, 2 => a12
    | 2, 0 => a20
    | 2, 1 => a21
    | _, _ => a22

/-- Structural `List` indexing into `MatmulScheme n l.length`. -/
def schemeOfList {n : Nat} (l : List (RankOneTerm n)) : MatmulScheme n l.length :=
  fun t => l.get t

private abbrev T := true
private abbrev F := false

/-! ## Strassen (1969): Certified 2×2 Matrix Multiplication in 7 Multiplications -/

/-- Strassen's 7 rank-1 products over `𝔽₂`. -/
def strassen2x2List : List (RankOneTerm 2) :=
  [ -- M1 = (A00 + A11)(B00 + B11) -> C00, C11
    ⟨mat2 T F F T, mat2 T F F T, mat2 T F F T⟩,
    -- M2 = (A10 + A11) B00 -> C10, C11
    ⟨mat2 F F T T, mat2 T F F F, mat2 F F T T⟩,
    -- M3 = A00 (B01 + B11) -> C01, C11
    ⟨mat2 T F F F, mat2 F T F T, mat2 F T F T⟩,
    -- M4 = A11 (B10 + B00) -> C00, C10
    ⟨mat2 F F F T, mat2 T F T F, mat2 T F T F⟩,
    -- M5 = (A00 + A01) B11 -> C00, C01
    ⟨mat2 T T F F, mat2 F F F T, mat2 T T F F⟩,
    -- M6 = (A10 + A00)(B00 + B01) -> C11
    ⟨mat2 T F T F, mat2 T T F F, mat2 F F F T⟩,
    -- M7 = (A01 + A11)(B10 + B11) -> C00
    ⟨mat2 F T F T, mat2 F F T T, mat2 T F F F⟩
  ]

/-- Strassen's 2×2 scheme as a `MatmulScheme 2 7`. -/
def strassen2x2 : MatmulScheme 2 7 := schemeOfList strassen2x2List

theorem strassen2x2_check : checkMatmulScheme 2 strassen2x2 = true := rfl

theorem strassen2x2_computes : ComputesMatmul 2 7 strassen2x2 :=
  checkMatmulScheme_sound strassen2x2 strassen2x2_check

/-- Strassen upper bound: `R_{𝔽₂}(2, 2, 2) ≤ 7`. -/
theorem matmul_rank_2x2_le_7 : HasMatmulRankLe 2 7 :=
  ⟨7, strassen2x2, Nat.le_refl 7, strassen2x2_computes⟩

/-! ## Laderman (1976): Certified 3×3 Matrix Multiplication in 23 Multiplications -/

/-- Laderman's 23 rank-1 products reduced modulo 2 (exact over `𝔽₂`). -/
def laderman3x3List : List (RankOneTerm 3) :=
  [ -- m1 = (a11 + a12 + a13 + a21 + a22 + a32 + a33) * b22 -> c12
    ⟨mat3 T T T  T T F  F T T,  mat3 F F F  F T F  F F F,  mat3 F T F  F F F  F F F⟩,
    -- m2 = (a11 + a21) * (b12 + b22) -> c21, c22
    ⟨mat3 T F F  T F F  F F F,  mat3 F T F  F T F  F F F,  mat3 F F F  T T F  F F F⟩,
    -- m3 = a22 * (b11 + b12 + b21 + b22 + b23 + b31 + b33) -> c21
    ⟨mat3 F F F  F T F  F F F,  mat3 T T F  T T T  T F T,  mat3 F F F  T F F  F F F⟩,
    -- m4 = (a11 + a21 + a22) * (b11 + b12 + b22) -> c12, c21, c22
    ⟨mat3 T F F  T T F  F F F,  mat3 T T F  F T F  F F F,  mat3 F T F  T T F  F F F⟩,
    -- m5 = (a21 + a22) * (b11 + b12) -> c12, c22
    ⟨mat3 F F F  T T F  F F F,  mat3 T T F  F F F  F F F,  mat3 F T F  F T F  F F F⟩,
    -- m6 = a11 * b11 -> c11, c12, c13, c21, c22, c31, c33
    ⟨mat3 T F F  F F F  F F F,  mat3 T F F  F F F  F F F,  mat3 T T T  T T F  T F T⟩,
    -- m7 = (a11 + a31 + a32) * (b11 + b13 + b23) -> c13, c31, c33
    ⟨mat3 T F F  F F F  T T F,  mat3 T F T  F F T  F F F,  mat3 F F T  F F F  T F T⟩,
    -- m8 = (a11 + a31) * (b13 + b23) -> c31, c33
    ⟨mat3 T F F  F F F  T F F,  mat3 F F T  F F T  F F F,  mat3 F F F  F F F  T F T⟩,
    -- m9 = (a31 + a32) * (b11 + b13) -> c13, c33
    ⟨mat3 F F F  F F F  T T F,  mat3 T F T  F F F  F F F,  mat3 F F T  F F F  F F T⟩,
    -- m10 = (a11 + a12 + a13 + a22 + a23 + a31 + a32) * b23 -> c13
    ⟨mat3 T T T  F T T  T T F,  mat3 F F F  F F T  F F F,  mat3 F F T  F F F  F F F⟩,
    -- m11 = a32 * (b11 + b13 + b21 + b22 + b23 + b31 + b32) -> c31
    ⟨mat3 F F F  F F F  F T F,  mat3 T F T  T T T  T T F,  mat3 F F F  F F F  T F F⟩,
    -- m12 = (a13 + a32 + a33) * (b22 + b31 + b32) -> c12, c31, c32
    ⟨mat3 F F T  F F F  F T T,  mat3 F F F  F T F  T T F,  mat3 F T F  F F F  T T F⟩,
    -- m13 = (a13 + a33) * (b22 + b32) -> c31, c32
    ⟨mat3 F F T  F F F  F F T,  mat3 F F F  F T F  F T F,  mat3 F F F  F F F  T T F⟩,
    -- m14 = a13 * b31 -> c11, c12, c13, c21, c23, c31, c32
    ⟨mat3 F F T  F F F  F F F,  mat3 F F F  F F F  T F F,  mat3 T T T  T F T  T T F⟩,
    -- m15 = (a32 + a33) * (b31 + b32) -> c12, c32
    ⟨mat3 F F F  F F F  F T T,  mat3 F F F  F F F  T T F,  mat3 F T F  F F F  F T F⟩,
    -- m16 = (a13 + a22 + a23) * (b23 + b31 + b33) -> c13, c21, c23
    ⟨mat3 F F T  F T T  F F F,  mat3 F F F  F F T  T F T,  mat3 F F T  T F T  F F F⟩,
    -- m17 = (a13 + a23) * (b23 + b33) -> c21, c23
    ⟨mat3 F F T  F F T  F F F,  mat3 F F F  F F T  F F T,  mat3 F F F  T F T  F F F⟩,
    -- m18 = (a22 + a23) * (b31 + b33) -> c13, c23
    ⟨mat3 F F F  F T T  F F F,  mat3 F F F  F F F  T F T,  mat3 F F T  F F T  F F F⟩,
    -- m19 = a12 * b21 -> c11
    ⟨mat3 F T F  F F F  F F F,  mat3 F F F  T F F  F F F,  mat3 T F F  F F F  F F F⟩,
    -- m20 = a23 * b32 -> c22
    ⟨mat3 F F F  F F T  F F F,  mat3 F F F  F F F  F T F,  mat3 F F F  F T F  F F F⟩,
    -- m21 = a21 * b13 -> c23
    ⟨mat3 F F F  T F F  F F F,  mat3 F F T  F F F  F F F,  mat3 F F F  F F T  F F F⟩,
    -- m22 = a31 * b12 -> c32
    ⟨mat3 F F F  F F F  T F F,  mat3 F T F  F F F  F F F,  mat3 F F F  F F F  F T F⟩,
    -- m23 = a33 * b33 -> c33
    ⟨mat3 F F F  F F F  F F T,  mat3 F F F  F F F  F F T,  mat3 F F F  F F F  F F T⟩
  ]

/-- Laderman's 3×3 scheme as a `MatmulScheme 3 23`. -/
def laderman3x3 : MatmulScheme 3 23 := schemeOfList laderman3x3List

theorem laderman3x3_check : checkMatmulScheme 3 laderman3x3 = true := rfl

theorem laderman3x3_computes : ComputesMatmul 3 23 laderman3x3 :=
  checkMatmulScheme_sound laderman3x3 laderman3x3_check

/-- Laderman upper bound: `R_{𝔽₂}(3, 3, 3) ≤ 23`. -/
theorem matmul_rank_3x3_le_23 : HasMatmulRankLe 3 23 :=
  ⟨23, laderman3x3, Nat.le_refl 23, laderman3x3_computes⟩

/-! ## Explicit Wrong-Scheme Rejections (Proved by `rfl` + `checkMatmulScheme_complete`) -/

/-- Corrupted Strassen 7-mult scheme with one bit flipped in `M1.U` (`A01` flipped `F → T`). -/
def strassen2x2CorruptedList : List (RankOneTerm 2) :=
  [ ⟨mat2 T T F T, mat2 T F F T, mat2 T F F T⟩,
    ⟨mat2 F F T T, mat2 T F F F, mat2 F F T T⟩,
    ⟨mat2 T F F F, mat2 F T F T, mat2 F T F T⟩,
    ⟨mat2 F F F T, mat2 T F T F, mat2 T F T F⟩,
    ⟨mat2 T T F F, mat2 F F F T, mat2 T T F F⟩,
    ⟨mat2 T F T F, mat2 T T F F, mat2 F F F T⟩,
    ⟨mat2 F T F T, mat2 F F T T, mat2 T F F F⟩
  ]

def strassen2x2Corrupted : MatmulScheme 2 7 := schemeOfList strassen2x2CorruptedList

theorem strassen2x2Corrupted_rejected : checkMatmulScheme 2 strassen2x2Corrupted = false := rfl

theorem strassen2x2Corrupted_not_computes : ¬ ComputesMatmul 2 7 strassen2x2Corrupted :=
  checkMatmulScheme_complete strassen2x2Corrupted strassen2x2Corrupted_rejected

/-- Truncated 6-mult prefix of Strassen (dropping `M7`). -/
def strassen2x2Truncated6 : MatmulScheme 2 6 :=
  fun t => strassen2x2 ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩

theorem strassen2x2Truncated6_rejected : checkMatmulScheme 2 strassen2x2Truncated6 = false := rfl

theorem strassen2x2Truncated6_not_computes : ¬ ComputesMatmul 2 6 strassen2x2Truncated6 :=
  checkMatmulScheme_complete strassen2x2Truncated6 strassen2x2Truncated6_rejected

/-- Truncated 22-mult prefix of Laderman (dropping `m23`). -/
def laderman3x3Truncated22 : MatmulScheme 3 22 :=
  fun t => laderman3x3 ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩

theorem laderman3x3Truncated22_rejected : checkMatmulScheme 3 laderman3x3Truncated22 = false := rfl

theorem laderman3x3Truncated22_not_computes : ¬ ComputesMatmul 3 22 laderman3x3Truncated22 :=
  checkMatmulScheme_complete laderman3x3Truncated22 laderman3x3Truncated22_rejected

end MatmulF2
