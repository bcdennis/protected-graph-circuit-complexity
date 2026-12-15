/-
  CombEncodings.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO Mathlib, ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `native_decide` / `Lean.ofReduceBool`).

  Formalizes exact mathematical definitions, DIMACS CNF encoders (matching
  `gen_lrat_comb.cpp` and `certs/*.cnf` clause-for-clause), pure-kernel CNF
  soundness theorems bridged directly to `FcKernel.P7_LratFast.checkLratFast_sound`,
  and pure-kernel (`rfl`) lower-bound coloring witnesses for three classical
  finite Ramsey-theory benchmarks:

    1. Ramsey number `R(3, 4) = 9`:
       - Lower bound `R(3, 4) > 8`: explicit symmetric circulant 2-coloring of `K_8`
         (red on cyclic distances `{1, 4}`, blue on `{2, 3}`), verified by `rfl`.
       - Upper bound `R(3, 4) ≤ 9`: `ramsey34_lrat_implies_le_9` from 36-var, 210-clause
         `ramsey34Cnf 9` + LRAT refutation (`certs/r34_k9.{cnf,lrat}`).

    2. Classical Schur number `S(3) = 13`:
       - Lower bound `S(3) ≥ 13`: explicit sum-free 3-coloring of `{1..13}`
         (`{1,4,10,13}`, `{2,3,11,12}`, `{5,6,7,8,9}`), verified by `rfl`.
       - Upper bound `S(3) ≤ 13`: `schur3_lrat_implies_le_13` from 42-var, 203-clause
         `schur3Cnf 14` (on `{1..14}`) + LRAT refutation (`certs/s3_n14.{cnf,lrat}`).

    3. Van der Waerden number `W(3, 3) = W(3; 3) = 27` (3 colors, 3-term AP):
       - Lower bound `W(3, 3) > 26`: explicit 3-AP-free 3-coloring of `{1..26}`,
         verified by `rfl`.
       - Upper bound `W(3, 3) ≤ 27`: `vdw33_lrat_implies_le_27` from 81-var, 615-clause
         `vdw33Cnf 27` (on `{1..27}`) + LRAT refutation (`certs/w33_n27.{cnf,lrat}`).
-/

import FcKernel.P7_LratFast

namespace OodLratComb

open FcKernel.P6Lrat
open FcKernel.P7_LratFast

/-! ============================================================================
    SECTION 1: Shared Literal & Clause-Indexing Helpers
    ============================================================================ -/

/-- Positive DIMACS literal `+v`. -/
@[inline] def posLit (v : Nat) : DimacsLit := ⟨v, true⟩

/-- Negative DIMACS literal `-v`. -/
@[inline] def negLit (v : Nat) : DimacsLit := ⟨v, false⟩

/-- Assign consecutive 1-based clause IDs to a list of clauses. -/
def indexClausesAux (idx : Nat) : List DimacsClause → DimacsCnf
  | [] => []
  | c :: cs => (idx, c) :: indexClausesAux (idx + 1) cs

def indexClauses (clauses : List DimacsClause) : DimacsCnf :=
  indexClausesAux 1 clauses

theorem indexClausesAux_eval (α : Nat → Bool) (idx : Nat) (clauses : List DimacsClause) :
    DimacsCnf.eval α (indexClausesAux idx clauses) = true ↔
      ∀ c ∈ clauses, DimacsClause.eval α c = true := by
  induction clauses generalizing idx with
  | nil => simp [indexClausesAux, DimacsCnf.eval]
  | cons c cs ih =>
    simp only [indexClausesAux, DimacsCnf.eval, List.all_cons, Bool.and_eq_true, List.mem_cons]
    have ih' := ih (idx + 1)
    unfold DimacsCnf.eval at ih'
    rw [ih']
    constructor
    · rintro ⟨hc, hcs⟩ x (rfl | hx)
      · exact hc
      · exact hcs x hx
    · intro h
      exact ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem indexClauses_eval (α : Nat → Bool) (clauses : List DimacsClause) :
    DimacsCnf.eval α (indexClauses clauses) = true ↔
      ∀ c ∈ clauses, DimacsClause.eval α c = true :=
  indexClausesAux_eval α 1 clauses

/-- Helper: a list-of-clauses disjunction evaluates to `true` as soon as one literal is `true`. -/
theorem eval_clause_of_mem {α : Nat → Bool} {c : DimacsClause} {l : DimacsLit}
    (hl : l ∈ c) (hv : l.eval α = true) :
    DimacsClause.eval α c = true :=
  (DimacsClause.eval_iff α c).mpr ⟨l, hl, hv⟩

/-- Helper: iterate a boolean check over `0 .. n-1`. -/
def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

theorem allRange_eq_true {n : Nat} {p : Nat → Bool} :
    allRange n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allRange
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    exact h i (List.mem_range.mpr hi)
  · intro h i hi
    exact h i (List.mem_range.mp hi)

/-! ============================================================================
    SECTION 2: Ramsey Number `R(3, 4) = 9`
    ============================================================================ -/

/-- Symmetry predicate for an edge 2-coloring of `K_n`. -/
def IsSymmetric (n : Nat) (c : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, c i j = c j i

/-- `c` contains a red (`true`) triangle `K_3` on `K_n`. -/
def HasRedK3 (n : Nat) (c : Fin n → Fin n → Bool) : Prop :=
  ∃ i j k : Fin n, i.val < j.val ∧ j.val < k.val ∧
    c i j = true ∧ c i k = true ∧ c j k = true

/-- `c` contains a blue (`false`) clique `K_4` on `K_n`. -/
def HasBlueK4 (n : Nat) (c : Fin n → Fin n → Bool) : Prop :=
  ∃ a b d e : Fin n, a.val < b.val ∧ b.val < d.val ∧ d.val < e.val ∧
    c a b = false ∧ c a d = false ∧ c a e = false ∧
    c b d = false ∧ c b e = false ∧ c d e = false

/-- `c` avoids both red `K_3` and blue `K_4`. -/
def EdgeColoringAvoids34 (n : Nat) (c : Fin n → Fin n → Bool) : Prop :=
  ¬ HasRedK3 n c ∧ ¬ HasBlueK4 n c

/-- Dense 1-based triangular variable index for edge `(i, j)` (`0 ≤ i < j < n`):
    maps the `n*(n-1)/2` unordered pairs bijectively onto `{1, ..., n*(n-1)/2}`. -/
def edgeVar (n i j : Nat) : Nat :=
  (i * (2 * n - 1 - i)) / 2 + (j - i)

private theorem mul_odd_sub_even (n i : Nat) (_hi : i < n) :
    (i * (2 * n - 1 - i)) % 2 = 0 := by
  have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · have : i = 2 * (i / 2) := by omega
    rw [this]
    have hmul : 2 * (i / 2) * (2 * n - 1 - 2 * (i / 2)) =
        2 * ((i / 2) * (2 * n - 1 - 2 * (i / 2))) := by
      rw [Nat.mul_assoc]
    rw [hmul]
    omega
  · have hev : (2 * n - 1 - i) % 2 = 0 := by omega
    have : 2 * n - 1 - i = 2 * ((2 * n - 1 - i) / 2) := by omega
    rw [this]
    have hmul : i * (2 * ((2 * n - 1 - i) / 2)) =
        2 * (i * ((2 * n - 1 - i) / 2)) := by
      rw [Nat.mul_left_comm]
    rw [hmul]
    omega

private theorem two_mul_edgeVar (n i j : Nat) (hij : i < j) (hj : j < n) :
    2 * edgeVar n i j = i * (2 * n - 1 - i) + 2 * (j - i) := by
  unfold edgeVar
  have hev := mul_odd_sub_even n i (by omega)
  omega

private theorem edgeBase_step (n i : Nat) (hi : i + 1 < n) :
    i * (2 * n - 1 - i) + 2 * (n - 1 - i) = (i + 1) * (2 * n - 1 - (i + 1)) := by
  have h1 : 2 * n - 1 - i = (2 * n - 1 - (i + 1)) + 1 := by omega
  rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega

private theorem edgeBase_mono (n : Nat) :
    ∀ a b, a ≤ b → b < n → a * (2 * n - 1 - a) ≤ b * (2 * n - 1 - b) := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases hle : a ≤ m
    · have h1 := ih hle (by omega)
      have h2 := edgeBase_step n m hb
      omega
    · have : a = m + 1 := by omega
      subst this; exact Nat.le_refl _

theorem edgeVar_lt_of_row_lt {n i₁ j₁ i₂ j₂ : Nat}
    (h1 : i₁ < j₁) (hj1 : j₁ < n) (h2 : i₂ < j₂) (hj2 : j₂ < n) (hi : i₁ < i₂) :
    edgeVar n i₁ j₁ < edgeVar n i₂ j₂ := by
  have ht1 := two_mul_edgeVar n i₁ j₁ h1 hj1
  have ht2 := two_mul_edgeVar n i₂ j₂ h2 hj2
  have hstep := edgeBase_step n i₁ (by omega)
  have hmono := edgeBase_mono n (i₁ + 1) i₂ (by omega) (by omega)
  omega

theorem edgeVar_inj {n i₁ j₁ i₂ j₂ : Nat}
    (h1 : i₁ < j₁) (hj1 : j₁ < n) (h2 : i₂ < j₂) (hj2 : j₂ < n)
    (heq : edgeVar n i₁ j₁ = edgeVar n i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  by_cases hlt : i₁ < i₂
  · have := edgeVar_lt_of_row_lt h1 hj1 h2 hj2 hlt
    omega
  · by_cases hgt : i₂ < i₁
    · have := edgeVar_lt_of_row_lt h2 hj2 h1 hj1 hgt
      omega
    · have hi : i₁ = i₂ := by omega
      subst hi
      unfold edgeVar at heq
      omega

/-- Truth assignment induced by an edge 2-coloring `c : Fin n → Fin n → Bool`. -/
def alphaOfEdge (n : Nat) (c : Fin n → Fin n → Bool) (v : Nat) : Bool :=
  (List.range n).any fun i =>
    (List.range n).any fun j =>
      if hi : i < n then
        if hj : j < n then
          decide (i < j) && (edgeVar n i j == v) && c ⟨i, hi⟩ ⟨j, hj⟩
        else false
      else false

theorem alphaOfEdge_edgeVar (n : Nat) (c : Fin n → Fin n → Bool)
    (i j : Fin n) (hij : i.val < j.val) :
    alphaOfEdge n c (edgeVar n i.val j.val) = c i j := by
  cases hc : c i j
  · cases ha : alphaOfEdge n c (edgeVar n i.val j.val)
    · rfl
    · exfalso
      unfold alphaOfEdge at ha
      rw [List.any_eq_true] at ha
      rcases ha with ⟨i', hi'r, ha2⟩
      rw [List.any_eq_true] at ha2
      rcases ha2 with ⟨j', hj'r, hcond⟩
      have hi' : i' < n := List.mem_range.mp hi'r
      have hj' : j' < n := List.mem_range.mp hj'r
      simp only [hi', hj', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hlt', hev⟩, hct⟩
      have ⟨hieq, hjeq⟩ := edgeVar_inj hlt' hj' hij j.isLt hev
      have hiFin : (⟨i', hi'⟩ : Fin n) = i := Fin.ext hieq
      have hjFin : (⟨j', hj'⟩ : Fin n) = j := Fin.ext hjeq
      rw [hiFin, hjFin, hc] at hct
      cases hct
  · unfold alphaOfEdge
    rw [List.any_eq_true]
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    rw [List.any_eq_true]
    refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    simp only [i.isLt, j.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true,
      and_true]
    exact ⟨hij, hc⟩

/-- Red-`K_3` forbidding clauses for `K_n` (matching `gen_lrat_comb.cpp`). -/
def ramsey34RedClauses (n : Nat) : List DimacsClause :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if i < j then
        (List.range n).flatMap fun k =>
          if j < k then
            [[negLit (edgeVar n i j), negLit (edgeVar n i k), negLit (edgeVar n j k)]]
          else []
      else []

/-- Blue-`K_4` forbidding clauses for `K_n` (matching `gen_lrat_comb.cpp`). -/
def ramsey34BlueClauses (n : Nat) : List DimacsClause :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      if a < b then
        (List.range n).flatMap fun d =>
          if b < d then
            (List.range n).flatMap fun e =>
              if d < e then
                [[posLit (edgeVar n a b), posLit (edgeVar n a d), posLit (edgeVar n a e),
                  posLit (edgeVar n b d), posLit (edgeVar n b e), posLit (edgeVar n d e)]]
              else []
          else []
      else []

/-- Exact DIMACS CNF encoding of Ramsey `R(3, 4)` on `K_n`. -/
def ramsey34Cnf (n : Nat) : DimacsCnf :=
  indexClauses (ramsey34RedClauses n ++ ramsey34BlueClauses n)

theorem ramsey34_coloring_satisfies_cnf (n : Nat) (c : Fin n → Fin n → Bool)
    (havoid : EdgeColoringAvoids34 n c) :
    DimacsCnf.eval (alphaOfEdge n c) (ramsey34Cnf n) = true := by
  rw [ramsey34Cnf, indexClauses_eval]
  intro cl hcl
  rcases List.mem_append.mp hcl with hred | hblue
  · unfold ramsey34RedClauses at hred
    rw [List.mem_flatMap] at hred; rcases hred with ⟨i, hi, hred⟩
    rw [List.mem_flatMap] at hred; rcases hred with ⟨j, hj, hred⟩
    split at hred
    · rename_i hij
      rw [List.mem_flatMap] at hred; rcases hred with ⟨k, hk, hred⟩
      split at hred
      · rename_i hjk
        simp only [List.mem_singleton] at hred
        subst hred
        have hi' : i < n := List.mem_range.mp hi
        have hj' : j < n := List.mem_range.mp hj
        have hk' : k < n := List.mem_range.mp hk
        let fi : Fin n := ⟨i, hi'⟩
        let fj : Fin n := ⟨j, hj'⟩
        let fk : Fin n := ⟨k, hk'⟩
        have h1 := alphaOfEdge_edgeVar n c fi fj hij
        have h2 := alphaOfEdge_edgeVar n c fi fk (Nat.lt_trans hij hjk)
        have h3 := alphaOfEdge_edgeVar n c fj fk hjk
        dsimp only [fi, fj, fk] at h1 h2 h3
        cases hc1 : c fi fj
        · simp [DimacsClause.eval, negLit, DimacsLit.eval, h1, fi, fj] at hc1 ⊢; exact Or.inl hc1
        · cases hc2 : c fi fk
          · simp [DimacsClause.eval, negLit, DimacsLit.eval, h2, fi, fk] at hc2 ⊢; exact Or.inr (Or.inl hc2)
          · cases hc3 : c fj fk
            · simp [DimacsClause.eval, negLit, DimacsLit.eval, h3, fj, fk] at hc3 ⊢; exact Or.inr (Or.inr hc3)
            · exact (havoid.1 ⟨fi, fj, fk, hij, hjk, hc1, hc2, hc3⟩).elim
      · simp at hred
    · simp at hred
  · unfold ramsey34BlueClauses at hblue
    rw [List.mem_flatMap] at hblue; rcases hblue with ⟨a, ha, hblue⟩
    rw [List.mem_flatMap] at hblue; rcases hblue with ⟨b, hb, hblue⟩
    split at hblue
    · rename_i hab
      rw [List.mem_flatMap] at hblue; rcases hblue with ⟨d, hd, hblue⟩
      split at hblue
      · rename_i hbd
        rw [List.mem_flatMap] at hblue; rcases hblue with ⟨e, he, hblue⟩
        split at hblue
        · rename_i hde
          simp only [List.mem_singleton] at hblue
          subst hblue
          let fa : Fin n := ⟨a, List.mem_range.mp ha⟩
          let fb : Fin n := ⟨b, List.mem_range.mp hb⟩
          let fd : Fin n := ⟨d, List.mem_range.mp hd⟩
          let fe : Fin n := ⟨e, List.mem_range.mp he⟩
          have h1 := alphaOfEdge_edgeVar n c fa fb hab
          have h2 := alphaOfEdge_edgeVar n c fa fd (Nat.lt_trans hab hbd)
          have h3 := alphaOfEdge_edgeVar n c fa fe (Nat.lt_trans (Nat.lt_trans hab hbd) hde)
          have h4 := alphaOfEdge_edgeVar n c fb fd hbd
          have h5 := alphaOfEdge_edgeVar n c fb fe (Nat.lt_trans hbd hde)
          have h6 := alphaOfEdge_edgeVar n c fd fe hde
          dsimp only [fa, fb, fd, fe] at h1 h2 h3 h4 h5 h6
          cases hc1 : c fa fb
          · cases hc2 : c fa fd
            · cases hc3 : c fa fe
              · cases hc4 : c fb fd
                · cases hc5 : c fb fe
                  · cases hc6 : c fd fe
                    · exact (havoid.2 ⟨fa, fb, fd, fe, hab, hbd, hde, hc1, hc2, hc3, hc4, hc5, hc6⟩).elim
                    · dsimp only [fd, fe] at hc6; simp [DimacsClause.eval, posLit, DimacsLit.eval, h6, hc6]
                  · dsimp only [fb, fe] at hc5; simp [DimacsClause.eval, posLit, DimacsLit.eval, h5, hc5]
                · dsimp only [fb, fd] at hc4; simp [DimacsClause.eval, posLit, DimacsLit.eval, h4, hc4]
              · dsimp only [fa, fe] at hc3; simp [DimacsClause.eval, posLit, DimacsLit.eval, h3, hc3]
            · dsimp only [fa, fd] at hc2; simp [DimacsClause.eval, posLit, DimacsLit.eval, h2, hc2]
          · dsimp only [fa, fb] at hc1; simp [DimacsClause.eval, posLit, DimacsLit.eval, h1, hc1]
        · simp at hblue
      · simp at hblue
    · simp at hblue

/-- **Ramsey Soundness Theorem (`ramsey34_unsat_implies_bound`):**
    If `ramsey34Cnf n` is unsatisfiable, then every 2-coloring of `K_n` has a red `K_3` or blue `K_4`. -/
theorem ramsey34_unsat_implies_bound (n : Nat) (hunsat : Unsatisfiable (ramsey34Cnf n)) :
    ∀ c : Fin n → Fin n → Bool, HasRedK3 n c ∨ HasBlueK4 n c := by
  intro c
  apply Classical.byContradiction
  intro hnot
  have havoid : EdgeColoringAvoids34 n c :=
    ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hsat := ramsey34_coloring_satisfies_cnf n c havoid
  have hfalse := hunsat (alphaOfEdge n c)
  rw [hsat] at hfalse
  cases hfalse

/-- **LRAT-Bridged Ramsey Upper Bound (`R(3, 4) ≤ 9`):**
    Any LRAT refutation accepted by `checkLratFast` on `ramsey34Cnf 9` proves `R(3, 4) ≤ 9`. -/
theorem ramsey34_lrat_implies_le_9 {proof : LratProof}
    (hchk : checkLratFast (ramsey34Cnf 9) proof = true) :
    ∀ c : Fin 9 → Fin 9 → Bool, HasRedK3 9 c ∨ HasBlueK4 9 c :=
  ramsey34_unsat_implies_bound 9 (checkLratFast_sound hchk)

/-- Decidable symmetry checker for an edge 2-coloring of `K_n`. -/
def checkSym (n : Nat) (c : Fin n → Fin n → Bool) : Bool :=
  allRange n fun i => allRange n fun j =>
    if hi : i < n then
      if hj : j < n then c ⟨i, hi⟩ ⟨j, hj⟩ == c ⟨j, hj⟩ ⟨i, hi⟩
      else true
    else true

theorem checkSym_sound {n : Nat} {c : Fin n → Fin n → Bool}
    (h : checkSym n c = true) : IsSymmetric n c := by
  intro i j
  have h1 := allRange_eq_true.mp (allRange_eq_true.mp h i.val i.isLt) j.val j.isLt
  simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta, beq_iff_eq] at h1
  exact h1

/-- Decidable red-`K_3` avoidance checker. -/
def checkNoRedK3 (n : Nat) (c : Fin n → Fin n → Bool) : Bool :=
  allRange n fun i => allRange n fun j => allRange n fun k =>
    if hi : i < n then
      if hj : j < n then
        if hk : k < n then
          if i < j ∧ j < k then
            !(c ⟨i, hi⟩ ⟨j, hj⟩ && c ⟨i, hi⟩ ⟨k, hk⟩ && c ⟨j, hj⟩ ⟨k, hk⟩)
          else true
        else true
      else true
    else true

theorem checkNoRedK3_sound {n : Nat} {c : Fin n → Fin n → Bool}
    (h : checkNoRedK3 n c = true) : ¬ HasRedK3 n c := by
  rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
  have hchk :=
    allRange_eq_true.mp
      (allRange_eq_true.mp (allRange_eq_true.mp h i.val i.isLt) j.val j.isLt)
      k.val k.isLt
  simp only [i.isLt, j.isLt, k.isLt, hij, hjk, and_self, ↓reduceDIte, ↓reduceIte,
    Fin.eta, h1, h2, h3, Bool.and_true, Bool.not_true] at hchk
  cases hchk

/-- Decidable blue-`K_4` avoidance checker. -/
def checkNoBlueK4 (n : Nat) (c : Fin n → Fin n → Bool) : Bool :=
  allRange n fun a => allRange n fun b => allRange n fun d => allRange n fun e =>
    if ha : a < n then
      if hb : b < n then
        if hd : d < n then
          if he : e < n then
            if a < b ∧ b < d ∧ d < e then
              c ⟨a, ha⟩ ⟨b, hb⟩ || c ⟨a, ha⟩ ⟨d, hd⟩ || c ⟨a, ha⟩ ⟨e, he⟩ ||
              c ⟨b, hb⟩ ⟨d, hd⟩ || c ⟨b, hb⟩ ⟨e, he⟩ || c ⟨d, hd⟩ ⟨e, he⟩
            else true
          else true
        else true
      else true
    else true

theorem checkNoBlueK4_sound {n : Nat} {c : Fin n → Fin n → Bool}
    (h : checkNoBlueK4 n c = true) : ¬ HasBlueK4 n c := by
  rintro ⟨a, b, d, e, hab, hbd, hde, h1, h2, h3, h4, h5, h6⟩
  have hchk :=
    allRange_eq_true.mp
      (allRange_eq_true.mp
        (allRange_eq_true.mp (allRange_eq_true.mp h a.val a.isLt) b.val b.isLt)
        d.val d.isLt)
      e.val e.isLt
  simp only [a.isLt, b.isLt, d.isLt, e.isLt, hab, hbd, hde, and_self, ↓reduceDIte, ↓reduceIte,
    Fin.eta, h1, h2, h3, h4, h5, h6, Bool.or_false] at hchk
  cases hchk

/-- Explicit circulant 2-coloring of `K_8` (red on cyclic distances `{1, 4}`, blue on `{2, 3}`). -/
def r34Witness8 (i j : Fin 8) : Bool :=
  let diff := (i.val + 8 - j.val) % 8
  diff == 1 || diff == 4 || diff == 7

theorem r34Witness8_sym_ok : checkSym 8 r34Witness8 = true := rfl
theorem r34Witness8_no_red_k3_ok : checkNoRedK3 8 r34Witness8 = true := rfl
theorem r34Witness8_no_blue_k4_ok : checkNoBlueK4 8 r34Witness8 = true := rfl

/-- **Pure-Kernel Ramsey Lower Bound (`R(3, 4) > 8`):**
    Verified by `rfl` on the explicit symmetric circulant coloring `r34Witness8`. -/
theorem ramsey34_gt_8 :
    ∃ c : Fin 8 → Fin 8 → Bool, IsSymmetric 8 c ∧ EdgeColoringAvoids34 8 c :=
  ⟨r34Witness8, checkSym_sound r34Witness8_sym_ok,
    checkNoRedK3_sound r34Witness8_no_red_k3_ok,
    checkNoBlueK4_sound r34Witness8_no_blue_k4_ok⟩

/-! ============================================================================
    SECTION 3: Shared 3-Coloring Encoding Infrastructure (Schur & Van der Waerden)
    ============================================================================ -/

/-- Variable ID for "element `i` (`0 ≤ i < n`, representing `i + 1`) has color `c ∈ {0,1,2}`":
    maps `(i, c)` bijectively onto `{1, ..., 3 * n}`. -/
@[inline] def color3Var (i c : Nat) : Nat :=
  3 * i + c + 1

/-- Truth assignment induced by a 3-coloring `col : Fin n → Fin 3`. -/
def alphaOfColor3 (n : Nat) (col : Fin n → Fin 3) (v : Nat) : Bool :=
  if hv : 1 ≤ v ∧ (v - 1) / 3 < n then
    (col ⟨(v - 1) / 3, hv.2⟩).val == (v - 1) % 3
  else false

theorem alphaOfColor3_var (n : Nat) (col : Fin n → Fin 3) (i : Fin n) (c : Nat) (hc : c < 3) :
    alphaOfColor3 n col (color3Var i.val c) = ((col i).val == c) := by
  unfold alphaOfColor3 color3Var
  have hge : 1 ≤ 3 * i.val + c + 1 := by omega
  have hdiv : (3 * i.val + c + 1 - 1) / 3 = i.val := by omega
  have hmod : (3 * i.val + c + 1 - 1) % 3 = c := by omega
  have hlt : (3 * i.val + c + 1 - 1) / 3 < n := by rw [hdiv]; exact i.isLt
  have hv : 1 ≤ 3 * i.val + c + 1 ∧ (3 * i.val + c + 1 - 1) / 3 < n := ⟨hge, hlt⟩
  rw [dite_eq_left hv]
  simp only [hmod]
  have hfin : (⟨(3 * i.val + c + 1 - 1) / 3, hlt⟩ : Fin n) = i := Fin.ext hdiv
  rw [hfin]

/-- At-least-one-color clauses for `0 ≤ i < n`. -/
def color3AloClauses (n : Nat) : List DimacsClause :=
  (List.range n).map fun i =>
    [posLit (color3Var i 0), posLit (color3Var i 1), posLit (color3Var i 2)]

/-- At-most-one-color clauses for `0 ≤ i < n`. -/
def color3AmoClauses (n : Nat) : List DimacsClause :=
  (List.range n).flatMap fun i =>
    [[negLit (color3Var i 0), negLit (color3Var i 1)],
     [negLit (color3Var i 0), negLit (color3Var i 2)],
     [negLit (color3Var i 1), negLit (color3Var i 2)]]

theorem color3Alo_eval (n : Nat) (col : Fin n → Fin 3) :
    ∀ cl ∈ color3AloClauses n, DimacsClause.eval (alphaOfColor3 n col) cl = true := by
  intro cl hcl
  unfold color3AloClauses at hcl
  rw [List.mem_map] at hcl
  rcases hcl with ⟨i, hi, rfl⟩
  let fi : Fin n := ⟨i, List.mem_range.mp hi⟩
  have hlt3 : (col fi).val < 3 := (col fi).isLt
  match hcv : (col fi).val with
  | 0 =>
    have h0 := alphaOfColor3_var n col fi 0 (by omega)
    dsimp only [fi] at h0 hcv
    simp [DimacsClause.eval, posLit, DimacsLit.eval, h0, hcv]
  | 1 =>
    have h1 := alphaOfColor3_var n col fi 1 (by omega)
    dsimp only [fi] at h1 hcv
    simp [DimacsClause.eval, posLit, DimacsLit.eval, h1, hcv]
  | 2 =>
    have h2 := alphaOfColor3_var n col fi 2 (by omega)
    dsimp only [fi] at h2 hcv
    simp [DimacsClause.eval, posLit, DimacsLit.eval, h2, hcv]
  | k + 3 => omega

theorem color3Amo_eval (n : Nat) (col : Fin n → Fin 3) :
    ∀ cl ∈ color3AmoClauses n, DimacsClause.eval (alphaOfColor3 n col) cl = true := by
  intro cl hcl
  unfold color3AmoClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨i, hi, hmem⟩
  let fi : Fin n := ⟨i, List.mem_range.mp hi⟩
  have h0 := alphaOfColor3_var n col fi 0 (by omega)
  have h1 := alphaOfColor3_var n col fi 1 (by omega)
  have h2 := alphaOfColor3_var n col fi 2 (by omega)
  dsimp only [fi] at h0 h1 h2
  have hlt3 : (col fi).val < 3 := (col fi).isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · match hcv : (col fi).val with
    | 0 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h1, hcv]
    | 1 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h0, hcv]
    | 2 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h0, hcv]
    | k + 3 => omega
  · match hcv : (col fi).val with
    | 0 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h2, hcv]
    | 1 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h0, hcv]
    | 2 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h0, hcv]
    | k + 3 => omega
  · match hcv : (col fi).val with
    | 0 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h1, hcv]
    | 1 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h2, hcv]
    | 2 => dsimp only [fi] at hcv; simp [DimacsClause.eval, negLit, DimacsLit.eval, h1, hcv]
    | k + 3 => omega

/-! ============================================================================
    SECTION 4: Classical Schur Number `S(3) = 13`
    ============================================================================ -/

/-- A 3-coloring `col : Fin n → Fin 3` of `{1, ..., n}` (index `i` denotes `i + 1`)
    contains a monochromatic Schur triple `x + y = z` (`1 ≤ x ≤ y`, `z ≤ n`). -/
def HasMonoSchur (n : Nat) (col : Fin n → Fin 3) : Prop :=
  ∃ x y z : Fin n, x.val ≤ y.val ∧ (x.val + 1) + (y.val + 1) = z.val + 1 ∧
    col x = col y ∧ col y = col z

/-- Sum-free predicate: `col` has no monochromatic `x + y = z` in `{1, ..., n}`. -/
def IsSumFree3 (n : Nat) (col : Fin n → Fin 3) : Prop :=
  ¬ HasMonoSchur n col

/-- Sum-free triple forbidding clauses for `{1, ..., n}` (matching `gen_lrat_comb.cpp`). -/
def schurTripleClauses (n : Nat) : List DimacsClause :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if i ≤ j ∧ i + j + 1 < n then
        let k := i + j + 1
        (List.range 3).map fun c =>
          if i == j then
            [negLit (color3Var i c), negLit (color3Var k c)]
          else
            [negLit (color3Var i c), negLit (color3Var j c), negLit (color3Var k c)]
      else []

/-- Exact DIMACS CNF encoding of classical Schur `S(3)` on `{1, ..., n}`. -/
def schur3Cnf (n : Nat) : DimacsCnf :=
  indexClauses (color3AloClauses n ++ color3AmoClauses n ++ schurTripleClauses n)

theorem schur3_coloring_satisfies_cnf (n : Nat) (col : Fin n → Fin 3)
    (hsf : IsSumFree3 n col) :
    DimacsCnf.eval (alphaOfColor3 n col) (schur3Cnf n) = true := by
  rw [schur3Cnf, indexClauses_eval]
  intro cl hcl
  rcases List.mem_append.mp hcl with halo_amo | htrip
  · rcases List.mem_append.mp halo_amo with halo | hamo
    · exact color3Alo_eval n col cl halo
    · exact color3Amo_eval n col cl hamo
  · unfold schurTripleClauses at htrip
    rw [List.mem_flatMap] at htrip; rcases htrip with ⟨i, hi, htrip⟩
    rw [List.mem_flatMap] at htrip; rcases htrip with ⟨j, hj, htrip⟩
    split at htrip
    · rename_i hcond
      rcases hcond with ⟨hij, hklt⟩
      rw [List.mem_map] at htrip
      rcases htrip with ⟨c, hc, rfl⟩
      have hc3 : c < 3 := List.mem_range.mp hc
      let fi : Fin n := ⟨i, List.mem_range.mp hi⟩
      let fj : Fin n := ⟨j, List.mem_range.mp hj⟩
      let fk : Fin n := ⟨i + j + 1, hklt⟩
      have hi_ev := alphaOfColor3_var n col fi c hc3
      have hj_ev := alphaOfColor3_var n col fj c hc3
      have hk_ev := alphaOfColor3_var n col fk c hc3
      dsimp only [fi, fj, fk] at hi_ev hj_ev hk_ev
      by_cases heq : i = j
      · have hbeq : (i == j) = true := beq_iff_eq.mpr heq
        simp only [hbeq, ↓reduceIte]
        cases hci : ((col fi).val == c)
        · dsimp only [fi] at hci; simp [DimacsClause.eval, negLit, DimacsLit.eval, hi_ev, hci]
        · cases hck : ((col fk).val == c)
          · dsimp only [fk] at hck; simp [DimacsClause.eval, negLit, DimacsLit.eval, hk_ev, hck]
          · exfalso
            have h1 : (col fi).val = c := beq_iff_eq.mp hci
            have h2 : (col fk).val = c := beq_iff_eq.mp hck
            have hfi_fj : fi = fj := Fin.ext heq
            have hce1 : col fi = col fj := by rw [hfi_fj]
            have hce2 : col fj = col fk := Fin.ext (by rw [← hfi_fj, h1, h2])
            exact hsf ⟨fi, fj, fk, hij, by dsimp [fi, fj, fk]; omega, hce1, hce2⟩
      · have hbeq : (i == j) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hci : ((col fi).val == c)
        · dsimp only [fi] at hci; simp [DimacsClause.eval, negLit, DimacsLit.eval, hi_ev, hci]
        · cases hcj : ((col fj).val == c)
          · dsimp only [fj] at hcj; simp [DimacsClause.eval, negLit, DimacsLit.eval, hj_ev, hcj]
          · cases hck : ((col fk).val == c)
            · dsimp only [fk] at hck; simp [DimacsClause.eval, negLit, DimacsLit.eval, hk_ev, hck]
            · exfalso
              have h1 : (col fi).val = c := beq_iff_eq.mp hci
              have h2 : (col fj).val = c := beq_iff_eq.mp hcj
              have h3 : (col fk).val = c := beq_iff_eq.mp hck
              exact hsf ⟨fi, fj, fk, hij, by dsimp [fi, fj, fk]; omega,
                Fin.ext (h1.trans h2.symm), Fin.ext (h2.trans h3.symm)⟩
    · simp at htrip

/-- **Schur Soundness Theorem (`schur3_unsat_implies_bound`):**
    If `schur3Cnf n` is unsatisfiable, every 3-coloring of `{1, ..., n}` has a monochromatic `x + y = z`. -/
theorem schur3_unsat_implies_bound (n : Nat) (hunsat : Unsatisfiable (schur3Cnf n)) :
    ∀ col : Fin n → Fin 3, HasMonoSchur n col := by
  intro col
  apply Classical.byContradiction
  intro hsf
  have hsat := schur3_coloring_satisfies_cnf n col hsf
  have hfalse := hunsat (alphaOfColor3 n col)
  rw [hsat] at hfalse
  cases hfalse

/-- **LRAT-Bridged Schur Upper Bound (`S(3) ≤ 13`):**
    Any LRAT refutation accepted by `checkLratFast` on `schur3Cnf 14` proves every 3-coloring
    of `{1, ..., 14}` has a monochromatic Schur triple (`S(3) ≤ 13`). -/
theorem schur3_lrat_implies_le_13 {proof : LratProof}
    (hchk : checkLratFast (schur3Cnf 14) proof = true) :
    ∀ col : Fin 14 → Fin 3, HasMonoSchur 14 col :=
  schur3_unsat_implies_bound 14 (checkLratFast_sound hchk)

/-- Decidable sum-free checker for 3-colorings of `{1, ..., n}`. -/
def checkSumFree3 (n : Nat) (col : Fin n → Fin 3) : Bool :=
  allRange n fun i => allRange n fun j =>
    if hi : i < n then
      if hj : j < n then
        if hk : i + j + 1 < n then
          if i ≤ j then
            !((col ⟨i, hi⟩ == col ⟨j, hj⟩) && (col ⟨j, hj⟩ == col ⟨i + j + 1, hk⟩))
          else true
        else true
      else true
    else true

theorem checkSumFree3_sound {n : Nat} {col : Fin n → Fin 3}
    (h : checkSumFree3 n col = true) : IsSumFree3 n col := by
  rintro ⟨x, y, z, hxy, hsum, hc1, hc2⟩
  have hzeq : x.val + y.val + 1 = z.val := by omega
  have hk : x.val + y.val + 1 < n := by rw [hzeq]; exact z.isLt
  have hchk := allRange_eq_true.mp (allRange_eq_true.mp h x.val x.isLt) y.val y.isLt
  have hzfin : (⟨x.val + y.val + 1, hk⟩ : Fin n) = z := Fin.ext hzeq
  simp only [x.isLt, y.isLt, hk, hxy, ↓reduceDIte, ↓reduceIte, Fin.eta, hzfin, hc1, hc2,
    beq_self_eq_true, Bool.and_true, Bool.not_true] at hchk
  cases hchk

/-- Explicit classical sum-free 3-coloring of `{1..13}`:
    color 0 = `{1, 4, 10, 13}`, color 1 = `{2, 3, 11, 12}`, color 2 = `{5, 6, 7, 8, 9}`. -/
def s3Witness13 (i : Fin 13) : Fin 3 :=
  match i.val with
  | 0 | 3 | 9 | 12 => ⟨0, by decide⟩
  | 1 | 2 | 10 | 11 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

theorem s3Witness13_ok : checkSumFree3 13 s3Witness13 = true := rfl

/-- **Pure-Kernel Schur Lower Bound (`S(3) ≥ 13`):**
    Verified by `rfl` on the explicit sum-free 3-coloring `s3Witness13` of `{1..13}`. -/
theorem schur3_ge_13 : ∃ col : Fin 13 → Fin 3, IsSumFree3 13 col :=
  ⟨s3Witness13, checkSumFree3_sound s3Witness13_ok⟩

/-! ============================================================================
    SECTION 5: Van der Waerden Number `W(3, 3) = W(3; 3) = 27` (3 Colors, 3-AP)
    ============================================================================ -/

/-- A 3-coloring `col : Fin n → Fin 3` of `{1, ..., n}` contains a monochromatic 3-term
    arithmetic progression `(a, a + d, a + 2d)` with `d > 0` and `a + 2d < n`. -/
def HasMonoAP3 (n : Nat) (col : Fin n → Fin 3) : Prop :=
  ∃ (a d : Nat) (h1 : a < n) (h2 : a + d < n) (h3 : a + 2 * d < n),
    0 < d ∧ col ⟨a, h1⟩ = col ⟨a + d, h2⟩ ∧ col ⟨a + d, h2⟩ = col ⟨a + 2 * d, h3⟩

/-- 3-AP-free predicate on 3-colorings of `{1, ..., n}`. -/
def IsAP3Free3 (n : Nat) (col : Fin n → Fin 3) : Prop :=
  ¬ HasMonoAP3 n col

/-- 3-AP forbidding clauses for 3-colorings of `{1, ..., n}` (matching `gen_lrat_comb.cpp`). -/
def vdwApClauses (n : Nat) : List DimacsClause :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun d =>
      if 0 < d ∧ a + 2 * d < n then
        (List.range 3).map fun c =>
          [negLit (color3Var a c), negLit (color3Var (a + d) c), negLit (color3Var (a + 2 * d) c)]
      else []

/-- Exact DIMACS CNF encoding of Van der Waerden `W(3, 3) = W(3; 3)` on `{1, ..., n}`. -/
def vdw33Cnf (n : Nat) : DimacsCnf :=
  indexClauses (color3AloClauses n ++ color3AmoClauses n ++ vdwApClauses n)

theorem vdw33_coloring_satisfies_cnf (n : Nat) (col : Fin n → Fin 3)
    (hfree : IsAP3Free3 n col) :
    DimacsCnf.eval (alphaOfColor3 n col) (vdw33Cnf n) = true := by
  rw [vdw33Cnf, indexClauses_eval]
  intro cl hcl
  rcases List.mem_append.mp hcl with halo_amo | hap
  · rcases List.mem_append.mp halo_amo with halo | hamo
    · exact color3Alo_eval n col cl halo
    · exact color3Amo_eval n col cl hamo
  · unfold vdwApClauses at hap
    rw [List.mem_flatMap] at hap; rcases hap with ⟨a, ha, hap⟩
    rw [List.mem_flatMap] at hap; rcases hap with ⟨d, _, hap⟩
    split at hap
    · rename_i hcond
      rcases hcond with ⟨hdpos, h3lt⟩
      rw [List.mem_map] at hap
      rcases hap with ⟨c, hc, rfl⟩
      have hc3 : c < 3 := List.mem_range.mp hc
      have h1lt : a < n := List.mem_range.mp ha
      have h2lt : a + d < n := by omega
      let f1 : Fin n := ⟨a, h1lt⟩
      let f2 : Fin n := ⟨a + d, h2lt⟩
      let f3 : Fin n := ⟨a + 2 * d, h3lt⟩
      have ev1 := alphaOfColor3_var n col f1 c hc3
      have ev2 := alphaOfColor3_var n col f2 c hc3
      have ev3 := alphaOfColor3_var n col f3 c hc3
      dsimp only [f1, f2, f3] at ev1 ev2 ev3
      cases hc1 : ((col f1).val == c)
      · dsimp only [f1] at hc1; simp [DimacsClause.eval, negLit, DimacsLit.eval, ev1, hc1]
      · cases hc2 : ((col f2).val == c)
        · dsimp only [f2] at hc2; simp [DimacsClause.eval, negLit, DimacsLit.eval, ev2, hc2]
        · cases hc3' : ((col f3).val == c)
          · dsimp only [f3] at hc3'; simp [DimacsClause.eval, negLit, DimacsLit.eval, ev3, hc3']
          · exfalso
            have e1 : (col f1).val = c := beq_iff_eq.mp hc1
            have e2 : (col f2).val = c := beq_iff_eq.mp hc2
            have e3 : (col f3).val = c := beq_iff_eq.mp hc3'
            exact hfree ⟨a, d, h1lt, h2lt, h3lt, hdpos,
              Fin.ext (e1.trans e2.symm), Fin.ext (e2.trans e3.symm)⟩
    · simp at hap

/-- **Van der Waerden Soundness Theorem (`vdw33_unsat_implies_bound`):**
    If `vdw33Cnf n` is unsatisfiable, every 3-coloring of `{1, ..., n}` contains a monochromatic 3-AP. -/
theorem vdw33_unsat_implies_bound (n : Nat) (hunsat : Unsatisfiable (vdw33Cnf n)) :
    ∀ col : Fin n → Fin 3, HasMonoAP3 n col := by
  intro col
  apply Classical.byContradiction
  intro hfree
  have hsat := vdw33_coloring_satisfies_cnf n col hfree
  have hfalse := hunsat (alphaOfColor3 n col)
  rw [hsat] at hfalse
  cases hfalse

/-- **LRAT-Bridged Van der Waerden Upper Bound (`W(3, 3) ≤ 27`):**
    Any LRAT refutation accepted by `checkLratFast` on `vdw33Cnf 27` proves `W(3, 3) ≤ 27`. -/
theorem vdw33_lrat_implies_le_27 {proof : LratProof}
    (hchk : checkLratFast (vdw33Cnf 27) proof = true) :
    ∀ col : Fin 27 → Fin 3, HasMonoAP3 27 col :=
  vdw33_unsat_implies_bound 27 (checkLratFast_sound hchk)

/-- Decidable 3-AP-free checker for 3-colorings of `{1, ..., n}`. -/
def checkAP3Free3 (n : Nat) (col : Fin n → Fin 3) : Bool :=
  allRange n fun a => allRange n fun d =>
    if h1 : a < n then
      if h2 : a + d < n then
        if h3 : a + 2 * d < n then
          if 0 < d then
            !((col ⟨a, h1⟩ == col ⟨a + d, h2⟩) && (col ⟨a + d, h2⟩ == col ⟨a + 2 * d, h3⟩))
          else true
        else true
      else true
    else true

theorem checkAP3Free3_sound {n : Nat} {col : Fin n → Fin 3}
    (h : checkAP3Free3 n col = true) : IsAP3Free3 n col := by
  rintro ⟨a, d, h1, h2, h3, hdpos, hc1, hc2⟩
  have hdlt : d < n := by omega
  have hchk := allRange_eq_true.mp (allRange_eq_true.mp h a h1) d hdlt
  simp only [h1, h2, h3, hdpos, ↓reduceDIte, ↓reduceIte, hc1, hc2,
    beq_self_eq_true, Bool.and_true, Bool.not_true] at hchk
  cases hchk

/-- Explicit 3-AP-free 3-coloring of `{1..26}` witnessing `W(3, 3) > 26`:
    `[2, 2, 0, 0, 2, 2, 0, 1, 0, 1, 1, 2, 1, 2, 2, 0, 2, 0, 0, 1, 2, 1, 1, 0, 1, 0]`. -/
def w33Witness26 (i : Fin 26) : Fin 3 :=
  match i.val with
  | 2 | 3 | 6 | 8 | 15 | 17 | 18 | 23 | 25 => ⟨0, by decide⟩
  | 7 | 9 | 10 | 12 | 19 | 21 | 22 | 24 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

theorem w33Witness26_ok : checkAP3Free3 26 w33Witness26 = true := rfl

/-- **Pure-Kernel Van der Waerden Lower Bound (`W(3, 3) > 26`):**
    Verified by `rfl` on the explicit 3-AP-free 3-coloring `w33Witness26` of `{1..26}`. -/
theorem vdw33_gt_26 : ∃ col : Fin 26 → Fin 3, IsAP3Free3 26 col :=
  ⟨w33Witness26, checkAP3Free3_sound w33Witness26_ok⟩

/-! ============================================================================
    SECTION 6: Exact CNF Clause & Variable Count Certificates (Kernel `rfl`)
    ============================================================================ -/

set_option maxRecDepth 65536 in
theorem ramsey34Cnf_9_bounds : scanCnfBounds 0 0 (ramsey34Cnf 9) = (210, 36) := rfl
set_option maxRecDepth 65536 in
theorem schur3Cnf_14_bounds : scanCnfBounds 0 0 (schur3Cnf 14) = (203, 42) := rfl
set_option maxRecDepth 65536 in
theorem vdw33Cnf_27_bounds : scanCnfBounds 0 0 (vdw33Cnf 27) = (615, 81) := rfl

end OodLratComb
