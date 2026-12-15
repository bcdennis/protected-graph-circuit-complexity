/-
  AigSatBridge.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO Mathlib, 0 sorry, 0 admit, 0 native_decide, 0 axiom).

  Implements and proves:
  1. Fast O(1) Array-backed RUP/LRAT proof checker (`checkLratFast`, `checkLratFast_sound`)
     plus kernel-checked (`rfl`) positive and negative (forged-proof) self-tests.
  2. Exact straight-line `s`-gate AIG DAG SAT encoding (`aigSatEncoding`, `aigSatEncodingG0`,
     `aigSatEncodingG0G1`) with closed-form variable IDs and clause order matching
     `solve_aig_npn4.cpp` clause-for-clause, including all five soundness-proved symmetry
     breakers (fanout >= 1, strict colexicographic order, no-`(a, h)` reconvergence,
     non-constant active gates, and optional gate-0 / gate-1 canonicalization).
  3. Pure-kernel DAG canonicalization (`exists_canonical_aig`, `exists_canonical_aig_g0`)
     proving that any well-formed `≤ s`-gate AIG DAG can be transformed without increasing
     gate count into a canonical DAG satisfying every clause of `aigSatEncoding`.
  4. End-to-end lower-bound bridge theorems:
       - `aigSatEncoding_unsat_implies_aigLB`
       - `aig_lrat_certifies_lb`
       - `aig_lrat_g0_certifies_lb`
       - `parity4_aig_lb_9_of_lrat`
       - `aig_lrat_g0_g1_certifies_lb`
-/

import Aig4

namespace OodAigNpn4

/-! ============================================================================
    SECTION 1: DIMACS CNF Semantics & Proven-Sound O(1) Array-Backed LRAT Checker
    ============================================================================ -/

/-- A DIMACS literal: variable index `var : Nat` and polarity `pos : Bool`. -/
structure DimacsLit where
  var : Nat
  pos : Bool
deriving DecidableEq, Repr, Inhabited

/-- Literal negation. -/
@[inline] def DimacsLit.neg (l : DimacsLit) : DimacsLit :=
  { var := l.var, pos := !l.pos }

/-- Construct a `DimacsLit` from a signed nonzero DIMACS integer (`+v` / `-v`). -/
@[inline] def DimacsLit.ofInt (n : Int) : DimacsLit :=
  if n ≥ 0 then ⟨n.toNat, true⟩ else ⟨(-n).toNat, false⟩

/-- Evaluate a literal under truth assignment `α : Nat → Bool`. -/
@[inline] def DimacsLit.eval (α : Nat → Bool) (l : DimacsLit) : Bool :=
  if l.pos then α l.var else !(α l.var)

theorem DimacsLit.eval_neg (α : Nat → Bool) (l : DimacsLit) :
    l.neg.eval α = !(l.eval α) := by
  unfold DimacsLit.neg DimacsLit.eval
  cases l.pos <;> cases α l.var <;> rfl

/-- Dense literal index `2 * var + (if pos then 1 else 0)` for O(1) array lookup. -/
@[inline] def litIdx (l : DimacsLit) : Nat :=
  2 * l.var + (if l.pos then 1 else 0)

theorem litIdx_injective {l₁ l₂ : DimacsLit} (h : litIdx l₁ = litIdx l₂) : l₁ = l₂ := by
  cases l₁ with | mk v₁ p₁ =>
  cases l₂ with | mk v₂ p₂ =>
  unfold litIdx at h
  cases p₁ <;> cases p₂ <;> simp at h <;> first | exact congrArg (DimacsLit.mk · _) (by omega) | omega

/-- A DIMACS clause (disjunction of literals). -/
abbrev DimacsClause := List DimacsLit

/-- Evaluate a clause under assignment `α`. -/
def DimacsClause.eval (α : Nat → Bool) (c : DimacsClause) : Bool :=
  c.any (DimacsLit.eval α)

theorem DimacsClause.eval_iff (α : Nat → Bool) (c : DimacsClause) :
    DimacsClause.eval α c = true ↔ ∃ l ∈ c, l.eval α = true := by
  unfold DimacsClause.eval
  exact List.any_eq_true

theorem DimacsClause.eval_nil (α : Nat → Bool) :
    DimacsClause.eval α [] = false := rfl

/-- An ID-indexed DIMACS CNF formula: list of `(clauseId, clause)` pairs. -/
abbrev DimacsCnf := List (Nat × DimacsClause)

/-- Build a 1-indexed `DimacsCnf` from standard integer clause lists. -/
def ofDimacsInts (clauses : List (List Int)) : DimacsCnf :=
  let rec go (idx : Nat) (acc : DimacsCnf) : List (List Int) → DimacsCnf
    | [] => acc.reverse
    | c :: cs => go (idx + 1) ((idx, c.map DimacsLit.ofInt) :: acc) cs
  go 1 [] clauses

/-- Index a list of `DimacsClause`s starting at clause ID `1`. -/
def indexClauses (clauses : List DimacsClause) : DimacsCnf :=
  let rec go (idx : Nat) (acc : DimacsCnf) : List DimacsClause → DimacsCnf
    | [] => acc.reverse
    | c :: cs => go (idx + 1) ((idx, c) :: acc) cs
  go 1 [] clauses

/-- Evaluate an indexed CNF under assignment `α`. -/
def DimacsCnf.eval (α : Nat → Bool) (cnf : DimacsCnf) : Bool :=
  cnf.all (fun p => DimacsClause.eval α p.2)

theorem DimacsCnf.eval_iff (α : Nat → Bool) (cnf : DimacsCnf) :
    DimacsCnf.eval α cnf = true ↔ ∀ p ∈ cnf, DimacsClause.eval α p.2 = true := by
  unfold DimacsCnf.eval
  exact List.all_eq_true

theorem indexClauses_eval_iff (α : Nat → Bool) (clauses : List DimacsClause) :
    DimacsCnf.eval α (indexClauses clauses) = true ↔
      ∀ cl ∈ clauses, DimacsClause.eval α cl = true := by
  have hgo : ∀ (idx : Nat) (acc : DimacsCnf) (cs : List DimacsClause),
      (∀ p ∈ indexClauses.go idx acc cs, DimacsClause.eval α p.2 = true) ↔
        (∀ p ∈ acc, DimacsClause.eval α p.2 = true) ∧
        (∀ cl ∈ cs, DimacsClause.eval α cl = true) := by
    intro idx acc cs
    induction cs generalizing idx acc with
    | nil =>
      simp only [indexClauses.go, List.mem_reverse, List.not_mem_nil, false_implies, implies_true, and_true]
    | cons c rest ih =>
      simp only [indexClauses.go, ih (idx + 1) ((idx, c) :: acc), List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun p hp => h1 p (Or.inr hp), fun cl hcl => by
          rcases hcl with rfl | hrest
          · exact h1 (idx, cl) (Or.inl rfl)
          · exact h2 cl hrest⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, fun cl hcl => h2 cl (Or.inr hcl)⟩
        rcases hp with rfl | hacc
        · exact h2 c (Or.inl rfl)
        · exact h1 p hacc
  rw [DimacsCnf.eval_iff, indexClauses, hgo 1 [] clauses]
  simp

/-- Satisfiability of a DIMACS CNF. -/
def Satisfiable (cnf : DimacsCnf) : Prop :=
  ∃ α : Nat → Bool, DimacsCnf.eval α cnf = true

/-- Unsatisfiability of a DIMACS CNF. -/
def Unsatisfiable (cnf : DimacsCnf) : Prop :=
  ∀ α : Nat → Bool, DimacsCnf.eval α cnf = false

theorem unsatisfiable_iff_not_satisfiable (cnf : DimacsCnf) :
    Unsatisfiable cnf ↔ ¬ Satisfiable cnf := by
  constructor
  · rintro h ⟨α, hα⟩
    have hf := h α
    rw [hα] at hf; cases hf
  · intro h α
    cases he : DimacsCnf.eval α cnf
    · rfl
    · exact (h ⟨α, he⟩).elim

/-- A single LRAT proof step: RUP clause addition with explicit hint clause IDs, or deletion. -/
inductive LratStep where
  | add (cid : Nat) (clause : DimacsClause) (hints : List Nat)
  | del (ids : List Nat)
deriving DecidableEq, Repr, Inhabited

/-- An LRAT proof is a sequence of addition and deletion steps terminating in the empty clause. -/
abbrev LratProof := List LratStep

inductive ClauseStatus where
  | sat
  | falsified
  | unit (l : DimacsLit)
  | unresolved
deriving DecidableEq, Repr

@[inline] def isMarked (marks : Array Bool) (idx : Nat) : Bool :=
  if h : idx < marks.size then marks[idx] else false

@[inline] def lookupClauseFast (db : Array (Option DimacsClause)) (cid : Nat) :
    Option DimacsClause :=
  if h : cid < db.size then db[cid] else none

def classifyClauseAux (marks : Array Bool) :
    DimacsClause → Option DimacsLit → ClauseStatus
  | [], none => .falsified
  | [], some u => .unit u
  | l :: rest, acc =>
    if isMarked marks (litIdx l) then .sat
    else if isMarked marks (litIdx l.neg) then classifyClauseAux marks rest acc
    else
      match acc with
      | none => classifyClauseAux marks rest (some l)
      | some u =>
        if l == u then classifyClauseAux marks rest (some u)
        else .unresolved

@[inline] def classifyClause (marks : Array Bool) (cl : DimacsClause) : ClauseStatus :=
  classifyClauseAux marks cl none

def markNegClause (marks : Array Bool) (trail : List Nat) :
    DimacsClause → Bool × Array Bool × List Nat
  | [] => (false, marks, trail)
  | l :: rest =>
    let posIdx := litIdx l
    let negIdx := litIdx l.neg
    if isMarked marks posIdx then
      (true, marks, trail)
    else if isMarked marks negIdx then
      markNegClause marks trail rest
    else
      markNegClause (marks.setIfInBounds negIdx true) (negIdx :: trail) rest

def checkHintsFast (db : Array (Option DimacsClause)) (marks : Array Bool)
    (trail : List Nat) : List Nat → Bool × Array Bool × List Nat
  | [] => (false, marks, trail)
  | hid :: rest =>
    match lookupClauseFast db hid with
    | none => (false, marks, trail)
    | some cl =>
      match classifyClause marks cl with
      | .falsified => (true, marks, trail)
      | .sat => checkHintsFast db marks trail rest
      | .unresolved => (false, marks, trail)
      | .unit u =>
        let idx := litIdx u
        checkHintsFast db (marks.setIfInBounds idx true) (idx :: trail) rest

def clearTrail (marks : Array Bool) : List Nat → Array Bool
  | [] => marks
  | idx :: rest => clearTrail (marks.setIfInBounds idx false) rest

def checkRupFast (db : Array (Option DimacsClause)) (marks : Array Bool)
    (cl : DimacsClause) (hints : List Nat) : Bool × Array Bool :=
  let (taut, marks1, trail1) := markNegClause marks [] cl
  if taut then
    (true, clearTrail marks1 trail1)
  else
    let (ok, marks2, trail2) := checkHintsFast db marks1 trail1 hints
    (ok, clearTrail marks2 trail2)

def deleteIdsFast (db : Array (Option DimacsClause)) : List Nat → Array (Option DimacsClause)
  | [] => db
  | cid :: rest => deleteIdsFast (db.setIfInBounds cid none) rest

def loadCnfIntoDb (db : Array (Option DimacsClause)) : DimacsCnf → Array (Option DimacsClause)
  | [] => db
  | (cid, cl) :: rest => loadCnfIntoDb (db.setIfInBounds cid (some cl)) rest

def maxVarClause (acc : Nat) : DimacsClause → Nat
  | [] => acc
  | l :: rest => maxVarClause (Nat.max acc l.var) rest

def scanCnfBounds (maxCid maxVar : Nat) : DimacsCnf → Nat × Nat
  | [] => (maxCid, maxVar)
  | (cid, cl) :: rest => scanCnfBounds (Nat.max maxCid cid) (maxVarClause maxVar cl) rest

def scanProofBounds (maxCid maxVar : Nat) : LratProof → Nat × Nat
  | [] => (maxCid, maxVar)
  | .del _ :: rest => scanProofBounds maxCid maxVar rest
  | .add cid cl _ :: rest => scanProofBounds (Nat.max maxCid cid) (maxVarClause maxVar cl) rest

def checkLratLoopFast (db : Array (Option DimacsClause)) (marks : Array Bool) :
    LratProof → Bool
  | [] => false
  | .del ids :: rest => checkLratLoopFast (deleteIdsFast db ids) marks rest
  | .add cid cl hints :: rest =>
    let (ok, marks') := checkRupFast db marks cl hints
    if ok then
      if cl.isEmpty then true
      else checkLratLoopFast (db.setIfInBounds cid (some cl)) marks' rest
    else false

/-- Top-level O(1) Array-backed computable LRAT/RUP refutation checker. -/
def checkLratFast (cnf : DimacsCnf) (proof : LratProof) : Bool :=
  let (c1, v1) := scanCnfBounds 0 0 cnf
  let (maxCid, maxVar) := scanProofBounds c1 v1 proof
  let db0 := loadCnfIntoDb (Array.replicate (maxCid + 1) none) cnf
  let marks0 := Array.replicate (2 * maxVar + 2) false
  checkLratLoopFast db0 marks0 proof

private def DbSound (α : Nat → Bool) (db : Array (Option DimacsClause)) : Prop :=
  ∀ (cid : Nat) (cl : DimacsClause),
    lookupClauseFast db cid = some cl → DimacsClause.eval α cl = true

private def MarksSound (α : Nat → Bool) (marks : Array Bool) : Prop :=
  ∀ (l : DimacsLit), isMarked marks (litIdx l) = true → l.eval α = true

private def MarksClean (marks : Array Bool) (trail : List Nat) : Prop :=
  ∀ (i : Nat), isMarked marks i = true → i ∈ trail

private def AllFalse (marks : Array Bool) : Prop :=
  ∀ (i : Nat), isMarked marks i = false

private theorem isMarked_setIfInBounds (marks : Array Bool) (idx : Nat) (b : Bool) (i : Nat) :
    isMarked (marks.setIfInBounds idx b) i =
      if i = idx then (if idx < marks.size then b else false)
      else isMarked marks i := by
  unfold isMarked Array.setIfInBounds
  by_cases hidx : idx < marks.size
  · simp only [dite_eq_left, hidx, ite_true, Array.size_set]
    by_cases hi : i < marks.size
    · simp only [dite_eq_left, hi, Array.getElem_set]
      by_cases heq : i = idx
      · subst heq; simp
      · have hne : idx ≠ i := Ne.symm heq
        simp [heq, hne]
    · have hne : i ≠ idx := by omega
      simp [hi, hne]
  · simp only [hidx, ite_false]
    by_cases heq : i = idx
    · subst heq; simp [hidx]
    · simp [heq]

private theorem lookupClauseFast_setIfInBounds (db : Array (Option DimacsClause))
    (cid : Nat) (v : Option DimacsClause) (i : Nat) :
    lookupClauseFast (db.setIfInBounds cid v) i =
      if i = cid then (if cid < db.size then v else none)
      else lookupClauseFast db i := by
  unfold lookupClauseFast Array.setIfInBounds
  by_cases hcid : cid < db.size
  · simp only [dite_eq_left, hcid, ite_true, Array.size_set]
    by_cases hi : i < db.size
    · simp only [dite_eq_left, hi, Array.getElem_set]
      by_cases heq : i = cid
      · subst heq; simp
      · have hne : cid ≠ i := Ne.symm heq
        simp [heq, hne]
    · have hne : i ≠ cid := by omega
      simp [hi, hne]
  · simp only [hcid, ite_false]
    by_cases heq : i = cid
    · subst heq; simp [hcid]
    · simp [heq]

private theorem allFalse_replicate (n : Nat) : AllFalse (Array.replicate n false) := by
  intro i; unfold isMarked; split <;> simp

private theorem allFalse_imp_marksClean {marks : Array Bool} (h : AllFalse marks) :
    MarksClean marks [] := by
  intro i hi; rw [h i] at hi; cases hi

private theorem allFalse_imp_marksSound (α : Nat → Bool) {marks : Array Bool} (h : AllFalse marks) :
    MarksSound α marks := by
  intro l hl; rw [h (litIdx l)] at hl; cases hl

private theorem marksClean_set_true {marks : Array Bool} {trail : List Nat} {idx : Nat}
    (h : MarksClean marks trail) :
    MarksClean (marks.setIfInBounds idx true) (idx :: trail) := by
  intro i hi
  rw [isMarked_setIfInBounds] at hi
  by_cases heq : i = idx
  · subst heq; exact List.mem_cons_self
  · simp only [heq, ite_false] at hi
    exact List.mem_cons_of_mem idx (h i hi)

private theorem clearTrail_allFalse :
    ∀ (trail : List Nat) (marks : Array Bool),
      MarksClean marks trail → AllFalse (clearTrail marks trail)
  | [], marks, h => by
    intro i; simp only [clearTrail]
    cases hb : isMarked marks i
    · rfl
    · exact (List.not_mem_nil (h i hb)).elim
  | idx :: rest, marks, h => by
    apply clearTrail_allFalse rest (marks.setIfInBounds idx false)
    intro i hi
    rw [isMarked_setIfInBounds] at hi
    by_cases heq : i = idx
    · subst heq; simp only [ite_true] at hi
      by_cases hlt : i < marks.size <;> simp [hlt] at hi
    · simp only [heq, ite_false] at hi
      rcases List.mem_cons.mp (h i hi) with rfl | hmem
      · exact (heq rfl).elim
      · exact hmem

private theorem marksSound_set_true {α : Nat → Bool} {marks : Array Bool} {u : DimacsLit}
    (hm : MarksSound α marks) (hu : u.eval α = true) :
    MarksSound α (marks.setIfInBounds (litIdx u) true) := by
  intro l hl
  rw [isMarked_setIfInBounds] at hl
  by_cases heq : litIdx l = litIdx u
  · have hlu : l = u := litIdx_injective heq
    subst hlu; exact hu
  · simp only [heq, ite_false] at hl
    exact hm l hl

private theorem dbSound_replicate (α : Nat → Bool) (n : Nat) :
    DbSound α (Array.replicate n none) := by
  intro cid cl h; unfold lookupClauseFast at h; split at h <;> simp at h

private theorem dbSound_set_some {α : Nat → Bool} {db : Array (Option DimacsClause)}
    {cid : Nat} {cl : DimacsClause}
    (hdb : DbSound α db) (hcl : DimacsClause.eval α cl = true) :
    DbSound α (db.setIfInBounds cid (some cl)) := by
  intro i c h
  rw [lookupClauseFast_setIfInBounds] at h
  by_cases heq : i = cid
  · subst heq; simp only [ite_true] at h
    split at h
    · injection h with h'; subst h'; exact hcl
    · cases h
  · simp only [heq, ite_false] at h
    exact hdb i c h

private theorem dbSound_set_none {α : Nat → Bool} {db : Array (Option DimacsClause)} (cid : Nat)
    (hdb : DbSound α db) :
    DbSound α (db.setIfInBounds cid none) := by
  intro i c h
  rw [lookupClauseFast_setIfInBounds] at h
  by_cases heq : i = cid
  · subst heq; simp only [ite_true] at h
    split at h <;> cases h
  · simp only [heq, ite_false] at h
    exact hdb i c h

private theorem dbSound_deleteIdsFast {α : Nat → Bool} :
    ∀ (ids : List Nat) (db : Array (Option DimacsClause)),
      DbSound α db → DbSound α (deleteIdsFast db ids)
  | [], _, hdb => hdb
  | cid :: rest, db, hdb =>
    dbSound_deleteIdsFast rest (db.setIfInBounds cid none) (dbSound_set_none cid hdb)

private theorem dbSound_loadCnfIntoDb {α : Nat → Bool} :
    ∀ (cnf : DimacsCnf) (db : Array (Option DimacsClause)),
      DimacsCnf.eval α cnf = true → DbSound α db → DbSound α (loadCnfIntoDb db cnf)
  | [], _, _, hdb => hdb
  | (cid, cl) :: rest, db, hev, hdb => by
    have hall := (DimacsCnf.eval_iff α ((cid, cl) :: rest)).mp hev
    have hcl : DimacsClause.eval α cl = true := hall (cid, cl) List.mem_cons_self
    have hrest : DimacsCnf.eval α rest = true :=
      (DimacsCnf.eval_iff α rest).mpr (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    exact dbSound_loadCnfIntoDb rest (db.setIfInBounds cid (some cl)) hrest
      (dbSound_set_some hdb hcl)

private theorem classifyClauseAux_falsified {α : Nat → Bool} {marks : Array Bool}
    (hm : MarksSound α marks) :
    ∀ (cl : DimacsClause) (acc : Option DimacsLit),
      classifyClauseAux marks cl acc = .falsified →
      acc = none ∧ ∀ l ∈ cl, l.eval α = false := by
  intro cl
  induction cl with
  | nil =>
    intro acc h
    cases acc with
    | none => exact ⟨rfl, fun _ hm => by simp at hm⟩
    | some _ => simp [classifyClauseAux] at h
  | cons l rest ih =>
    intro acc h
    unfold classifyClauseAux at h
    cases h1 : isMarked marks (litIdx l)
    · simp only [h1, Bool.false_eq_true, ite_false] at h
      cases h2 : isMarked marks (litIdx l.neg)
      · simp only [h2, Bool.false_eq_true, ite_false] at h
        cases acc with
        | none =>
          have ⟨hsome, _⟩ := ih (some l) h
          cases hsome
        | some u =>
          dsimp only at h
          cases hlu : (l == u)
          · simp [hlu] at h
          · simp only [hlu, ite_true] at h
            have ⟨hsome, _⟩ := ih (some u) h
            cases hsome
      · simp only [h2, ite_true] at h
        rcases ih acc h with ⟨hacc, hrest⟩
        refine ⟨hacc, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hn : x.neg.eval α = true := hm x.neg h2
          rw [DimacsLit.eval_neg] at hn
          cases hv : x.eval α <;> simp_all
        · exact hrest x hxr
    · simp [h1] at h

private theorem classifyClauseAux_unit {α : Nat → Bool} {marks : Array Bool}
    (hm : MarksSound α marks) :
    ∀ (cl : DimacsClause) (acc : Option DimacsLit) (u : DimacsLit),
      classifyClauseAux marks cl acc = .unit u →
      (∀ w, acc = some w → w = u) ∧ ∀ l ∈ cl, l ≠ u → l.eval α = false := by
  intro cl
  induction cl with
  | nil =>
    intro acc u h
    cases acc with
    | none => simp [classifyClauseAux] at h
    | some w =>
      simp only [classifyClauseAux, ClauseStatus.unit.injEq] at h
      exact ⟨fun w' hw => by cases hw; exact h, fun _ hm => by simp at hm⟩
  | cons l rest ih =>
    intro acc u h
    unfold classifyClauseAux at h
    cases h1 : isMarked marks (litIdx l)
    · simp only [h1, Bool.false_eq_true, ite_false] at h
      cases h2 : isMarked marks (litIdx l.neg)
      · simp only [h2, Bool.false_eq_true, ite_false] at h
        cases acc with
        | none =>
          rcases ih (some l) u h with ⟨hlu, hrest⟩
          have heq : l = u := hlu l rfl
          refine ⟨fun _ hw => (by cases hw), fun x hx hxu => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact (hxu heq).elim
          · exact hrest x hxr hxu
        | some w =>
          dsimp only at h
          cases hlw : (l == w)
          · simp [hlw] at h
          · simp only [hlw, ite_true] at h
            rcases ih (some w) u h with ⟨hwu, hrest⟩
            have hwu' : w = u := hwu w rfl
            have hlu' : l = u := (beq_iff_eq.mp hlw).trans hwu'
            refine ⟨hwu, fun x hx hxu => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact (hxu hlu').elim
            · exact hrest x hxr hxu
      · simp only [h2, ite_true] at h
        rcases ih acc u h with ⟨hacc, hrest⟩
        refine ⟨hacc, fun x hx hxu => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hn : x.neg.eval α = true := hm x.neg h2
          rw [DimacsLit.eval_neg] at hn
          cases hv : x.eval α <;> simp_all
        · exact hrest x hxr hxu
    · simp [h1] at h

private theorem markNegClause_clean :
    ∀ (cl : DimacsClause) (marks : Array Bool) (trail : List Nat),
      MarksClean marks trail →
      MarksClean (markNegClause marks trail cl).2.1 (markNegClause marks trail cl).2.2 := by
  intro cl
  induction cl with
  | nil => intro marks trail h; exact h
  | cons l rest ih =>
    intro marks trail h
    unfold markNegClause; dsimp only
    cases hpos : isMarked marks (litIdx l)
    · simp only [Bool.false_eq_true, ite_false]
      cases hneg : isMarked marks (litIdx l.neg)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih (marks.setIfInBounds (litIdx l.neg) true) (litIdx l.neg :: trail)
          (marksClean_set_true h)
      · simp only [ite_true]; exact ih marks trail h
    · simp only [ite_true]; exact h

private theorem markNegClause_sound {α : Nat → Bool} :
    ∀ (cl : DimacsClause) (marks : Array Bool) (trail : List Nat),
      MarksSound α marks →
      (∀ l ∈ cl, l.eval α = false) →
      (markNegClause marks trail cl).1 = false ∧
      MarksSound α (markNegClause marks trail cl).2.1 := by
  intro cl
  induction cl with
  | nil => intro marks trail hm _; exact ⟨rfl, hm⟩
  | cons l rest ih =>
    intro marks trail hm hcl
    have hl : l.eval α = false := hcl l List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.eval α = false := fun x hx => hcl x (List.mem_cons_of_mem l hx)
    unfold markNegClause; dsimp only
    cases hpos : isMarked marks (litIdx l)
    · simp only [Bool.false_eq_true, ite_false]
      cases hneg : isMarked marks (litIdx l.neg)
      · simp only [Bool.false_eq_true, ite_false]
        have hlneg : l.neg.eval α = true := by rw [DimacsLit.eval_neg, hl]; rfl
        exact ih (marks.setIfInBounds (litIdx l.neg) true) (litIdx l.neg :: trail)
          (marksSound_set_true hm hlneg) hrest
      · simp only [ite_true]; exact ih marks trail hm hrest
    · exfalso; have ht : l.eval α = true := hm l hpos; rw [ht] at hl; cases hl

private theorem checkHintsFast_clean (db : Array (Option DimacsClause)) :
    ∀ (hints : List Nat) (marks : Array Bool) (trail : List Nat),
      MarksClean marks trail →
      MarksClean (checkHintsFast db marks trail hints).2.1
        (checkHintsFast db marks trail hints).2.2 := by
  intro hints
  induction hints with
  | nil => intro marks trail h; exact h
  | cons hid rest ih =>
    intro marks trail h
    unfold checkHintsFast
    cases hlu : lookupClauseFast db hid with
    | none => simp only; exact h
    | some cl =>
      dsimp only
      cases hst : classifyClause marks cl with
      | falsified => simp only; exact h
      | unresolved => simp only; exact h
      | sat => simp only; exact ih marks trail h
      | unit u =>
        dsimp only
        exact ih (marks.setIfInBounds (litIdx u) true) (litIdx u :: trail)
          (marksClean_set_true h)

private theorem checkHintsFast_sound {α : Nat → Bool} {db : Array (Option DimacsClause)}
    (hdb : DbSound α db) :
    ∀ (hints : List Nat) (marks : Array Bool) (trail : List Nat),
      MarksSound α marks →
      (checkHintsFast db marks trail hints).1 = true → False := by
  intro hints
  induction hints with
  | nil => intro marks trail _ h; simp [checkHintsFast] at h
  | cons hid rest ih =>
    intro marks trail hm h
    simp only [checkHintsFast] at h
    cases hlu : lookupClauseFast db hid with
    | none => simp [hlu] at h
    | some cl =>
      simp only [hlu] at h
      have hcl_sat : DimacsClause.eval α cl = true := hdb hid cl hlu
      cases hst : classifyClause marks cl with
      | unresolved => simp [hst] at h
      | sat => simp only [hst] at h; exact ih marks trail hm h
      | falsified =>
        have hfalse := (classifyClauseAux_falsified hm cl none hst).2
        rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
        have hlf := hfalse l hl; rw [hlt] at hlf; cases hlf
      | unit u =>
        simp only [hst] at h
        have hother := (classifyClauseAux_unit hm cl none u hst).2
        have hu_true : u.eval α = true := by
          rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
          by_cases hlu' : l = u
          · subst hlu'; exact hlt
          · have hlf := hother l hl hlu'; rw [hlt] at hlf; cases hlf
        exact ih (marks.setIfInBounds (litIdx u) true) (litIdx u :: trail)
          (marksSound_set_true hm hu_true) h

private theorem checkRupFast_allFalse {db : Array (Option DimacsClause)} {marks : Array Bool}
    {cl : DimacsClause} {hints : List Nat} (hall : AllFalse marks) :
    AllFalse (checkRupFast db marks cl hints).2 := by
  have hmc := markNegClause_clean cl marks [] (allFalse_imp_marksClean hall)
  rcases hmc_eq : markNegClause marks [] cl with ⟨taut, marks1, trail1⟩
  rw [hmc_eq] at hmc
  unfold checkRupFast; rw [hmc_eq]; dsimp only
  cases taut
  · simp only [Bool.false_eq_true, ite_false]
    have hhc := checkHintsFast_clean db hints marks1 trail1 hmc
    rcases hhc_eq : checkHintsFast db marks1 trail1 hints with ⟨ok, marks2, trail2⟩
    rw [hhc_eq] at hhc; dsimp only
    exact clearTrail_allFalse trail2 marks2 hhc
  · simp only [ite_true]; exact clearTrail_allFalse trail1 marks1 hmc

private theorem checkRupFast_sound {α : Nat → Bool} {db : Array (Option DimacsClause)}
    {marks : Array Bool} {cl : DimacsClause} {hints : List Nat}
    (hdb : DbSound α db) (hall : AllFalse marks)
    (hrup : (checkRupFast db marks cl hints).1 = true) :
    DimacsClause.eval α cl = true := by
  cases hev : DimacsClause.eval α cl
  · exfalso
    have hclFalse : ∀ l ∈ cl, l.eval α = false := by
      intro l hl
      cases hle : l.eval α
      · rfl
      · exfalso
        have ht : DimacsClause.eval α cl = true := (DimacsClause.eval_iff α cl).mpr ⟨l, hl, hle⟩
        rw [ht] at hev; cases hev
    have ⟨htautFalse, hm1⟩ :=
      markNegClause_sound cl marks [] (allFalse_imp_marksSound α hall) hclFalse
    rcases hmc_eq : markNegClause marks [] cl with ⟨taut, marks1, trail1⟩
    rw [hmc_eq] at htautFalse hm1; dsimp only at htautFalse hm1; subst htautFalse
    unfold checkRupFast at hrup; rw [hmc_eq] at hrup
    simp only [Bool.false_eq_true, ite_false] at hrup
    exact checkHintsFast_sound hdb hints marks1 trail1 hm1 hrup
  · rfl

private theorem checkLratLoopFast_sound {α : Nat → Bool} :
    ∀ (proof : LratProof) (db : Array (Option DimacsClause)) (marks : Array Bool),
      DbSound α db → AllFalse marks → checkLratLoopFast db marks proof = true → False := by
  intro proof
  induction proof with
  | nil => intro db marks _ _ h; simp [checkLratLoopFast] at h
  | cons step rest ih =>
    intro db marks hdb hall h
    cases step with
    | del ids =>
      simp only [checkLratLoopFast] at h
      exact ih (deleteIdsFast db ids) marks (dbSound_deleteIdsFast ids db hdb) hall h
    | add cid cl hints =>
      simp only [checkLratLoopFast] at h
      have hall' : AllFalse (checkRupFast db marks cl hints).2 := checkRupFast_allFalse hall
      cases hok : (checkRupFast db marks cl hints).1
      · simp [hok] at h
      · simp only [hok, ite_true] at h
        have hcl : DimacsClause.eval α cl = true := checkRupFast_sound hdb hall hok
        cases hemp : cl.isEmpty
        · simp only [hemp, Bool.false_eq_true, ite_false] at h
          exact ih (db.setIfInBounds cid (some cl)) (checkRupFast db marks cl hints).2
            (dbSound_set_some hdb hcl) hall' h
        · cases cl with
          | nil => simp [DimacsClause.eval_nil] at hcl
          | cons _ _ => simp at hemp

/-- **Headline Theorem (`checkLratFast_sound`):**
    If our O(1) Array-backed computable Lean 4 LRAT/RUP checker accepts `(cnf, proof)`,
    then `cnf` is mathematically `Unsatisfiable`. -/
theorem checkLratFast_sound {cnf : DimacsCnf} {proof : LratProof}
    (h : checkLratFast cnf proof = true) : Unsatisfiable cnf := by
  intro α
  cases he : DimacsCnf.eval α cnf
  · rfl
  · exfalso
    unfold checkLratFast at h
    rcases h1 : scanCnfBounds 0 0 cnf with ⟨c1, v1⟩
    rw [h1] at h; dsimp only at h
    rcases h2 : scanProofBounds c1 v1 proof with ⟨maxCid, maxVar⟩
    rw [h2] at h; dsimp only at h
    have hdb := dbSound_loadCnfIntoDb cnf (Array.replicate (maxCid + 1) none) he
      (dbSound_replicate α (maxCid + 1))
    have hall := allFalse_replicate (2 * maxVar + 2)
    exact checkLratLoopFast_sound proof _ _ hdb hall h

/-- Pigeonhole Principle `PHP(3, 2)` in DIMACS CNF (positive/negative kernel self-test). -/
def php32Cnf : DimacsCnf :=
  ofDimacsInts [
    [1, 2], [3, 4], [5, 6],
    [-1, -3], [-1, -5], [-3, -5],
    [-2, -4], [-2, -6], [-4, -6]
  ]

def php32LratProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10],
  .add 12 [] [11, 4, 2, 5, 3, 9]
]

def forgedBadHintProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10],
  .add 12 [] [11, 4, 2, 5, 3, 7]
]

def forgedIncompleteProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10]
]

theorem php32_lrat_checked : checkLratFast php32Cnf php32LratProof = true := rfl
theorem php32_unsat : Unsatisfiable php32Cnf := checkLratFast_sound php32_lrat_checked
theorem forged_lrat_bad_hint_rejected : checkLratFast php32Cnf forgedBadHintProof = false := rfl
theorem forged_lrat_incomplete_rejected : checkLratFast php32Cnf forgedIncompleteProof = false := rfl

/-! ============================================================================
    SECTION 2: Exact `s`-Gate Straight-Line AIG DAG SAT Encoding
               (100% Bit-Identical Variable IDs & Clause Order to `solve_aig_npn4.cpp`)
    ============================================================================ -/

@[inline] def posLit (v : Nat) : DimacsLit := ⟨v, true⟩
@[inline] def negLit (v : Nat) : DimacsLit := ⟨v, false⟩

@[inline] def varOutNeg : Nat := 1
@[inline] def varOutConst : Nat := 2
@[inline] def varOutWire (w : Nat) : Nat := 3 + w
@[inline] def varActive (s g : Nat) : Nat := 7 + s + g
@[inline] def gateBase (s g : Nat) : Nat := 7 + 2 * s + g * (2 * s + 58)
@[inline] def varSelL (s g w : Nat) : Nat := gateBase s g + w
@[inline] def varSelR (s g w : Nat) : Nat := gateBase s g + (4 + s) + w
@[inline] def varNegL (s g : Nat) : Nat := gateBase s g + 2 * (4 + s)
@[inline] def varNegR (s g : Nat) : Nat := gateBase s g + 2 * (4 + s) + 1
@[inline] def varVal (s g r : Nat) : Nat := gateBase s g + 2 * (4 + s) + 2 + r
@[inline] def varInL (s g r : Nat) : Nat := gateBase s g + 2 * (4 + s) + 18 + r
@[inline] def varInR (s g r : Nat) : Nat := gateBase s g + 2 * (4 + s) + 34 + r

/-- Pairwise at-most-one clauses `[-x_i, -x_j]` for `i < j`. -/
def amoPairs : List Nat → List DimacsClause
  | [] => []
  | v :: vs => (vs.map (fun u => [negLit v, negLit u])) ++ amoPairs vs

/-- Block 1: Output selection ALO + AMO over `{outConst, outWire[0..4+s-1]}`. -/
def clausesBlock1 (s : Nat) : List DimacsClause :=
  let vs := varOutConst :: (List.range (4 + s)).map varOutWire
  [vs.map posLit] ++ amoPairs vs

/-- Block 2: `active[g] ↔ (outWire[4+g] ∨ active[g+1])`. -/
def clausesBlock2 (s : Nat) : List DimacsClause :=
  (List.range s).flatMap fun g =>
    if g + 1 == s then
      [[negLit (varActive s g), posLit (varOutWire (4 + g))],
       [posLit (varActive s g), negLit (varOutWire (4 + g))]]
    else
      [[negLit (varActive s g), posLit (varOutWire (4 + g)), posLit (varActive s (g + 1))],
       [posLit (varActive s g), negLit (varOutWire (4 + g))],
       [posLit (varActive s g), negLit (varActive s (g + 1))]]

/-- Block 3: Output truth-table match for rows `r = 0..15`. -/
def clausesBlock3 (tt s : Nat) : List DimacsClause :=
  (List.range 16).flatMap fun r =>
    let target := tt.testBit r
    let cConst : DimacsClause :=
      if target then [negLit varOutConst, posLit varOutNeg]
      else [negLit varOutConst, negLit varOutNeg]
    let cInputs : List DimacsClause :=
      (List.range 4).map fun w =>
        let xbit := r.testBit w
        if xbit == target then [negLit (varOutWire w), negLit varOutNeg]
        else [negLit (varOutWire w), posLit varOutNeg]
    let cGates : List DimacsClause :=
      (List.range s).flatMap fun g =>
        if target then
          [[negLit (varOutWire (4 + g)), negLit varOutNeg, negLit (varVal s g r)],
           [negLit (varOutWire (4 + g)), posLit varOutNeg, posLit (varVal s g r)]]
        else
          [[negLit (varOutWire (4 + g)), negLit varOutNeg, posLit (varVal s g r)],
           [negLit (varOutWire (4 + g)), posLit varOutNeg, negLit (varVal s g r)]]
    cConst :: (cInputs ++ cGates)

/-- Block 4: Per-gate wiring ALO/AMO, `left < right`, dummy pinning, and truth-table evaluation. -/
def clausesBlock4Gate (s g : Nat) : List DimacsClause :=
  let nw := 4 + g
  let vsL := (List.range nw).map (varSelL s g)
  let vsR := (List.range nw).map (varSelR s g)
  let c4a := [vsL.map posLit, vsR.map posLit] ++ amoPairs vsL ++ amoPairs vsR
  let c4b :=
    [[negLit (varSelL s g (nw - 1))], [negLit (varSelR s g 0)]] ++
    (List.range nw).flatMap fun i =>
      (List.range (i + 1)).map fun j =>
        [negLit (varSelL s g i), negLit (varSelR s g j)]
  let dummyR := if g == 0 then 1 else 4 + g - 1
  let c4c := [
    [posLit (varActive s g), posLit (varSelL s g 0)],
    [posLit (varActive s g), posLit (varSelR s g dummyR)],
    [posLit (varActive s g), negLit (varNegL s g)],
    [posLit (varActive s g), negLit (varNegR s g)]
  ]
  let c4d := (List.range 16).flatMap fun r =>
    let cIn := (List.range 4).flatMap fun w =>
      if r.testBit w then
        [[negLit (varSelL s g w), negLit (varNegL s g), negLit (varInL s g r)],
         [negLit (varSelL s g w), posLit (varNegL s g), posLit (varInL s g r)],
         [negLit (varSelR s g w), negLit (varNegR s g), negLit (varInR s g r)],
         [negLit (varSelR s g w), posLit (varNegR s g), posLit (varInR s g r)]]
      else
        [[negLit (varSelL s g w), negLit (varNegL s g), posLit (varInL s g r)],
         [negLit (varSelL s g w), posLit (varNegL s g), negLit (varInL s g r)],
         [negLit (varSelR s g w), negLit (varNegR s g), posLit (varInR s g r)],
         [negLit (varSelR s g w), posLit (varNegR s g), negLit (varInR s g r)]]
    let cPrev := (List.range g).flatMap fun h =>
      let w := 4 + h
      [[negLit (varSelL s g w), negLit (varNegL s g), negLit (varVal s h r), negLit (varInL s g r)],
       [negLit (varSelL s g w), negLit (varNegL s g), posLit (varVal s h r), posLit (varInL s g r)],
       [negLit (varSelL s g w), posLit (varNegL s g), negLit (varVal s h r), posLit (varInL s g r)],
       [negLit (varSelL s g w), posLit (varNegL s g), posLit (varVal s h r), negLit (varInL s g r)],
       [negLit (varSelR s g w), negLit (varNegR s g), negLit (varVal s h r), negLit (varInR s g r)],
       [negLit (varSelR s g w), negLit (varNegR s g), posLit (varVal s h r), posLit (varInR s g r)],
       [negLit (varSelR s g w), posLit (varNegR s g), negLit (varVal s h r), posLit (varInR s g r)],
       [negLit (varSelR s g w), posLit (varNegR s g), posLit (varVal s h r), negLit (varInR s g r)]]
    let cAnd := [
      [negLit (varVal s g r), posLit (varInL s g r)],
      [negLit (varVal s g r), posLit (varInR s g r)],
      [posLit (varVal s g r), negLit (varInL s g r), negLit (varInR s g r)]
    ]
    cIn ++ cPrev ++ cAnd
  c4a ++ c4b ++ c4c ++ c4d

def clausesBlock4 (s : Nat) : List DimacsClause :=
  (List.range s).flatMap (clausesBlock4Gate s)

/-- Block 5a: Fanout >= 1 for internal active gates. -/
def clausesBlock5a (s : Nat) : List DimacsClause :=
  if s ≤ 1 then []
  else (List.range (s - 1)).map fun g =>
    negLit (varActive s (g + 1)) ::
      ((List.range (s - (g + 1))).flatMap fun d =>
        let gp := g + 1 + d
        [posLit (varSelL s gp (4 + g)), posLit (varSelR s gp (4 + g))])

/-- Block 5b: Strict colexicographic order `(right, left, negL, negR)` on adjacent gates. -/
def clausesBlock5b (s : Nat) : List DimacsClause :=
  if s ≤ 1 then []
  else (List.range (s - 1)).flatMap fun g =>
    let nw0 := 4 + g
    let cRight := (List.range (nw0 - 1)).flatMap fun d1 =>
      let j1 := 1 + d1
      (List.range (j1 - 1)).map fun d2 =>
        let j2 := 1 + d2
        [negLit (varSelR s g j1), negLit (varSelR s (g + 1) j2)]
    let cSameRight := (List.range (nw0 - 1)).flatMap fun dj =>
      let j := 1 + dj
      (List.range j).flatMap fun i1 =>
        let cLeft := (List.range i1).map fun i2 =>
          [negLit (varSelR s g j), negLit (varSelR s (g + 1) j),
           negLit (varSelL s g i1), negLit (varSelL s (g + 1) i2)]
        let pfx := [negLit (varSelR s g j), negLit (varSelR s (g + 1) j),
                    negLit (varSelL s g i1), negLit (varSelL s (g + 1) i1)]
        let cNeg := [
          pfx ++ [negLit (varNegL s g), negLit (varNegR s g)],
          pfx ++ [negLit (varNegL s g), posLit (varNegL s (g + 1))],
          pfx ++ [posLit (varNegL s g), posLit (varNegL s (g + 1)), negLit (varNegR s g), posLit (varNegR s (g + 1))],
          pfx ++ [posLit (varNegL s g), posLit (varNegR s g), posLit (varNegL s (g + 1)), posLit (varNegR s (g + 1))],
          pfx ++ [posLit (varNegL s g), negLit (varNegR s g), posLit (varNegL s (g + 1)), negLit (varNegR s (g + 1))],
          pfx ++ [negLit (varNegL s g), posLit (varNegR s g), negLit (varNegL s (g + 1)), posLit (varNegR s (g + 1))]
        ]
        cLeft ++ cNeg
    cRight ++ cSameRight

/-- Block 5c: No-`(a, h)` reconvergence for active gates. -/
def clausesBlock5c (s : Nat) : List DimacsClause :=
  if s ≤ 1 then []
  else (List.range (s - 1)).flatMap fun dg =>
    let g := 1 + dg
    (List.range g).flatMap fun h =>
      (List.range (4 + h)).flatMap fun a =>
        [[negLit (varActive s g), negLit (varSelR s g (4 + h)), negLit (varSelL s g a), negLit (varSelL s h a)],
         [negLit (varActive s g), negLit (varSelR s g (4 + h)), negLit (varSelL s g a), negLit (varSelR s h a)]]

/-- Block 5d: Active gates cannot evaluate to constant `0` or constant `1`. -/
def clausesBlock5d (s : Nat) : List DimacsClause :=
  (List.range s).flatMap fun g =>
    [negLit (varActive s g) :: (List.range 16).map (fun r => posLit (varVal s g r)),
     negLit (varActive s g) :: (List.range 16).map (fun r => negLit (varVal s g r))]

/-- Block 5e: Optional gate-0 canonicalization (`g0 = AND(x0, x1)` when `active[0]`). -/
def clausesBlock5e (s : Nat) : List DimacsClause :=
  if s ≥ 1 then
    [[negLit (varActive s 0), posLit (varSelL s 0 0)],
     [negLit (varActive s 0), posLit (varSelR s 0 1)],
     [negLit (varActive s 0), negLit (varNegL s 0)],
     [negLit (varActive s 0), negLit (varNegR s 0)]]
  else []

/-- Block 5f: Optional gate-1 pair cube (`(left_1, right_1) = (g1L, g1R)` when `active[1]`). -/
def clausesBlock5f (s g1L g1R : Nat) : List DimacsClause :=
  if s ≥ 2 then
    [[negLit (varActive s 1), posLit (varSelL s 1 g1L)],
     [negLit (varActive s 1), posLit (varSelR s 1 g1R)]]
  else []

def aigSatEncodingClauses (tt s : Nat) (fixG0 : Bool) (g1Pair : Option (Nat × Nat)) : List DimacsClause :=
  clausesBlock1 s ++
  clausesBlock2 s ++
  clausesBlock3 tt s ++
  clausesBlock4 s ++
  clausesBlock5a s ++
  clausesBlock5b s ++
  clausesBlock5c s ++
  clausesBlock5d s ++
  (if fixG0 then clausesBlock5e s else []) ++
  (match g1Pair with | none => [] | some (l1, r1) => clausesBlock5f s l1 r1)

/-- **Exact `s`-gate straight-line AIG DAG SAT encoding** (all ≤ `s`-gate circuits). -/
def aigSatEncoding (tt s : Nat) : DimacsCnf :=
  indexClauses (aigSatEncodingClauses tt s false none)

/-- Gate-0 canonicalized `s`-gate AIG DAG SAT encoding (`g0 = AND(x0, x1)`). -/
def aigSatEncodingG0 (tt s : Nat) : DimacsCnf :=
  indexClauses (aigSatEncodingClauses tt s true none)

/-- Gate-0 + Gate-1 cube-split `s`-gate AIG DAG SAT encoding. -/
def aigSatEncodingG0G1 (tt s g1L g1R : Nat) : DimacsCnf :=
  indexClauses (aigSatEncodingClauses tt s true (some (g1L, g1R)))

/-! ### Exact `g0Reps` (32-Element Stabilizer Quotient) and `g1ValidPairs` -/

/-- The 32-element subgroup `H ⊆ NPN_4` stabilizing `g0 = AND(x0, x1)` up to commutativity. -/
def permSwap01Only : Perm4 := permSwap01
def permSwap23Only : Perm4 := permSwap23
def permSwap0123 : Perm4 := permSwap01.comp permSwap23

def g0Subgroup32 : List Npn4 :=
  [Perm4.id, permSwap01Only, permSwap23Only, permSwap0123].flatMap fun p =>
    ([⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩] : List (Fin 16)).flatMap fun inN =>
      [false, true].map fun outN =>
        { perm := p, inNeg := inN, outNeg := outN }

def g0Canon (tt : Nat) : Nat :=
  minList 65536 (g0Subgroup32.map fun h => actMask16 h tt)

private def g0Perm01 : Perm4 := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, by decide⟩
private def g0Perm02 : Perm4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, by decide⟩
private def g0Perm03 : Perm4 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
private def g0Perm12 : Perm4 := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, by decide⟩
private def g0Perm13 : Perm4 := ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, by decide⟩
private def g0Perm23 : Perm4 := ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩

/-- All 24 NPN-4 transforms mapping any ordered pair `(a < b)` with polarities `(p, q)`
    to `AND(x0, x1)`. -/
def mkG0Transform (a b : Fin 4) (p q : Bool) : Npn4 :=
  let pm : Perm4 :=
    match a.val, b.val with
    | 0, 1 => g0Perm01
    | 0, 2 => g0Perm02
    | 0, 3 => g0Perm03
    | 1, 2 => g0Perm12
    | 1, 3 => g0Perm13
    | 2, 3 => g0Perm23
    | _, _ => Perm4.id
  let inMask := (if p then 2 ^ a.val else 0) + (if q then 2 ^ b.val else 0)
  { perm := pm, inNeg := ⟨inMask % 16, Nat.mod_lt _ (by omega)⟩, outNeg := false }

private def dedupNatSorted (xs : List Nat) : List Nat :=
  let rec insert (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insert x ys
  xs.foldl (fun acc x => insert x acc) []

/-- Exact sorted deduplicated `g0Reps` list matching `solve_aig_npn4.cpp::getG0RepsWithTransforms`. -/
def g0Reps (tt : Nat) : List Nat :=
  let pairs : List (Fin 4 × Fin 4) := [
    (⟨0, by omega⟩, ⟨1, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨3, by omega⟩),
    (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨3, by omega⟩), (⟨2, by omega⟩, ⟨3, by omega⟩)
  ]
  let raw := pairs.flatMap fun (a, b) =>
    [false, true].flatMap fun p =>
      [false, true].map fun q =>
        g0Canon (actMask16 (mkG0Transform a b p q) tt)
  dedupNatSorted raw

/-- The 8 valid `(left_1, right_1)` pairs for gate 1 once `g0 = AND(x0, x1)` and
    no-`(a, 0)` reconvergence excludes `(0, 4)` and `(1, 4)`. -/
def g1ValidPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (2, 4), (3, 4)]

private theorem ofMask16_parity4 (x : Fin 16) :
    ofMask16 0x6996 x = xor (xor (x.val.testBit 0) (x.val.testBit 1))
                             (xor (x.val.testBit 2) (x.val.testBit 3)) := by
  revert x; decide

private theorem ofMask16_nparity4 (x : Fin 16) :
    ofMask16 0x9669 x = !(ofMask16 0x6996 x) := by
  revert x; decide

private theorem xor4_perm (p : Perm4) (b0 b1 b2 b3 : Bool) :
    let f : Fin 4 → Bool
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      | ⟨n + 4, h⟩ => absurd h (by omega)
    xor (xor (f (p.apply ⟨0, by omega⟩)) (f (p.apply ⟨1, by omega⟩)))
        (xor (f (p.apply ⟨2, by omega⟩)) (f (p.apply ⟨3, by omega⟩))) =
    xor (xor b0 b1) (xor b2 b3) := by
  rcases p with ⟨p0, p1, p2, p3, hnd⟩
  revert p0 p1 p2 p3 hnd b0 b1 b2 b3
  decide

private theorem xor4_perm_fn (p : Perm4) (f : Fin 4 → Bool) :
    xor (xor (f (p.apply ⟨0, by omega⟩)) (f (p.apply ⟨1, by omega⟩)))
        (xor (f (p.apply ⟨2, by omega⟩)) (f (p.apply ⟨3, by omega⟩))) =
    xor (xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
        (xor (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)) := by
  have h := xor4_perm p (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)
  have hfn : ∀ k : Fin 4,
      (match k with | ⟨0, _⟩ => f ⟨0, by omega⟩ | ⟨1, _⟩ => f ⟨1, by omega⟩
                    | ⟨2, _⟩ => f ⟨2, by omega⟩ | ⟨3, _⟩ => f ⟨3, by omega⟩
                    | ⟨n + 4, hk⟩ => absurd hk (by omega)) = f k := by
    intro k; rcases k with ⟨kv, hk⟩
    match kv, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hk => omega
  dsimp only at h
  rw [hfn, hfn, hfn, hfn] at h
  exact h

private theorem xor4_split (a0 a1 a2 a3 b0 b1 b2 b3 o : Bool) :
    xor (xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3))) o =
    xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor (xor b0 b1) (xor b2 b3)) o) := by
  have h2 : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by decide
  rw [h2 a0 b0 a1 b1, h2 a2 b2 a3 b3, h2 (xor a0 a1) (xor b0 b1) (xor a2 a3) (xor b2 b3), Bool.xor_assoc]

private theorem actMask16_parity4 (T : Npn4) :
    actMask16 T 0x6996 = 0x6996 ∨ actMask16 T 0x6996 = 0x9669 := by
  have hbit : ∀ x : Fin 16,
      applyNpn4 T (ofMask16 0x6996) x =
        xor (ofMask16 0x6996 x)
            (xor (xor (xor (T.inNegBit ⟨0, by omega⟩) (T.inNegBit ⟨1, by omega⟩))
                      (xor (T.inNegBit ⟨2, by omega⟩) (T.inNegBit ⟨3, by omega⟩))) T.outNeg) := by
    intro x
    unfold applyNpn4
    rw [ofMask16_parity4, ofMask16_parity4]
    rw [testBit_remapInput T x ⟨0, by omega⟩, testBit_remapInput T x ⟨1, by omega⟩,
        testBit_remapInput T x ⟨2, by omega⟩, testBit_remapInput T x ⟨3, by omega⟩]
    rw [xor4_split]
    have hp := xor4_perm_fn T.perm (fun k => x.val.testBit k.val)
    dsimp only at hp
    rw [hp]
  cases hc : xor (xor (xor (T.inNegBit ⟨0, by omega⟩) (T.inNegBit ⟨1, by omega⟩))
                      (xor (T.inNegBit ⟨2, by omega⟩) (T.inNegBit ⟨3, by omega⟩))) T.outNeg
  · left
    have hfun : applyNpn4 T (ofMask16 0x6996) = ofMask16 0x6996 := by
      funext x; rw [hbit x, hc, Bool.xor_false]
    unfold actMask16; rw [hfun]; rfl
  · right
    have hfun : applyNpn4 T (ofMask16 0x6996) = ofMask16 0x9669 := by
      funext x; rw [hbit x, hc, ofMask16_nparity4]; cases ofMask16 0x6996 x <;> rfl
    unfold actMask16; rw [hfun]; rfl

private theorem actMask16_nparity4 (T : Npn4) :
    actMask16 T 0x9669 = 0x6996 ∨ actMask16 T 0x9669 = 0x9669 := by
  let flipOut : Npn4 := { perm := Perm4.id, inNeg := ⟨0, by decide⟩, outNeg := true }
  have hremap : ∀ x : Fin 16, remapInput flipOut x = x := fun x => by
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 4) (remapInput flipOut x).isLt x.isLt
    intro k hk
    rw [testBit_remapInput flipOut x ⟨k, hk⟩]
    simp [flipOut, Perm4.apply_id, Npn4.inNegBit]
  have hflip : ofMask16 0x9669 = applyNpn4 flipOut (ofMask16 0x6996) := by
    funext x; rw [ofMask16_nparity4]; unfold applyNpn4; rw [hremap x]
    cases ofMask16 0x6996 x <;> rfl
  have hcomp : actMask16 T 0x9669 = actMask16 (T.comp flipOut) 0x6996 := by
    unfold actMask16; rw [hflip, ← applyNpn4_comp]
  rw [hcomp]
  exact actMask16_parity4 _

private theorem g0Canon_parity4 : g0Canon 0x6996 = 0x6996 ∧ g0Canon 0x9669 = 0x6996 := by
  have hmem_id : Npn4.id ∈ g0Subgroup32 := by decide
  have hmem_neg : { perm := Perm4.id, inNeg := ⟨0, by decide⟩, outNeg := true } ∈ g0Subgroup32 := by decide
  have hact_id : actMask16 Npn4.id 0x6996 = 0x6996 := by decide
  have hact_neg : actMask16 { perm := Perm4.id, inNeg := ⟨0, by decide⟩, outNeg := true } 0x9669 = 0x6996 := by decide
  have hmin_ge : ∀ (t : Nat), (∀ h ∈ g0Subgroup32, 0x6996 ≤ actMask16 h t) → 0x6996 ≤ g0Canon t := by
    intro t hge
    unfold g0Canon
    rcases minList_mem_or_init 65536 (g0Subgroup32.map fun h => actMask16 h t) with h | h
    · omega
    · rcases List.mem_map.mp h with ⟨h, hh, heq⟩; rw [← heq]; exact hge h hh
  constructor
  · have hle : g0Canon 0x6996 ≤ 0x6996 := by
      have := minList_le_mem 65536 (g0Subgroup32.map fun h => actMask16 h 0x6996)
        (List.mem_map.mpr ⟨Npn4.id, hmem_id, hact_id⟩)
      exact this
    have hge : 0x6996 ≤ g0Canon 0x6996 := hmin_ge 0x6996 fun h _ => by
      rcases actMask16_parity4 h with h1 | h2 <;> omega
    omega
  · have hle : g0Canon 0x9669 ≤ 0x6996 := by
      have := minList_le_mem 65536 (g0Subgroup32.map fun h => actMask16 h 0x9669)
        (List.mem_map.mpr ⟨{ perm := Perm4.id, inNeg := ⟨0, by decide⟩, outNeg := true }, hmem_neg, hact_neg⟩)
      exact this
    have hge : 0x6996 ≤ g0Canon 0x9669 := hmin_ge 0x9669 fun h _ => by
      rcases actMask16_nparity4 h with h1 | h2 <;> omega
    omega

/-- 4-input parity `0x6996` is completely symmetric under all 24 gate-0 choices! -/
theorem parity4_g0Reps : g0Reps 0x6996 = [0x6996] := by
  have hall : ∀ (a b : Fin 4) (p q : Bool),
      g0Canon (actMask16 (mkG0Transform a b p q) 0x6996) = 0x6996 := fun a b p q => by
    rcases actMask16_parity4 (mkG0Transform a b p q) with h1 | h2
    · rw [h1]; exact g0Canon_parity4.1
    · rw [h2]; exact g0Canon_parity4.2
  unfold g0Reps
  simp only [hall]
  rfl

/-! ============================================================================
    SECTION 3: Pure-Kernel AIG DAG Canonicalization
               (Size / Weight / Colex Minimization + Gate-0 & Gate-1 Soundness)
    ============================================================================ -/

/-- Value of wire `w` when evaluating gate list `gs` at 4-bit input `x : Fin 16`. -/
def evalWire (gs : List AigGate) (x : Fin 16) (w : Nat) : Bool :=
  getWire (evalGates (initWires x) gs) w

private theorem evalGates_append (w : Array Bool) :
    ∀ (a b : List AigGate), evalGates w (a ++ b) = evalGates (evalGates w a) b
  | [], _ => rfl
  | g :: rest, b => by
    simp only [List.cons_append, evalGates]
    exact evalGates_append (w.push _) rest b

private theorem evalWire_lt4 (gs : List AigGate) (x : Fin 16) {w : Nat} (hw : w < 4) :
    evalWire gs x w = x.val.testBit w := by
  unfold evalWire
  rw [evalGates_getWire_prefix (initWires x) gs w (by simp [initWires]; omega)]
  match w, hw with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, hw => exact absurd hw (by omega)

private theorem evalWire_take (gs : List AigGate) (x : Fin 16) {k w : Nat} (hw : w < 4 + k)
    (hk : k ≤ gs.length) :
    evalWire (gs.take k) x w = evalWire gs x w := by
  unfold evalWire
  have hsplit : evalGates (initWires x) gs =
      evalGates (evalGates (initWires x) (gs.take k)) (gs.drop k) := by
    rw [← evalGates_append, List.take_append_drop]
  rw [hsplit]
  have hsz : (evalGates (initWires x) (gs.take k)).size = 4 + k := by
    rw [evalGates_size, List.length_take]
    simp [initWires]; omega
  exact (evalGates_getWire_prefix _ (gs.drop k) w (by omega)).symm

private theorem evalWire_gate (gs : List AigGate) (x : Fin 16) {g : Nat} (hg : g < gs.length)
    (hl : gs[g].left < 4 + g) (hr : gs[g].right < 4 + g) :
    evalWire gs x (4 + g) =
      (xor (evalWire gs x gs[g].left) gs[g].negLeft &&
       xor (evalWire gs x gs[g].right) gs[g].negRight) := by
  have hsplit : gs = gs.take g ++ gs[g] :: gs.drop (g + 1) := by
    have h1 := (List.take_append_drop g gs).symm
    have h2 : gs.drop g = gs[g] :: gs.drop (g + 1) := List.drop_eq_getElem_cons hg
    rw [h2] at h1; exact h1
  have hsz : (evalGates (initWires x) (gs.take g)).size = 4 + g := by
    rw [evalGates_size, List.length_take]; simp [initWires]; omega
  have hval : evalWire gs x (4 + g) =
      (xor (evalWire (gs.take g) x gs[g].left) gs[g].negLeft &&
       xor (evalWire (gs.take g) x gs[g].right) gs[g].negRight) := by
    unfold evalWire
    have heq : evalGates (initWires x) gs =
        evalGates (evalGates (initWires x) (gs.take g)) (gs[g] :: gs.drop (g + 1)) := by
      rw [← evalGates_append, ← hsplit]
    rw [heq]
    simp only [evalGates]
    rw [evalGates_getWire_prefix _ (gs.drop (g + 1)) (4 + g) (by simp [Array.size_push, hsz])]
    rw [getWire_push, hsz]
    simp
  rw [hval, evalWire_take gs x hl (by omega), evalWire_take gs x hr (by omega)]

private theorem evalWire_snoc (gs : List AigGate) (g : AigGate) (x : Fin 16) (w : Nat) :
    evalWire (gs ++ [g]) x w =
      if w < 4 + gs.length then evalWire gs x w
      else if w = 4 + gs.length then
        xor (evalWire gs x g.left) g.negLeft && xor (evalWire gs x g.right) g.negRight
      else false := by
  unfold evalWire
  rw [evalGates_append]
  simp only [evalGates]
  rw [getWire_push, evalGates_size]
  simp [initWires]

private theorem gatesWellFormed_iff :
    ∀ (n : Nat) (gs : List AigGate),
      gatesWellFormed n gs ↔ ∀ i (hi : i < gs.length), gs[i].left < n + i ∧ gs[i].right < n + i := by
  intro n gs
  induction gs generalizing n with
  | nil => simp [gatesWellFormed]
  | cons g rest ih =>
    simp only [gatesWellFormed, ih (n + 1)]
    constructor
    · rintro ⟨hl, hr, hrest⟩ i hi
      cases i with
      | zero => exact ⟨hl, hr⟩
      | succ j =>
        have hj : j < rest.length := by simp at hi; omega
        have ⟨h1, h2⟩ := hrest j hj
        exact ⟨by simp; omega, by simp; omega⟩
    · intro hall
      refine ⟨(hall 0 (by simp)).1, (hall 0 (by simp)).2, fun j hj => ?_⟩
      have ⟨h1, h2⟩ := hall (j + 1) (by simp; omega)
      exact ⟨by simp at h1; omega, by simp at h2; omega⟩

private theorem gatesWellFormed_append_singleton {n : Nat} {gs : List AigGate} {g : AigGate}
    (hwf : gatesWellFormed n gs) (hl : g.left < n + gs.length) (hr : g.right < n + gs.length) :
    gatesWellFormed n (gs ++ [g]) := by
  rw [gatesWellFormed_iff] at hwf ⊢
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]
    exact hwf i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

private theorem gatesWellFormed_take {n : Nat} {gs : List AigGate} (k : Nat)
    (hwf : gatesWellFormed n gs) : gatesWellFormed n (gs.take k) := by
  rw [gatesWellFormed_iff] at hwf ⊢
  intro i hi
  rw [List.length_take] at hi
  have hi' : i < gs.length := by omega
  simp only [List.getElem_take]
  exact hwf i hi'

private def applyWireNeg (v : Sum Bool (Nat × Bool)) (neg : Bool) : Sum Bool (Nat × Bool) :=
  match v with
  | .inl b => .inl (xor b neg)
  | .inr (w, fl) => .inr (w, xor fl neg)

/-- Unified gate-elimination & constant-folding pass: given a well-formed circuit `c` where
    gate `target < c.gates.length` is semantically equivalent to either a constant `b` or a
    strictly earlier wire `(w, fl)` (`w < 4 + target`), constructs a strictly smaller
    well-formed circuit computing the exact same `TruthTable4`. -/
private theorem exists_elim_gate (c : AigCircuit) (hwf : c.WellFormed)
    (target : Nat) (htarget : target < c.gates.length) (rep : Sum Bool (Nat × Bool))
    (hrep : match rep with
      | .inl b => ∀ x : Fin 16, evalWire c.gates x (4 + target) = b
      | .inr (w, fl) => w < 4 + target ∧ ∀ x : Fin 16, evalWire c.gates x (4 + target) = xor (evalWire c.gates x w) fl) :
    ∃ c' : AigCircuit, c'.WellFormed ∧ c'.gates.length < c.gates.length ∧ evalAig c' = evalAig c := by
  have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
  have hfold : ∀ i ≤ c.gates.length,
      ∃ (newGs : List AigGate) (wmap : Nat → Sum Bool (Nat × Bool)),
        gatesWellFormed 4 newGs ∧
        newGs.length ≤ i ∧
        (target < i → newGs.length < i) ∧
        (∀ w < 4 + i, match wmap w with
          | .inl b => ∀ x : Fin 16, evalWire c.gates x w = b
          | .inr (w', fl) => w' < 4 + newGs.length ∧ ∀ x : Fin 16, xor (evalWire newGs x w') fl = evalWire c.gates x w) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨[], fun w => .inr (w, false), trivial, Nat.le_refl 0, fun h => by omega, ?_⟩
      intro w hw
      refine ⟨hw, fun x => ?_⟩
      simp [evalWire_lt4 c.gates x hw, evalWire_lt4 [] x hw]
    | succ i ih =>
      intro hi_le
      have hi : i < c.gates.length := by omega
      rcases ih (by omega) with ⟨newGs, wmap, hnewWf, hlen_le, hlen_lt, hmap⟩
      have hneg_sound : ∀ (w : Nat) (neg : Bool), w < 4 + i →
          match applyWireNeg (wmap w) neg with
          | .inl b => ∀ x : Fin 16, xor (evalWire c.gates x w) neg = b
          | .inr (w', fl) => w' < 4 + newGs.length ∧
              ∀ x : Fin 16, xor (evalWire newGs x w') fl = xor (evalWire c.gates x w) neg := by
        intro w neg hw
        have hm := hmap w hw
        cases hwv : wmap w with
        | inl b =>
          rw [hwv] at hm; simp only [applyWireNeg]; intro x; rw [hm x]
        | inr p =>
          rcases p with ⟨w', fl⟩
          rw [hwv] at hm; simp only [applyWireNeg]
          refine ⟨hm.1, fun x => ?_⟩
          rw [← hm.2 x]
          cases evalWire newGs x w' <;> cases fl <;> cases neg <;> rfl
      by_cases hit : i = target
      · subst hit
        cases rep with
        | inl b =>
          refine ⟨newGs, fun u => if u = 4 + i then .inl b else wmap u, hnewWf, by omega, fun _ => by omega, ?_⟩
          intro w hw
          by_cases hweq : w = 4 + i
          · subst hweq; simp only [ite_true]; exact hrep
          · simp only [hweq, ite_false]; exact hmap w (by omega)
        | inr p =>
          rcases p with ⟨u, fl⟩
          refine ⟨newGs, fun u' => if u' = 4 + i then applyWireNeg (wmap u) fl else wmap u',
                  hnewWf, by omega, fun _ => by omega, ?_⟩
          intro w hw
          by_cases hweq : w = 4 + i
          · subst hweq; simp only [ite_true]
            have hns := hneg_sound u fl hrep.1
            cases han : applyWireNeg (wmap u) fl with
            | inl b =>
              rw [han] at hns; intro x; rw [hrep.2 x, hns x]
            | inr q =>
              rcases q with ⟨w', fl'⟩
              rw [han] at hns
              exact ⟨hns.1, fun x => by rw [hrep.2 x, hns.2 x]⟩
          · simp only [hweq, ite_false]; exact hmap w (by omega)
      · have ⟨hgl, hgr⟩ := hwf_idx i hi
        have hlv := hneg_sound c.gates[i].left c.gates[i].negLeft hgl
        have hrv := hneg_sound c.gates[i].right c.gates[i].negRight hgr
        have hev_i : ∀ x : Fin 16, evalWire c.gates x (4 + i) =
            (xor (evalWire c.gates x c.gates[i].left) c.gates[i].negLeft &&
             xor (evalWire c.gates x c.gates[i].right) c.gates[i].negRight) :=
          fun x => evalWire_gate c.gates x hi hgl hgr
        cases hL : applyWireNeg (wmap c.gates[i].left) c.gates[i].negLeft with
        | inl bl =>
          rw [hL] at hlv
          cases bl
          · -- left = false -> gate is false
            refine ⟨newGs, fun u => if u = 4 + i then .inl false else wmap u,
                    hnewWf, by omega, fun ht => by have := hlen_lt (by omega); omega, ?_⟩
            intro w hw
            by_cases hweq : w = 4 + i
            · subst hweq; simp only [ite_true]; intro x; rw [hev_i x, hlv x]; rfl
            · simp only [hweq, ite_false]; exact hmap w (by omega)
          · -- left = true -> gate = right
            let rval := applyWireNeg (wmap c.gates[i].right) c.gates[i].negRight
            refine ⟨newGs, fun u => if u = 4 + i then rval else wmap u,
                    hnewWf, by omega, fun ht => by have := hlen_lt (by omega); omega, ?_⟩
            intro w hw
            by_cases hweq : w = 4 + i
            · subst hweq; simp only [ite_true, rval]
              cases hR : applyWireNeg (wmap c.gates[i].right) c.gates[i].negRight with
              | inl br =>
                rw [hR] at hrv; intro x; rw [hev_i x, hlv x, hrv x]; rfl
              | inr pr =>
                rcases pr with ⟨r', nr'⟩; rw [hR] at hrv
                exact ⟨hrv.1, fun x => by rw [hev_i x, hlv x, hrv.2 x]; rfl⟩
            · simp only [hweq, ite_false]; exact hmap w (by omega)
        | inr pl =>
          rcases pl with ⟨l', nl'⟩; rw [hL] at hlv
          cases hR : applyWireNeg (wmap c.gates[i].right) c.gates[i].negRight with
          | inl br =>
            rw [hR] at hrv
            cases br
            · -- right = false -> gate is false
              refine ⟨newGs, fun u => if u = 4 + i then .inl false else wmap u,
                      hnewWf, by omega, fun ht => by have := hlen_lt (by omega); omega, ?_⟩
              intro w hw
              by_cases hweq : w = 4 + i
              · subst hweq; simp only [ite_true]; intro x; rw [hev_i x, hrv x]; simp
              · simp only [hweq, ite_false]; exact hmap w (by omega)
            · -- right = true -> gate = left
              refine ⟨newGs, fun u => if u = 4 + i then .inr (l', nl') else wmap u,
                      hnewWf, by omega, fun ht => by have := hlen_lt (by omega); omega, ?_⟩
              intro w hw
              by_cases hweq : w = 4 + i
              · subst hweq; simp only [ite_true]
                exact ⟨hlv.1, fun x => by rw [hev_i x, hrv x, hlv.2 x]; simp⟩
              · simp only [hweq, ite_false]; exact hmap w (by omega)
          | inr pr =>
            rcases pr with ⟨r', nr'⟩; rw [hR] at hrv
            let ng : AigGate := ⟨l', r', nl', nr'⟩
            let newGs' := newGs ++ [ng]
            have hnewWf' : gatesWellFormed 4 newGs' :=
              gatesWellFormed_append_singleton hnewWf hlv.1 hrv.1
            have hlen' : newGs'.length = newGs.length + 1 := by simp [newGs']
            refine ⟨newGs', fun u => if u = 4 + i then .inr (4 + newGs.length, false) else wmap u,
                    hnewWf', by omega, fun ht => by have := hlen_lt (by omega); omega, ?_⟩
            intro w hw
            by_cases hweq : w = 4 + i
            · subst hweq; simp only [ite_true]
              refine ⟨by omega, fun x => ?_⟩
              simp only [Bool.xor_false, newGs', evalWire_snoc, Nat.lt_irrefl, ite_false, ite_true]
              rw [hev_i x, hlv.2 x, hrv.2 x]
            · simp only [hweq, ite_false]
              have hm := hmap w (by omega)
              cases hwv : wmap w with
              | inl b => rw [hwv] at hm; exact hm
              | inr q =>
                rcases q with ⟨w', fl'⟩; rw [hwv] at hm
                refine ⟨by omega, fun x => ?_⟩
                simp only [newGs', evalWire_snoc, hm.1, ite_true]
                exact hm.2 x
  rcases hfold c.gates.length (Nat.le_refl _) with ⟨newGs, wmap, hnewWf, _, hnewLen, hmap⟩
  cases hout : c.out with
  | const b =>
    refine ⟨{ gates := newGs, out := .const b }, ⟨hnewWf, trivial⟩, hnewLen htarget, ?_⟩
    funext x; simp [evalAig, hout]
  | wire idx neg =>
    have hidx : idx < 4 + c.gates.length := by have h2 := hwf.2; rw [hout] at h2; exact h2
    have hm := hmap idx hidx
    cases hwm : wmap idx with
    | inl b =>
      rw [hwm] at hm
      refine ⟨{ gates := newGs, out := .const (xor b neg) }, ⟨hnewWf, trivial⟩, hnewLen htarget, ?_⟩
      funext x
      simp only [evalAig, hout]
      exact (congrArg (xor · neg) (hm x)).symm
    | inr p =>
      rcases p with ⟨w', fl⟩; rw [hwm] at hm
      refine ⟨{ gates := newGs, out := .wire w' (xor fl neg) }, ⟨hnewWf, hm.1⟩, hnewLen htarget, ?_⟩
      funext x
      simp only [evalAig, hout]
      change xor (evalWire newGs x w') (xor fl neg) = xor (evalWire c.gates x idx) neg
      rw [← hm.2 x]
      cases evalWire newGs x w' <;> cases fl <;> cases neg <;> rfl

/-- Eliminate a dead internal gate `target < c.gates.length - 1` not read by any later gate
    or by the output, shifting wire indices `> 4 + target` down by 1. -/
private theorem exists_elim_dead_gate (c : AigCircuit) (hwf : c.WellFormed)
    (target : Nat) (htarget : target < c.gates.length)
    (hdead_gates : ∀ i (hi : i < c.gates.length), target < i →
      c.gates[i].left ≠ 4 + target ∧ c.gates[i].right ≠ 4 + target)
    (hdead_out : ∀ idx neg, c.out = .wire idx neg → idx ≠ 4 + target) :
    ∃ c' : AigCircuit, c'.WellFormed ∧ c'.gates.length < c.gates.length ∧ evalAig c' = evalAig c := by
  let shift (w : Nat) : Nat := if w > 4 + target then w - 1 else w
  let shiftGate (g : AigGate) : AigGate := ⟨shift g.left, shift g.right, g.negLeft, g.negRight⟩
  let newGs : List AigGate := c.gates.take target ++ (c.gates.drop (target + 1)).map shiftGate
  have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
  have hlen : newGs.length = c.gates.length - 1 := by
    simp [newGs, List.length_take, List.length_drop]; omega
  have hnew_get : ∀ i (hi : i < newGs.length),
      newGs[i] = if h : i < target then c.gates[i] else shiftGate c.gates[i + 1] := by
    intro i hi
    unfold newGs
    by_cases hlt : i < target
    · have htlen : i < (c.gates.take target).length := by rw [List.length_take]; omega
      simp only [List.getElem_append_left htlen, List.getElem_take, hlt, dite_true]
    · have htlen : (c.gates.take target).length = target := by rw [List.length_take]; omega
      simp only [List.getElem_append_right (by omega : (c.gates.take target).length ≤ i),
                 htlen, List.getElem_map, List.getElem_drop, hlt, dite_false]
      have hidx : target + 1 + (i - target) = i + 1 := by omega
      simp [hidx]
  have hnewWf : gatesWellFormed 4 newGs := by
    rw [gatesWellFormed_iff]
    intro i hi
    rw [hnew_get i hi]
    by_cases hlt : i < target
    · simp only [hlt, dite_true]; exact hwf_idx i (by omega)
    · simp only [hlt, dite_false, shiftGate, shift]
      have h1 := (hwf_idx (i + 1) (by omega)).1
      have h2 := (hwf_idx (i + 1) (by omega)).2
      have hne1 := (hdead_gates (i + 1) (by omega) (by omega)).1
      have hne2 := (hdead_gates (i + 1) (by omega) (by omega)).2
      constructor <;> split <;> omega
  have hsync : ∀ (x : Fin 16) (n : Nat), n ≤ newGs.length →
      ∀ w < 4 + n,
        evalWire newGs x w = evalWire c.gates x (if w < 4 + target then w else w + 1) := by
    intro x n
    induction n with
    | zero =>
      intro _ w hw
      have hlt : w < 4 + target := by omega
      simp only [hlt, ite_true]
      rw [evalWire_lt4 newGs x hw, evalWire_lt4 c.gates x hw]
    | succ n ih =>
      intro hn w hw
      by_cases hwn : w < 4 + n
      · exact ih (by omega) w hwn
      · have hweq : w = 4 + n := by omega
        subst hweq
        have hnewWf_idx := (gatesWellFormed_iff 4 newGs).mp hnewWf
        have hnl := (hnewWf_idx n (by omega)).1
        have hnr := (hnewWf_idx n (by omega)).2
        rw [evalWire_gate newGs x (by omega) hnl hnr, hnew_get n (by omega)]
        by_cases hnt : n < target
        · have hwlt : 4 + n < 4 + target := by omega
          simp only [hnt, dite_true, hwlt, ite_true]
          have hgl := (hwf_idx n (by omega)).1
          have hgr := (hwf_idx n (by omega)).2
          rw [evalWire_gate c.gates x (by omega) hgl hgr]
          have hl1 := ih (by omega) c.gates[n].left hgl
          have hr1 := ih (by omega) c.gates[n].right hgr
          have hll : c.gates[n].left < 4 + target := by omega
          have hrr : c.gates[n].right < 4 + target := by omega
          simp only [hll, hrr, ite_true] at hl1 hr1
          rw [hl1, hr1]
        · have hwge : ¬ (4 + n < 4 + target) := by omega
          simp only [hnt, dite_false, hwge, ite_false, shiftGate]
          have hgl := (hwf_idx (n + 1) (by omega)).1
          have hgr := (hwf_idx (n + 1) (by omega)).2
          have hne1 := (hdead_gates (n + 1) (by omega) (by omega)).1
          have hne2 := (hdead_gates (n + 1) (by omega) (by omega)).2
          have h4n1 : 4 + n + 1 = 4 + (n + 1) := by omega
          rw [h4n1, evalWire_gate c.gates x (by omega) hgl hgr]
          have hsh : ∀ u, u < 4 + (n + 1) → u ≠ 4 + target →
              evalWire newGs x (shift u) = evalWire c.gates x u := by
            intro u hu hune
            have hsu : shift u < 4 + n := by unfold shift; split <;> omega
            have hih := ih (by omega) (shift u) hsu
            have hback : (if shift u < 4 + target then shift u else shift u + 1) = u := by
              unfold shift; split <;> split <;> omega
            rwa [hback] at hih
          rw [hsh _ hgl hne1, hsh _ hgr hne2]
  let newOut : AigOutput :=
    match c.out with
    | .const b => .const b
    | .wire idx neg => .wire (shift idx) neg
  refine ⟨{ gates := newGs, out := newOut }, ⟨hnewWf, ?_⟩, by simp [hlen]; omega, ?_⟩
  · cases hout : c.out with
    | const b => simp [newOut, hout, outWellFormed]
    | wire idx neg =>
      have hidx : idx < 4 + c.gates.length := by have h2 := hwf.2; rw [hout] at h2; exact h2
      have hne := hdead_out idx neg hout
      simp only [newOut, hout, outWellFormed, shift, hlen]
      split <;> omega
  · funext x
    cases hout : c.out with
    | const b => simp [evalAig, newOut, hout]
    | wire idx neg =>
      have hidx : idx < 4 + c.gates.length := by have h2 := hwf.2; rw [hout] at h2; exact h2
      have hne := hdead_out idx neg hout
      simp only [evalAig, newOut, hout]
      change xor (evalWire newGs x (shift idx)) neg = xor (evalWire c.gates x idx) neg
      have hsu : shift idx < 4 + newGs.length := by unfold shift; split <;> omega
      have hih := hsync x newGs.length (Nat.le_refl _) (shift idx) hsu
      have hback : (if shift idx < 4 + target then shift idx else shift idx + 1) = idx := by
        unfold shift; split <;> split <;> omega
      rw [hback] at hih
      rw [hih]

/-- Normalize one gate so `left ≤ right` (swapping inputs if `left > right`). -/
def normGate (g : AigGate) : AigGate :=
  if g.left ≤ g.right then g else ⟨g.right, g.left, g.negRight, g.negLeft⟩

def normCircuitLR (c : AigCircuit) : AigCircuit :=
  { gates := c.gates.map normGate, out := c.out }

private theorem normCircuitLR_spec (c : AigCircuit) (hwf : c.WellFormed) :
    (normCircuitLR c).WellFormed ∧
    (normCircuitLR c).gates.length = c.gates.length ∧
    evalAig (normCircuitLR c) = evalAig c ∧
    (∀ i (hi : i < (normCircuitLR c).gates.length), (normCircuitLR c).gates[i].left ≤ (normCircuitLR c).gates[i].right) := by
  have hlen : (normCircuitLR c).gates.length = c.gates.length := List.length_map _
  have hwf_gs : gatesWellFormed 4 (normCircuitLR c).gates := by
    have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
    rw [gatesWellFormed_iff]
    intro i hi
    rw [hlen] at hi
    simp only [normCircuitLR, List.getElem_map, normGate]
    have ⟨h1, h2⟩ := hwf_idx i hi
    split <;> exact ⟨by omega, by omega⟩
  have hev_gs : ∀ (w : Array Bool) (gs : List AigGate),
      evalGates w (gs.map normGate) = evalGates w gs := by
    intro w gs
    induction gs generalizing w with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map, evalGates, normGate]
      split
      · exact ih _
      · have hcomm : (xor (getWire w g.right) g.negRight && xor (getWire w g.left) g.negLeft) =
            (xor (getWire w g.left) g.negLeft && xor (getWire w g.right) g.negRight) := Bool.and_comm _ _
        rw [hcomm]; exact ih _
  refine ⟨⟨hwf_gs, by rw [hlen]; exact hwf.2⟩, hlen, ?_, ?_⟩
  · funext x; simp [evalAig, normCircuitLR, hev_gs]
  · intro i hi
    rw [hlen] at hi
    simp only [normCircuitLR, List.getElem_map, normGate]
    split
    · omega
    · dsimp; omega

/-- Strict colexicographic ordering key `(right, left, negLeft, negRight)` for a gate under budget `k`. -/
@[inline] def boolBit (b : Bool) : Nat := if b then 1 else 0

@[inline] def gateKey (k : Nat) (g : AigGate) : Nat :=
  ((g.right * (4 + k) + g.left) * 2 + boolBit g.negLeft) * 2 + boolBit g.negRight

private theorem gateKey_lt_bound {k : Nat} {g : AigGate} (hl : g.left < 4 + k) (hr : g.right < 4 + k) :
    gateKey k g < (4 + k) * (4 + k) * 4 := by
  unfold gateKey boolBit
  have hmul : g.right * (4 + k) + g.left < (4 + k) * (4 + k) := by
    have h1 : g.right + 1 ≤ 4 + k := hr
    have h2 : (g.right + 1) * (4 + k) ≤ (4 + k) * (4 + k) := Nat.mul_le_mul_right (4 + k) h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  cases g.negLeft <;> cases g.negRight <;> simp <;> omega

private theorem gateKey_injective {k : Nat} {g1 g2 : AigGate}
    (hl1 : g1.left < 4 + k) (hl2 : g2.left < 4 + k)
    (heq : gateKey k g1 = gateKey k g2) : g1 = g2 := by
  rcases g1 with ⟨l1, r1, nl1, nr1⟩
  rcases g2 with ⟨l2, r2, nl2, nr2⟩
  unfold gateKey boolBit at heq
  dsimp only at heq hl1 hl2
  have hnr : nr1 = nr2 := by cases nr1 <;> cases nr2 <;> simp_all <;> omega
  subst hnr
  have hnl : nl1 = nl2 := by cases nl1 <;> cases nl2 <;> cases nr1 <;> simp_all <;> omega
  subst hnl
  have hpair : r1 * (4 + k) + l1 = r2 * (4 + k) + l2 := by
    cases nl1 <;> cases nr1 <;> simp_all <;> omega
  have hmod : (r1 * (4 + k) + l1) % (4 + k) = (r2 * (4 + k) + l2) % (4 + k) := congrArg (· % (4 + k)) hpair
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hmod
  subst hmod
  have hr : r1 = r2 := by
    have hmul : r1 * (4 + k) = r2 * (4 + k) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  subst hr; rfl

private theorem gateKey_le_right {k : Nat} {g1 g2 : AigGate}
    (hl1 : g1.left < 4 + k) (hl2 : g2.left < 4 + k)
    (hlt : gateKey k g1 < gateKey k g2) : g1.right ≤ g2.right := by
  rcases g1 with ⟨l1, r1, nl1, nr1⟩
  rcases g2 with ⟨l2, r2, nl2, nr2⟩
  unfold gateKey boolBit at hlt
  dsimp only at hl1 hl2 hlt ⊢
  by_cases h : r1 ≤ r2
  · exact h
  · exfalso
    have hge : r2 + 1 ≤ r1 := by omega
    have hm : (r2 + 1) * (4 + k) ≤ r1 * (4 + k) := Nat.mul_le_mul_right (4 + k) hge
    rw [Nat.add_mul, Nat.one_mul] at hm
    cases nl1 <;> cases nr1 <;> cases nl2 <;> cases nr2 <;> simp at hlt <;> omega

/-- Full canonical structural properties of a minimal AIG circuit `c` (matching all 5 symmetry
    breakers in `aigSatEncoding`). -/
def CanonicalAig (c : AigCircuit) : Prop :=
  c.WellFormed ∧
  (c.gates.length > 0 → ∃ neg, c.out = .wire (4 + c.gates.length - 1) neg) ∧
  (∀ i (hi : i < c.gates.length), c.gates[i].left < c.gates[i].right) ∧
  (∀ i (hi : i < c.gates.length),
    (∃ x : Fin 16, evalWire c.gates x (4 + i) = true) ∧
    (∃ x : Fin 16, evalWire c.gates x (4 + i) = false)) ∧
  (∀ i (hi : i + 1 < c.gates.length),
    ∃ g', ∃ (hg' : g' < c.gates.length), i < g' ∧
      (c.gates[g'].left = 4 + i ∨ c.gates[g'].right = 4 + i)) ∧
  (∀ g (hg : g < c.gates.length) (h : Nat) (_hh : h < g),
    c.gates[g].right = 4 + h →
      c.gates[g].left ≠ c.gates[h].left ∧ c.gates[g].left ≠ c.gates[h].right) ∧
  (∀ g (hg : g + 1 < c.gates.length),
    gateKey c.gates.length c.gates[g] < gateKey c.gates.length c.gates[g + 1])

/-- Properties implied purely by size-minimality of a `left < right` circuit. -/
private def MinSizeProps (f : TruthTable4) (c : AigCircuit) : Prop :=
  c.WellFormed ∧ evalAig c = f ∧
  (∀ c' : AigCircuit, c'.WellFormed → evalAig c' = f → c.gates.length ≤ c'.gates.length) ∧
  (∀ i (hi : i < c.gates.length), c.gates[i].left < c.gates[i].right)

private theorem minSizeProps_out_last {f : TruthTable4} {c : AigCircuit} (hm : MinSizeProps f c)
    (hpos : c.gates.length > 0) : ∃ neg, c.out = .wire (4 + c.gates.length - 1) neg := by
  rcases hm with ⟨hwf, hev, hmin, _⟩
  cases hout : c.out with
  | const b =>
    exfalso
    have h0 := hmin { gates := [], out := .const b } ⟨trivial, trivial⟩ (by funext x; rw [← hev]; simp [evalAig, hout])
    dsimp at h0; omega
  | wire idx neg =>
    by_cases hlt4 : idx < 4
    · exfalso
      have hc0 : evalAig { gates := [], out := .wire idx neg } = f := by
        funext x; rw [← hev]; simp only [evalAig, hout]
        change xor (evalWire [] x idx) neg = xor (evalWire c.gates x idx) neg
        rw [evalWire_lt4 [] x hlt4, evalWire_lt4 c.gates x hlt4]
      have h0 := hmin { gates := [], out := .wire idx neg } ⟨trivial, hlt4⟩ hc0
      dsimp at h0; omega
    · have hidx : idx < 4 + c.gates.length := by have h2 := hwf.2; rw [hout] at h2; exact h2
      by_cases hlast : idx = 4 + c.gates.length - 1
      · exact ⟨neg, by rw [hlast]⟩
      · exfalso
        let k := idx - 4 + 1
        have hk_lt : k < c.gates.length := by omega
        let c' : AigCircuit := { gates := c.gates.take k, out := .wire idx neg }
        have hlen' : c'.gates.length = k := by simp [c', List.length_take]; omega
        have hwf' : c'.WellFormed := ⟨gatesWellFormed_take k hwf.1, by simp [c', outWellFormed, hlen']; omega⟩
        have hev' : evalAig c' = f := by
          funext x; rw [← hev]; simp only [evalAig, hout, c']
          change xor (evalWire (c.gates.take k) x idx) neg = xor (evalWire c.gates x idx) neg
          rw [evalWire_take c.gates x (by omega) (by omega)]
        have h0 := hmin c' hwf' hev'
        omega

private theorem minSizeProps_nonconst {f : TruthTable4} {c : AigCircuit} (hm : MinSizeProps f c)
    (i : Nat) (hi : i < c.gates.length) :
    (∃ x : Fin 16, evalWire c.gates x (4 + i) = true) ∧
    (∃ x : Fin 16, evalWire c.gates x (4 + i) = false) := by
  rcases hm with ⟨hwf, hev, hmin, _⟩
  constructor
  · exact Classical.byContradiction fun hno => by
      have hall : ∀ x : Fin 16, evalWire c.gates x (4 + i) = false := fun x => by
        cases hv : evalWire c.gates x (4 + i)
        · rfl
        · exact (hno ⟨x, hv⟩).elim
      rcases exists_elim_gate c hwf i hi (.inl false) hall with ⟨c', hwf', hlt', hev'⟩
      have := hmin c' hwf' (hev'.trans hev); omega
  · exact Classical.byContradiction fun hno => by
      have hall : ∀ x : Fin 16, evalWire c.gates x (4 + i) = true := fun x => by
        cases hv : evalWire c.gates x (4 + i)
        · exact (hno ⟨x, hv⟩).elim
        · rfl
      rcases exists_elim_gate c hwf i hi (.inl true) hall with ⟨c', hwf', hlt', hev'⟩
      have := hmin c' hwf' (hev'.trans hev); omega

private theorem minSizeProps_fanout {f : TruthTable4} {c : AigCircuit} (hm : MinSizeProps f c)
    (i : Nat) (hi : i + 1 < c.gates.length) :
    ∃ g', ∃ (hg' : g' < c.gates.length), i < g' ∧
      (c.gates[g'].left = 4 + i ∨ c.gates[g'].right = 4 + i) := by
  have ⟨neg, hout⟩ := minSizeProps_out_last hm (by omega)
  rcases hm with ⟨hwf, hev, hmin, _⟩
  exact Classical.byContradiction fun hno => by
    have hdg : ∀ j (hj : j < c.gates.length), i < j →
        c.gates[j].left ≠ 4 + i ∧ c.gates[j].right ≠ 4 + i := by
      intro j hj hij
      constructor <;> intro heq <;> exact hno ⟨j, hj, hij, by simp [heq]⟩
    have hdo : ∀ idx ng, c.out = .wire idx ng → idx ≠ 4 + i := by
      intro idx ng hco; rw [hout] at hco; injection hco with h1 _; omega
    rcases exists_elim_dead_gate c hwf i (by omega) hdg hdo with ⟨c', hwf', hlt', hev'⟩
    have := hmin c' hwf' (hev'.trans hev); omega

private theorem minSizeProps_nodup_gates {f : TruthTable4} {c : AigCircuit} (hm : MinSizeProps f c)
    (g1 g2 : Nat) (h12 : g1 < g2) (hg2 : g2 < c.gates.length) :
    c.gates[g1] ≠ c.gates[g2] := by
  intro heq
  rcases hm with ⟨hwf, hev, hmin, _⟩
  have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
  have ⟨hl1, hr1⟩ := hwf_idx g1 (by omega)
  have ⟨hl2, hr2⟩ := hwf_idx g2 hg2
  have hsame : ∀ x : Fin 16, evalWire c.gates x (4 + g2) = xor (evalWire c.gates x (4 + g1)) false := by
    intro x
    rw [Bool.xor_false, evalWire_gate c.gates x hg2 hl2 hr2,
        evalWire_gate c.gates x (by omega) hl1 hr1, heq]
  rcases exists_elim_gate c hwf g2 hg2 (.inr (4 + g1, false)) ⟨by omega, hsame⟩ with ⟨c', hwf', hlt', hev'⟩
  have := hmin c' hwf' (hev'.trans hev); omega

private def circuitWeight (gs : List AigGate) : Nat :=
  (gs.map (fun g => g.left + g.right)).sum

private theorem list_sum_set {l : List Nat} {i v : Nat} (hi : i < l.length) :
    (l.set i v).sum + l[i] = l.sum + v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp; omega
    | succ j =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih (by simp at hi; omega)
      omega

private def noReconv (gs : List AigGate) : Prop :=
  ∀ g (hg : g < gs.length) (h : Nat) (_hh : h < g),
    gs[g].right = 4 + h → gs[g].left ≠ gs[h].left ∧ gs[g].left ≠ gs[h].right

/-- Stage 1 + Stage 2: Every circuit computing `f` has a size-minimal, `left < right`,
    no-`(a, h)` reconvergent equivalent circuit of size ≤ `c0.gates.length`. -/
private theorem exists_minSize_noReconv {f : TruthTable4} {s : Nat} (hub : AigUB f s) :
    ∃ c : AigCircuit, c.gates.length ≤ s ∧ MinSizeProps f c ∧ noReconv c.gates := by
  -- Stage 1: minimize `c.gates.length` via strong induction on `s`
  have hmin_sz : ∀ k, AigUB f k →
      ∃ c : AigCircuit, c.gates.length ≤ k ∧ MinSizeProps f c := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih
    rintro ⟨c, hwf, hlen, hev⟩
    by_cases hex : ∃ m < c.gates.length, AigUB f m
    · rcases hex with ⟨m, hm, hubm⟩
      rcases ih m (by omega) hubm with ⟨c', hle', hmp'⟩
      exact ⟨c', by omega, hmp'⟩
    · have hmin : ∀ c' : AigCircuit, c'.WellFormed → evalAig c' = f → c.gates.length ≤ c'.gates.length := by
        intro c' hwf' hev'
        rcases Nat.lt_or_ge c'.gates.length c.gates.length with hlt | hge
        · exact (hex ⟨c'.gates.length, hlt, ⟨c', hwf', Nat.le_refl _, hev'⟩⟩).elim
        · exact hge
      rcases normCircuitLR_spec c hwf with ⟨hwfn, hlenn, hevn, hlelr⟩
      refine ⟨normCircuitLR c, by omega, hwfn, hevn.trans hev, fun c' hw' he' => by rw [hlenn]; exact hmin c' hw' he', ?_⟩
      intro i hi
      have hle := hlelr i hi
      by_cases heq : (normCircuitLR c).gates[i].left = (normCircuitLR c).gates[i].right
      · exfalso
        have hwf_idx := (gatesWellFormed_iff 4 (normCircuitLR c).gates).mp hwfn.1
        have ⟨hl, hr⟩ := hwf_idx i hi
        let g := (normCircuitLR c).gates[i]
        have hgw : ∀ x : Fin 16, evalWire (normCircuitLR c).gates x (4 + i) =
            (xor (evalWire (normCircuitLR c).gates x g.left) g.negLeft &&
             xor (evalWire (normCircuitLR c).gates x g.left) g.negRight) := fun x => by
          have := evalWire_gate (normCircuitLR c).gates x hi hl hr
          simpa [g, heq] using this
        by_cases hneg : g.negLeft = g.negRight
        · have hrep : ∀ x : Fin 16, evalWire (normCircuitLR c).gates x (4 + i) =
              xor (evalWire (normCircuitLR c).gates x g.left) g.negLeft := fun x => by
            rw [hgw x, hneg]; cases xor (evalWire (normCircuitLR c).gates x g.left) g.negRight <;> rfl
          rcases exists_elim_gate (normCircuitLR c) hwfn i hi (.inr (g.left, g.negLeft)) ⟨hl, hrep⟩ with ⟨c', hw', hlt', he'⟩
          have := hmin c' hw' (he'.trans (hevn.trans hev)); omega
        · have hrep : ∀ x : Fin 16, evalWire (normCircuitLR c).gates x (4 + i) = false := fun x => by
            rw [hgw x]
            cases h1 : evalWire (normCircuitLR c).gates x g.left <;>
            cases h2 : g.negLeft <;> cases h3 : g.negRight <;> simp_all
          rcases exists_elim_gate (normCircuitLR c) hwfn i hi (.inl false) hrep with ⟨c', hw', hlt', he'⟩
          have := hmin c' hw' (he'.trans (hevn.trans hev)); omega
      · omega
  rcases hmin_sz s hub with ⟨c0, hlen0, hmp0⟩
  -- Stage 2: among all circuits with `MinSizeProps f c`, minimize `circuitWeight c.gates`
  have hmin_wt : ∀ w, (∃ c : AigCircuit, circuitWeight c.gates = w ∧ MinSizeProps f c) →
      ∃ c : AigCircuit, MinSizeProps f c ∧ noReconv c.gates := by
    intro w
    refine Nat.strongRecOn w ?_
    intro w ih
    rintro ⟨c, hcw, hmp⟩
    by_cases hnr : noReconv c.gates
    · exact ⟨c, hmp, hnr⟩
    · have hex_bad : ∃ g, ∃ (hg : g < c.gates.length), ∃ (h : Nat), ∃ (_hh : h < g),
          c.gates[g].right = 4 + h ∧ (c.gates[g].left = c.gates[h].left ∨ c.gates[g].left = c.gates[h].right) :=
        Classical.byContradiction fun hno => hnr fun g hg h hh hr =>
          ⟨fun h1 => hno ⟨g, hg, h, hh, hr, Or.inl h1⟩,
           fun h2 => hno ⟨g, hg, h, hh, hr, Or.inr h2⟩⟩
      rcases hex_bad with ⟨g, hg, h, hh, hgr, hshared⟩
      rcases hmp with ⟨hwf, hev, hmin, hlr⟩
      have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
      have ⟨hgl, hgr_lt⟩ := hwf_idx g hg
      have ⟨hhl, hhr⟩ := hwf_idx h (by omega)
      have hhlr : c.gates[h].left < c.gates[h].right := hlr h (by omega)
      let a := c.gates[g].left
      let p := c.gates[g].negLeft
      let q := c.gates[g].negRight
      have hab : ∃ (b : Nat) (na nb : Bool),
          b < 4 + h ∧ a ≠ b ∧
          (∀ x : Fin 16, evalWire c.gates x (4 + h) =
            (xor (evalWire c.gates x a) na && xor (evalWire c.gates x b) nb)) := by
        rcases hshared with h1 | h2
        · refine ⟨c.gates[h].right, c.gates[h].negLeft, c.gates[h].negRight, hhr, by omega, fun x => ?_⟩
          rw [evalWire_gate c.gates x (by omega) hhl hhr]; simp [a, h1]
        · refine ⟨c.gates[h].left, c.gates[h].negRight, c.gates[h].negLeft, hhl, by omega, fun x => ?_⟩
          rw [evalWire_gate c.gates x (by omega) hhl hhr, Bool.and_comm]; simp [a, h2]
      rcases hab with ⟨b, na, nb, hb_lt, hab_ne, hval_h⟩
      have hval_g : ∀ x : Fin 16, evalWire c.gates x (4 + g) =
          (xor (evalWire c.gates x a) p &&
           xor (xor (evalWire c.gates x a) na && xor (evalWire c.gates x b) nb) q) := fun x => by
        rw [evalWire_gate c.gates x hg hgl hgr_lt, hgr, hval_h x]
      cases hq : q
      · by_cases hpna : p = na
        · exfalso
          have hrep : ∀ x : Fin 16, evalWire c.gates x (4 + g) = xor (evalWire c.gates x (4 + h)) false := fun x => by
            rw [hval_g x, hval_h x, hq, hpna]
            cases evalWire c.gates x a <;> cases evalWire c.gates x b <;> cases na <;> cases nb <;> rfl
          rcases exists_elim_gate c hwf g hg (.inr (4 + h, false)) ⟨by omega, hrep⟩ with ⟨c', hw', hlt', he'⟩
          have := hmin c' hw' (he'.trans hev); omega
        · exfalso
          have hrep : ∀ x : Fin 16, evalWire c.gates x (4 + g) = false := fun x => by
            rw [hval_g x, hq]
            cases h1 : evalWire c.gates x a <;> cases h2 : evalWire c.gates x b <;>
            cases h3 : p <;> cases h4 : na <;> cases h5 : nb <;> simp_all
          rcases exists_elim_gate c hwf g hg (.inl false) hrep with ⟨c', hw', hlt', he'⟩
          have := hmin c' hw' (he'.trans hev); omega
      · by_cases hpna : p = na
        · let ng := normGate ⟨a, b, p, !nb⟩
          let newGs := c.gates.set g ng
          let c' : AigCircuit := { gates := newGs, out := c.out }
          have hlen' : newGs.length = c.gates.length := List.length_set
          have hwf' : c'.WellFormed := by
            refine ⟨?_, by simp [c', hlen']; exact hwf.2⟩
            rw [gatesWellFormed_iff]
            intro i hi
            rw [hlen'] at hi
            by_cases hig : i = g
            · subst hig
              have hget_g : newGs[i]'(by omega) = ng := List.getElem_set_self (by omega)
              rw [hget_g]; unfold ng normGate
              split <;> dsimp <;> exact ⟨by omega, by omega⟩
            · have hget_i : newGs[i]'(by omega) = c.gates[i] := List.getElem_set_ne (Ne.symm hig) (by omega)
              rw [hget_i]; exact hwf_idx i hi
          have hlr' : ∀ i (hi : i < newGs.length), newGs[i].left < newGs[i].right := by
            intro i hi; rw [hlen'] at hi
            by_cases hig : i = g
            · subst i
              have hget_g : newGs[g]'(by omega) = ng := List.getElem_set_self (by omega)
              rw [hget_g]; unfold ng normGate; dsimp only
              split <;> dsimp only <;> omega
            · have hget_i : newGs[i]'(by omega) = c.gates[i] := List.getElem_set_ne (Ne.symm hig) (by omega)
              rw [hget_i]; exact hlr i hi
          have hwire_eq : ∀ (x : Fin 16) (n : Nat), n ≤ c.gates.length →
              ∀ u < 4 + n, evalWire newGs x u = evalWire c.gates x u := by
            intro x n
            induction n with
            | zero => intro _ u hu; rw [evalWire_lt4 newGs x hu, evalWire_lt4 c.gates x hu]
            | succ n ihn =>
              intro hn u hu
              by_cases hun : u < 4 + n
              · exact ihn (by omega) u hun
              · have hueq : u = 4 + n := by omega
                subst hueq
                have hwf'_idx := (gatesWellFormed_iff 4 newGs).mp hwf'.1
                have hnl := (hwf'_idx n (by omega)).1
                have hnr' := (hwf'_idx n (by omega)).2
                have hol := (hwf_idx n (by omega)).1
                have hor := (hwf_idx n (by omega)).2
                rw [evalWire_gate newGs x (by omega) hnl hnr']
                by_cases hng : n = g
                · subst n
                  rw [hval_g x, hq]
                  have hget_n : newGs[g]'(by omega) = ng := List.getElem_set_self (by simp; omega)
                  rw [hget_n]; unfold ng normGate; dsimp only
                  have ha_lt : a < 4 + g := hgl
                  have hb_lt' : b < 4 + g := by omega
                  split
                  · dsimp only
                    rw [ihn (by omega) a ha_lt, ihn (by omega) b hb_lt', hpna]
                    cases evalWire c.gates x a <;> cases evalWire c.gates x b <;> cases na <;> cases nb <;> rfl
                  · dsimp only
                    rw [ihn (by omega) b hb_lt', ihn (by omega) a ha_lt, hpna]
                    cases evalWire c.gates x a <;> cases evalWire c.gates x b <;> cases na <;> cases nb <;> rfl
                · rw [evalWire_gate c.gates x (by omega) hol hor]
                  have hget_n : newGs[n]'(by omega) = c.gates[n]'(by omega) := List.getElem_set_ne (Ne.symm hng) (by simp; omega)
                  rw [hget_n, ihn (by omega) _ hol, ihn (by omega) _ hor]
          have hev' : evalAig c' = f := by
            funext x; rw [← hev]
            cases hout : c.out with
            | const bv => simp [evalAig, c', hout]
            | wire idx neg =>
              have hidx : idx < 4 + c.gates.length := by have h2 := hwf.2; rw [hout] at h2; exact h2
              simp only [evalAig, c', hout]
              change xor (evalWire newGs x idx) neg = xor (evalWire c.gates x idx) neg
              rw [hwire_eq x c.gates.length (Nat.le_refl _) idx hidx]
          have hwt_lt : circuitWeight newGs < w := by
            rw [← hcw]; unfold circuitWeight
            have hmap_set : newGs.map (fun gt => gt.left + gt.right) =
                (c.gates.map (fun gt => gt.left + gt.right)).set g (ng.left + ng.right) := by
              simp [newGs, List.map_set]
            rw [hmap_set]
            have hsum := list_sum_set (l := c.gates.map (fun gt => gt.left + gt.right))
              (i := g) (v := ng.left + ng.right) (by simp [hg])
            simp only [List.getElem_map] at hsum
            have hng_sum : ng.left + ng.right = a + b := by
              unfold ng normGate; split <;> dsimp <;> omega
            have hcur_sum : c.gates[g].left + c.gates[g].right = a + (4 + h) := by
              simp [a, hgr]
            omega
          have hmp' : MinSizeProps f c' := ⟨hwf', hev', fun c2 hw2 he2 => by simp [c', hlen']; exact hmin c2 hw2 he2, hlr'⟩
          exact ih (circuitWeight newGs) hwt_lt ⟨c', rfl, hmp'⟩
        · exfalso
          have hrep : ∀ x : Fin 16, evalWire c.gates x (4 + g) = xor (evalWire c.gates x a) p := fun x => by
            rw [hval_g x, hq]
            cases h1 : evalWire c.gates x a <;> cases h2 : evalWire c.gates x b <;>
            cases h3 : p <;> cases h4 : na <;> cases h5 : nb <;> simp_all
          rcases exists_elim_gate c hwf g hg (.inr (a, p)) ⟨hgl, hrep⟩ with ⟨c', hw', hlt', he'⟩
          have := hmin c' hw' (he'.trans hev); omega
  rcases hmin_wt (circuitWeight c0.gates) ⟨c0, rfl, hmp0⟩ with ⟨c1, hmp1, hnr1⟩
  have hle1 : c1.gates.length ≤ s := by
    have := hmp1.2.2.1 c0 hmp0.1 hmp0.2.1
    omega
  exact ⟨c1, hle1, hmp1, hnr1⟩

/-- Base-`B` lexicographic score of a gate list's `(gateKey k)` sequence (gate 0 most significant). -/
private def colexBase (k : Nat) : Nat := (4 + k) * (4 + k) * 4 + 1

private def colexLexScore (k : Nat) : List AigGate → Nat
  | [] => 0
  | g :: rest => gateKey k g * (colexBase k) ^ rest.length + colexLexScore k rest

private theorem colexLexScore_lt_pow (k : Nat) :
    ∀ gs : List AigGate, (∀ i (hi : i < gs.length), gs[i].left < 4 + k ∧ gs[i].right < 4 + k) →
      colexLexScore k gs < (colexBase k) ^ gs.length
  | [], _ => by simp [colexLexScore]
  | g :: rest, hlt => by
    have h0 := hlt 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ⟨hl, hr⟩ := h0
    have hgk : gateKey k g + 1 ≤ colexBase k := by
      unfold colexBase
      have := gateKey_lt_bound (k := k) hl hr
      omega
    have hrest : colexLexScore k rest < (colexBase k) ^ rest.length :=
      colexLexScore_lt_pow k rest (fun i hi => hlt (i + 1) (by simp; omega))
    simp only [colexLexScore, List.length_cons, Nat.pow_succ']
    have h1 : (gateKey k g + 1) * (colexBase k) ^ rest.length ≤ colexBase k * (colexBase k) ^ rest.length :=
      Nat.mul_le_mul_right _ hgk
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

private theorem colexLexScore_lt_of_first_diff (k : Nat) :
    ∀ (a b : List AigGate) (g : Nat) (hlen : a.length = b.length) (hg : g < a.length),
      (∀ i (hi : i < a.length), a[i].left < 4 + k ∧ a[i].right < 4 + k) →
      (∀ i (hi : i < g), a[i]'(by omega) = b[i]'(by omega)) →
      gateKey k (a[g]'hg) < gateKey k (b[g]'(by omega)) →
      colexLexScore k a < colexLexScore k b
  | [], [], _, _, hg, _, _, _ => by simp at hg
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, 0, hlen, _, hlt, _, hgk => by
    have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
    have hxs : colexLexScore k xs < (colexBase k) ^ ys.length := by
      rw [← hlen']
      exact colexLexScore_lt_pow k xs (fun i hi => hlt (i + 1) (by simp; omega))
    simp only [colexLexScore, hlen']
    have hle : (gateKey k x + 1) * (colexBase k) ^ ys.length ≤ gateKey k y * (colexBase k) ^ ys.length :=
      Nat.mul_le_mul_right _ (by simp at hgk; omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  | x :: xs, y :: ys, g + 1, hlen, hg, hlt, hpfx, hgk => by
    have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
    have hxy : x = y := hpfx 0 (by omega)
    subst hxy
    simp only [colexLexScore, hlen']
    have hih := colexLexScore_lt_of_first_diff k xs ys g hlen' (by simp at hg; omega)
      (fun i hi => hlt (i + 1) (by simp; omega))
      (fun i hi => hpfx (i + 1) (by omega))
      (by simpa using hgk)
    omega

/-- Swap adjacent wires `4 + g` and `4 + g + 1` in a wire index. -/
private def swapWire (g w : Nat) : Nat :=
  if w = 4 + g then 4 + g + 1 else if w = 4 + g + 1 then 4 + g else w

private theorem swapWire_invol (g w : Nat) : swapWire g (swapWire g w) = w := by
  unfold swapWire
  by_cases h1 : w = 4 + g
  · subst h1; simp
  · by_cases h2 : w = 4 + g + 1
    · subst h2; simp
    · simp [h1, h2]

private theorem swapWire_inj (g : Nat) {a b : Nat} (h : swapWire g a = swapWire g b) : a = b := by
  have := congrArg (swapWire g) h
  rwa [swapWire_invol, swapWire_invol] at this

private theorem swapWire_eq_self {g w : Nat} (h1 : w ≠ 4 + g) (h2 : w ≠ 4 + g + 1) :
    swapWire g w = w := by
  unfold swapWire; simp only [h1, h2, ite_false]

private theorem swapWire_lt {g w m : Nat} (hw : w < m) (hm : 4 + g + 1 < m) :
    swapWire g w < m := by
  unfold swapWire
  by_cases h1 : w = 4 + g
  · simp only [h1, ite_true]; omega
  · simp only [h1, ite_false]
    by_cases h2 : w = 4 + g + 1
    · simp only [h2, ite_true]; omega
    · simp only [h2, ite_false]; exact hw

private def swapGateWires (g : Nat) (gt : AigGate) : AigGate :=
  normGate ⟨swapWire g gt.left, swapWire g gt.right, gt.negLeft, gt.negRight⟩

/-- Swap adjacent gates `g` and `g + 1` in a gate list (valid when gate `g + 1` does not
    depend on gate `g`), updating wire references `4 + g ↔ 4 + g + 1` in all later gates. -/
private def swapAdjGates (gs : List AigGate) (g : Nat) : List AigGate :=
  (List.range gs.length).map fun i =>
    if i = g then gs.getD (g + 1) default
    else if i = g + 1 then gs.getD g default
    else if i > g + 1 then swapGateWires g (gs.getD i default)
    else gs.getD i default

private theorem swapAdjGates_spec (f : TruthTable4) (c : AigCircuit) (hm : MinSizeProps f c)
    (hnr : noReconv c.gates) (g : Nat) (hg : g + 1 < c.gates.length)
    (hgt : gateKey c.gates.length c.gates[g + 1] < gateKey c.gates.length c.gates[g]) :
    let newGs := swapAdjGates c.gates g
    let c' : AigCircuit := { gates := newGs, out := c.out }
    MinSizeProps f c' ∧ noReconv newGs ∧
    colexLexScore c.gates.length newGs < colexLexScore c.gates.length c.gates ∧
    (g > 0 → newGs[0]'(by simp [newGs, swapAdjGates]; omega) = c.gates[0]'(by omega)) := by
  rcases hm with ⟨hwf, hev, hmin, hlr⟩
  have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
  have ⟨hl_g, hr_g⟩ := hwf_idx g (by omega)
  have ⟨hl_g1, hr_g1⟩ := hwf_idx (g + 1) hg
  have hlr_g1 : c.gates[g + 1].left < c.gates[g + 1].right := hlr (g + 1) hg
  have hr_le : c.gates[g + 1].right ≤ c.gates[g].right :=
    gateKey_le_right (k := c.gates.length) (by omega) (by omega) hgt
  have hdep_r : c.gates[g + 1].right < 4 + g := by omega
  have hdep_l : c.gates[g + 1].left < 4 + g := by omega
  -- Also `g + 1` cannot be the last gate `c.gates.length - 1` because fanout >= 1 on gate `g`
  -- forces gate `g + 1` to use wire `4 + g` if `g + 1 = c.gates.length - 1`!
  have hnot_last : g + 2 < c.gates.length := by
    have ⟨gp, hgp, hgtp, huse⟩ := minSizeProps_fanout ⟨hwf, hev, hmin, hlr⟩ g hg
    by_cases heq : gp = g + 1
    · subst heq
      rcases huse with h1 | h2 <;> omega
    · omega
  have ⟨outNeg, hout⟩ := minSizeProps_out_last ⟨hwf, hev, hmin, hlr⟩ (by omega)
  let newGs := swapAdjGates c.gates g
  have hlen : newGs.length = c.gates.length := by simp [newGs, swapAdjGates]
  have hget : ∀ i (hi : i < c.gates.length),
      newGs[i]'(by omega) =
        if i = g then c.gates[g + 1]
        else if i = g + 1 then c.gates[g]
        else if i > g + 1 then swapGateWires g c.gates[i]
        else c.gates[i] := by
    intro i hi
    simp only [newGs, swapAdjGates, List.getElem_map, List.getElem_range]
    split
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    · split
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g < c.gates.length)]
      · split
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hwf_new : gatesWellFormed 4 newGs := by
    rw [gatesWellFormed_iff]
    intro i hi; rw [hlen] at hi
    rw [hget i hi]
    by_cases h1 : i = g
    · subst i; simp; exact ⟨hdep_l, hdep_r⟩
    · by_cases h2 : i = g + 1
      · subst i; simp; exact ⟨by omega, by omega⟩
      · by_cases h3 : i > g + 1
        · simp only [h1, h2, h3, ite_false, ite_true, swapGateWires, normGate]
          have ⟨hli, hri⟩ := hwf_idx i hi
          have hswl : swapWire g c.gates[i].left < 4 + i := swapWire_lt hli (by omega)
          have hswr : swapWire g c.gates[i].right < 4 + i := swapWire_lt hri (by omega)
          split
          · exact ⟨hswl, hswr⟩
          · exact ⟨hswr, hswl⟩
        · simp [h1, h2, h3]; exact hwf_idx i hi
  have hlr_new : ∀ i (hi : i < newGs.length), newGs[i].left < newGs[i].right := by
    intro i hi; rw [hlen] at hi
    rw [hget i hi]
    by_cases h1 : i = g
    · subst i; simp; exact hlr (g + 1) hg
    · by_cases h2 : i = g + 1
      · subst i; simp; exact hlr g (by omega)
      · by_cases h3 : i > g + 1
        · simp only [h1, h2, h3, ite_false, ite_true, swapGateWires, normGate]
          have hne : swapWire g c.gates[i].left ≠ swapWire g c.gates[i].right := by
            intro heq; have := swapWire_inj g heq; have := hlr i hi; omega
          split <;> (dsimp; omega)
        · simp [h1, h2, h3]; exact hlr i hi
  -- Wire synchronization: `evalWire newGs x w = evalWire c.gates x (swapWire g w)`!
  have hsync : ∀ (x : Fin 16) (n : Nat), n ≤ c.gates.length →
      (n ≠ g + 1) →
      ∀ w < 4 + n, evalWire newGs x w = evalWire c.gates x (swapWire g w) := by
    intro x n
    refine Nat.strongRecOn n ?_
    intro n ih hn hne w hw
    by_cases hlt_g : n ≤ g
    · -- all wires `< 4 + n ≤ 4 + g` are untouched!
      have hsw : swapWire g w = w := swapWire_eq_self (by omega) (by omega)
      rw [hsw]
      -- induction on `w` inside `≤ g`
      have hbase : ∀ m ≤ g, ∀ u < 4 + m, evalWire newGs x u = evalWire c.gates x u := by
        intro m
        induction m with
        | zero => intro _ u hu; rw [evalWire_lt4 newGs x hu, evalWire_lt4 c.gates x hu]
        | succ m ihm =>
          intro hm u hu
          by_cases hum : u < 4 + m
          · exact ihm (by omega) u hum
          · have hueq : u = 4 + m := by omega
            subst hueq
            have hwf'_idx := (gatesWellFormed_iff 4 newGs).mp hwf_new
            have ⟨hnl, hnr'⟩ := hwf'_idx m (by omega)
            have ⟨hol, hor⟩ := hwf_idx m (by omega)
            rw [evalWire_gate newGs x (by omega) hnl hnr', evalWire_gate c.gates x (by omega) hol hor,
                hget m (by omega)]
            have hm1 : m ≠ g := by omega
            have hm2 : m ≠ g + 1 := by omega
            have hm3 : ¬ (m > g + 1) := by omega
            simp only [hm1, hm2, hm3, ite_false]
            rw [ihm (by omega) _ hol, ihm (by omega) _ hor]
      exact hbase n hlt_g w hw
    · by_cases hng2 : n = g + 2
      · subst hng2
        by_cases hwg : w < 4 + g
        · exact ih g (by omega) (by omega) (by omega) w hwg
        · by_cases hw0 : w = 4 + g
          · subst hw0
            have hsw : swapWire g (4 + g) = 4 + (g + 1) := by unfold swapWire; simp; omega
            rw [hsw]
            have hwf'_idx := (gatesWellFormed_iff 4 newGs).mp hwf_new
            have ⟨hnl, hnr'⟩ := hwf'_idx g (by omega)
            rw [evalWire_gate newGs x (by omega) hnl hnr', hget g (by omega)]
            simp only [ite_true]
            rw [evalWire_gate c.gates x hg hl_g1 hr_g1]
            have h1 := ih g (by omega) (by omega) (by omega) c.gates[g + 1].left hdep_l
            have h2 := ih g (by omega) (by omega) (by omega) c.gates[g + 1].right hdep_r
            have hsw1 : swapWire g c.gates[g + 1].left = c.gates[g + 1].left :=
              swapWire_eq_self (by omega) (by omega)
            have hsw2 : swapWire g c.gates[g + 1].right = c.gates[g + 1].right :=
              swapWire_eq_self (by omega) (by omega)
            rw [hsw1] at h1; rw [hsw2] at h2; rw [h1, h2]
          · have hw1 : w = 4 + (g + 1) := by omega
            subst hw1
            have hsw : swapWire g (4 + (g + 1)) = 4 + g := by
              unfold swapWire
              have heq' : 4 + (g + 1) = 4 + g + 1 := by omega
              simp [heq']
            rw [hsw]
            have hwf'_idx := (gatesWellFormed_iff 4 newGs).mp hwf_new
            have ⟨hnl, hnr'⟩ := hwf'_idx (g + 1) (by omega)
            rw [evalWire_gate newGs x (by omega) hnl hnr', hget (g + 1) hg]
            have hne' : g + 1 ≠ g := by omega
            simp only [hne', ite_false, ite_true]
            rw [evalWire_gate c.gates x (by omega) hl_g hr_g]
            have h1 := ih g (by omega) (by omega) (by omega) c.gates[g].left hl_g
            have h2 := ih g (by omega) (by omega) (by omega) c.gates[g].right hr_g
            have hsw1 : swapWire g c.gates[g].left = c.gates[g].left :=
              swapWire_eq_self (by omega) (by omega)
            have hsw2 : swapWire g c.gates[g].right = c.gates[g].right :=
              swapWire_eq_self (by omega) (by omega)
            rw [hsw1] at h1; rw [hsw2] at h2; rw [h1, h2]
      · -- `n > g + 2`, so `n - 1 ≥ g + 2 ≠ g + 1`!
        have hn_gt : n > g + 2 := by omega
        by_cases hwprev : w < 4 + (n - 1)
        · exact ih (n - 1) (by omega) (by omega) (by omega) w hwprev
        · have hweq : w = 4 + (n - 1) := by omega
          subst hweq
          have hsw : swapWire g (4 + (n - 1)) = 4 + (n - 1) :=
            swapWire_eq_self (by omega) (by omega)
          rw [hsw]
          have hwf'_idx := (gatesWellFormed_iff 4 newGs).mp hwf_new
          have ⟨hnl, hnr'⟩ := hwf'_idx (n - 1) (by omega)
          have ⟨hol, hor⟩ := hwf_idx (n - 1) (by omega)
          rw [evalWire_gate newGs x (by omega) hnl hnr', hget (n - 1) (by omega)]
          have hm1 : n - 1 ≠ g := by omega
          have hm2 : n - 1 ≠ g + 1 := by omega
          have hm3 : n - 1 > g + 1 := by omega
          simp only [hm1, hm2, hm3, ite_false, ite_true, swapGateWires, normGate]
          rw [evalWire_gate c.gates x (by omega) hol hor]
          have hswl_lt : swapWire g c.gates[n - 1].left < 4 + (n - 1) := swapWire_lt hol (by omega)
          have hswr_lt : swapWire g c.gates[n - 1].right < 4 + (n - 1) := swapWire_lt hor (by omega)
          have h1 := ih (n - 1) (by omega) (by omega) (by omega) (swapWire g c.gates[n - 1].left) hswl_lt
          have h2 := ih (n - 1) (by omega) (by omega) (by omega) (swapWire g c.gates[n - 1].right) hswr_lt
          rw [swapWire_invol] at h1 h2
          split
          · rw [h1, h2]
          · rw [h1, h2, Bool.and_comm]
  have hev_new : evalAig { gates := newGs, out := c.out } = f := by
    funext x; rw [← hev]; simp only [evalAig, hout]
    change xor (evalWire newGs x (4 + c.gates.length - 1)) outNeg =
      xor (evalWire c.gates x (4 + c.gates.length - 1)) outNeg
    have hs := hsync x c.gates.length (Nat.le_refl _) (by omega) (4 + c.gates.length - 1) (by omega)
    have hsw : swapWire g (4 + c.gates.length - 1) = 4 + c.gates.length - 1 :=
      swapWire_eq_self (by omega) (by omega)
    rw [hsw] at hs; rw [hs]
  -- Preserve `noReconv newGs`!
  have hpi_lt : ∀ i, i < c.gates.length →
      (if i = g then g + 1 else if i = g + 1 then g else i) < c.gates.length := by
    intro i hi
    by_cases h1 : i = g
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]
      by_cases h2 : i = g + 1
      · simp only [h2, ite_true]; omega
      · simp only [h2, ite_false]; exact hi
  have hinputs : ∀ i (hi : i < c.gates.length) (u : Nat),
      (newGs[i]'(by omega)).left = u ∨ (newGs[i]'(by omega)).right = u ↔
      (c.gates[if i = g then g + 1 else if i = g + 1 then g else i]'(hpi_lt i hi)).left = swapWire g u ∨
      (c.gates[if i = g then g + 1 else if i = g + 1 then g else i]'(hpi_lt i hi)).right = swapWire g u := by
    intro i hi u
    rw [hget i hi]
    by_cases h1 : i = g
    · subst i; simp only [ite_true]
      constructor
      · rintro (rfl | rfl)
        · left; exact (swapWire_eq_self (by omega) (by omega)).symm
        · right; exact (swapWire_eq_self (by omega) (by omega)).symm
      · rintro (hl | hr)
        · left; have := congrArg (swapWire g) hl; rw [swapWire_invol] at this
          have hsw : swapWire g c.gates[g + 1].left = c.gates[g + 1].left :=
            swapWire_eq_self (by omega) (by omega)
          omega
        · right; have := congrArg (swapWire g) hr; rw [swapWire_invol] at this
          have hsw : swapWire g c.gates[g + 1].right = c.gates[g + 1].right :=
            swapWire_eq_self (by omega) (by omega)
          omega
    · by_cases h2 : i = g + 1
      · subst i; simp only [h1, ite_false, ite_true]
        constructor
        · rintro (rfl | rfl)
          · left; exact (swapWire_eq_self (by omega) (by omega)).symm
          · right; exact (swapWire_eq_self (by omega) (by omega)).symm
        · rintro (hl | hr)
          · left; have := congrArg (swapWire g) hl; rw [swapWire_invol] at this
            have hsw : swapWire g c.gates[g].left = c.gates[g].left :=
              swapWire_eq_self (by omega) (by omega)
            omega
          · right; have := congrArg (swapWire g) hr; rw [swapWire_invol] at this
            have hsw : swapWire g c.gates[g].right = c.gates[g].right :=
              swapWire_eq_self (by omega) (by omega)
            omega
      · by_cases h3 : i > g + 1
        · simp only [h1, h2, h3, ite_false, ite_true, swapGateWires, normGate]
          split
          · constructor
            · rintro (rfl | rfl) <;> simp [swapWire_invol]
            · rintro (hl | hr)
              · left; exact (congrArg (swapWire g) hl).trans (swapWire_invol g u)
              · right; exact (congrArg (swapWire g) hr).trans (swapWire_invol g u)
          · constructor
            · rintro (rfl | rfl) <;> simp [swapWire_invol]
            · rintro (hl | hr)
              · right; exact (congrArg (swapWire g) hl).trans (swapWire_invol g u)
              · left; exact (congrArg (swapWire g) hr).trans (swapWire_invol g u)
        · simp only [h1, h2, h3, ite_false]
          have ⟨hli, hri⟩ := hwf_idx i hi
          constructor
          · rintro (rfl | rfl)
            · left; exact (swapWire_eq_self (by omega) (by omega)).symm
            · right; exact (swapWire_eq_self (by omega) (by omega)).symm
          · rintro (hl | hr)
            · left; have := congrArg (swapWire g) hl; rw [swapWire_invol] at this
              have hsw : swapWire g c.gates[i].left = c.gates[i].left :=
                swapWire_eq_self (by omega) (by omega)
              omega
            · right; have := congrArg (swapWire g) hr; rw [swapWire_invol] at this
              have hsw : swapWire g c.gates[i].right = c.gates[i].right :=
                swapWire_eq_self (by omega) (by omega)
              omega
  have hnr_new : noReconv newGs := by
    intro i hi h hh hir
    rw [hlen] at hi
    let i0 := if i = g then g + 1 else if i = g + 1 then g else i
    let h0 := if h = g then g + 1 else if h = g + 1 then g else h
    have hi0 : i0 < c.gates.length := hpi_lt i hi
    have hh0 : h0 < c.gates.length := hpi_lt h (by omega)
    have hsw_h : swapWire g (4 + h) = 4 + h0 := by
      dsimp only [h0]; unfold swapWire
      by_cases h1 : h = g
      · subst h1; simp; omega
      · by_cases h2 : h = g + 1
        · subst h2
          have heq' : 4 + (g + 1) = 4 + g + 1 := by omega
          simp [heq']
        · have hne2 : 4 + h ≠ 4 + g + 1 := by omega
          simp [h1, h2, hne2]
    -- `newGs[i].right = 4 + h` means `4 + h0` is an input of `c.gates[i0]`, and `swapWire g (newGs[i].left)` is the other!
    have hmem_r : c.gates[i0].left = 4 + h0 ∨ c.gates[i0].right = 4 + h0 := by
      rw [← hsw_h]; exact (hinputs i hi (4 + h)).mp (Or.inr hir)
    have hmem_l : c.gates[i0].left = swapWire g newGs[i].left ∨ c.gates[i0].right = swapWire g newGs[i].left :=
      (hinputs i hi newGs[i].left).mp (Or.inl rfl)
    -- Since `newGs[i].left < newGs[i].right = 4 + h`, check whether `swapWire g (newGs[i].left) < 4 + h0`!
    -- Wait: what if `newGs[i].left = 4 + g` and `h = g + 1` (so `h0 = g`, `swapWire g (4+g) = 4+g+1 > 4+g`)?
    -- Then `c.gates[i0]` uses BOTH `4 + g` and `4 + g + 1`, so `c.gates[i0].right = 4 + g + 1` and `c.gates[i0].left = 4 + g`!
    -- Could `4 + g` be an input of `c.gates[g + 1]`? NO! `c.gates[g + 1]` has `left < right < 4 + g`!
    -- So we check both cases (`c.gates[i0].right = 4 + h0` vs `c.gates[i0].left = 4 + h0`)!
    have hno_share : ∀ a, (newGs[i].left = a) → ¬(newGs[h].left = a ∨ newGs[h].right = a) := by
      intro a ha hha
      have hmem_ha : c.gates[h0].left = swapWire g a ∨ c.gates[h0].right = swapWire g a :=
        (hinputs h (by omega) a).mp hha
      have hwf_h0 := hwf_idx h0 hh0
      have hswa_lt : swapWire g a < 4 + h0 := by
        rcases hmem_ha with hl | hr <;> omega
      have hwf_i0 := hwf_idx i0 hi0
      have hhlr_i0 := hlr i0 hi0
      have hne_al : swapWire g a ≠ 4 + h0 := by omega
      have hi0_r : c.gates[i0].right = 4 + h0 := by
        rcases hmem_r with hl | hr
        · exfalso
          rw [ha] at hmem_l
          rcases hmem_l with hll | hlr'
          · omega
          · omega
        · exact hr
      have hi0_l : c.gates[i0].left = swapWire g a := by
        rw [ha] at hmem_l
        rcases hmem_l with hll | hlr'
        · exact hll
        · omega
      have hh0_lt_i0 : h0 < i0 := by omega
      have ⟨hneq1, hneq2⟩ := hnr i0 hi0 h0 hh0_lt_i0 hi0_r
      rw [hi0_l] at hneq1 hneq2
      rcases hmem_ha with h1 | h2
      · exact hneq1 h1.symm
      · exact hneq2 h2.symm
    exact ⟨fun h1 => hno_share newGs[i].left rfl (Or.inl h1.symm),
           fun h2 => hno_share newGs[i].left rfl (Or.inr h2.symm)⟩
  -- Strictly decreases `colexLexScore c.gates.length`!
  have hscore_lt : colexLexScore c.gates.length newGs < colexLexScore c.gates.length c.gates := by
    apply colexLexScore_lt_of_first_diff c.gates.length newGs c.gates g hlen (by omega)
    · intro i hi
      have ⟨h1, h2⟩ := (gatesWellFormed_iff 4 newGs).mp hwf_new i hi
      exact ⟨by omega, by omega⟩
    · intro i hi
      rw [hget i (by omega)]
      have h1 : i ≠ g := by omega
      have h2 : i ≠ g + 1 := by omega
      have h3 : ¬ (i > g + 1) := by omega
      simp [h1, h2, h3]
    · rw [hget g (by omega)]; simp only [ite_true]; exact hgt
  refine ⟨⟨⟨hwf_new, by rw [hlen]; exact hwf.2⟩, hev_new,
          fun c2 hw2 he2 => by rw [hlen]; exact hmin c2 hw2 he2, hlr_new⟩,
          hnr_new, hscore_lt, ?_⟩
  intro hgpos
  rw [hget 0 (by omega)]
  have h1 : (0 : Nat) ≠ g := by omega
  have h3 : ¬ ((0 : Nat) > g + 1) := by omega
  simp [h1, h3]

/-- Stage 3: Given any size-minimal `noReconv` circuit `c0`, minimize `colexLexScore` to produce
    a full `CanonicalAig` circuit of the exact same size (and if `c0.gates[0] = ⟨0, 1, false, false⟩`,
    it stays permanently pinned at index 0!). -/
private theorem exists_colex_from_minSize {f : TruthTable4} (c0 : AigCircuit)
    (hmp0 : MinSizeProps f c0) (hnr0 : noReconv c0.gates) :
    ∃ c : AigCircuit,
      ∃ (hlen : c.gates.length = c0.gates.length),
      evalAig c = f ∧
      CanonicalAig c ∧
      (∀ hpos : c0.gates.length > 0, c0.gates[0] = ⟨0, 1, false, false⟩ →
        c.gates[0]'(by omega) = ⟨0, 1, false, false⟩) := by
  let k := c0.gates.length
  have hstrong : ∀ sc,
      (∃ c : AigCircuit, ∃ (hck : c.gates.length = k), colexLexScore k c.gates = sc ∧
        MinSizeProps f c ∧ noReconv c.gates ∧
        (∀ hpos : c0.gates.length > 0, c0.gates[0] = ⟨0, 1, false, false⟩ →
          c.gates[0]'(by omega) = ⟨0, 1, false, false⟩)) →
      ∃ c : AigCircuit, ∃ (hck : c.gates.length = k), evalAig c = f ∧ CanonicalAig c ∧
        (∀ hpos : c0.gates.length > 0, c0.gates[0] = ⟨0, 1, false, false⟩ →
          c.gates[0]'(by omega) = ⟨0, 1, false, false⟩) := by
    intro sc
    refine Nat.strongRecOn sc ?_
    intro sc ih
    rintro ⟨c, hck, hsc, hmp, hnr, hg0pin⟩
    by_cases hcolex : ∀ g (hg : g + 1 < c.gates.length),
        gateKey c.gates.length c.gates[g] < gateKey c.gates.length c.gates[g + 1]
    · refine ⟨c, hck, hmp.2.1, ?_, hg0pin⟩
      exact ⟨hmp.1, minSizeProps_out_last hmp, hmp.2.2.2, minSizeProps_nonconst hmp,
             minSizeProps_fanout hmp, hnr, hcolex⟩
    · have hex : ∃ g, ∃ (hg : g + 1 < c.gates.length),
          ¬ (gateKey c.gates.length c.gates[g] < gateKey c.gates.length c.gates[g + 1]) :=
        Classical.byContradiction fun hno => hcolex fun g hg =>
          Classical.byContradiction fun hng => hno ⟨g, hg, hng⟩
      rcases hex with ⟨g, hg, hnotlt⟩
      have hne_g : c.gates[g] ≠ c.gates[g + 1] := minSizeProps_nodup_gates hmp g (g + 1) (by omega) hg
      have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hmp.1.1
      have hne_key : gateKey c.gates.length c.gates[g] ≠ gateKey c.gates.length c.gates[g + 1] := fun heq =>
        hne_g (gateKey_injective (by have := (hwf_idx g (by omega)).1; omega)
                                 (by have := (hwf_idx (g + 1) hg).1; omega) heq)
      have hgt : gateKey c.gates.length c.gates[g + 1] < gateKey c.gates.length c.gates[g] := by omega
      have hsw := swapAdjGates_spec f c hmp hnr g hg hgt
      rcases hsw with ⟨hmp', hnr', hsc_lt, hg0_keep⟩
      have hlen' : (swapAdjGates c.gates g).length = k := by simp [swapAdjGates, hck]
      have hsc_lt' : colexLexScore k (swapAdjGates c.gates g) < sc := by
        rw [← hsc, ← hck]; exact hsc_lt
      refine ih (colexLexScore k (swapAdjGates c.gates g)) hsc_lt'
        ⟨{ gates := swapAdjGates c.gates g, out := c.out }, hlen', rfl, hmp', hnr', ?_⟩
      intro hpos hg00
      have hgpos : g > 0 := by
        by_cases hg0 : g = 0
        · exfalso
          subst hg0
          have hc0 : c.gates[0] = ⟨0, 1, false, false⟩ := hg0pin hpos hg00
          have hkey0 : gateKey c.gates.length c.gates[0] = 4 * (4 + c.gates.length) := by
            rw [hc0]; unfold gateKey boolBit; simp; omega
          have hlr1 := hmp.2.2.2 1 hg
          have hkey1 : 4 * (4 + c.gates.length) ≤ gateKey c.gates.length c.gates[1] := by
            unfold gateKey boolBit
            have hr1 : 1 ≤ c.gates[1].right := by omega
            have hm : 1 * (4 + c.gates.length) ≤ c.gates[1].right * (4 + c.gates.length) :=
              Nat.mul_le_mul_right _ hr1
            cases c.gates[1].negLeft <;> cases c.gates[1].negRight <;> simp <;> omega
          simp only [Nat.zero_add] at hgt
          omega
        · omega
      rw [hg0_keep hgpos]
      exact hg0pin hpos hg00
  exact hstrong (colexLexScore k c0.gates) ⟨c0, rfl, rfl, hmp0, hnr0, fun _ h => h⟩

/-- **Main Canonicalization Theorem (`exists_canonical_aig`):**
    If `AigUB f s`, then there exists a canonical AIG DAG `c` of size `≤ s` computing `f`. -/
theorem exists_canonical_aig {f : TruthTable4} {s : Nat} (hub : AigUB f s) :
    ∃ c : AigCircuit, c.gates.length ≤ s ∧ evalAig c = f ∧ CanonicalAig c := by
  rcases exists_minSize_noReconv hub with ⟨c0, hle0, hmp0, hnr0⟩
  rcases exists_colex_from_minSize c0 hmp0 hnr0 with ⟨c, hlen, hev, hcan, _⟩
  exact ⟨c, by omega, hev, hcan⟩

/-! ### Gate-0 Canonicalization (`g0Reps`) & Gate-1 Pair Enumeration (`g1ValidPairs`) -/

private theorem mem_dedupNatSorted {x : Nat} : ∀ (xs : List Nat), x ∈ dedupNatSorted xs ↔ x ∈ xs := by
  have hins : ∀ (y : Nat) (l : List Nat), x ∈ dedupNatSorted.insert y l ↔ x = y ∨ x ∈ l := by
    intro y l
    induction l with
    | nil => simp [dedupNatSorted.insert]
    | cons z zs ih =>
      unfold dedupNatSorted.insert
      by_cases hlt : y < z
      · simp [hlt]
      · simp only [hlt, ite_false]
        by_cases heq : (y == z) = true
        · have hyz : y = z := beq_iff_eq.mp heq
          subst hyz; simp
        · have hne : (y == z) = false := Bool.eq_false_iff.mpr heq
          simp only [hne, Bool.false_eq_true, ite_false, List.mem_cons, ih]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
  have hfold : ∀ (acc xs : List Nat),
      x ∈ xs.foldl (fun a v => dedupNatSorted.insert v a) acc ↔ x ∈ acc ∨ x ∈ xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldl_cons, ih, hins, List.mem_cons]
      constructor
      · rintro ((rfl | h1) | h2)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2
  intro xs
  unfold dedupNatSorted
  rw [hfold [] xs]
  simp

private theorem g0Canon_mem_subgroup (tt : Nat) :
    ∃ h ∈ g0Subgroup32, actMask16 h tt = g0Canon tt := by
  unfold g0Canon
  rcases minList_mem_or_init 65536 (g0Subgroup32.map fun h => actMask16 h tt) with h | h
  · exfalso
    have hmem : Npn4.id ∈ g0Subgroup32 := by decide
    have hle := minList_le_mem 65536 (g0Subgroup32.map fun h => actMask16 h tt)
      (List.mem_map.mpr ⟨Npn4.id, hmem, rfl⟩)
    have hlt := actMask16_lt Npn4.id tt
    omega
  · rcases List.mem_map.mp h with ⟨h, hh, heq⟩
    exact ⟨h, hh, heq⟩

private theorem normGate_transform_g0_fix (h : Npn4) (hh : h ∈ g0Subgroup32) :
    normGate (transformGate h ⟨0, 1, false, false⟩) = ⟨0, 1, false, false⟩ := by
  revert h hh
  decide

private theorem transformGate_mkG0 :
    ∀ (a b : Fin 4) (p q : Bool), a.val < b.val →
      transformGate (mkG0Transform a b p q) ⟨a.val, b.val, p, q⟩ = ⟨0, 1, false, false⟩ := by
  decide

private theorem transformGate_left (T : Npn4) (gt : AigGate) :
    (transformGate T gt).left =
      if h : gt.left < 4 then (T.perm.apply ⟨gt.left, h⟩).val else gt.left := by
  unfold transformGate; dsimp only; split <;> rfl

private theorem transformGate_right (T : Npn4) (gt : AigGate) :
    (transformGate T gt).right =
      if h : gt.right < 4 then (T.perm.apply ⟨gt.right, h⟩).val else gt.right := by
  unfold transformGate; dsimp only; split <;> rfl

/-- Transforming a `noReconv` circuit by any `T : Npn4` + `normCircuitLR` preserves `noReconv`! -/
private theorem transformAig_preserves_noReconv (T : Npn4) (c : AigCircuit)
    (hwf : c.WellFormed) (hlr : ∀ i (hi : i < c.gates.length), c.gates[i].left < c.gates[i].right)
    (hnr : noReconv c.gates) :
    noReconv (normCircuitLR (transformAig T c)).gates := by
  let tw (w : Nat) : Nat := if h : w < 4 then (T.perm.apply ⟨w, h⟩).val else w
  have htw_inj : ∀ a b, tw a = tw b → a = b := by
    intro a b hab
    unfold tw at hab
    by_cases ha : a < 4 <;> by_cases hb : b < 4
    · simp only [ha, hb, dite_true] at hab
      have hf : T.perm.apply ⟨a, ha⟩ = T.perm.apply ⟨b, hb⟩ := Fin.ext hab
      have hinj := congrArg T.perm.invApply hf
      rw [Perm4.invApply_apply, Perm4.invApply_apply] at hinj
      exact congrArg Fin.val hinj
    · simp only [ha, hb, dite_true, dite_false] at hab
      have := (T.perm.apply ⟨a, ha⟩).isLt; omega
    · simp only [ha, hb, dite_true, dite_false] at hab
      have := (T.perm.apply ⟨b, hb⟩).isLt; omega
    · simp only [ha, hb, dite_false] at hab; exact hab
  have htw_ge4 : ∀ w, 4 ≤ w → tw w = w := fun w hw => by
    have hnot : ¬ (w < 4) := by omega
    simp only [tw, hnot, dite_false]
  have htw_lt : ∀ w m, 4 ≤ m → w < m → tw w < m := fun w m hm hw => by
    unfold tw; split
    · rename_i hw4; have := (T.perm.apply ⟨w, hw4⟩).isLt; omega
    · exact hw
  have hlen : (normCircuitLR (transformAig T c)).gates.length = c.gates.length := by
    simp [normCircuitLR, transformAig]
  have hwf_idx := (gatesWellFormed_iff 4 c.gates).mp hwf.1
  have htg_l : ∀ i (hi : i < c.gates.length), (transformGate T c.gates[i]).left = tw c.gates[i].left :=
    fun i hi => transformGate_left T c.gates[i]
  have htg_r : ∀ i (hi : i < c.gates.length), (transformGate T c.gates[i]).right = tw c.gates[i].right :=
    fun i hi => transformGate_right T c.gates[i]
  have hgate_lr : ∀ i (hi : i < c.gates.length) (u : Nat),
      ((normCircuitLR (transformAig T c)).gates[i]'(by omega)).left = u ∨
      ((normCircuitLR (transformAig T c)).gates[i]'(by omega)).right = u ↔
      tw c.gates[i].left = u ∨ tw c.gates[i].right = u := by
    intro i hi u
    simp only [normCircuitLR, transformAig, List.getElem_map, normGate]
    split
    · rw [htg_l i hi, htg_r i hi]
    · dsimp only; rw [htg_l i hi, htg_r i hi]; exact Or.comm
  intro g hg h hh hgr
  rw [hlen] at hg
  have ⟨hgl, hgr_lt⟩ := hwf_idx g hg
  have hgl_old_ge : ¬ (c.gates[g].left ≥ 4 + h) := by
    have : tw c.gates[g].left = 4 + h ∨ tw c.gates[g].right = 4 + h :=
      (hgate_lr g hg (4 + h)).mp (Or.inr hgr)
    rcases this with h1 | h2
    · have hge : c.gates[g].left = 4 + h := htw_inj _ _ (h1.trans (htw_ge4 (4 + h) (by omega)).symm)
      have := hlr g hg
      have hrl_tw : tw c.gates[g].right > 4 + h := by
        rw [htw_ge4 _ (by omega)]; omega
      have hge_r : ((normCircuitLR (transformAig T c)).gates[g]'(by omega)).right ≥ tw c.gates[g].right := by
        simp only [normCircuitLR, transformAig, List.getElem_map, normGate]
        split
        · rw [htg_r g hg]; exact Nat.le_refl _
        · dsimp only; rw [htg_l g hg]; rw [htg_l g hg, htg_r g hg] at *; omega
      omega
    · have heq : c.gates[g].right = 4 + h := htw_inj _ _ (h2.trans (htw_ge4 (4 + h) (by omega)).symm)
      have := hlr g hg; omega
  have hgr_old : c.gates[g].right = 4 + h := by
    have : tw c.gates[g].left = 4 + h ∨ tw c.gates[g].right = 4 + h :=
      (hgate_lr g hg (4 + h)).mp (Or.inr hgr)
    rcases this with h1 | h2
    · have := htw_inj _ _ (h1.trans (htw_ge4 (4 + h) (by omega)).symm); omega
    · exact htw_inj _ _ (h2.trans (htw_ge4 (4 + h) (by omega)).symm)
  have hgl_new : ((normCircuitLR (transformAig T c)).gates[g]'(by omega)).left = tw c.gates[g].left := by
    have hlt_tw : tw c.gates[g].left < 4 + h := htw_lt c.gates[g].left (4 + h) (by omega) (by have := hlr g hg; omega)
    have hrt_tw : tw c.gates[g].right = 4 + h := by rw [hgr_old]; exact htw_ge4 _ (by omega)
    simp only [normCircuitLR, transformAig, List.getElem_map, normGate]
    have hle : (transformGate T c.gates[g]).left ≤ (transformGate T c.gates[g]).right := by
      rw [htg_l g hg, htg_r g hg, hrt_tw]; omega
    simp only [hle, ite_true]
    exact htg_l g hg
  have ⟨hne1, hne2⟩ := hnr g hg h hh hgr_old
  have hno : ∀ u, u = tw c.gates[g].left →
      ¬(((normCircuitLR (transformAig T c)).gates[h]'(by omega)).left = u ∨
        ((normCircuitLR (transformAig T c)).gates[h]'(by omega)).right = u) := by
    intro u hu hmem
    rw [hgate_lr h (by omega) u, hu] at hmem
    rcases hmem with h1 | h2
    · exact hne1 (htw_inj _ _ h1).symm
    · exact hne2 (htw_inj _ _ h2).symm
  rw [hgl_new]
  exact ⟨fun h1 => hno _ rfl (Or.inl h1.symm), fun h2 => hno _ rfl (Or.inr h2.symm)⟩

/-- **Gate-0 Canonicalization Theorem (`exists_canonical_aig_g0`):**
    If `AigUB (ofMask16 tt) s`, then EITHER `AigUB (ofMask16 tt) 0` (so `u ∈ g0Reps tt`
    also has a 0-gate canonical circuit), OR there exists `u ∈ g0Reps tt` and a canonical
    circuit `c` of size `1 ≤ c.gates.length ≤ s` computing `ofMask16 u` with
    `c.gates[0] = ⟨0, 1, false, false⟩`! -/
theorem exists_canonical_aig_g0 {tt s : Nat} (hub : AigUB (ofMask16 tt) s) :
    ∃ u ∈ g0Reps tt, ∃ c : AigCircuit,
      c.gates.length ≤ s ∧ evalAig c = ofMask16 u ∧ CanonicalAig c ∧
      (∀ hpos : c.gates.length > 0, c.gates[0] = ⟨0, 1, false, false⟩) := by
  rcases exists_minSize_noReconv hub with ⟨c0, hle0, hmp0, hnr0⟩
  cases hlen0 : c0.gates.length with
  | zero =>
    -- 0-gate circuit: pick any `u ∈ g0Reps tt` (from `a=0, b=1, p=false, q=false`)
    let T0 := mkG0Transform ⟨0, by omega⟩ ⟨1, by omega⟩ false false
    rcases g0Canon_mem_subgroup (actMask16 T0 tt) with ⟨h, hh, hheq⟩
    let T := h.comp T0
    have hu_mem : g0Canon (actMask16 T0 tt) ∈ g0Reps tt := by
      unfold g0Reps
      rw [mem_dedupNatSorted]
      exact List.mem_flatMap.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp,
        List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨false, by simp, rfl⟩⟩⟩
    let cT := transformAig T c0
    have hwfT := transformAig_wellFormed T hmp0.1
    have hlenT : cT.gates.length = 0 := by simp [cT, transformAig_length, hlen0]
    have hevT : evalAig cT = ofMask16 (g0Canon (actMask16 T0 tt)) := by
      rw [evalAig_transformAig, hmp0.2.1, ← hheq, ← actMask16_comp]
      simp [actMask16, ofMask16_toMask16, T]
    refine ⟨g0Canon (actMask16 T0 tt), hu_mem, cT, by omega, hevT, ?_, fun hp => by omega⟩
    exact ⟨hwfT, fun hp => by omega, fun i hi => by omega, fun i hi => by omega,
           fun i hi => by omega, fun g hg => by omega, fun g hg => by omega⟩
  | succ k =>
    -- `c0` has size `k + 1 ≥ 1`; gate 0 has `a < b < 4`!
    have hwf0_idx := (gatesWellFormed_iff 4 c0.gates).mp hmp0.1.1
    have ⟨ha4, hb4⟩ := hwf0_idx 0 (by omega)
    have hab : (c0.gates[0]'(by omega)).left < (c0.gates[0]'(by omega)).right := hmp0.2.2.2 0 (by omega)
    let a : Fin 4 := ⟨(c0.gates[0]'(by omega)).left, ha4⟩
    let b : Fin 4 := ⟨(c0.gates[0]'(by omega)).right, hb4⟩
    let p : Bool := (c0.gates[0]'(by omega)).negLeft
    let q : Bool := (c0.gates[0]'(by omega)).negRight
    let T0 := mkG0Transform a b p q
    rcases g0Canon_mem_subgroup (actMask16 T0 tt) with ⟨h, hh, hheq⟩
    let T := h.comp T0
    have hu_mem : g0Canon (actMask16 T0 tt) ∈ g0Reps tt := by
      unfold g0Reps
      rw [mem_dedupNatSorted]
      have hp_mem : (a, b) ∈ [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
          (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
          (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)] := by
        have hpair : ∀ (x y : Fin 4), x.val < y.val →
            (x, y) ∈ ([(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
              (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
              (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)] : List (Fin 4 × Fin 4)) := by
          decide
        exact hpair a b hab
      exact List.mem_flatMap.mpr ⟨(a, b), hp_mem,
        List.mem_flatMap.mpr ⟨p, by cases p <;> simp, List.mem_map.mpr ⟨q, by cases q <;> simp, rfl⟩⟩⟩
    let c1 := normCircuitLR (transformAig T c0)
    have hwf1_spec := normCircuitLR_spec (transformAig T c0) (transformAig_wellFormed T hmp0.1)
    have hlen1 : c1.gates.length = k + 1 := by rw [hwf1_spec.2.1, transformAig_length, hlen0]
    have hev1 : evalAig c1 = ofMask16 (g0Canon (actMask16 T0 tt)) := by
      rw [hwf1_spec.2.2.1, evalAig_transformAig, hmp0.2.1, ← hheq, ← actMask16_comp]
      simp [actMask16, ofMask16_toMask16, T]
    have hmin1 : ∀ c' : AigCircuit, c'.WellFormed → evalAig c' = ofMask16 (g0Canon (actMask16 T0 tt)) →
        c1.gates.length ≤ c'.gates.length := by
      intro c' hw' he'
      have hinv_ev : evalAig (transformAig T.inv c') = ofMask16 tt := by
        rw [evalAig_transformAig, he', ← hheq, ← actMask16_comp]
        simp only [actMask16, ofMask16_toMask16, T]
        rw [applyNpn4_inv_left]
      have := hmp0.2.2.1 (transformAig T.inv c') (transformAig_wellFormed T.inv hw') hinv_ev
      rw [transformAig_length] at this
      omega
    have hlr1 : ∀ i (hi : i < c1.gates.length), c1.gates[i].left < c1.gates[i].right := by
      intro i hi
      have hle := hwf1_spec.2.2.2 i hi
      have hne : c1.gates[i].left ≠ c1.gates[i].right := by
        have hi0 : i < c0.gates.length := by omega
        have hlt0 := hmp0.2.2.2 i hi0
        simp only [c1, normCircuitLR, transformAig, List.getElem_map, normGate]
        have htg_ne : (transformGate T c0.gates[i]).left ≠ (transformGate T c0.gates[i]).right := by
          rw [transformGate_left, transformGate_right]
          split <;> split
          · intro heq; have hfeq := congrArg T.perm.invApply (Fin.ext heq)
            rw [Perm4.invApply_apply, Perm4.invApply_apply] at hfeq
            have hval := congrArg Fin.val hfeq
            dsimp at hval; omega
          · rename_i hl4 _; have := (T.perm.apply ⟨c0.gates[i].left, hl4⟩).isLt; omega
          · rename_i _ hr4; have := (T.perm.apply ⟨c0.gates[i].right, hr4⟩).isLt; omega
          · omega
        split
        · exact htg_ne
        · dsimp only; exact Ne.symm htg_ne
      exact Nat.lt_of_le_of_ne hle hne
    have hnr1 : noReconv c1.gates := transformAig_preserves_noReconv T c0 hmp0.1 hmp0.2.2.2 hnr0
    -- Prove `c1.gates[0] = ⟨0, 1, false, false⟩`!
    have hg0_eq : c1.gates[0]'(by omega) = ⟨0, 1, false, false⟩ := by
      have htg_comp : ∀ (A B : Npn4) (gt : AigGate),
          transformGate (A.comp B) gt = transformGate A (transformGate B gt) := by
        intro A B gt
        have hwire : ∀ (w : Nat) (neg : Bool),
            (if h : w < 4 then (((A.comp B).perm.apply ⟨w, h⟩).val, xor neg ((A.comp B).inNegBit ⟨w, h⟩))
             else (w, neg)) =
            (let p := if h : w < 4 then ((B.perm.apply ⟨w, h⟩).val, xor neg (B.inNegBit ⟨w, h⟩)) else (w, neg)
             if h : p.1 < 4 then ((A.perm.apply ⟨p.1, h⟩).val, xor p.2 (A.inNegBit ⟨p.1, h⟩)) else p) := by
          intro w neg
          by_cases hw : w < 4
          · have hbw : (B.perm.apply ⟨w, hw⟩).val < 4 := (B.perm.apply ⟨w, hw⟩).isLt
            simp only [hw, hbw, dite_true, Npn4.perm_comp, Perm4.apply_comp, Npn4.inNegBit_comp]
            apply Prod.ext
            · rfl
            · have hxor : ∀ x y z : Bool, xor x (xor y z) = xor (xor x z) y := by decide
              exact hxor _ _ _
          · simp [hw]
        unfold transformGate
        dsimp only
        rw [hwire gt.left gt.negLeft, hwire gt.right gt.negRight]
      simp only [c1, normCircuitLR, transformAig, List.getElem_map]
      rw [htg_comp h T0 (c0.gates[0]'(by omega))]
      have hgt0 : c0.gates[0]'(by omega) = ⟨a.val, b.val, p, q⟩ := rfl
      rw [hgt0, transformGate_mkG0 a b p q hab]
      exact normGate_transform_g0_fix h hh
    rcases exists_colex_from_minSize c1 ⟨hwf1_spec.1, hev1, hmin1, hlr1⟩ hnr1 with ⟨c, hclen, hcev, hccan, hcg0⟩
    exact ⟨g0Canon (actMask16 T0 tt), hu_mem, c, by omega, hcev, hccan, fun _ => hcg0 (by omega) hg0_eq⟩

/-! ============================================================================
    SECTION 4: Satisfying Assignment Construction & Lower-Bound Bridge Theorems
    ============================================================================ -/

/-- Canonical padded gate `g < s` for a canonical circuit `c` of size `k ≤ s`. -/
private def padGate (c : AigCircuit) (g : Nat) : AigGate :=
  if h : g < c.gates.length then c.gates[g]
  else ⟨0, if g == 0 then 1 else 4 + g - 1, false, false⟩

private def padGates (c : AigCircuit) (s : Nat) : List AigGate :=
  (List.range s).map (padGate c)

/-- Truth assignment `α : Nat → Bool` encoding a canonical circuit `c` under budget `s`. -/
def assignOfCanonical (c : AigCircuit) (s : Nat) (v : Nat) : Bool :=
  let k := c.gates.length
  let pg := padGates c s
  if v = varOutNeg then
    match c.out with
    | .const b => b
    | .wire _ neg => neg
  else if v = varOutConst then
    match c.out with
    | .const _ => true
    | .wire _ _ => false
  else if 3 ≤ v ∧ v < 7 + s then
    let w := v - 3
    match c.out with
    | .const _ => false
    | .wire idx _ => idx == w
  else if 7 + s ≤ v ∧ v < 7 + 2 * s then
    let g := v - (7 + s)
    decide (g < k)
  else if 7 + 2 * s ≤ v then
    let stride := 2 * s + 58
    let rel := v - (7 + 2 * s)
    let g := rel / stride
    let off := rel % stride
    let gt := padGate c g
    if off < 4 + s then
      gt.left == off
    else if off < 2 * (4 + s) then
      gt.right == (off - (4 + s))
    else if off = 2 * (4 + s) then
      gt.negLeft
    else if off = 2 * (4 + s) + 1 then
      gt.negRight
    else if off < 2 * (4 + s) + 18 then
      let r := off - (2 * (4 + s) + 2)
      if hr : r < 16 then evalWire pg ⟨r, hr⟩ (4 + g) else false
    else if off < 2 * (4 + s) + 34 then
      let r := off - (2 * (4 + s) + 18)
      if hr : r < 16 then xor (evalWire pg ⟨r, hr⟩ gt.left) gt.negLeft else false
    else if off < 2 * (4 + s) + 50 then
      let r := off - (2 * (4 + s) + 34)
      if hr : r < 16 then xor (evalWire pg ⟨r, hr⟩ gt.right) gt.negRight else false
    else false
  else false

private theorem assign_varOutNeg (c : AigCircuit) (s : Nat) :
    assignOfCanonical c s varOutNeg = match c.out with | .const b => b | .wire _ neg => neg := by
  simp [assignOfCanonical, varOutNeg]

private theorem assign_varOutConst (c : AigCircuit) (s : Nat) :
    assignOfCanonical c s varOutConst = match c.out with | .const _ => true | .wire _ _ => false := by
  simp [assignOfCanonical, varOutNeg, varOutConst]

private theorem assign_varOutWire (c : AigCircuit) (s w : Nat) (hw : w < 4 + s) :
    assignOfCanonical c s (varOutWire w) = match c.out with | .const _ => false | .wire idx _ => idx == w := by
  unfold assignOfCanonical varOutWire varOutNeg varOutConst
  have h1 : ¬ (3 + w = 1) := by omega
  have h2 : ¬ (3 + w = 2) := by omega
  have h3 : 3 ≤ 3 + w ∧ 3 + w < 7 + s := by omega
  have hsub : 3 + w - 3 = w := by omega
  simp only [h1, h2, h3, and_self, ite_false, ite_true, hsub]

private theorem assign_varActive (c : AigCircuit) (s g : Nat) (hg : g < s) :
    assignOfCanonical c s (varActive s g) = decide (g < c.gates.length) := by
  unfold assignOfCanonical varActive varOutNeg varOutConst
  have h1 : ¬ (7 + s + g = 1) := by omega
  have h2 : ¬ (7 + s + g = 2) := by omega
  have h3 : ¬ (3 ≤ 7 + s + g ∧ 7 + s + g < 7 + s) := by omega
  have h4 : 7 + s ≤ 7 + s + g ∧ 7 + s + g < 7 + 2 * s := by omega
  have hsub : 7 + s + g - (7 + s) = g := by omega
  simp only [h1, h2, h3, h4, and_self, ite_false, ite_true, hsub]

private theorem assign_gate_helper (c : AigCircuit) (s g off : Nat) (hoff : off < 2 * s + 58) :
    assignOfCanonical c s (gateBase s g + off) =
      let pg := padGates c s
      let gt := padGate c g
      if off < 4 + s then gt.left == off
      else if off < 2 * (4 + s) then gt.right == (off - (4 + s))
      else if off = 2 * (4 + s) then gt.negLeft
      else if off = 2 * (4 + s) + 1 then gt.negRight
      else if off < 2 * (4 + s) + 18 then
        let r := off - (2 * (4 + s) + 2)
        if hr : r < 16 then evalWire pg ⟨r, hr⟩ (4 + g) else false
      else if off < 2 * (4 + s) + 34 then
        let r := off - (2 * (4 + s) + 18)
        if hr : r < 16 then xor (evalWire pg ⟨r, hr⟩ gt.left) gt.negLeft else false
      else if off < 2 * (4 + s) + 50 then
        let r := off - (2 * (4 + s) + 34)
        if hr : r < 16 then xor (evalWire pg ⟨r, hr⟩ gt.right) gt.negRight else false
      else false := by
  unfold assignOfCanonical gateBase varOutNeg varOutConst
  have h1 : ¬ (7 + 2 * s + g * (2 * s + 58) + off = 1) := by omega
  have h2 : ¬ (7 + 2 * s + g * (2 * s + 58) + off = 2) := by omega
  have h3 : ¬ (3 ≤ 7 + 2 * s + g * (2 * s + 58) + off ∧ 7 + 2 * s + g * (2 * s + 58) + off < 7 + s) := by omega
  have h4 : ¬ (7 + s ≤ 7 + 2 * s + g * (2 * s + 58) + off ∧ 7 + 2 * s + g * (2 * s + 58) + off < 7 + 2 * s) := by omega
  have h5 : 7 + 2 * s ≤ 7 + 2 * s + g * (2 * s + 58) + off := by omega
  have hrel : 7 + 2 * s + g * (2 * s + 58) + off - (7 + 2 * s) = g * (2 * s + 58) + off := by omega
  have hpos : 0 < 2 * s + 58 := by omega
  have hdiv : (g * (2 * s + 58) + off) / (2 * s + 58) = g := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, Nat.add_zero]
  have hmod : (g * (2 * s + 58) + off) % (2 * s + 58) = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  simp only [h1, h2, h3, h4, h5, ite_false, ite_true, hrel, hdiv, hmod]

private theorem assign_varSelL (c : AigCircuit) (s g w : Nat) (hw : w < 4 + s) :
    assignOfCanonical c s (varSelL s g w) = ((padGate c g).left == w) := by
  unfold varSelL
  rw [assign_gate_helper c s g w (by omega)]
  simp only [hw, ite_true]

private theorem assign_varSelR (c : AigCircuit) (s g w : Nat) (hw : w < 4 + s) :
    assignOfCanonical c s (varSelR s g w) = ((padGate c g).right == w) := by
  unfold varSelR
  rw [Nat.add_assoc, assign_gate_helper c s g ((4 + s) + w) (by omega)]
  have h1 : ¬ (4 + s + w < 4 + s) := by omega
  have h2 : 4 + s + w < 2 * (4 + s) := by omega
  have hsub : 4 + s + w - (4 + s) = w := by omega
  simp only [h1, h2, ite_false, ite_true, hsub]

private theorem assign_varNegL (c : AigCircuit) (s g : Nat) :
    assignOfCanonical c s (varNegL s g) = (padGate c g).negLeft := by
  unfold varNegL
  rw [assign_gate_helper c s g (2 * (4 + s)) (by omega)]
  have h1 : ¬ (2 * (4 + s) < 4 + s) := by omega
  have h2 : ¬ (2 * (4 + s) < 2 * (4 + s)) := by omega
  simp only [h1, h2, ite_false, ite_true]

private theorem assign_varNegR (c : AigCircuit) (s g : Nat) :
    assignOfCanonical c s (varNegR s g) = (padGate c g).negRight := by
  unfold varNegR
  rw [Nat.add_assoc, assign_gate_helper c s g (2 * (4 + s) + 1) (by omega)]
  have h1 : ¬ (2 * (4 + s) + 1 < 4 + s) := by omega
  have h2 : ¬ (2 * (4 + s) + 1 < 2 * (4 + s)) := by omega
  have h3 : ¬ (2 * (4 + s) + 1 = 2 * (4 + s)) := by omega
  simp only [h1, h2, h3, ite_false, ite_true]

private theorem assign_varVal (c : AigCircuit) (s g r : Nat) (hr : r < 16) :
    assignOfCanonical c s (varVal s g r) = evalWire (padGates c s) ⟨r, hr⟩ (4 + g) := by
  unfold varVal
  have heq : gateBase s g + 2 * (4 + s) + 2 + r = gateBase s g + (2 * (4 + s) + 2 + r) := by omega
  rw [heq, assign_gate_helper c s g (2 * (4 + s) + 2 + r) (by omega)]
  have h1 : ¬ (2 * (4 + s) + 2 + r < 4 + s) := by omega
  have h2 : ¬ (2 * (4 + s) + 2 + r < 2 * (4 + s)) := by omega
  have h3 : ¬ (2 * (4 + s) + 2 + r = 2 * (4 + s)) := by omega
  have h4 : ¬ (2 * (4 + s) + 2 + r = 2 * (4 + s) + 1) := by omega
  have h5 : 2 * (4 + s) + 2 + r < 2 * (4 + s) + 18 := by omega
  have hsub : 2 * (4 + s) + 2 + r - (2 * (4 + s) + 2) = r := by omega
  simp only [h1, h2, h3, h4, h5, ite_false, ite_true, hsub, hr, dite_true]

private theorem assign_varInL (c : AigCircuit) (s g r : Nat) (hr : r < 16) :
    assignOfCanonical c s (varInL s g r) =
      xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).left) (padGate c g).negLeft := by
  unfold varInL
  have heq : gateBase s g + 2 * (4 + s) + 18 + r = gateBase s g + (2 * (4 + s) + 18 + r) := by omega
  rw [heq, assign_gate_helper c s g (2 * (4 + s) + 18 + r) (by omega)]
  have h1 : ¬ (2 * (4 + s) + 18 + r < 4 + s) := by omega
  have h2 : ¬ (2 * (4 + s) + 18 + r < 2 * (4 + s)) := by omega
  have h3 : ¬ (2 * (4 + s) + 18 + r = 2 * (4 + s)) := by omega
  have h4 : ¬ (2 * (4 + s) + 18 + r = 2 * (4 + s) + 1) := by omega
  have h5 : ¬ (2 * (4 + s) + 18 + r < 2 * (4 + s) + 18) := by omega
  have h6 : 2 * (4 + s) + 18 + r < 2 * (4 + s) + 34 := by omega
  have hsub : 2 * (4 + s) + 18 + r - (2 * (4 + s) + 18) = r := by omega
  simp only [h1, h2, h3, h4, h5, h6, ite_false, ite_true, hsub, hr, dite_true]

private theorem assign_varInR (c : AigCircuit) (s g r : Nat) (hr : r < 16) :
    assignOfCanonical c s (varInR s g r) =
      xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).right) (padGate c g).negRight := by
  unfold varInR
  have heq : gateBase s g + 2 * (4 + s) + 34 + r = gateBase s g + (2 * (4 + s) + 34 + r) := by omega
  rw [heq, assign_gate_helper c s g (2 * (4 + s) + 34 + r) (by omega)]
  have h1 : ¬ (2 * (4 + s) + 34 + r < 4 + s) := by omega
  have h2 : ¬ (2 * (4 + s) + 34 + r < 2 * (4 + s)) := by omega
  have h3 : ¬ (2 * (4 + s) + 34 + r = 2 * (4 + s)) := by omega
  have h4 : ¬ (2 * (4 + s) + 34 + r = 2 * (4 + s) + 1) := by omega
  have h5 : ¬ (2 * (4 + s) + 34 + r < 2 * (4 + s) + 18) := by omega
  have h6 : ¬ (2 * (4 + s) + 34 + r < 2 * (4 + s) + 34) := by omega
  have h7 : 2 * (4 + s) + 34 + r < 2 * (4 + s) + 50 := by omega
  have hsub : 2 * (4 + s) + 34 + r - (2 * (4 + s) + 34) = r := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true, hsub, hr, dite_true]

private theorem padGates_take_eq (c : AigCircuit) (s : Nat) (hle : c.gates.length ≤ s) :
    (padGates c s).take c.gates.length = c.gates := by
  apply List.ext_getElem
  · simp [padGates, List.length_take]; omega
  · intro i h1 h2
    simp only [padGates, List.getElem_take, List.getElem_map, List.getElem_range, padGate, h2, dite_true]

private theorem evalWire_padGates_eq (c : AigCircuit) (s : Nat) (hle : c.gates.length ≤ s)
    (x : Fin 16) {w : Nat} (hw : w < 4 + c.gates.length) :
    evalWire (padGates c s) x w = evalWire c.gates x w := by
  have ht := evalWire_take (padGates c s) x hw (by simp [padGates]; omega)
  rw [padGates_take_eq c s hle] at ht
  exact ht.symm

private theorem padGate_wf {c : AigCircuit} (hwf : c.WellFormed) (g : Nat) :
    (padGate c g).left < 4 + g ∧ (padGate c g).right < 4 + g := by
  unfold padGate
  by_cases hg : g < c.gates.length
  · simp only [hg, dite_true]; exact (gatesWellFormed_iff 4 c.gates).mp hwf.1 g hg
  · simp only [hg, dite_false]
    cases g <;> simp <;> omega

private theorem padGate_lr {c : AigCircuit} (hcan : CanonicalAig c) (g : Nat) :
    (padGate c g).left < (padGate c g).right := by
  unfold padGate
  by_cases hg : g < c.gates.length
  · simp only [hg, dite_true]; exact hcan.2.2.1 g hg
  · simp only [hg, dite_false]
    cases g <;> simp <;> omega

private theorem amoPairs_eval {α : Nat → Bool} :
    ∀ (vs : List Nat),
      (∀ i j (hi : i < vs.length) (hj : j < vs.length), i < j → α vs[i] = true → α vs[j] = false) →
      ∀ cl ∈ amoPairs vs, DimacsClause.eval α cl = true
  | [], _, cl, h => by simp [amoPairs] at h
  | v :: vs, hamo, cl, h => by
    simp only [amoPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, hu, rfl⟩ | hrest
    · rcases List.getElem_of_mem hu with ⟨j, hj, rfl⟩
      rw [DimacsClause.eval_iff]
      cases hv : α v
      · exact ⟨negLit v, List.mem_cons_self, by simp [negLit, DimacsLit.eval, hv]⟩
      · have hjf : α vs[j] = false := hamo 0 (j + 1) (by simp) (by simp; omega) (by omega) hv
        exact ⟨negLit vs[j], List.mem_cons_of_mem _ List.mem_cons_self, by simp [negLit, DimacsLit.eval, hjf]⟩
    · exact amoPairs_eval vs (fun i j hi hj hij => hamo (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)) cl hrest

private theorem colex_neg_clauses_sat (a b c d : Bool)
    (h : boolBit a * 2 + boolBit b < boolBit c * 2 + boolBit d) :
    ((!a) = true ∨ (!b) = true) ∧
    ((!a) = true ∨ c = true) ∧
    (a = true ∨ c = true ∨ (!b) = true ∨ d = true) ∧
    (a = true ∨ b = true ∨ c = true ∨ d = true) ∧
    (a = true ∨ (!b) = true ∨ c = true ∨ (!d) = true) ∧
    ((!a) = true ∨ b = true ∨ (!c) = true ∨ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolBit] at h ⊢

/-- Every clause of `aigSatEncodingClauses tt s fixG0 g1Pair` is satisfied by `assignOfCanonical c s`
    whenever `c` is a canonical circuit of size `≤ s` computing `ofMask16 tt` (plus gate-0/gate-1
    assumptions when enabled). -/
theorem assignOfCanonical_satisfies {tt s : Nat} {c : AigCircuit}
    (hle : c.gates.length ≤ s) (hev : evalAig c = ofMask16 tt) (hcan : CanonicalAig c)
    (fixG0 : Bool) (hfix0 : fixG0 = true → ∀ hpos : c.gates.length > 0, c.gates[0] = ⟨0, 1, false, false⟩)
    (g1Pair : Option (Nat × Nat))
    (hfix1 : ∀ l1 r1, g1Pair = some (l1, r1) → ∀ h2 : 1 < c.gates.length,
      c.gates[1].left = l1 ∧ c.gates[1].right = r1) :
    DimacsCnf.eval (assignOfCanonical c s) (indexClauses (aigSatEncodingClauses tt s fixG0 g1Pair)) = true := by
  let α := assignOfCanonical c s
  have hα : α = assignOfCanonical c s := rfl
  rw [indexClauses_eval_iff]
  intro cl hcl
  unfold aigSatEncodingClauses at hcl
  simp only [List.mem_append] at hcl
  have hwf := hcan.1
  have hout_last := hcan.2.1
  have hlr := hcan.2.2.1
  have hnonconst := hcan.2.2.2.1
  have hfanout := hcan.2.2.2.2.1
  have hreconv := hcan.2.2.2.2.2.1
  have hcolex := hcan.2.2.2.2.2.2
  have hpg_len : (padGates c s).length = s := by simp [padGates]
  have hpg_get : ∀ g (hg : g < s), (padGates c s)[g]'(by omega) = padGate c g := by
    intro g hg; simp [padGates]
  -- Helper: evaluate a literal cleanly
  rcases hcl with (((((((((hb1 | hb2) | hb3) | hb4) | hb5a) | hb5b) | hb5c) | hb5d) | hb5e) | hb5f)
  · -- Block 1: Output selection ALO + AMO
    unfold clausesBlock1 at hb1
    simp only [List.mem_append, List.mem_singleton] at hb1
    rcases hb1 with rfl | hamo
    · rw [DimacsClause.eval_iff]
      cases hout : c.out with
      | const b =>
        refine ⟨posLit varOutConst, by simp, ?_⟩
        simp [posLit, DimacsLit.eval, assign_varOutConst, hout]
      | wire idx neg =>
        have hidx : idx < 4 + s := by have := hwf.2; rw [hout] at this; exact Nat.lt_of_lt_of_le this (by omega)
        refine ⟨posLit (varOutWire idx), ?_, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨varOutWire idx, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩, rfl⟩)
        · simp [posLit, DimacsLit.eval, assign_varOutWire c s idx hidx, hout]
    · apply amoPairs_eval _ _ cl hamo
      intro i j hi hj hij hti
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < 4 + s := by simp at hj; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hti ⊢
          rw [assign_varOutConst] at hti
          rw [assign_varOutWire c s j' hj']
          cases hout : c.out <;> simp_all
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < 4 + s := by simp at hi; omega
          have hj' : j' < 4 + s := by simp at hj; omega
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hti ⊢
          rw [assign_varOutWire c s i' hi'] at hti
          rw [assign_varOutWire c s j' hj']
          cases hout : c.out with
          | const _ => simp [hout] at hti
          | wire idx neg =>
            simp only [hout, beq_iff_eq] at hti
            subst hti; simp; omega
  · -- Block 2: active[g] <-> (outWire[4+g] \/ active[g+1])
    unfold clausesBlock2 at hb2
    rcases List.mem_flatMap.mp hb2 with ⟨g, hg_mem, hcl_g⟩
    have hg : g < s := List.mem_range.mp hg_mem
    have hout_wire_iff : ∀ g' (hg' : g' < s),
        assignOfCanonical c s (varOutWire (4 + g')) = decide (c.gates.length = g' + 1) := by
      intro g' hg'
      rw [assign_varOutWire c s (4 + g') (by omega)]
      by_cases hpos : c.gates.length > 0
      · rcases hout_last hpos with ⟨neg, hout⟩
        rw [hout]; simp only
        by_cases heq : c.gates.length = g' + 1
        · simp [heq]
        · simp [heq]; omega
      · have h0 : c.gates.length = 0 := by omega
        have hlt4 : ∀ idx neg, c.out = .wire idx neg → idx < 4 := by
          intro idx neg ho; have := hwf.2; rw [ho, h0] at this; exact this
        cases ho : c.out with
        | const _ => simp [h0]
        | wire idx neg =>
          have := hlt4 idx neg ho
          simp [h0]; omega
    by_cases hlast : g + 1 = s
    · have hbeq : (g + 1 == s) = true := beq_iff_eq.mpr hlast
      simp only [hbeq, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hcl_g
      rcases hcl_g with rfl | rfl <;>
        (rw [DimacsClause.eval_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
           posLit, negLit, DimacsLit.eval, assign_varActive c s g hg, hout_wire_iff g hg]
         by_cases hlt : g < c.gates.length <;> simp [hlt] <;> try omega)
    · have hbeq : (g + 1 == s) = false := beq_false_of_ne hlast
      simp only [hbeq, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl_g
      have hg1 : g + 1 < s := by omega
      rcases hcl_g with rfl | rfl | rfl <;>
        (rw [DimacsClause.eval_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
           posLit, negLit, DimacsLit.eval, assign_varActive c s g hg, assign_varActive c s (g + 1) hg1, hout_wire_iff g hg]
         by_cases h1 : g < c.gates.length <;> by_cases h2 : g + 1 < c.gates.length <;> simp [h1, h2] <;> try omega)
  · -- Block 3: Output truth-table match for r = 0..15
    unfold clausesBlock3 at hb3
    rcases List.mem_flatMap.mp hb3 with ⟨r, hr_mem, hcl_r⟩
    have hr : r < 16 := List.mem_range.mp hr_mem
    have hev_r : evalAig c ⟨r, hr⟩ = tt.testBit r := by
      have := congrFun hev ⟨r, hr⟩; exact this
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hcl_r
    rcases hcl_r with rfl | ⟨w, hw_mem, rfl⟩ | ⟨g, hg_mem, hcl_g⟩
    · -- outConst
      cases hout : c.out with
      | const b =>
        have hbt : b = tt.testBit r := by rw [← hev_r]; simp [evalAig, hout]
        cases ht : tt.testBit r
        · rw [ht] at hbt; subst hbt
          rw [DimacsClause.eval_iff]
          refine ⟨negLit varOutNeg, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [negLit, DimacsLit.eval, assign_varOutNeg, hout]
        · rw [ht] at hbt; subst hbt
          rw [DimacsClause.eval_iff]
          refine ⟨posLit varOutNeg, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [posLit, DimacsLit.eval, assign_varOutNeg, hout]
      | wire idx neg =>
        cases ht : tt.testBit r <;>
          (rw [DimacsClause.eval_iff]; refine ⟨negLit varOutConst, List.mem_cons_self, ?_⟩;
           simp [negLit, DimacsLit.eval, assign_varOutConst, hout])
    · -- outWire w (w < 4)
      have hw : w < 4 := List.mem_range.mp hw_mem
      cases hout : c.out with
      | const b =>
        split <;>
          (rw [DimacsClause.eval_iff]; refine ⟨negLit (varOutWire w), List.mem_cons_self, ?_⟩;
           simp [negLit, DimacsLit.eval, assign_varOutWire c s w (by omega), hout])
      | wire idx neg =>
        by_cases hidx : idx = w
        · subst hidx
          have hxr : xor (r.testBit idx) neg = tt.testBit r := by
            rw [← hev_r]; simp only [evalAig, hout]
            change xor (r.testBit idx) neg = xor (evalWire c.gates ⟨r, hr⟩ idx) neg
            rw [evalWire_lt4 c.gates ⟨r, hr⟩ hw]
          cases hxb : r.testBit idx <;> cases ht : tt.testBit r <;> cases neg <;> simp_all <;>
            (rw [DimacsClause.eval_iff]; simp [posLit, negLit, DimacsLit.eval, assign_varOutWire c s idx (by omega), assign_varOutNeg, hout])
        · split <;>
            (rw [DimacsClause.eval_iff]; refine ⟨negLit (varOutWire w), List.mem_cons_self, ?_⟩;
             simp [negLit, DimacsLit.eval, assign_varOutWire c s w (by omega), hout, hidx])
    · -- outWire (4 + g) (g < s)
      have hg : g < s := List.mem_range.mp hg_mem
      cases hout : c.out with
      | const b =>
        cases ht : tt.testBit r <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl_g <;>
          (rcases hcl_g with rfl | rfl <;>
            (rw [DimacsClause.eval_iff]; refine ⟨negLit (varOutWire (4 + g)), List.mem_cons_self, ?_⟩;
             simp [negLit, DimacsLit.eval, assign_varOutWire c s (4 + g) (by omega), hout]))
      | wire idx neg =>
        by_cases hidx : idx = 4 + g
        · subst hidx
          have hgk : 4 + g < 4 + c.gates.length := by have := hwf.2; rw [hout] at this; exact this
          have hval : xor (evalWire (padGates c s) ⟨r, hr⟩ (4 + g)) neg = tt.testBit r := by
            rw [evalWire_padGates_eq c s hle ⟨r, hr⟩ hgk, ← hev_r]; simp [evalAig, hout, evalWire]
          cases ht : tt.testBit r <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl_g <;>
            (rcases hcl_g with rfl | rfl <;>
              (rw [DimacsClause.eval_iff];
               simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                 posLit, negLit, DimacsLit.eval, assign_varOutWire c s (4 + g) (by omega), assign_varOutNeg, assign_varVal c s g r hr, hout];
               cases hv : evalWire (padGates c s) ⟨r, hr⟩ (4 + g) <;> cases neg <;> simp_all))
        · cases ht : tt.testBit r <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl_g <;>
            (rcases hcl_g with rfl | rfl <;>
              (rw [DimacsClause.eval_iff]; refine ⟨negLit (varOutWire (4 + g)), List.mem_cons_self, ?_⟩;
               simp [negLit, DimacsLit.eval, assign_varOutWire c s (4 + g) (by omega), hout, hidx]))
  · -- Block 4: Per-gate wiring, left < right, dummy pinning, and evaluation
    unfold clausesBlock4 at hb4
    rcases List.mem_flatMap.mp hb4 with ⟨g, hg_mem, hcl_g⟩
    have hg : g < s := List.mem_range.mp hg_mem
    have ⟨hgl, hgr⟩ := padGate_wf hwf g
    have hglr := padGate_lr hcan g
    unfold clausesBlock4Gate at hcl_g
    simp only [List.mem_append] at hcl_g
    rcases hcl_g with (((((h4a_alo | h4a_amoL) | h4a_amoR) | h4b) | h4c) | h4d)
    · -- 4a ALO
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4a_alo
      rcases h4a_alo with rfl | rfl
      · rw [DimacsClause.eval_iff]
        refine ⟨posLit (varSelL s g (padGate c g).left), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨varSelL s g (padGate c g).left, List.mem_map.mpr ⟨(padGate c g).left, List.mem_range.mpr hgl, rfl⟩, rfl⟩
        · simp [posLit, DimacsLit.eval, assign_varSelL c s g (padGate c g).left (by omega)]
      · rw [DimacsClause.eval_iff]
        refine ⟨posLit (varSelR s g (padGate c g).right), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨varSelR s g (padGate c g).right, List.mem_map.mpr ⟨(padGate c g).right, List.mem_range.mpr hgr, rfl⟩, rfl⟩
        · simp [posLit, DimacsLit.eval, assign_varSelR c s g (padGate c g).right (by omega)]
    · -- 4a AMO left
      apply amoPairs_eval _ _ cl h4a_amoL
      intro i j hi hj hij hti
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range] at hti ⊢
      rw [assign_varSelL c s g i (by omega)] at hti
      rw [assign_varSelL c s g j (by omega)]
      have heq := beq_iff_eq.mp hti
      simp; omega
    · -- 4a AMO right
      apply amoPairs_eval _ _ cl h4a_amoR
      intro i j hi hj hij hti
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range] at hti ⊢
      rw [assign_varSelR c s g i (by omega)] at hti
      rw [assign_varSelR c s g j (by omega)]
      have heq := beq_iff_eq.mp hti
      simp; omega
    · -- 4b left < right
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at h4b
      rcases h4b with (rfl | rfl) | ⟨i, hi_mem, j, hj_mem, rfl⟩
      · rw [DimacsClause.eval_iff]; refine ⟨negLit (varSelL s g (4 + g - 1)), List.mem_cons_self, ?_⟩
        simp only [negLit, DimacsLit.eval, assign_varSelL c s g (4 + g - 1) (by omega)]
        simp; omega
      · rw [DimacsClause.eval_iff]; refine ⟨negLit (varSelR s g 0), List.mem_cons_self, ?_⟩
        simp [negLit, DimacsLit.eval, assign_varSelR c s g 0 (by omega)]
        omega
      · have hi : i < 4 + g := List.mem_range.mp hi_mem
        have hj : j < i + 1 := List.mem_range.mp hj_mem
        rw [DimacsClause.eval_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          negLit, DimacsLit.eval, assign_varSelL c s g i (by omega), assign_varSelR c s g j (by omega)]
        by_cases hl : (padGate c g).left = i
        · right; simp; omega
        · left; simp [hl]
    · -- 4c dummy pinning when !active[g]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4c
      by_cases hact : g < c.gates.length
      · rcases h4c with rfl | rfl | rfl | rfl <;>
          (rw [DimacsClause.eval_iff]; refine ⟨posLit (varActive s g), List.mem_cons_self, ?_⟩;
           simp [posLit, DimacsLit.eval, assign_varActive c s g hg, hact])
      · have hpd : padGate c g = ⟨0, if g == 0 then 1 else 4 + g - 1, false, false⟩ := by
          unfold padGate; simp [hact]
        rcases h4c with rfl | rfl | rfl | rfl <;>
          (rw [DimacsClause.eval_iff];
           simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             posLit, negLit, DimacsLit.eval];
           right;
           first
           | (rw [assign_varSelL c s g 0 (by omega), hpd]; simp)
           | (rw [assign_varSelR c s g (if g == 0 then 1 else 4 + g - 1) (by cases g <;> simp <;> omega), hpd]; simp)
           | (rw [assign_varNegL c s g, hpd]; rfl)
           | (rw [assign_varNegR c s g, hpd]; rfl))
    · -- 4d evaluation clauses for r = 0..15
      rcases List.mem_flatMap.mp h4d with ⟨r, hr_mem, hcl_r⟩
      have hr : r < 16 := List.mem_range.mp hr_mem
      simp only [List.mem_append, List.mem_flatMap] at hcl_r
      rcases hcl_r with (⟨w, hw_mem, hcl_w⟩ | ⟨h, hh_mem, hcl_h⟩) | hAnd
      · -- primary input w < 4
        have hw : w < 4 := List.mem_range.mp hw_mem
        have hlt4_val : evalWire (padGates c s) ⟨r, hr⟩ w = r.testBit w := evalWire_lt4 _ ⟨r, hr⟩ hw
        cases hxb : r.testBit w <;> simp only [hxb, Bool.false_eq_true, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl_w <;>
          (rcases hcl_w with rfl | rfl | rfl | rfl <;>
            (rw [DimacsClause.eval_iff];
             simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
               posLit, negLit, DimacsLit.eval,
               assign_varSelL c s g w (by omega), assign_varSelR c s g w (by omega),
               assign_varNegL c s g, assign_varNegR c s g,
               assign_varInL c s g r hr, assign_varInR c s g r hr];
             first
             | (by_cases he : (padGate c g).left = w
                · rw [he, hlt4_val, hxb]; cases (padGate c g).negLeft <;> simp
                · left; simp [he])
             | (by_cases he : (padGate c g).right = w
                · rw [he, hlt4_val, hxb]; cases (padGate c g).negRight <;> simp
                · left; simp [he])))
      · -- prior gate h < g (wire 4 + h)
        have hh : h < g := List.mem_range.mp hh_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_h
        rcases hcl_h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [DimacsClause.eval_iff];
           simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             posLit, negLit, DimacsLit.eval,
             assign_varSelL c s g (4 + h) (by omega), assign_varSelR c s g (4 + h) (by omega),
             assign_varNegL c s g, assign_varNegR c s g,
             assign_varVal c s h r hr, assign_varInL c s g r hr, assign_varInR c s g r hr];
           first
           | (by_cases he : (padGate c g).left = 4 + h
              · rw [he]; cases (padGate c g).negLeft <;> cases evalWire (padGates c s) ⟨r, hr⟩ (4 + h) <;> simp
              · left; simp [he])
           | (by_cases he : (padGate c g).right = 4 + h
              · rw [he]; cases (padGate c g).negRight <;> cases evalWire (padGates c s) ⟨r, hr⟩ (4 + h) <;> simp
              · left; simp [he]))
      · -- AND gate consistency: val[g,r] = inL[g,r] && inR[g,r]
        have hev_g : evalWire (padGates c s) ⟨r, hr⟩ (4 + g) =
            (xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).left) (padGate c g).negLeft &&
             xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).right) (padGate c g).negRight) := by
          have hg' : g < (padGates c s).length := by omega
          have h1 := evalWire_gate (padGates c s) ⟨r, hr⟩ hg' (by rw [hpg_get g hg]; exact hgl) (by rw [hpg_get g hg]; exact hgr)
          rwa [hpg_get g hg] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hAnd
        rcases hAnd with rfl | rfl | rfl <;>
          (rw [DimacsClause.eval_iff];
           simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             posLit, negLit, DimacsLit.eval, assign_varVal c s g r hr, assign_varInL c s g r hr, assign_varInR c s g r hr, hev_g];
           cases xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).left) (padGate c g).negLeft <;>
           cases xor (evalWire (padGates c s) ⟨r, hr⟩ (padGate c g).right) (padGate c g).negRight <;> simp)
  · -- Block 5a: Fanout >= 1 for internal active gates
    unfold clausesBlock5a at hb5a
    split at hb5a
    · simp at hb5a
    · rcases List.mem_map.mp hb5a with ⟨g, hg_mem, rfl⟩
      have hg : g < s - 1 := List.mem_range.mp hg_mem
      rw [DimacsClause.eval_iff]
      by_cases hact : g + 1 < c.gates.length
      · rcases hfanout g hact with ⟨gp, hgp, hgt, huse⟩
        have hd_lt : gp - (g + 1) < s - (g + 1) := by omega
        have hgp_eq : g + 1 + (gp - (g + 1)) = gp := by omega
        have hpg_gp : padGate c gp = c.gates[gp] := by unfold padGate; simp [hgp]
        rcases huse with hL | hR
        · refine ⟨posLit (varSelL s gp (4 + g)), List.mem_cons_of_mem _ ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨gp - (g + 1), List.mem_range.mpr hd_lt, by rw [hgp_eq]; simp⟩
          · simp [posLit, DimacsLit.eval, assign_varSelL c s gp (4 + g) (by omega), hpg_gp, hL]
        · refine ⟨posLit (varSelR s gp (4 + g)), List.mem_cons_of_mem _ ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨gp - (g + 1), List.mem_range.mpr hd_lt, by rw [hgp_eq]; simp⟩
          · simp [posLit, DimacsLit.eval, assign_varSelR c s gp (4 + g) (by omega), hpg_gp, hR]
      · refine ⟨negLit (varActive s (g + 1)), List.mem_cons_self, ?_⟩
        simp [negLit, DimacsLit.eval, assign_varActive c s (g + 1) (by omega), hact]
  · -- Block 5b: Strict colexicographic order `(right, left, negL, negR)` on ALL adjacent gates `g, g + 1`
    unfold clausesBlock5b at hb5b
    split at hb5b
    · simp at hb5b
    · rcases List.mem_flatMap.mp hb5b with ⟨g, hg_mem, hcl_g⟩
      have hg : g < s - 1 := List.mem_range.mp hg_mem
      -- Prove strict colex between `padGate c g` and `padGate c (g + 1)`!
      let g0 := padGate c g
      let g1 := padGate c (g + 1)
      have hstrict : g0.right < g1.right ∨
          (g0.right = g1.right ∧ g0.left < g1.left) ∨
          (g0.right = g1.right ∧ g0.left = g1.left ∧
            boolBit g0.negLeft * 2 + boolBit g0.negRight < boolBit g1.negLeft * 2 + boolBit g1.negRight) := by
        by_cases h1 : g + 1 < c.gates.length
        · have h0 : g < c.gates.length := by omega
          have hkey := hcolex g h1
          have hg0_eq : g0 = c.gates[g] := by unfold g0 padGate; simp [h0]
          have hg1_eq : g1 = c.gates[g + 1] := by unfold g1 padGate; simp [h1]
          rw [← hg0_eq, ← hg1_eq] at hkey
          have ⟨hgl0, _⟩ := padGate_wf hwf g
          have ⟨hgl1, _⟩ := padGate_wf hwf (g + 1)
          have hrle := gateKey_le_right (k := c.gates.length) (show g0.left < 4 + c.gates.length by dsimp [g0]; omega)
            (show g1.left < 4 + c.gates.length by dsimp [g1]; omega) hkey
          by_cases hreq : g0.right = g1.right
          · right
            unfold gateKey at hkey; rw [hreq] at hkey
            by_cases hleq : g0.left = g1.left
            · right; refine ⟨hreq, hleq, ?_⟩; rw [hleq] at hkey; omega
            · left; refine ⟨hreq, ?_⟩
              have hbl0 : boolBit g0.negLeft ≤ 1 := by cases g0.negLeft <;> decide
              have hbr0 : boolBit g0.negRight ≤ 1 := by cases g0.negRight <;> decide
              have hbl1 : boolBit g1.negLeft ≤ 1 := by cases g1.negLeft <;> decide
              have hbr1 : boolBit g1.negRight ≤ 1 := by cases g1.negRight <;> decide
              omega
          · left; omega
        · by_cases h0 : g < c.gates.length
          · left
            have ⟨_, hgr0⟩ := padGate_wf hwf g
            have hg1_eq : g1 = ⟨0, 4 + g, false, false⟩ := by
              unfold g1 padGate; simp [h1]
            rw [hg1_eq]; exact hgr0
          · left
            have hg0_eq : g0 = ⟨0, if g == 0 then 1 else 4 + g - 1, false, false⟩ := by
              unfold g0 padGate; simp [h0]
            have hg1_eq : g1 = ⟨0, 4 + g, false, false⟩ := by
              unfold g1 padGate; simp [h1]
            rw [hg0_eq, hg1_eq]
            cases g <;> simp <;> omega
      dsimp only [g0, g1] at hstrict
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hcl_g
      rcases hcl_g with ⟨d1, hd1, d2, hd2, rfl⟩ | ⟨dj, hdj, i1, hi1, hcl_i1⟩
      · have hj1_lt : 1 + d1 < 4 + g := by have := List.mem_range.mp hd1; omega
        have hj2_lt : 1 + d2 < 1 + d1 := by have := List.mem_range.mp hd2; omega
        rw [DimacsClause.eval_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          negLit, DimacsLit.eval, assign_varSelR c s g (1 + d1) (by omega), assign_varSelR c s (g + 1) (1 + d2) (by omega)]
        by_cases hr0 : (padGate c g).right = 1 + d1
        · right; simp; intro hr1
          rcases hstrict with h | ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
        · left; simp [hr0]
      · have hj_lt : 1 + dj < 4 + g := by have := List.mem_range.mp hdj; omega
        have hi1_lt : i1 < 1 + dj := List.mem_range.mp hi1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i1
        rcases hcl_i1 with ⟨i2, hi2, rfl⟩ | hneg_cl
        · have hi2_lt : i2 < i1 := List.mem_range.mp hi2
          rw [DimacsClause.eval_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            negLit, DimacsLit.eval,
            assign_varSelR c s g (1 + dj) (by omega), assign_varSelR c s (g + 1) (1 + dj) (by omega),
            assign_varSelL c s g i1 (by omega), assign_varSelL c s (g + 1) i2 (by omega)]
          by_cases h1 : (padGate c g).right = 1 + dj
          · by_cases h2 : (padGate c (g + 1)).right = 1 + dj
            · by_cases h3 : (padGate c g).left = i1
              · right; right; right; simp; intro h4
                rcases hstrict with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
              · right; right; left; simp [h3]
            · right; left; simp [h2]
          · left; simp [h1]
        · let pfx : DimacsClause :=
            [negLit (varSelR s g (1 + dj)), negLit (varSelR s (g + 1) (1 + dj)),
             negLit (varSelL s g i1), negLit (varSelL s (g + 1) i1)]
          have hpfx_or :
              (∃ l ∈ pfx, DimacsLit.eval (assignOfCanonical c s) l = true) ∨
              ((padGate c g).right = 1 + dj ∧ (padGate c (g + 1)).right = 1 + dj ∧
               (padGate c g).left = i1 ∧ (padGate c (g + 1)).left = i1) := by
            by_cases h1 : (padGate c g).right = 1 + dj
            · by_cases h2 : (padGate c (g + 1)).right = 1 + dj
              · by_cases h3 : (padGate c g).left = i1
                · by_cases h4 : (padGate c (g + 1)).left = i1
                  · exact Or.inr ⟨h1, h2, h3, h4⟩
                  · exact Or.inl ⟨negLit (varSelL s (g + 1) i1), by simp [pfx], by
                      simp [negLit, DimacsLit.eval, assign_varSelL c s (g + 1) i1 (by omega), h4]⟩
                · exact Or.inl ⟨negLit (varSelL s g i1), by simp [pfx], by
                    simp [negLit, DimacsLit.eval, assign_varSelL c s g i1 (by omega), h3]⟩
              · exact Or.inl ⟨negLit (varSelR s (g + 1) (1 + dj)), by simp [pfx], by
                  simp [negLit, DimacsLit.eval, assign_varSelR c s (g + 1) (1 + dj) (by omega), h2]⟩
            · exact Or.inl ⟨negLit (varSelR s g (1 + dj)), by simp [pfx], by
                simp [negLit, DimacsLit.eval, assign_varSelR c s g (1 + dj) (by omega), h1]⟩
          rcases hpfx_or with ⟨l, hl_pfx, hl_ev⟩ | ⟨h1, h2, h3, h4⟩
          · rcases hneg_cl with rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (DimacsClause.eval_iff _ _).mpr ⟨l, List.mem_append_left _ hl_pfx, hl_ev⟩
          · have hnb : boolBit (padGate c g).negLeft * 2 + boolBit (padGate c g).negRight <
                boolBit (padGate c (g + 1)).negLeft * 2 + boolBit (padGate c (g + 1)).negRight := by
              rcases hstrict with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
            have ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := colex_neg_clauses_sat _ _ _ _ hnb
            rcases hneg_cl with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [DimacsClause.eval_iff]
              rcases hc1 with ha | hb
              · exact ⟨negLit (varNegL s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨negLit (varNegR s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegR, hb]⟩
            · rw [DimacsClause.eval_iff]
              rcases hc2 with ha | hc'
              · exact ⟨negLit (varNegL s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨posLit (varNegL s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, hc']⟩
            · rw [DimacsClause.eval_iff]
              rcases hc3 with ha | hc' | hb | hd
              · exact ⟨posLit (varNegL s g), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨posLit (varNegL s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, hc']⟩
              · exact ⟨negLit (varNegR s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegR, hb]⟩
              · exact ⟨posLit (varNegR s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegR, hd]⟩
            · rw [DimacsClause.eval_iff]
              rcases hc4 with ha | hb | hc' | hd
              · exact ⟨posLit (varNegL s g), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨posLit (varNegR s g), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegR, hb]⟩
              · exact ⟨posLit (varNegL s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, hc']⟩
              · exact ⟨posLit (varNegR s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegR, hd]⟩
            · rw [DimacsClause.eval_iff]
              rcases hc5 with ha | hb | hc' | hd
              · exact ⟨posLit (varNegL s g), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨negLit (varNegR s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegR, hb]⟩
              · exact ⟨posLit (varNegL s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegL, hc']⟩
              · exact ⟨negLit (varNegR s (g + 1)), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegR, hd]⟩
            · rw [DimacsClause.eval_iff]
              rcases hc6 with ha | hb | hc' | hd
              · exact ⟨negLit (varNegL s g), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegL, ha]⟩
              · exact ⟨posLit (varNegR s g), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegR, hb]⟩
              · exact ⟨negLit (varNegL s (g + 1)), List.mem_append_right _ (by simp), by simp [negLit, DimacsLit.eval, assign_varNegL, hc']⟩
              · exact ⟨posLit (varNegR s (g + 1)), List.mem_append_right _ (by simp), by simp [posLit, DimacsLit.eval, assign_varNegR, hd]⟩
  · -- Block 5c: No-`(a, h)` reconvergence for active gates
    unfold clausesBlock5c at hb5c
    split at hb5c
    · simp at hb5c
    · rcases List.mem_flatMap.mp hb5c with ⟨dg, hdg, hcl_g⟩
      have hg : 1 + dg < s := by have := List.mem_range.mp hdg; omega
      rcases List.mem_flatMap.mp hcl_g with ⟨h, hh_mem, hcl_h⟩
      have hh : h < 1 + dg := List.mem_range.mp hh_mem
      rcases List.mem_flatMap.mp hcl_h with ⟨a, ha_mem, hcl_a⟩
      have ha : a < 4 + h := List.mem_range.mp ha_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_a
      by_cases hact : 1 + dg < c.gates.length
      · have hpg_g : padGate c (1 + dg) = c.gates[1 + dg] := by unfold padGate; simp [hact]
        have hpg_h : padGate c h = c.gates[h]'(by omega) := by unfold padGate; simp [show h < c.gates.length by omega]
        rcases hcl_a with rfl | rfl <;>
          (rw [DimacsClause.eval_iff];
           simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             negLit, DimacsLit.eval,
             assign_varActive c s (1 + dg) hg, assign_varSelR c s (1 + dg) (4 + h) (by omega),
             assign_varSelL c s (1 + dg) a (by omega), assign_varSelL c s h a (by omega),
             assign_varSelR c s h a (by omega), hpg_g, hpg_h];
           by_cases hgr : c.gates[1 + dg].right = 4 + h
           · by_cases hgl : c.gates[1 + dg].left = a
             · have ⟨hne1, hne2⟩ := hreconv (1 + dg) hact h hh hgr
               rw [hgl] at hne1 hne2
               right; right; right; simp [Ne.symm hne1, Ne.symm hne2]
             · right; right; left; simp [hgl]
           · right; left; simp [hgr])
      · rcases hcl_a with rfl | rfl <;>
          (rw [DimacsClause.eval_iff]; refine ⟨negLit (varActive s (1 + dg)), List.mem_cons_self, ?_⟩;
           simp [negLit, DimacsLit.eval, assign_varActive c s (1 + dg) hg, hact])
  · -- Block 5d: Active gates non-constant
    unfold clausesBlock5d at hb5d
    rcases List.mem_flatMap.mp hb5d with ⟨g, hg_mem, hcl_g⟩
    have hg : g < s := List.mem_range.mp hg_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_g
    by_cases hact : g < c.gates.length
    · have ⟨⟨xt, hxt⟩, ⟨xf, hxf⟩⟩ := hnonconst g hact
      rcases hcl_g with rfl | rfl
      · rw [DimacsClause.eval_iff]
        refine ⟨posLit (varVal s g xt.val), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xt.val, List.mem_range.mpr xt.isLt, rfl⟩), ?_⟩
        simp only [posLit, DimacsLit.eval, assign_varVal c s g xt.val xt.isLt, evalWire_padGates_eq c s hle xt (w := 4 + g) (by omega), hxt]
        rfl
      · rw [DimacsClause.eval_iff]
        refine ⟨negLit (varVal s g xf.val), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xf.val, List.mem_range.mpr xf.isLt, rfl⟩), ?_⟩
        simp only [negLit, DimacsLit.eval, assign_varVal c s g xf.val xf.isLt, evalWire_padGates_eq c s hle xf (w := 4 + g) (by omega), hxf]
        rfl
    · rcases hcl_g with rfl | rfl <;>
        (rw [DimacsClause.eval_iff]; refine ⟨negLit (varActive s g), List.mem_cons_self, ?_⟩;
         simp [negLit, DimacsLit.eval, assign_varActive c s g hg, hact])
  · -- Block 5e: Optional gate-0 canonicalization
    cases fixG0
    · simp at hb5e
    · simp only [ite_true] at hb5e
      unfold clausesBlock5e at hb5e
      split at hb5e
      · rename_i hs1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb5e
        by_cases hact : 0 < c.gates.length
        · have hg0 := hfix0 rfl hact
          have hpg0 : padGate c 0 = ⟨0, 1, false, false⟩ := by unfold padGate; simp [hact, hg0]
          rcases hb5e with rfl | rfl | rfl | rfl <;>
            (rw [DimacsClause.eval_iff];
             simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
               posLit, negLit, DimacsLit.eval];
             right;
             first
             | (rw [assign_varSelL c s 0 0 (by omega), hpg0]; rfl)
             | (rw [assign_varSelR c s 0 1 (by omega), hpg0]; rfl)
             | (rw [assign_varNegL c s 0, hpg0]; rfl)
             | (rw [assign_varNegR c s 0, hpg0]; rfl))
        · rcases hb5e with rfl | rfl | rfl | rfl <;>
            (rw [DimacsClause.eval_iff]; refine ⟨negLit (varActive s 0), List.mem_cons_self, ?_⟩;
             simp [negLit, DimacsLit.eval, assign_varActive c s 0 (by omega), hact])
      · simp at hb5e
  · -- Block 5f: Optional gate-1 pair cube
    cases hg1p : g1Pair with
    | none => simp [hg1p] at hb5f
    | some p =>
      rcases p with ⟨l1, r1⟩
      simp only [hg1p] at hb5f
      unfold clausesBlock5f at hb5f
      split at hb5f
      · rename_i hs2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb5f
        by_cases hact : 1 < c.gates.length
        · have ⟨hl1, hr1⟩ := hfix1 l1 r1 hg1p hact
          have hpg1 : padGate c 1 = c.gates[1] := by unfold padGate; simp [hact]
          have ⟨hl_lt, hr_lt⟩ := padGate_wf hwf 1
          rw [hpg1] at hl_lt hr_lt
          rcases hb5f with rfl | rfl <;>
            (rw [DimacsClause.eval_iff];
             simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
               posLit, negLit, DimacsLit.eval];
             right;
             first
             | (rw [assign_varSelL c s 1 l1 (by omega), hpg1, hl1]; simp)
             | (rw [assign_varSelR c s 1 r1 (by omega), hpg1, hr1]; simp))
        · rcases hb5f with rfl | rfl <;>
            (rw [DimacsClause.eval_iff]; refine ⟨negLit (varActive s 1), List.mem_cons_self, ?_⟩;
             simp [negLit, DimacsLit.eval, assign_varActive c s 1 (by omega), hact])
      · simp at hb5f

/-! ### Headline End-to-End Lower-Bound Bridge Theorems -/

/-- **Headline Theorem (`aigSatEncoding_unsat_implies_aigLB`):**
    If the `s`-gate AIG DAG SAT encoding `aigSatEncoding tt s` is mathematically unsatisfiable,
    then every well-formed 4-input AIG DAG computing `ofMask16 tt` requires at least `s + 1` gates. -/
theorem aigSatEncoding_unsat_implies_aigLB {tt s : Nat}
    (hunsat : Unsatisfiable (aigSatEncoding tt s)) :
    AigLB (ofMask16 tt) (s + 1) := by
  intro c hwf hev
  rcases Nat.lt_or_ge c.gates.length (s + 1) with hlt | hge
  · exfalso
    have hub : AigUB (ofMask16 tt) s := ⟨c, hwf, by omega, hev⟩
    rcases exists_canonical_aig hub with ⟨c', hle', hev', hcan'⟩
    have hsat := assignOfCanonical_satisfies hle' hev' hcan' false (fun h => by cases h) none (fun _ _ h => by cases h)
    have hf := hunsat (assignOfCanonical c' s)
    unfold aigSatEncoding at hf
    rw [hsat] at hf; cases hf
  · exact hge

/-- **Headline Theorem (`aig_lrat_certifies_lb`):**
    A single `checkLratFast`-verified UNSAT LRAT proof of `aigSatEncoding tt s`
    machine-checks the exact circuit lower bound `AigLB (ofMask16 tt) (s + 1)`. -/
theorem aig_lrat_certifies_lb {tt s : Nat} {proof : LratProof}
    (hcheck : checkLratFast (aigSatEncoding tt s) proof = true) :
    AigLB (ofMask16 tt) (s + 1) :=
  aigSatEncoding_unsat_implies_aigLB (checkLratFast_sound hcheck)

/-- **Headline Theorem (`aig_lrat_g0_certifies_lb`):**
    If every `H`-canonical gate-0 representative `u ∈ g0Reps tt` has a `checkLratFast`-verified
    UNSAT LRAT proof for `aigSatEncodingG0 u s`, then `AigLB (ofMask16 tt) (s + 1)`. -/
theorem aig_lrat_g0_certifies_lb {tt s : Nat}
    (hreps : ∀ u ∈ g0Reps tt, ∃ proof : LratProof, checkLratFast (aigSatEncodingG0 u s) proof = true) :
    AigLB (ofMask16 tt) (s + 1) := by
  intro c hwf hev
  rcases Nat.lt_or_ge c.gates.length (s + 1) with hlt | hge
  · exfalso
    have hub : AigUB (ofMask16 tt) s := ⟨c, hwf, by omega, hev⟩
    rcases exists_canonical_aig_g0 hub with ⟨u, hu, c', hle', hev', hcan', hg0⟩
    rcases hreps u hu with ⟨proof, hcheck⟩
    have hunsat := checkLratFast_sound hcheck
    have hsat := assignOfCanonical_satisfies hle' hev' hcan' true (fun _ => hg0) none (fun _ _ h => by cases h)
    have hf := hunsat (assignOfCanonical c' s)
    unfold aigSatEncodingG0 at hf
    rw [hsat] at hf; cases hf
  · exact hge

/-- **Headline Theorem (`parity4_aig_lb_9_of_lrat`):**
    Because `g0Reps 0x6996 = [0x6996]` (proved by pure kernel `rfl`), a SINGLE LRAT proof
    of `aigSatEncodingG0 0x6996 8` certifies the exact 9-gate lower bound for 4-input parity! -/
theorem parity4_aig_lb_9_of_lrat {proof : LratProof}
    (hcheck : checkLratFast (aigSatEncodingG0 0x6996 8) proof = true) :
    AigLB (ofMask16 0x6996) 9 := by
  apply aig_lrat_g0_certifies_lb
  intro u hu
  rw [parity4_g0Reps, List.mem_singleton] at hu
  subst hu
  exact ⟨proof, hcheck⟩

/-- **Headline Theorem (`aig_lrat_g0_g1_certifies_lb`):**
    If every cube `(u, (l1, r1)) ∈ g0Reps tt × g1ValidPairs` has a `checkLratFast`-verified
    UNSAT LRAT proof for `aigSatEncodingG0G1 u s l1 r1`, then `AigLB (ofMask16 tt) (s + 1)`. -/
theorem aig_lrat_g0_g1_certifies_lb {tt s : Nat}
    (hcubes : ∀ u ∈ g0Reps tt, ∀ p ∈ g1ValidPairs,
      ∃ proof : LratProof, checkLratFast (aigSatEncodingG0G1 u s p.1 p.2) proof = true) :
    AigLB (ofMask16 tt) (s + 1) := by
  intro c hwf hev
  rcases Nat.lt_or_ge c.gates.length (s + 1) with hlt | hge
  · exfalso
    have hub : AigUB (ofMask16 tt) s := ⟨c, hwf, by omega, hev⟩
    rcases exists_canonical_aig_g0 hub with ⟨u, hu, c', hle', hev', hcan', hg0⟩
    by_cases h2 : 1 < c'.gates.length
    · have ⟨hl1, hr1⟩ := (gatesWellFormed_iff 4 c'.gates).mp hcan'.1.1 1 h2
      have hlr1 := hcan'.2.2.1 1 h2
      have hnr1 := hcan'.2.2.2.2.2.1 1 h2 0 (by omega)
      have hg0_eq := hg0 (by omega)
      have hpair_mem : (c'.gates[1].left, c'.gates[1].right) ∈ g1ValidPairs := by
        unfold g1ValidPairs
        have hnot04 : ¬ (c'.gates[1].right = 4 ∧ (c'.gates[1].left = 0 ∨ c'.gates[1].left = 1)) := by
          rintro ⟨hr4, h01⟩
          have ⟨hn1, hn2⟩ := hnr1 hr4
          rw [hg0_eq] at hn1 hn2
          rcases h01 with h0 | h1 <;> simp_all
        rcases h1v : c'.gates[1].left with _ | _ | _ | _ | _ <;>
        rcases h2v : c'.gates[1].right with _ | _ | _ | _ | _ | _ <;>
        simp_all <;> omega
      rcases hcubes u hu (c'.gates[1].left, c'.gates[1].right) hpair_mem with ⟨proof, hcheck⟩
      have hunsat := checkLratFast_sound hcheck
      have hsat := assignOfCanonical_satisfies hle' hev' hcan' true (fun _ => hg0)
        (some (c'.gates[1].left, c'.gates[1].right))
        (fun l1 r1 hsome _ => by injection hsome with hp; exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩)
      have hf := hunsat (assignOfCanonical c' s)
      unfold aigSatEncodingG0G1 at hf
      rw [hsat] at hf; cases hf
    · -- `c'.gates.length ≤ 1` -> vacuously satisfies ANY `g1Pair` (`(0, 1) ∈ g1ValidPairs`)!
      rcases hcubes u hu (0, 1) (by simp [g1ValidPairs]) with ⟨proof, hcheck⟩
      have hunsat := checkLratFast_sound hcheck
      have hsat := assignOfCanonical_satisfies hle' hev' hcan' true (fun _ => hg0)
        (some (0, 1)) (fun _ _ _ hlt2 => absurd hlt2 h2)
      have hf := hunsat (assignOfCanonical c' s)
      unfold aigSatEncodingG0G1 at hf
      rw [hsat] at hf; cases hf
  · exact hge

end OodAigNpn4
