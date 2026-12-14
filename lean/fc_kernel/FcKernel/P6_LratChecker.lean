/-
  FcKernel/P6_LratChecker.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) formalization of Deliverable 3:

    1. DIMACS CNF syntax, literal/clause/formula semantics, `Satisfiable`, `Unsatisfiable`.
    2. Computable RUP/LRAT proof checker `checkLrat : DimacsCnf → LratProof → Bool`
       supporting RUP clause additions with explicit hint clause IDs, tautology guards,
       and clause deletions.
    3. Pure-kernel soundness theorem:
         `checkLrat_sound : checkLrat cnf proof = true → Unsatisfiable cnf`.
    4. Formal circuit-encoding bridges:
         - `circuit_encoding_unsat_implies_fcLB`
         - `circuit_encoding_unsat_implies_monLB`
         - `circuit_encoding_unsat_implies_lb`
         - `orbit_lrat_unsat_implies_fcLB` & `orbit_lrat_unsat_implies_monLB`
           (matching Tier-A orbit-decomposed LRAT circuit lower bounds).
    5. Kernel-checked (`rfl` / `by decide`) self-test refuting the Pigeonhole Principle
       `PHP(3, 2)` via a genuine multi-step LRAT refutation with hints and deletions.
-/

import FcKernel.PriorTrackLemmas

namespace FcKernel.P6Lrat

open FcKernel

/-! ============================================================================
    SECTION 1: DIMACS CNF Syntax & Semantics
    ============================================================================ -/

/-- A DIMACS literal: variable index `var : Nat` and polarity `pos : Bool`
    (`true` = positive literal `x`, `false` = negated literal `¬x`). -/
structure DimacsLit where
  var : Nat
  pos : Bool
deriving DecidableEq, Repr

/-- Literal negation. -/
def DimacsLit.neg (l : DimacsLit) : DimacsLit :=
  { var := l.var, pos := !l.pos }

/-- Construct a `DimacsLit` from a signed nonzero DIMACS integer (`+v` / `-v`). -/
def DimacsLit.ofInt (n : Int) : DimacsLit :=
  if n ≥ 0 then ⟨n.toNat, true⟩ else ⟨(-n).toNat, false⟩

/-- Evaluate a literal under truth assignment `α : Nat → Bool`. -/
def DimacsLit.eval (α : Nat → Bool) (l : DimacsLit) : Bool :=
  if l.pos then α l.var else !(α l.var)

theorem DimacsLit.eval_neg (α : Nat → Bool) (l : DimacsLit) :
    l.neg.eval α = !(l.eval α) := by
  unfold DimacsLit.neg DimacsLit.eval
  cases l.pos <;> cases α l.var <;> rfl

theorem DimacsLit.neg_neg (l : DimacsLit) : l.neg.neg = l := by
  cases l with | mk v p => cases p <;> rfl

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

/-- Build a 1-indexed `DimacsCnf` from standard integer clause lists `[[1, -2], ...]`. -/
def ofDimacsInts (clauses : List (List Int)) : DimacsCnf :=
  let rec go (idx : Nat) : List (List Int) → DimacsCnf
    | [] => []
    | c :: cs => (idx, c.map DimacsLit.ofInt) :: go (idx + 1) cs
  go 1 clauses

/-- Evaluate an indexed CNF under assignment `α`. -/
def DimacsCnf.eval (α : Nat → Bool) (cnf : DimacsCnf) : Bool :=
  cnf.all (fun p => DimacsClause.eval α p.2)

theorem DimacsCnf.eval_iff (α : Nat → Bool) (cnf : DimacsCnf) :
    DimacsCnf.eval α cnf = true ↔ ∀ p ∈ cnf, DimacsClause.eval α p.2 = true := by
  unfold DimacsCnf.eval
  exact List.all_eq_true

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

/-! ============================================================================
    SECTION 2: Computable RUP / LRAT Checker (`checkLrat`)
    ============================================================================ -/

/-- A single LRAT proof step: RUP clause addition with explicit hint clause IDs, or deletion. -/
inductive LratStep where
  | add (cid : Nat) (clause : DimacsClause) (hints : List Nat)
  | del (ids : List Nat)
deriving DecidableEq, Repr

/-- An LRAT proof is a sequence of addition and deletion steps terminating in the empty clause. -/
abbrev LratProof := List LratStep

/-- Outcome of evaluating a clause under a list of currently assumed-true literals `A`. -/
inductive ClauseStatus where
  | sat
  | falsified
  | unit (l : DimacsLit)
  | unresolved
deriving DecidableEq, Repr

/-- Classify clause `cl` relative to assumed-true literals `A`:
    - `.sat` if some literal of `cl` is in `A`,
    - `.falsified` if every literal `l ∈ cl` has `l.neg ∈ A`,
    - `.unit u` if `u ∈ cl` is the unique literal not falsified by `A` (and no literal is in `A`),
    - `.unresolved` if two or more distinct literals are unassigned. -/
def classifyClauseAux (A : List DimacsLit) : DimacsClause → Option DimacsLit → ClauseStatus
  | [], none => .falsified
  | [], some u => .unit u
  | l :: rest, acc =>
    if A.contains l then .sat
    else if A.contains l.neg then classifyClauseAux A rest acc
    else
      match acc with
      | none => classifyClauseAux A rest (some l)
      | some u =>
        if l == u then classifyClauseAux A rest (some u)
        else .unresolved

def classifyClause (A : List DimacsLit) (cl : DimacsClause) : ClauseStatus :=
  classifyClauseAux A cl none

/-- Check whether `A` already contains a complementary literal pair `l` and `l.neg` (tautology). -/
def hasConflict (A : List DimacsLit) : Bool :=
  A.any (fun l => A.contains l.neg)

/-- Lookup a clause by ID in the active database. -/
def lookupClause (db : DimacsCnf) (cid : Nat) : Option DimacsClause :=
  match db with
  | [] => none
  | (id, cl) :: rest => if id == cid then some cl else lookupClause rest cid

/-- Propagate explicit LRAT hint clause IDs from assumed-true literals `A` until a conflict. -/
def checkHints (db : DimacsCnf) (A : List DimacsLit) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match lookupClause db hid with
    | none => false
    | some cl =>
      match classifyClause A cl with
      | .falsified => true
      | .unit u => checkHints db (u :: A) rest
      | .sat => checkHints db A rest
      | .unresolved => false

/-- Verify that clause `cl` is a valid RUP (Reverse Unit Propagation) consequence of `db`
    using hint sequence `hints` (also accepting tautological clauses immediately). -/
def checkRup (db : DimacsCnf) (cl : DimacsClause) (hints : List Nat) : Bool :=
  let A0 := cl.map DimacsLit.neg
  hasConflict A0 || checkHints db A0 hints

/-- Delete all clauses whose ID appears in `ids`. -/
def deleteIds (db : DimacsCnf) (ids : List Nat) : DimacsCnf :=
  db.filter (fun p => !ids.contains p.1)

/-- Main LRAT verification loop: processes additions and deletions until deriving `[]`. -/
def checkLratLoop (db : DimacsCnf) : LratProof → Bool
  | [] => false
  | .del ids :: rest => checkLratLoop (deleteIds db ids) rest
  | .add cid cl hints :: rest =>
    if checkRup db cl hints then
      if cl.isEmpty then true
      else checkLratLoop ((cid, cl) :: db) rest
    else false

/-- Top-level computable LRAT/RUP refutation checker. -/
def checkLrat (cnf : DimacsCnf) (proof : LratProof) : Bool :=
  checkLratLoop cnf proof

/-! ============================================================================
    SECTION 3: Pure-Kernel Soundness Proof (`checkLrat_sound`)
    ============================================================================ -/

theorem lookupClause_mem {db : DimacsCnf} {cid : Nat} {cl : DimacsClause}
    (h : lookupClause db cid = some cl) : (cid, cl) ∈ db := by
  induction db with
  | nil => simp [lookupClause] at h
  | cons p rest ih =>
    rcases p with ⟨id, c⟩
    simp only [lookupClause] at h
    by_cases heq : id = cid
    · subst heq
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hbf : (id == cid) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem hasConflict_contra {α : Nat → Bool} {A : List DimacsLit}
    (hA : ∀ l ∈ A, l.eval α = true) (hconf : hasConflict A = true) : False := by
  unfold hasConflict at hconf
  rw [List.any_eq_true] at hconf
  rcases hconf with ⟨l, hlA, hnegA⟩
  have h1 : l.eval α = true := hA l hlA
  have h2 : l.neg.eval α = true := hA l.neg (List.contains_iff_mem.mp hnegA)
  rw [DimacsLit.eval_neg, h1] at h2
  cases h2

theorem classifyClauseAux_falsified {α : Nat → Bool} {A : List DimacsLit}
    (hA : ∀ l ∈ A, l.eval α = true) :
    ∀ (cl : DimacsClause) (acc : Option DimacsLit),
      classifyClauseAux A cl acc = .falsified →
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
    by_cases h1 : A.contains l = true
    · rw [h1] at h; simp at h
    · have h1f : A.contains l = false := by cases hc : A.contains l <;> simp_all
      simp only [h1f, Bool.false_eq_true, ite_false] at h
      by_cases h2 : A.contains l.neg = true
      · simp only [h2, ite_true] at h
        rcases ih acc h with ⟨hacc, hrest⟩
        refine ⟨hacc, fun x hx => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · have hn : x.neg.eval α = true := hA x.neg (List.contains_iff_mem.mp h2)
          rw [DimacsLit.eval_neg] at hn
          cases hv : x.eval α <;> simp_all
        · exact hrest x hxr
      · have h2f : A.contains l.neg = false := by cases hc : A.contains l.neg <;> simp_all
        simp only [h2f, Bool.false_eq_true, ite_false] at h
        cases acc with
        | none =>
          have ⟨hsome, _⟩ := ih (some l) h
          cases hsome
        | some u =>
          dsimp only at h
          by_cases hlu : (l == u) = true
          · simp only [hlu, ite_true] at h
            have ⟨hsome, _⟩ := ih (some u) h
            cases hsome
          · have hluf : (l == u) = false := by cases hc : (l == u) <;> simp_all
            simp [hluf] at h

theorem classifyClauseAux_unit {α : Nat → Bool} {A : List DimacsLit}
    (hA : ∀ l ∈ A, l.eval α = true) :
    ∀ (cl : DimacsClause) (acc : Option DimacsLit) (u : DimacsLit),
      classifyClauseAux A cl acc = .unit u →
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
    by_cases h1 : A.contains l = true
    · rw [h1] at h; simp at h
    · have h1f : A.contains l = false := by cases hc : A.contains l <;> simp_all
      simp only [h1f, Bool.false_eq_true, ite_false] at h
      by_cases h2 : A.contains l.neg = true
      · simp only [h2, ite_true] at h
        rcases ih acc u h with ⟨hacc, hrest⟩
        refine ⟨hacc, fun x hx hxu => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hxr
        · have hn : x.neg.eval α = true := hA x.neg (List.contains_iff_mem.mp h2)
          rw [DimacsLit.eval_neg] at hn
          cases hv : x.eval α <;> simp_all
        · exact hrest x hxr hxu
      · have h2f : A.contains l.neg = false := by cases hc : A.contains l.neg <;> simp_all
        simp only [h2f, Bool.false_eq_true, ite_false] at h
        cases acc with
        | none =>
          rcases ih (some l) u h with ⟨hlu, hrest⟩
          have heq : l = u := hlu l rfl
          refine ⟨fun _ hw => (by cases hw), fun x hx hxu => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxr
          · exact (hxu heq).elim
          · exact hrest x hxr hxu
        | some w =>
          dsimp only at h
          by_cases hlw : (l == w) = true
          · simp only [hlw, ite_true] at h
            rcases ih (some w) u h with ⟨hwu, hrest⟩
            have hwu' : w = u := hwu w rfl
            have hlu' : l = u := (beq_iff_eq.mp hlw).trans hwu'
            refine ⟨hwu, fun x hx hxu => ?_⟩
            rw [List.mem_cons] at hx
            rcases hx with rfl | hxr
            · exact (hxu hlu').elim
            · exact hrest x hxr hxu
          · have hlwf : (l == w) = false := by cases hc : (l == w) <;> simp_all
            simp [hlwf] at h

theorem checkHints_sound {α : Nat → Bool} {db : DimacsCnf}
    (hdb : DimacsCnf.eval α db = true) :
    ∀ (hints : List Nat) (A : List DimacsLit),
      (∀ l ∈ A, l.eval α = true) →
      checkHints db A hints = true → False := by
  intro hints
  induction hints with
  | nil => intro A _ h; simp [checkHints] at h
  | cons hid rest ih =>
    intro A hA h
    simp only [checkHints] at h
    cases hlu : lookupClause db hid with
    | none => simp [hlu] at h
    | some cl =>
      simp only [hlu] at h
      have hcl_mem : (hid, cl) ∈ db := lookupClause_mem hlu
      have hcl_sat : DimacsClause.eval α cl = true :=
        (DimacsCnf.eval_iff α db).mp hdb (hid, cl) hcl_mem
      cases hst : classifyClause A cl with
      | unresolved => simp [hst] at h
      | sat =>
        simp only [hst] at h
        exact ih A hA h
      | falsified =>
        have hfalse := (classifyClauseAux_falsified hA cl none hst).2
        rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
        have hlf := hfalse l hl
        rw [hlt] at hlf; cases hlf
      | unit u =>
        simp only [hst] at h
        have hother := (classifyClauseAux_unit hA cl none u hst).2
        have hu_true : u.eval α = true := by
          rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
          by_cases hlu' : l = u
          · subst hlu'; exact hlt
          · have hlf := hother l hl hlu'
            rw [hlt] at hlf; cases hlf
        apply ih (u :: A) _ h
        intro l hl
        rw [List.mem_cons] at hl
        rcases hl with rfl | hlA
        · exact hu_true
        · exact hA l hlA

theorem checkRup_sound {α : Nat → Bool} {db : DimacsCnf} {cl : DimacsClause} {hints : List Nat}
    (hdb : DimacsCnf.eval α db = true) (hrup : checkRup db cl hints = true) :
    DimacsClause.eval α cl = true := by
  cases hev : DimacsClause.eval α cl
  · exfalso
    have hA0 : ∀ l ∈ cl.map DimacsLit.neg, l.eval α = true := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨x, hx, rfl⟩
      rw [DimacsLit.eval_neg]
      cases hxe : x.eval α
      · rfl
      · exfalso
        have ht : DimacsClause.eval α cl = true := (DimacsClause.eval_iff α cl).mpr ⟨x, hx, hxe⟩
        rw [ht] at hev; cases hev
    unfold checkRup at hrup
    simp only [Bool.or_eq_true] at hrup
    rcases hrup with hconf | hhints
    · exact hasConflict_contra hA0 hconf
    · exact checkHints_sound hdb hints (cl.map DimacsLit.neg) hA0 hhints
  · rfl

theorem eval_deleteIds {α : Nat → Bool} {db : DimacsCnf} (ids : List Nat)
    (hdb : DimacsCnf.eval α db = true) :
    DimacsCnf.eval α (deleteIds db ids) = true := by
  rw [DimacsCnf.eval_iff] at hdb ⊢
  intro p hp
  exact hdb p (List.mem_filter.mp hp).1

theorem checkLratLoop_sound {α : Nat → Bool} :
    ∀ (proof : LratProof) (db : DimacsCnf),
      DimacsCnf.eval α db = true → checkLratLoop db proof = true → False := by
  intro proof
  induction proof with
  | nil => intro db _ h; simp [checkLratLoop] at h
  | cons step rest ih =>
    intro db hdb h
    cases step with
    | del ids =>
      simp only [checkLratLoop] at h
      exact ih (deleteIds db ids) (eval_deleteIds ids hdb) h
    | add cid cl hints =>
      simp only [checkLratLoop] at h
      cases hrup : checkRup db cl hints
      · simp [hrup] at h
      · simp only [hrup, ite_true] at h
        have hcl : DimacsClause.eval α cl = true := checkRup_sound hdb hrup
        cases hemp : cl.isEmpty
        · simp only [hemp, Bool.false_eq_true, ite_false] at h
          have hdb' : DimacsCnf.eval α ((cid, cl) :: db) = true := by
            rw [DimacsCnf.eval_iff] at hdb ⊢
            intro p hp
            rw [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hcl
            · exact hdb p hp'
          exact ih ((cid, cl) :: db) hdb' h
        · cases cl with
          | nil => simp [DimacsClause.eval_nil] at hcl
          | cons _ _ => simp at hemp

/-- **Main Soundness Theorem (`checkLrat_sound`):**
    If our computable Lean 4 LRAT/RUP checker accepts `(cnf, proof)`, then `cnf` is
    mathematically `Unsatisfiable` (no truth assignment satisfies all clauses of `cnf`). -/
theorem checkLrat_sound {cnf : DimacsCnf} {proof : LratProof}
    (h : checkLrat cnf proof = true) : Unsatisfiable cnf := by
  intro α
  cases he : DimacsCnf.eval α cnf
  · rfl
  · exact (checkLratLoop_sound proof cnf he h).elim

/-! ============================================================================
    SECTION 4: Formal Circuit-Encoding Bridges (`circuit_encoding_unsat_implies_lb`)
    ============================================================================ -/

/-- **FC Circuit-Encoding Bridge:**
    For any Boolean function `f` and SAT encoding `cnf` whose satisfiability is entailed by
    the existence of a size-`≤ s` free-complement (`FC`) circuit computing `f`, an accepted
    LRAT refutation proves `FcLB f (s + 1)`. -/
theorem circuit_encoding_unsat_implies_fcLB {α : Type} {f : BoolFn α} {s : Nat}
    {cnf : DimacsCnf} {proof : LratProof}
    (henc : (∃ C : Circuit α, C.WellFormed ∧ C.eval = f ∧ C.size ≤ s) → Satisfiable cnf)
    (hchk : checkLrat cnf proof = true) :
    FcLB f (s + 1) := by
  intro C hwf hev
  apply Classical.byContradiction
  intro hlt
  have hle : C.size ≤ s := by omega
  have hsat : Satisfiable cnf := henc ⟨C, hwf, hev, hle⟩
  exact (unsatisfiable_iff_not_satisfiable cnf).mp (checkLrat_sound hchk) hsat

/-- **MON Circuit-Encoding Bridge:**
    For any Boolean function `f` and SAT encoding `cnf` whose satisfiability is entailed by
    the existence of a size-`≤ s` monotone (`MON`) circuit computing `f`, an accepted
    LRAT refutation proves `MonLB f (s + 1)`. -/
theorem circuit_encoding_unsat_implies_monLB {α : Type} {f : BoolFn α} {s : Nat}
    {cnf : DimacsCnf} {proof : LratProof}
    (henc : (∃ C : Circuit α, C.WellFormed ∧ C.IsMonotone ∧ C.eval = f ∧ C.size ≤ s) → Satisfiable cnf)
    (hchk : checkLrat cnf proof = true) :
    MonLB f (s + 1) := by
  intro C hwf hmon hev
  apply Classical.byContradiction
  intro hlt
  have hle : C.size ≤ s := by omega
  have hsat : Satisfiable cnf := henc ⟨C, hwf, hmon, hev, hle⟩
  exact (unsatisfiable_iff_not_satisfiable cnf).mp (checkLrat_sound hchk) hsat

/-- **Combined Circuit-Encoding Bridge (`circuit_encoding_unsat_implies_lb`):**
    Simultaneously packages both `FC` and `MON` encoding soundness bridges:
    given a predicate `IsTargetCircuit` (instantiated to `FC` or `MON`) whose existence
    at size `≤ s` yields a model of `cnf`, `checkLrat cnf proof = true` implies size `≥ s + 1`. -/
theorem circuit_encoding_unsat_implies_lb {α : Type} {f : BoolFn α} {s : Nat}
    {P : Circuit α → Prop} {cnf : DimacsCnf} {proof : LratProof}
    (henc : (∃ C : Circuit α, C.WellFormed ∧ P C ∧ C.eval = f ∧ C.size ≤ s) → Satisfiable cnf)
    (hchk : checkLrat cnf proof = true) :
    ∀ C : Circuit α, C.WellFormed → P C → C.eval = f → s + 1 ≤ C.size := by
  intro C hwf hP hev
  apply Classical.byContradiction
  intro hlt
  have hsat : Satisfiable cnf := henc ⟨C, hwf, hP, hev, by omega⟩
  exact (unsatisfiable_iff_not_satisfiable cnf).mp (checkLrat_sound hchk) hsat

/-- **Tier-A Orbit-Decomposed FC Bridge (`orbit_lrat_unsat_implies_fcLB`):**
    Matches the exact architecture of Round-5 Tier-A LRAT proofs (`verify_lrat_fc_exact.py`):
    given a proved base bound `FcLB f s` (e.g., from `c6_bare_fc_7`, `k23_bare_fc_8`, `f3_bare_fc_9`)
    and a finite list of symmetry-orbit SAT encodings + LRAT refutations such that any minimum
    size-`s` circuit satisfies at least one orbit CNF, verifying every orbit via `checkLrat`
    certifies `FcLB f (s + 1)`! -/
theorem orbit_lrat_unsat_implies_fcLB {α : Type} {f : BoolFn α} {s : Nat}
    {orbits : List (DimacsCnf × LratProof)}
    (hbase : FcLB f s)
    (hcover : ∀ C : Circuit α, IsMinCircuit C f → C.size = s →
      ∃ orb ∈ orbits, Satisfiable orb.1)
    (hall : orbits.all (fun orb => checkLrat orb.1 orb.2) = true) :
    FcLB f (s + 1) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hge : s ≤ C.size := hbase C hmin.1 hmin.2.1
  have heq : C.size = s := by omega
  rcases hcover C hmin heq with ⟨orb, horb, hsat⟩
  have hchk : checkLrat orb.1 orb.2 = true := (List.all_eq_true.mp hall) orb horb
  exact (unsatisfiable_iff_not_satisfiable orb.1).mp (checkLrat_sound hchk) hsat

/-- **Tier-A Orbit-Decomposed MON Bridge (`orbit_lrat_unsat_implies_monLB`):**
    Monotone analogue of `orbit_lrat_unsat_implies_fcLB`. -/
theorem orbit_lrat_unsat_implies_monLB {α : Type} {f : BoolFn α} {s : Nat}
    {orbits : List (DimacsCnf × LratProof)}
    (hbase : MonLB f s)
    (hcover : ∀ C : Circuit α, C.WellFormed → C.IsMonotone → C.eval = f → C.size = s →
      ∃ orb ∈ orbits, Satisfiable orb.1)
    (hall : orbits.all (fun orb => checkLrat orb.1 orb.2) = true) :
    MonLB f (s + 1) := by
  intro C hwf hmon hev
  have hge : s ≤ C.size := hbase C hwf hmon hev
  apply Classical.byContradiction
  intro hlt
  have heq : C.size = s := by omega
  rcases hcover C hwf hmon hev heq with ⟨orb, horb, hsat⟩
  have hchk : checkLrat orb.1 orb.2 = true := (List.all_eq_true.mp hall) orb horb
  exact (unsatisfiable_iff_not_satisfiable orb.1).mp (checkLrat_sound hchk) hsat

/-! ============================================================================
    SECTION 5: Kernel-Checked Self-Test — Nontrivial LRAT Refutation of `PHP(3, 2)`
    ============================================================================ -/

/-- Pigeonhole Principle `PHP(3, 2)` in DIMACS CNF (3 pigeons in 2 holes, 6 vars, 9 clauses):
    - Var `1 = p_{1,1}`, `2 = p_{1,2}` (pigeon 1 in hole 1 / 2)
    - Var `3 = p_{2,1}`, `4 = p_{2,2}` (pigeon 2 in hole 1 / 2)
    - Var `5 = p_{3,1}`, `6 = p_{3,2}` (pigeon 3 in hole 1 / 2)
    Clauses:
    - ID 1: `[1, 2]` (pigeon 1 placed)
    - ID 2: `[3, 4]` (pigeon 2 placed)
    - ID 3: `[5, 6]` (pigeon 3 placed)
    - ID 4..6: `[-1, -3]`, `[-1, -5]`, `[-3, -5]` (at most 1 pigeon in hole 1)
    - ID 7..9: `[-2, -4]`, `[-2, -6]`, `[-4, -6]` (at most 1 pigeon in hole 2) -/
def php32Cnf : DimacsCnf :=
  ofDimacsInts [
    [1, 2], [3, 4], [5, 6],
    [-1, -3], [-1, -5], [-3, -5],
    [-2, -4], [-2, -6], [-4, -6]
  ]

/-- Genuine multi-step LRAT refutation of `PHP(3, 2)` exercising multi-clause unit propagation
    chains, learned intermediate clauses, and clause deletion (`LratStep.del`):
    - Step 10: learn `[1, 3]` from hints `[9, 2, 7, 1, 3]`? Even cleaner:
      - Assume `-1, -3`: `1 -> +2`, `2 -> +4`, `7(-2,-4) -> conflict`! Hints `[1, 2, 7]`.
    - Step 11: learn `[1]` from hints `[10, 6, 3, 8, 1]`:
      - Assume `-1`: `10(1,3) -> +3`, `6(-3,-5) -> -5`, `3(5,6) -> +6`, `1(1,2) -> +2`, `8(-2,-6) -> conflict`!
    - Step 12: delete clause 10 (no longer needed!).
    - Step 13: learn `[]` (empty clause!) from hints `[11, 4, 2, 5, 3, 9]`:
      - `11(1) -> +1`, `4(-1,-3) -> -3`, `2(3,4) -> +4`, `5(-1,-5) -> -5`, `3(5,6) -> +6`, `9(-4,-6) -> conflict`! -/
def php32LratProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10],
  .add 12 [] [11, 4, 2, 5, 3, 9]
]

/-- Pure-kernel (`rfl`) check that `checkLrat` accepts the `PHP(3, 2)` LRAT refutation! -/
theorem php32_lrat_checked : checkLrat php32Cnf php32LratProof = true := rfl

/-- Machine-checked corollary: `PHP(3, 2)` is mathematically unsatisfiable! -/
theorem php32_unsat : Unsatisfiable php32Cnf :=
  checkLrat_sound php32_lrat_checked

end FcKernel.P6Lrat
