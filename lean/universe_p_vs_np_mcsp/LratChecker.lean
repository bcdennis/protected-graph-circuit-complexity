/-
  LratChecker.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, 100% standalone, pure kernel proofs).

  Implements an O(1) Array-backed LRAT/RUP proof checker with trail-based
  O(hint-length) literal marking and proves its pure-kernel soundness theorem:
    `checkLratFast_sound : checkLratFast cnf proof = true → Unsatisfiable cnf`
  along with kernel-checked (`rfl`) positive and negative (forged-proof) self-tests.
-/

namespace UniverseMcsp.Lrat

/-! ============================================================================
    SECTION 1: DIMACS CNF Syntax & Semantics
    ============================================================================ -/

/-- A DIMACS literal: variable index `var : Nat` and polarity `pos : Bool`
    (`true` = positive literal `x`, `false` = negated literal `¬x`). -/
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

theorem DimacsLit.neg_neg (l : DimacsLit) : l.neg.neg = l := by
  cases l with | mk v p => cases p <;> rfl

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

/-- Build a 1-indexed `DimacsCnf` from standard integer clause lists `[[1, -2], ...]`. -/
def ofDimacsInts (clauses : List (List Int)) : DimacsCnf :=
  let rec go (idx : Nat) (acc : DimacsCnf) : List (List Int) → DimacsCnf
    | [] => acc.reverse
    | c :: cs => go (idx + 1) ((idx, c.map DimacsLit.ofInt) :: acc) cs
  go 1 [] clauses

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
    SECTION 2: Fast O(1) Array-Backed LRAT / RUP Checker (`checkLratFast`)
    ============================================================================ -/

/-- A single LRAT proof step: RUP clause addition with explicit hint clause IDs, or deletion. -/
inductive LratStep where
  | add (cid : Nat) (clause : DimacsClause) (hints : List Nat)
  | del (ids : List Nat)
deriving DecidableEq, Repr, Inhabited

/-- An LRAT proof is a sequence of addition and deletion steps terminating in the empty clause. -/
abbrev LratProof := List LratStep

/-- Outcome of evaluating a clause under the current assumed-true literal marks. -/
inductive ClauseStatus where
  | sat
  | falsified
  | unit (l : DimacsLit)
  | unresolved
deriving DecidableEq, Repr

/-- O(1) bounds-checked lookup in the literal mark array. -/
@[inline] def isMarked (marks : Array Bool) (idx : Nat) : Bool :=
  if h : idx < marks.size then marks[idx] else false

/-- O(1) bounds-checked lookup in the clause database array. -/
@[inline] def lookupClauseFast (db : Array (Option DimacsClause)) (cid : Nat) :
    Option DimacsClause :=
  if h : cid < db.size then db[cid] else none

/-- Classify a clause `cl` relative to the current `marks` array in O(|cl|) time:
    - `.sat` if some literal `l ∈ cl` is marked true,
    - `.falsified` if every literal `l ∈ cl` has `l.neg` marked true,
    - `.unit u` if `u ∈ cl` is the unique literal not falsified by `marks`,
    - `.unresolved` if two or more distinct literals are unassigned. -/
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

/-- Mark every negated literal of `cl` in `marks`, pushing touched indices onto `trail`.
    Returns `(tautologyConflict, marks', trail')` in O(|cl|) time. -/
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

/-- Propagate explicit LRAT hint clause IDs using O(1) clause lookups and O(1) literal marks.
    Appends newly marked literal indices onto `trail`. -/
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

/-- Clear only the literal indices touched on `trail` back to `false` in O(|trail|) time. -/
def clearTrail (marks : Array Bool) : List Nat → Array Bool
  | [] => marks
  | idx :: rest => clearTrail (marks.setIfInBounds idx false) rest

/-- Verify one RUP step in O(|cl| + sum of hint clause lengths) time, restoring `marks`
    to all-false via `clearTrail` before returning. -/
def checkRupFast (db : Array (Option DimacsClause)) (marks : Array Bool)
    (cl : DimacsClause) (hints : List Nat) : Bool × Array Bool :=
  let (taut, marks1, trail1) := markNegClause marks [] cl
  if taut then
    (true, clearTrail marks1 trail1)
  else
    let (ok, marks2, trail2) := checkHintsFast db marks1 trail1 hints
    (ok, clearTrail marks2 trail2)

/-- Delete clauses from `db` in O(|ids|) time by overwriting each slot with `none`. -/
def deleteIdsFast (db : Array (Option DimacsClause)) : List Nat → Array (Option DimacsClause)
  | [] => db
  | cid :: rest => deleteIdsFast (db.setIfInBounds cid none) rest

/-- Load all initial CNF clauses into the ID-indexed clause database in O(|cnf|) time. -/
def loadCnfIntoDb (db : Array (Option DimacsClause)) : DimacsCnf → Array (Option DimacsClause)
  | [] => db
  | (cid, cl) :: rest => loadCnfIntoDb (db.setIfInBounds cid (some cl)) rest

/-- Tail-recursive max variable index in a clause. -/
def maxVarClause (acc : Nat) : DimacsClause → Nat
  | [] => acc
  | l :: rest => maxVarClause (Nat.max acc l.var) rest

/-- Tail-recursive max clause ID and max variable index in a CNF. -/
def scanCnfBounds (maxCid maxVar : Nat) : DimacsCnf → Nat × Nat
  | [] => (maxCid, maxVar)
  | (cid, cl) :: rest => scanCnfBounds (Nat.max maxCid cid) (maxVarClause maxVar cl) rest

/-- Tail-recursive max clause ID and max variable index across an LRAT proof. -/
def scanProofBounds (maxCid maxVar : Nat) : LratProof → Nat × Nat
  | [] => (maxCid, maxVar)
  | .del _ :: rest => scanProofBounds maxCid maxVar rest
  | .add cid cl _ :: rest => scanProofBounds (Nat.max maxCid cid) (maxVarClause maxVar cl) rest

/-- Main Array-backed LRAT verification loop (tail-recursive, O(1) per lookup/insert/delete). -/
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

/-! ============================================================================
    SECTION 3: Pure-Kernel Soundness Proof (`checkLratFast_sound`)
    ============================================================================ -/

/-- Every clause currently stored in `db` evaluates to `true` under `α`. -/
def DbSound (α : Nat → Bool) (db : Array (Option DimacsClause)) : Prop :=
  ∀ (cid : Nat) (cl : DimacsClause),
    lookupClauseFast db cid = some cl → DimacsClause.eval α cl = true

/-- Every literal currently marked `true` in `marks` evaluates to `true` under `α`. -/
def MarksSound (α : Nat → Bool) (marks : Array Bool) : Prop :=
  ∀ (l : DimacsLit), isMarked marks (litIdx l) = true → l.eval α = true

/-- Every index marked `true` in `marks` appears in `trail`. -/
def MarksClean (marks : Array Bool) (trail : List Nat) : Prop :=
  ∀ (i : Nat), isMarked marks i = true → i ∈ trail

/-- No index in `marks` is marked `true`. -/
def AllFalse (marks : Array Bool) : Prop :=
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

theorem allFalse_replicate (n : Nat) : AllFalse (Array.replicate n false) := by
  intro i
  unfold isMarked
  split <;> simp

theorem allFalse_imp_marksClean {marks : Array Bool} (h : AllFalse marks) :
    MarksClean marks [] := by
  intro i hi
  rw [h i] at hi
  cases hi

theorem allFalse_imp_marksSound (α : Nat → Bool) {marks : Array Bool} (h : AllFalse marks) :
    MarksSound α marks := by
  intro l hl
  rw [h (litIdx l)] at hl
  cases hl

theorem marksClean_set_true {marks : Array Bool} {trail : List Nat} {idx : Nat}
    (h : MarksClean marks trail) :
    MarksClean (marks.setIfInBounds idx true) (idx :: trail) := by
  intro i hi
  rw [isMarked_setIfInBounds] at hi
  by_cases heq : i = idx
  · subst heq; exact List.mem_cons_self
  · simp only [heq, ite_false] at hi
    exact List.mem_cons_of_mem idx (h i hi)

theorem clearTrail_allFalse :
    ∀ (trail : List Nat) (marks : Array Bool),
      MarksClean marks trail → AllFalse (clearTrail marks trail)
  | [], marks, h => by
    intro i
    simp only [clearTrail]
    cases hb : isMarked marks i
    · rfl
    · exact (List.not_mem_nil (h i hb)).elim
  | idx :: rest, marks, h => by
    apply clearTrail_allFalse rest (marks.setIfInBounds idx false)
    intro i hi
    rw [isMarked_setIfInBounds] at hi
    by_cases heq : i = idx
    · subst heq
      simp only [ite_true] at hi
      by_cases hlt : i < marks.size <;> simp [hlt] at hi
    · simp only [heq, ite_false] at hi
      rcases List.mem_cons.mp (h i hi) with rfl | hmem
      · exact (heq rfl).elim
      · exact hmem

theorem marksSound_set_true {α : Nat → Bool} {marks : Array Bool} {u : DimacsLit}
    (hm : MarksSound α marks) (hu : u.eval α = true) :
    MarksSound α (marks.setIfInBounds (litIdx u) true) := by
  intro l hl
  rw [isMarked_setIfInBounds] at hl
  by_cases heq : litIdx l = litIdx u
  · have hlu : l = u := litIdx_injective heq
    subst hlu; exact hu
  · simp only [heq, ite_false] at hl
    exact hm l hl

theorem dbSound_replicate (α : Nat → Bool) (n : Nat) :
    DbSound α (Array.replicate n none) := by
  intro cid cl h
  unfold lookupClauseFast at h
  split at h <;> simp at h

theorem dbSound_set_some {α : Nat → Bool} {db : Array (Option DimacsClause)}
    {cid : Nat} {cl : DimacsClause}
    (hdb : DbSound α db) (hcl : DimacsClause.eval α cl = true) :
    DbSound α (db.setIfInBounds cid (some cl)) := by
  intro i c h
  rw [lookupClauseFast_setIfInBounds] at h
  by_cases heq : i = cid
  · subst heq
    simp only [ite_true] at h
    split at h
    · injection h with h'; subst h'; exact hcl
    · cases h
  · simp only [heq, ite_false] at h
    exact hdb i c h

theorem dbSound_set_none {α : Nat → Bool} {db : Array (Option DimacsClause)} (cid : Nat)
    (hdb : DbSound α db) :
    DbSound α (db.setIfInBounds cid none) := by
  intro i c h
  rw [lookupClauseFast_setIfInBounds] at h
  by_cases heq : i = cid
  · subst heq
    simp only [ite_true] at h
    split at h <;> cases h
  · simp only [heq, ite_false] at h
    exact hdb i c h

theorem dbSound_deleteIdsFast {α : Nat → Bool} :
    ∀ (ids : List Nat) (db : Array (Option DimacsClause)),
      DbSound α db → DbSound α (deleteIdsFast db ids)
  | [], _, hdb => hdb
  | cid :: rest, db, hdb =>
    dbSound_deleteIdsFast rest (db.setIfInBounds cid none) (dbSound_set_none cid hdb)

theorem dbSound_loadCnfIntoDb {α : Nat → Bool} :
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

theorem classifyClauseAux_falsified {α : Nat → Bool} {marks : Array Bool}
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

theorem classifyClauseAux_unit {α : Nat → Bool} {marks : Array Bool}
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

theorem markNegClause_clean :
    ∀ (cl : DimacsClause) (marks : Array Bool) (trail : List Nat),
      MarksClean marks trail →
      MarksClean (markNegClause marks trail cl).2.1 (markNegClause marks trail cl).2.2 := by
  intro cl
  induction cl with
  | nil => intro marks trail h; exact h
  | cons l rest ih =>
    intro marks trail h
    unfold markNegClause
    dsimp only
    cases hpos : isMarked marks (litIdx l)
    · simp only [Bool.false_eq_true, ite_false]
      cases hneg : isMarked marks (litIdx l.neg)
      · simp only [Bool.false_eq_true, ite_false]
        exact ih (marks.setIfInBounds (litIdx l.neg) true) (litIdx l.neg :: trail)
          (marksClean_set_true h)
      · simp only [ite_true]
        exact ih marks trail h
    · simp only [ite_true]
      exact h

theorem markNegClause_sound {α : Nat → Bool} :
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
    unfold markNegClause
    dsimp only
    cases hpos : isMarked marks (litIdx l)
    · simp only [Bool.false_eq_true, ite_false]
      cases hneg : isMarked marks (litIdx l.neg)
      · simp only [Bool.false_eq_true, ite_false]
        have hlneg : l.neg.eval α = true := by rw [DimacsLit.eval_neg, hl]; rfl
        exact ih (marks.setIfInBounds (litIdx l.neg) true) (litIdx l.neg :: trail)
          (marksSound_set_true hm hlneg) hrest
      · simp only [ite_true]
        exact ih marks trail hm hrest
    · exfalso
      have ht : l.eval α = true := hm l hpos
      rw [ht] at hl; cases hl

theorem checkHintsFast_clean (db : Array (Option DimacsClause)) :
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

theorem checkHintsFast_sound {α : Nat → Bool} {db : Array (Option DimacsClause)}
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
      | sat =>
        simp only [hst] at h
        exact ih marks trail hm h
      | falsified =>
        have hfalse := (classifyClauseAux_falsified hm cl none hst).2
        rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
        have hlf := hfalse l hl
        rw [hlt] at hlf; cases hlf
      | unit u =>
        simp only [hst] at h
        have hother := (classifyClauseAux_unit hm cl none u hst).2
        have hu_true : u.eval α = true := by
          rcases (DimacsClause.eval_iff α cl).mp hcl_sat with ⟨l, hl, hlt⟩
          by_cases hlu' : l = u
          · subst hlu'; exact hlt
          · have hlf := hother l hl hlu'
            rw [hlt] at hlf; cases hlf
        exact ih (marks.setIfInBounds (litIdx u) true) (litIdx u :: trail)
          (marksSound_set_true hm hu_true) h

theorem checkRupFast_allFalse {db : Array (Option DimacsClause)} {marks : Array Bool}
    {cl : DimacsClause} {hints : List Nat}
    (hall : AllFalse marks) :
    AllFalse (checkRupFast db marks cl hints).2 := by
  have hmc := markNegClause_clean cl marks [] (allFalse_imp_marksClean hall)
  rcases hmc_eq : markNegClause marks [] cl with ⟨taut, marks1, trail1⟩
  rw [hmc_eq] at hmc
  unfold checkRupFast
  rw [hmc_eq]
  dsimp only
  cases taut
  · simp only [Bool.false_eq_true, ite_false]
    have hhc := checkHintsFast_clean db hints marks1 trail1 hmc
    rcases hhc_eq : checkHintsFast db marks1 trail1 hints with ⟨ok, marks2, trail2⟩
    rw [hhc_eq] at hhc
    dsimp only
    exact clearTrail_allFalse trail2 marks2 hhc
  · simp only [ite_true]
    exact clearTrail_allFalse trail1 marks1 hmc

theorem checkRupFast_sound {α : Nat → Bool} {db : Array (Option DimacsClause)}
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
    rw [hmc_eq] at htautFalse hm1
    dsimp only at htautFalse hm1
    subst htautFalse
    unfold checkRupFast at hrup
    rw [hmc_eq] at hrup
    simp only [Bool.false_eq_true, ite_false] at hrup
    exact checkHintsFast_sound hdb hints marks1 trail1 hm1 hrup
  · rfl

theorem checkLratLoopFast_sound {α : Nat → Bool} :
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
      have hall' : AllFalse (checkRupFast db marks cl hints).2 :=
        checkRupFast_allFalse hall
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

/-- **Main Soundness Theorem (`checkLratFast_sound`):**
    If our O(1) Array-backed computable Lean 4 LRAT/RUP checker accepts `(cnf, proof)`,
    then `cnf` is mathematically `Unsatisfiable` (no truth assignment satisfies all clauses). -/
theorem checkLratFast_sound {cnf : DimacsCnf} {proof : LratProof}
    (h : checkLratFast cnf proof = true) : Unsatisfiable cnf := by
  intro α
  cases he : DimacsCnf.eval α cnf
  · rfl
  · exfalso
    unfold checkLratFast at h
    rcases h1 : scanCnfBounds 0 0 cnf with ⟨c1, v1⟩
    rw [h1] at h
    dsimp only at h
    rcases h2 : scanProofBounds c1 v1 proof with ⟨maxCid, maxVar⟩
    rw [h2] at h
    dsimp only at h
    have hdb := dbSound_loadCnfIntoDb cnf (Array.replicate (maxCid + 1) none) he
      (dbSound_replicate α (maxCid + 1))
    have hall := allFalse_replicate (2 * maxVar + 2)
    exact checkLratLoopFast_sound proof _ _ hdb hall h

/-! ============================================================================
    SECTION 4: Kernel-Checked (`rfl`) Positive & Negative Self-Tests (`PHP(3,2)`)
    ============================================================================ -/

/-- Pigeonhole Principle `PHP(3, 2)` in DIMACS CNF (3 pigeons in 2 holes, 6 vars, 9 clauses). -/
def php32Cnf : DimacsCnf :=
  ofDimacsInts [
    [1, 2], [3, 4], [5, 6],
    [-1, -3], [-1, -5], [-3, -5],
    [-2, -4], [-2, -6], [-4, -6]
  ]

/-- Valid multi-step LRAT refutation of `PHP(3, 2)` exercising unit propagation chains,
    learned clauses, and clause deletion (`LratStep.del`). -/
def php32LratProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10],
  .add 12 [] [11, 4, 2, 5, 3, 9]
]

/-- Forged proof #1: corrupts a hint ID in the final empty-clause derivation. -/
def forgedBadHintProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10],
  .add 12 [] [11, 4, 2, 5, 3, 7]
]

/-- Forged proof #2: valid intermediate lemmas but truncated before deriving `[]`. -/
def forgedIncompleteProof : LratProof := [
  .add 10 ([1, 3].map DimacsLit.ofInt) [1, 2, 7],
  .add 11 ([1].map DimacsLit.ofInt) [10, 6, 3, 1, 8],
  .del [10]
]

/-- Pure-kernel (`rfl`) positive self-test: `checkLratFast` accepts `PHP(3, 2)` LRAT proof. -/
theorem php32_lrat_checked : checkLratFast php32Cnf php32LratProof = true := rfl

/-- Machine-checked corollary: `PHP(3, 2)` is mathematically unsatisfiable. -/
theorem php32_unsat : Unsatisfiable php32Cnf :=
  checkLratFast_sound php32_lrat_checked

/-- Pure-kernel (`rfl`) negative self-test #1: corrupted hint ID is rejected. -/
theorem forged_lrat_bad_hint_rejected :
    checkLratFast php32Cnf forgedBadHintProof = false := rfl

/-- Pure-kernel (`rfl`) negative self-test #2: incomplete proof without `[]` is rejected. -/
theorem forged_lrat_incomplete_rejected :
    checkLratFast php32Cnf forgedIncompleteProof = false := rfl

end UniverseMcsp.Lrat
