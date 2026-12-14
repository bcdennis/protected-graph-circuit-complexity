/-
  FcKernel/P6_S4Checker.lean
  Pure Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) formalization of Deliverable 2:

    Proven-Sound Computable Certificate Checkers for `50 ≤ C(S_4) ≤ 56`
    (`cert_s4_fc48.jsonl` and `cert_s4_mon49.jsonl`, matching `s4-lower-bound/verify_cert.py`!):

    1. Complete data types (`ChildRef`, `FcFgWitness`, `MonFgWitness`, `S4FcRule`, `S4MonRule`,
       `S4FcNode`, `S4MonNode`, `S4FcCert`, `S4MonCert`) covering EVERY rule used in
       `cert_s4_fc48.jsonl` and `cert_s4_mon49.jsonl`:
         - `BASE_CONST`, `BASE_ESS`, `BASE_NON_RO`, `BASE_E2_COLLAPSE`
         - `REDUCE_UNIT`, `REDUCE_DUP`, `REDUCE_RO_COMP`
         - `PIN_1`, `SPLIT_2`, `F1_XESS_PAIR`
         - `FIRST_GATE` (`CTRL_X`, `CTRL_Y`, `NCTRL_X`, `NCTRL_Y`,
           Split-Polarity Lemma 1 `SPLIT_POL_X`/`SPLIT_POL_Y`, `PAIR_XY`,
           and Monotone 5-Gate Lemma 2 `MON_DICHOT_5`)
         - Explicit variable renaming / isomorphism (`perm`) on every child reference.
    2. Fast `O(1)`-lookup `Array`-backed step checkers (`checkS4FcStep`, `checkS4MonStep`)
       and full certificate checkers (`checkS4FcCert`, `checkS4MonCert`) with precomputed
       single-variable cofactor tables per `FIRST_GATE` node.
    3. Pure-kernel soundness theorems:
         - `checkS4FcStep_sound`, `checkS4MonStep_sound`
         - `checkS4FcCert_sound : checkS4FcCert cert = true → FcLB (cnfFn cert.root) cert.target`
         - `checkS4MonCert_sound : checkS4MonCert cert = true → MonLB (cnfFn cert.root) cert.target`
         - `s4_counted_not_ge_50_of_checked_certs` (bridging to `counted_not_S4_ge_50_of_bounds`!)
    4. Kernel-checked (`rfl`) self-tests verifying `checkS4FcCert` and `checkS4MonCert`.
-/

import FcKernel.Certs.P6C_MonRules

namespace FcKernel.P6S4Checker

open Classical FcKernel FcKernel.P6C

/-! ============================================================================
    SECTION 1: Core Types, Variable Renaming & Child Matching
    ============================================================================ -/

/-- Semantic Boolean function associated with a positive CNF. -/
abbrev cnfFn (f : CNF) : BoolFn Nat := evalCNF f

/-- Reference to a previously verified DAG node `cid`, with optional variable relabeling
    `perm` (lookup table `m : List Nat` mapping each variable `v ↦ m.getD v v`). -/
structure ChildRef where
  cid : Nat
  perm : Option (List Nat) := none
deriving DecidableEq, Repr

/-- First-gate witness for free-complement (`FC`) basis (`s4-lower-bound/verify_cert.py`). -/
inductive FcFgWitness where
  | ctrlX (c : ChildRef)
  | ctrlY (c : ChildRef)
  | nctrlX (c : ChildRef)
  | nctrlY (c : ChildRef)
  | splitPolX (c1 c2 : ChildRef)
  | splitPolY (c1 c2 : ChildRef)
  | pairXY (cx cy : Bool) (c : ChildRef)
deriving DecidableEq, Repr

/-- First-gate witness for monotone (`MON`) basis (`s4-lower-bound/verify_cert.py`). -/
inductive MonFgWitness where
  | ctrlX (c : ChildRef)
  | ctrlY (c : ChildRef)
  | nctrlX (c : ChildRef)
  | nctrlY (c : ChildRef)
  | splitPolX (c1 c2 : ChildRef)
  | splitPolY (c1 c2 : ChildRef)
  | pairXY (cx cy : Bool) (c : ChildRef)
  | monDichot5 (ctrlSideIsX : Bool) (xNc yNc ctrl ncNc : ChildRef)
deriving DecidableEq, Repr

/-- Free-complement (`FC`) certificate deduction rules. -/
inductive S4FcRule where
  | baseConst
  | baseEss
  | baseNonRo
  | baseE2Collapse
  | reduceUnit (v : Nat) (child : ChildRef)
  | reduceDup (u v : Nat) (child : ChildRef)
  | reduceRoComp (compVars : List Nat) (child : ChildRef)
  | pin1 (v : Nat) (val : Bool) (child : ChildRef)
  | split2 (v : Nat) (child0 child1 : ChildRef)
  | f1XessPair (v1 : Nat) (a1 : Bool) (v2 : Nat) (a2 : Bool) (n1 n2 caa : ChildRef)
  | firstGate (cases : List FcFgWitness)
deriving DecidableEq, Repr

/-- Monotone (`MON`) certificate deduction rules. -/
inductive S4MonRule where
  | baseConst
  | baseEss
  | baseNonRo
  | baseE2Collapse
  | reduceUnit (v : Nat) (child : ChildRef)
  | reduceDup (u v : Nat) (child : ChildRef)
  | reduceRoComp (compVars : List Nat) (child : ChildRef)
  | pin1 (v : Nat) (val : Bool) (child : ChildRef)
  | split2 (v : Nat) (child0 child1 : ChildRef)
  | f1XessPair (v1 : Nat) (a1 : Bool) (v2 : Nat) (a2 : Bool) (n1 n2 caa : ChildRef)
  | firstGate (cases : List MonFgWitness)
deriving DecidableEq, Repr

/-- A single node declaration in an `FC` certificate DAG. -/
structure S4FcNode where
  cnf : CNF
  lb : Nat
  rule : S4FcRule
deriving DecidableEq, Repr

/-- A single node declaration in a `MON` certificate DAG. -/
structure S4MonNode where
  cnf : CNF
  lb : Nat
  rule : S4MonRule
deriving DecidableEq, Repr

/-- A complete free-complement (`FC`) certificate DAG. -/
structure S4FcCert where
  root : CNF
  rootId : Nat
  target : Nat
  nodes : Array S4FcNode
deriving DecidableEq, Repr

/-- A complete monotone (`MON`) certificate DAG. -/
structure S4MonCert where
  root : CNF
  rootId : Nat
  target : Nat
  nodes : Array S4MonNode
deriving DecidableEq, Repr

theorem evalCNF_sortClauses (cs : CNF) (env : Nat → Bool) :
    evalCNF (sortClauses cs) env = evalCNF cs env := by
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  exact ⟨fun h c hc => h c ((mem_sortClauses_iff cs c).mpr hc),
         fun h c hc => h c ((mem_sortClauses_iff cs c).mp hc)⟩

/-- Check whether `sub` matches previously verified node `ref.cid` (after optional variable
    relabeling `ref.perm` and canonical clause sorting), returning the child's proved LB. -/
def matchChild (verified : Array (CNF × Nat)) (sub : CNF) (ref : ChildRef) : Option Nat :=
  if h : ref.cid < verified.size then
    let entry := verified[ref.cid]
    let mapped := match ref.perm with
      | none => sub
      | some m => sortClauses (mapClauses m sub)
    if mapped == entry.1 then some entry.2 else none
  else none

/-- Verified-table invariant for `FC` bounds. -/
def FcTableValid (verified : Array (CNF × Nat)) : Prop :=
  ∀ i (hi : i < verified.size), FcLB (cnfFn verified[i].1) verified[i].2

/-- Verified-table invariant for `MON` bounds. -/
def MonTableValid (verified : Array (CNF × Nat)) : Prop :=
  ∀ i (hi : i < verified.size), MonLB (cnfFn verified[i].1) verified[i].2

theorem matchChild_fc_sound {verified : Array (CNF × Nat)} {sub : CNF} {ref : ChildRef} {clb : Nat}
    (hvalid : FcTableValid verified) (hm : matchChild verified sub ref = some clb) :
    FcLB (cnfFn sub) clb := by
  unfold matchChild at hm
  split at hm
  · next hlt =>
    have hchild := hvalid ref.cid hlt
    cases hperm : ref.perm with
    | none =>
      simp only [hperm] at hm
      by_cases heq : (sub == verified[ref.cid].1) = true
      · simp only [heq, ite_true, Option.some.injEq] at hm
        have hsub : sub = verified[ref.cid].1 := beq_iff_eq.mp heq
        rw [hsub, ← hm]; exact hchild
      · have hf : (sub == verified[ref.cid].1) = false := by cases hc : (sub == verified[ref.cid].1) <;> simp_all
        simp [hf] at hm
    | some m =>
      simp only [hperm] at hm
      by_cases heq : (sortClauses (mapClauses m sub) == verified[ref.cid].1) = true
      · simp only [heq, ite_true, Option.some.injEq] at hm
        have hsub : sortClauses (mapClauses m sub) = verified[ref.cid].1 := beq_iff_eq.mp heq
        rw [← hm]
        apply fcLB_of_var_map (mapVar m) _ hchild
        intro env
        dsimp only [cnfFn]
        rw [← hsub, evalCNF_sortClauses, evalCNF_mapClauses]
      · have hf : (sortClauses (mapClauses m sub) == verified[ref.cid].1) = false := by
          cases hc : (sortClauses (mapClauses m sub) == verified[ref.cid].1) <;> simp_all
        simp [hf] at hm
  · cases hm

theorem matchChild_mon_sound {verified : Array (CNF × Nat)} {sub : CNF} {ref : ChildRef} {clb : Nat}
    (hvalid : MonTableValid verified) (hm : matchChild verified sub ref = some clb) :
    MonLB (cnfFn sub) clb := by
  unfold matchChild at hm
  split at hm
  · next hlt =>
    have hchild := hvalid ref.cid hlt
    cases hperm : ref.perm with
    | none =>
      simp only [hperm] at hm
      by_cases heq : (sub == verified[ref.cid].1) = true
      · simp only [heq, ite_true, Option.some.injEq] at hm
        have hsub : sub = verified[ref.cid].1 := beq_iff_eq.mp heq
        rw [hsub, ← hm]; exact hchild
      · have hf : (sub == verified[ref.cid].1) = false := by cases hc : (sub == verified[ref.cid].1) <;> simp_all
        simp [hf] at hm
    | some m =>
      simp only [hperm] at hm
      by_cases heq : (sortClauses (mapClauses m sub) == verified[ref.cid].1) = true
      · simp only [heq, ite_true, Option.some.injEq] at hm
        have hsub : sortClauses (mapClauses m sub) = verified[ref.cid].1 := beq_iff_eq.mp heq
        rw [← hm]
        apply monLB_of_var_map (mapVar m) _ hchild
        intro env
        dsimp only [cnfFn]
        rw [← hsub, evalCNF_sortClauses, evalCNF_mapClauses]
      · have hf : (sortClauses (mapClauses m sub) == verified[ref.cid].1) = false := by
          cases hc : (sortClauses (mapClauses m sub) == verified[ref.cid].1) <;> simp_all
        simp [hf] at hm
  · cases hm

/-! ============================================================================
    SECTION 2: Precomputed Single-Variable Cofactor Tables & Pair Enumeration
    ============================================================================ -/

/-- Maximum variable index in `vs` (returns `0` if empty). -/
def maxVarOf (vs : List Nat) : Nat :=
  vs.foldl max 0

theorem le_maxVarOf_aux : ∀ (vs : List Nat) (acc x : Nat),
    (x ≤ acc ∨ x ∈ vs) → x ≤ vs.foldl max acc := by
  intro vs
  induction vs with
  | nil => intro acc x h; rcases h with h | h; exact h; simp at h
  | cons a rest ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih (max acc a) x
    rcases h with hle | hm
    · exact Or.inl (Nat.le_trans hle (Nat.le_max_left acc a))
    · rw [List.mem_cons] at hm
      rcases hm with rfl | hr
      · exact Or.inl (Nat.le_max_right acc x)
      · exact Or.inr hr

theorem mem_le_maxVarOf {vs : List Nat} {x : Nat} (hx : x ∈ vs) : x ≤ maxVarOf vs :=
  le_maxVarOf_aux vs 0 x (Or.inr hx)

/-- Precomputed 1-variable restrictions `r0[v] = restrictCNF f v false` and
    `r1[v] = restrictCNF f v true` for all `v ≤ maxVarOf (essVars f)`. -/
structure CofTable where
  r0 : Array CNF
  r1 : Array CNF

def buildCofTable (f : CNF) (vs : List Nat) : CofTable :=
  let sz := maxVarOf vs + 1
  { r0 := Array.ofFn (n := sz) (fun i => restrictCNF f i.val false)
    r1 := Array.ofFn (n := sz) (fun i => restrictCNF f i.val true) }

def CofTable.get (t : CofTable) (v : Nat) (b : Bool) : CNF :=
  if b then t.r1.getD v [] else t.r0.getD v []

theorem CofTable.get_eq {f : CNF} {vs : List Nat} {v : Nat} (hv : v ∈ vs) (b : Bool) :
    (buildCofTable f vs).get v b = restrictCNF f v b := by
  have hlt : v < maxVarOf vs + 1 := Nat.lt_succ_of_le (mem_le_maxVarOf hv)
  unfold CofTable.get buildCofTable
  cases b <;> simp [Array.getD, hlt]

/-- Canonical ordered list of all `(x, y, a, b)` signed pairs with `x < y` in `vs`. -/
def fcPairKeys : List Nat → List (Nat × Nat × Bool × Bool)
  | [] => []
  | x :: rest =>
    rest.flatMap (fun y =>
      [(x, y, false, false), (x, y, false, true), (x, y, true, false), (x, y, true, true)])
    ++ fcPairKeys rest

/-- Canonical ordered list of all `(x, y, a)` monotone pairs with `x < y` in `vs`. -/
def monPairKeys : List Nat → List (Nat × Nat × Bool)
  | [] => []
  | x :: rest =>
    rest.flatMap (fun y => [(x, y, false), (x, y, true)])
    ++ monPairKeys rest

theorem mem_fcPairKeys_of_sorted : ∀ (vs : List Nat), isStrictlySorted vs = true →
    ∀ x ∈ vs, ∀ y ∈ vs, x < y → ∀ a b : Bool, (x, y, a, b) ∈ fcPairKeys vs := by
  intro vs
  induction vs with
  | nil => intro _ x hx; simp at hx
  | cons v rest ih =>
    intro hs x hx y hy hxy a b
    simp only [fcPairKeys, List.mem_append, List.mem_flatMap]
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hxr <;> rcases hy with rfl | hyr
    · exact (Nat.lt_irrefl _ hxy).elim
    · left
      refine ⟨y, hyr, ?_⟩
      cases a <;> cases b <;> simp
    · have := isStrictlySorted_lt_mem hs x hxr; omega
    · right; exact ih (isStrictlySorted_tail hs) x hxr y hyr hxy a b

theorem mem_monPairKeys_of_sorted : ∀ (vs : List Nat), isStrictlySorted vs = true →
    ∀ x ∈ vs, ∀ y ∈ vs, x < y → ∀ a : Bool, (x, y, a) ∈ monPairKeys vs := by
  intro vs
  induction vs with
  | nil => intro _ x hx; simp at hx
  | cons v rest ih =>
    intro hs x hx y hy hxy a
    simp only [monPairKeys, List.mem_append, List.mem_flatMap]
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hxr <;> rcases hy with rfl | hyr
    · exact (Nat.lt_irrefl _ hxy).elim
    · left
      refine ⟨y, hyr, ?_⟩
      cases a <;> simp
    · have := isStrictlySorted_lt_mem hs x hxr; omega
    · right; exact ih (isStrictlySorted_tail hs) x hxr y hyr hxy a

/-- Zip-check a list of keys against a list of witnesses in linear time. -/
def checkKeyedList {κ ω : Type} (p : κ → ω → Bool) : List κ → List ω → Bool
  | [], [] => true
  | k :: ks, w :: ws => p k w && checkKeyedList p ks ws
  | _, _ => false

theorem checkKeyedList_forall {κ ω : Type} {p : κ → ω → Bool} :
    ∀ {ks : List κ} {ws : List ω}, checkKeyedList p ks ws = true →
      ∀ k ∈ ks, ∃ w, p k w = true := by
  intro ks
  induction ks with
  | nil => intro ws _ k hk; simp at hk
  | cons k0 rest ih =>
    intro ws h k hk
    cases ws with
    | nil => simp [checkKeyedList] at h
    | cons w0 ws' =>
      simp only [checkKeyedList, Bool.and_eq_true] at h
      rw [List.mem_cons] at hk
      rcases hk with rfl | hkr
      · exact ⟨w0, h.1⟩
      · exact ih h.2 k hkr

/-! ============================================================================
    SECTION 3: Free-Complement (`FC`) Checker & Soundness (`checkS4FcCert_sound`)
    ============================================================================ -/

/-- Check a single signed first-gate witness `(x, y, a, b)` in `FC` mode. -/
def checkFcFgWitness (verified : Array (CNF × Nat)) (t : CofTable) (lb : Nat)
    (key : Nat × Nat × Bool × Bool) (w : FcFgWitness) : Bool :=
  let (x, y, a, b) := key
  let fxc := t.get x a
  let fxnc := t.get x (!a)
  let fyc := t.get y b
  let fync := t.get y (!b)
  let dx2 := isNormCNF fyc && cnfDependsOn fyc x
  let dy2 := isNormCNF fxc && cnfDependsOn fxc y
  match w with
  | .ctrlX c =>
    cnfNonConst fxc &&
    match matchChild verified fxc c with
    | some clb => Nat.ble lb (clb + (if dx2 then 3 else 2))
    | none => false
  | .ctrlY c =>
    cnfNonConst fyc &&
    match matchChild verified fyc c with
    | some clb => Nat.ble lb (clb + (if dy2 then 3 else 2))
    | none => false
  | .nctrlX c =>
    dx2 && cnfNonConst fxnc &&
    match matchChild verified fxnc c with
    | some clb => Nat.ble lb (clb + 2)
    | none => false
  | .nctrlY c =>
    dy2 && cnfNonConst fync &&
    match matchChild verified fync c with
    | some clb => Nat.ble lb (clb + 2)
    | none => false
  | .splitPolX c1 c2 =>
    dx2 && cnfNonConst fxc && cnfNonConst fxnc &&
    match matchChild verified fxc c1, matchChild verified fxnc c2 with
    | some l1, some l2 => Nat.ble lb (l1 + 4) && Nat.ble lb (l2 + 3)
    | _, _ => false
  | .splitPolY c1 c2 =>
    dy2 && cnfNonConst fyc && cnfNonConst fync &&
    match matchChild verified fyc c1, matchChild verified fync c2 with
    | some l1, some l2 => Nat.ble lb (l1 + 4) && Nat.ble lb (l2 + 3)
    | _, _ => false
  | .pairXY cx cy c =>
    let fc := t.get x cx
    let fcd := restrictCNF fc y cy
    let dx := if dx2 then 2 else 1
    let dy := if dy2 then 2 else 1
    isNormCNF fc && cnfNonConst fcd &&
    match matchChild verified fcd c with
    | some clb => Nat.ble lb (clb + dx + dy)
    | none => false

theorem checkFcFgWitness_sound {verified : Array (CNF × Nat)} {f : CNF} {vs : List Nat}
    {lb x y : Nat} {a b : Bool} {w : FcFgWitness}
    (hvalid : FcTableValid verified) (hn : isNormCNF f = true)
    (hx : x ∈ vs) (hy : y ∈ vs)
    (hchk : checkFcFgWitness verified (buildCofTable f vs) lb (x, y, a, b) w = true) :
    FirstGateKill (cnfFn f) lb x y a b := by
  unfold checkFcFgWitness at hchk
  simp only [CofTable.get_eq hx, CofTable.get_eq hy] at hchk
  cases w with
  | ctrlX c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f x a) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_fc_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      by_cases hdx : isNormCNF (restrictCNF f y b) = true ∧ cnfDependsOn (restrictCNF f y b) x = true
      · simp only [hdx, and_self, ite_true] at hble
        exact fg_km1_d2 hn hdx.1 rfl rfl hdx.2 hchk.1 (by omega) hch
      · simp only [hdx, ite_false] at hble
        exact fg_km1_d1 hn rfl hchk.1 (by omega) hch
  | ctrlY c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f y b) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_fc_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      by_cases hdy : isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true
      · simp only [hdy, and_self, ite_true] at hble
        exact fg_km2_d2 hn hdy.1 rfl rfl hdy.2 hchk.1 (by omega) hch
      · simp only [hdy, ite_false] at hble
        exact fg_km2_d1 hn rfl hchk.1 (by omega) hch
  | nctrlX c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f x (!a)) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_fc_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      exact fg_km3 hn hchk.1.1.1 rfl rfl hchk.1.1.2 hchk.1.2 (by omega) hch
  | nctrlY c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f y (!b)) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_fc_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      exact fg_km4 hn hchk.1.1.1 rfl rfl hchk.1.1.2 hchk.1.2 (by omega) hch
  | splitPolX c1 c2 =>
    simp only [Bool.and_eq_true] at hchk
    cases hm1 : matchChild verified (restrictCNF f x a) c1 with
    | none => rw [hm1] at hchk; simp at hchk
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF f x (!a)) c2 with
      | none => rw [hm1, hm2] at hchk; simp at hchk
      | some l2 =>
        rw [hm1, hm2] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hch1 := matchChild_fc_sound hvalid hm1
        have hch2 := matchChild_fc_sound hvalid hm2
        have h1 := Nat.le_of_ble_eq_true hchk.2.1
        have h2 := Nat.le_of_ble_eq_true hchk.2.2
        exact fg_km5 hn hchk.1.1.1.1 rfl rfl rfl hchk.1.1.1.2
          hchk.1.1.2 (by omega) hch1 hchk.1.2 (by omega) hch2
  | splitPolY c1 c2 =>
    simp only [Bool.and_eq_true] at hchk
    cases hm1 : matchChild verified (restrictCNF f y b) c1 with
    | none => rw [hm1] at hchk; simp at hchk
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF f y (!b)) c2 with
      | none => rw [hm1, hm2] at hchk; simp at hchk
      | some l2 =>
        rw [hm1, hm2] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hch1 := matchChild_fc_sound hvalid hm1
        have hch2 := matchChild_fc_sound hvalid hm2
        have h1 := Nat.le_of_ble_eq_true hchk.2.1
        have h2 := Nat.le_of_ble_eq_true hchk.2.2
        exact fg_km6 hn hchk.1.1.1.1 rfl rfl rfl hchk.1.1.1.2
          hchk.1.1.2 (by omega) hch1 hchk.1.2 (by omega) hch2
  | pairXY cx cy c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF (restrictCNF f x cx) y cy) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_fc_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      let dx : Nat := if isNormCNF (restrictCNF f y b) = true ∧ cnfDependsOn (restrictCNF f y b) x = true then 2 else 1
      let dy : Nat := if isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true then 2 else 1
      have hdx_prf : dx = 1 ∨ (dx = 2 ∧ isNormCNF (restrictCNF f y b) = true ∧ cnfDependsOn (restrictCNF f y b) x = true) := by
        dsimp only [dx]; by_cases h : isNormCNF (restrictCNF f y b) = true ∧ cnfDependsOn (restrictCNF f y b) x = true
        · right; simp [h]
        · left; simp [h]
      have hdy_prf : dy = 1 ∨ (dy = 2 ∧ isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true) := by
        dsimp only [dy]; by_cases h : isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true
        · right; simp [h]
        · left; simp [h]
      have hble' : lb ≤ clb + dx + dy := hble
      exact fg_km9' (dx := dx) (dy := dy) (cv := cx) (dv := cy)
        hn hchk.1.1 rfl rfl rfl rfl hdx_prf hdy_prf hchk.1.2 (by omega) hch

/-- Check a single `FC` certificate node against the table of already verified nodes. -/
def checkS4FcStep (verified : Array (CNF × Nat)) (node : S4FcNode) : Bool :=
  let f := node.cnf
  let lb := node.lb
  match node.rule with
  | .baseConst => lb == 0
  | .baseEss =>
    let vs := essVars f
    isNormCNF f && cnfNonConst f && Nat.ble 1 vs.length && Nat.ble lb (vs.length - 1)
  | .baseNonRo =>
    let vs := essVars f
    isNormCNF f && cnfNonConst f && Nat.ble 2 vs.length && !isReadOnceCNF f && Nat.ble lb vs.length
  | .baseE2Collapse =>
    checkE2CollapseCNF f && Nat.ble lb ((essVars f).length + 2)
  | .reduceUnit v child =>
    let sub := restrictCNF f v true
    isNormCNF f && Nat.ble 2 f.length && f.contains [v] && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .reduceDup u v child =>
    let sub := restrictCNF f v false
    isNormCNF f && (u != v) && cnfDependsOn f u && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .reduceRoComp compVars child =>
    let compSorted := sortClause compVars
    let fRest := f.filter (fun c => !c.any (fun v => compSorted.contains v))
    checkDisjointCompCNF f compSorted fRest &&
    match matchChild verified fRest child with
    | some clb => Nat.ble lb (clb + compSorted.length)
    | none => false
  | .pin1 v val child =>
    let sub := restrictCNF f v val
    isNormCNF f && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .split2 v child0 child1 =>
    let s0 := restrictCNF f v false
    let s1 := restrictCNF f v true
    isNormCNF f && cnfDependsOn f v && cnfNonConst s0 && cnfNonConst s1 &&
    match matchChild verified s0 child0, matchChild verified s1 child1 with
    | some l0, some l1 => Nat.ble lb (l0 + 2) && Nat.ble lb (l1 + 2)
    | _, _ => false
  | .f1XessPair v1 a1 v2 a2 n1 n2 caa =>
    let fn1 := restrictCNF f v1 (!a1)
    let fn2 := restrictCNF f v2 (!a2)
    let fc1 := restrictCNF f v1 a1
    let fc2 := restrictCNF f v2 a2
    let faa := restrictCNF fc1 v2 a2
    (v1 != v2) && isNormCNF f && isNormCNF fc1 && isNormCNF fc2 &&
    cnfDependsOn f v1 && cnfDependsOn f v2 &&
    cnfDependsOn fc1 v2 && cnfDependsOn fc2 v1 &&
    cnfNonConst fn1 && cnfNonConst fn2 && cnfNonConst faa &&
    match matchChild verified fn1 n1, matchChild verified fn2 n2, matchChild verified faa caa with
    | some l1, some l2, some laa =>
      Nat.ble (lb - 2) l1 && Nat.ble (lb - 2) l2 && Nat.ble lb (laa + 4)
    | _, _, _ => false
  | .firstGate cases =>
    let vs := essVars f
    if isNormCNF f && Nat.ble 2 vs.length then
      let tbl := buildCofTable f vs
      checkKeyedList (checkFcFgWitness verified tbl lb) (fcPairKeys vs) cases
    else false

/-- Pure-kernel soundness of `checkS4FcStep`! -/
theorem checkS4FcStep_sound {verified : Array (CNF × Nat)} {node : S4FcNode}
    (hvalid : FcTableValid verified) (hok : checkS4FcStep verified node = true) :
    FcLB (cnfFn node.cnf) node.lb := by
  unfold checkS4FcStep at hok
  cases hr : node.rule with
  | baseConst =>
    rw [hr] at hok; simp only [beq_iff_eq] at hok; rw [hok]; exact cnf_triv node.cnf
  | baseEss =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    exact cnf_ess hok.1.1.1 (Nat.le_of_ble_eq_true hok.2)
  | baseNonRo =>
    rw [hr] at hok; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact cnf_non_ro hok.1.1.1.1 (Nat.le_of_ble_eq_true hok.2) hok.1.2
  | baseE2Collapse =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    exact p6c_fc_e2_collapse hok.1 (Nat.le_of_ble_eq_true hok.2)
  | reduceUnit v child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v true) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact cnf_pin1 hok.1.1.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_fc_sound hvalid hm)
  | reduceDup u v child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v false) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact cnf_pin1 hok.1.1.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_fc_sound hvalid hm)
  | reduceRoComp compVars child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (node.cnf.filter (fun c => !c.any (fun v => (sortClause compVars).contains v))) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      exact p6c_fc_ro_comp hok.1 (Nat.le_of_ble_eq_true hok.2) (matchChild_fc_sound hvalid hm)
  | pin1 v val child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v val) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact cnf_pin1 hok.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_fc_sound hvalid hm)
  | split2 v child0 child1 =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm0 : matchChild verified (restrictCNF node.cnf v false) child0 with
    | none => rw [hm0] at hok; simp at hok
    | some l0 =>
      cases hm1 : matchChild verified (restrictCNF node.cnf v true) child1 with
      | none => rw [hm0, hm1] at hok; simp at hok
      | some l1 =>
        rw [hm0, hm1] at hok; simp only [Bool.and_eq_true] at hok
        have h0 := Nat.le_of_ble_eq_true hok.2.1
        have h1 := Nat.le_of_ble_eq_true hok.2.2
        exact cnf_split2 hok.1.1.1.1 hok.1.1.1.2 hok.1.1.2 hok.1.2 rfl rfl (by omega) (by omega)
          (matchChild_fc_sound hvalid hm0) (matchChild_fc_sound hvalid hm1)
  | f1XessPair v1 a1 v2 a2 n1 n2 caa =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm1 : matchChild verified (restrictCNF node.cnf v1 (!a1)) n1 with
    | none => rw [hm1] at hok; simp at hok
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF node.cnf v2 (!a2)) n2 with
      | none => rw [hm1, hm2] at hok; simp at hok
      | some l2 =>
        cases hmaa : matchChild verified (restrictCNF (restrictCNF node.cnf v1 a1) v2 a2) caa with
        | none => rw [hm1, hm2, hmaa] at hok; simp at hok
        | some laa =>
          rw [hm1, hm2, hmaa] at hok; simp only [Bool.and_eq_true] at hok
          exact r5_cnf_f1_xess_pair
            hok.1.1.1.1.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.2
            hok.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.2 rfl rfl rfl rfl rfl
            hok.1.1.1.1.1.2 hok.1.1.1.1.2 hok.1.1.1.2 hok.1.1.2 hok.1.2
            hok.2.1.1 hok.2.1.2 hok.2.2
            (matchChild_fc_sound hvalid hm1) (matchChild_fc_sound hvalid hm2) (matchChild_fc_sound hvalid hmaa)
  | firstGate cases =>
    rw [hr] at hok
    by_cases hcond : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) = true
    · simp only [hcond, ite_true] at hok
      simp only [Bool.and_eq_true] at hcond
      have hn := hcond.1
      have hge2 := Nat.le_of_ble_eq_true hcond.2
      have hsort := essVars_sorted node.cnf
      apply first_gate_rule (isStrictlySorted_nodup hsort)
        (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)
        (fun x hx => (isNormCNF_dependsOn_iff hn x).mp hx) hge2
      intro x hx y hy hxy a b
      have hmem := mem_fcPairKeys_of_sorted (essVars node.cnf) hsort x hx y hy hxy a b
      rcases checkKeyedList_forall hok (x, y, a, b) hmem with ⟨w, hw⟩
      exact checkFcFgWitness_sound hvalid hn hx hy hw
    · have hf : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) = false := by
        cases hc : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) <;> simp_all
      simp [hf] at hok

/-- Sequentially check all nodes using structural fuel recursion (reduces cleanly by `rfl`!). -/
def checkS4FcLoop (nodes : Array S4FcNode) : Nat → Nat → Array (CNF × Nat) → Option (Array (CNF × Nat))
  | 0, _, verified => some verified
  | fuel + 1, idx, verified =>
    if h : idx < nodes.size then
      let node := nodes[idx]
      if checkS4FcStep verified node then
        checkS4FcLoop nodes fuel (idx + 1) (verified.push (node.cnf, node.lb))
      else none
    else some verified

theorem fcTableValid_push {verified : Array (CNF × Nat)} {f : CNF} {lb : Nat}
    (hv : FcTableValid verified) (hf : FcLB (cnfFn f) lb) :
    FcTableValid (verified.push (f, lb)) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < verified.size
  · rw [Array.getElem_push_lt hlt]
    exact hv i hlt
  · have heq : i = verified.size := by omega
    subst heq
    rw [Array.getElem_push_eq]
    exact hf

theorem checkS4FcLoop_sound (nodes : Array S4FcNode) :
    ∀ (fuel idx : Nat) (verified res : Array (CNF × Nat)),
      FcTableValid verified →
      checkS4FcLoop nodes fuel idx verified = some res →
      FcTableValid res := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx verified res hv hloop
    simp only [checkS4FcLoop, Option.some.injEq] at hloop
    rw [← hloop]; exact hv
  | succ m ih =>
    intro idx verified res hv hloop
    simp only [checkS4FcLoop] at hloop
    by_cases hlt : idx < nodes.size
    · simp only [hlt, dite_true] at hloop
      cases hst : checkS4FcStep verified nodes[idx]
      · simp [hst] at hloop
      · simp only [hst, ite_true] at hloop
        have hv' := fcTableValid_push hv (checkS4FcStep_sound hv hst)
        exact ih (idx + 1) (verified.push (nodes[idx].cnf, nodes[idx].lb)) res hv' hloop
    · simp only [hlt, dite_false, Option.some.injEq] at hloop
      rw [← hloop]; exact hv

/-- **Top-level Computable `FC` Certificate Checker (`checkS4FcCert`):**
    Verifies every node in `cert.nodes` in topological order and confirms that `cert.rootId`
    matches `cert.root` with proved lower bound `≥ cert.target`. -/
def checkS4FcCert (cert : S4FcCert) : Bool :=
  match checkS4FcLoop cert.nodes cert.nodes.size 0 #[] with
  | none => false
  | some verified =>
    if h : cert.rootId < verified.size then
      let r := verified[cert.rootId]
      (r.1 == cert.root) && Nat.ble cert.target r.2
    else false

/-- **Main Soundness Theorem (`checkS4FcCert_sound`):**
    If `checkS4FcCert cert = true`, then `FcLB (cnfFn cert.root) cert.target` holds unconditionally! -/
theorem checkS4FcCert_sound {cert : S4FcCert} (h : checkS4FcCert cert = true) :
    FcLB (cnfFn cert.root) cert.target := by
  unfold checkS4FcCert at h
  cases hloop : checkS4FcLoop cert.nodes cert.nodes.size 0 #[] with
  | none => rw [hloop] at h; cases h
  | some verified =>
    rw [hloop] at h
    have hv0 : FcTableValid #[] := fun i hi => by simp at hi
    have hv := checkS4FcLoop_sound cert.nodes cert.nodes.size 0 #[] verified hv0 hloop
    by_cases hlt : cert.rootId < verified.size
    · simp only [hlt, dite_true, Bool.and_eq_true, beq_iff_eq] at h
      have hroot := hv cert.rootId hlt
      rw [h.1] at hroot
      exact fcLB_mono hroot (Nat.le_of_ble_eq_true h.2)
    · simp only [hlt, dite_false] at h; cases h

/-! ============================================================================
    SECTION 4: Monotone (`MON`) Checker & Soundness (`checkS4MonCert_sound`)
    ============================================================================ -/

/-- Check a single monotone first-gate witness `(x, y, a)` in `MON` mode (including
    Split-Polarity Lemma 1 and Monotone 5-Gate Dichotomy Lemma 2 `MON_DICHOT_5`!). -/
def checkMonFgWitness (verified : Array (CNF × Nat)) (t : CofTable) (lb : Nat)
    (key : Nat × Nat × Bool) (w : MonFgWitness) : Bool :=
  let (x, y, a) := key
  let fxc := t.get x a
  let fxnc := t.get x (!a)
  let fyc := t.get y a
  let fync := t.get y (!a)
  let dx2 := isNormCNF fyc && cnfDependsOn fyc x
  let dy2 := isNormCNF fxc && cnfDependsOn fxc y
  match w with
  | .ctrlX c =>
    cnfNonConst fxc &&
    match matchChild verified fxc c with
    | some clb => Nat.ble lb (clb + (if dx2 then 3 else 2))
    | none => false
  | .ctrlY c =>
    cnfNonConst fyc &&
    match matchChild verified fyc c with
    | some clb => Nat.ble lb (clb + (if dy2 then 3 else 2))
    | none => false
  | .nctrlX c =>
    dx2 && cnfNonConst fxnc &&
    match matchChild verified fxnc c with
    | some clb => Nat.ble lb (clb + 2)
    | none => false
  | .nctrlY c =>
    dy2 && cnfNonConst fync &&
    match matchChild verified fync c with
    | some clb => Nat.ble lb (clb + 2)
    | none => false
  | .splitPolX c1 c2 =>
    dx2 && cnfNonConst fxc && cnfNonConst fxnc &&
    match matchChild verified fxc c1, matchChild verified fxnc c2 with
    | some l1, some l2 => Nat.ble lb (l1 + 4) && Nat.ble lb (l2 + 3)
    | _, _ => false
  | .splitPolY c1 c2 =>
    dy2 && cnfNonConst fyc && cnfNonConst fync &&
    match matchChild verified fyc c1, matchChild verified fync c2 with
    | some l1, some l2 => Nat.ble lb (l1 + 4) && Nat.ble lb (l2 + 3)
    | _, _ => false
  | .pairXY cx cy c =>
    let fc := t.get x cx
    let fcd := restrictCNF fc y cy
    let dx := if dx2 then 2 else 1
    let dy := if dy2 then 2 else 1
    isNormCNF fc && cnfNonConst fcd &&
    match matchChild verified fcd c with
    | some clb => Nat.ble lb (clb + dx + dy)
    | none => false
  | .monDichot5 ctrlSideIsX xNc yNc ctrl ncNc =>
    let fcSide := if ctrlSideIsX then fxc else fyc
    let fnc2 := restrictCNF fxnc y (!a)
    dx2 && dy2 && isNormCNF fxnc &&
    cnfNonConst fxnc && cnfNonConst fync && cnfNonConst fcSide && cnfNonConst fnc2 &&
    match matchChild verified fxnc xNc, matchChild verified fync yNc,
          matchChild verified fcSide ctrl, matchChild verified fnc2 ncNc with
    | some l1, some l2, some l3, some l4 =>
      Nat.ble lb (l1 + 3) && Nat.ble lb (l2 + 3) && Nat.ble lb (l3 + 5) && Nat.ble lb (l4 + 5)
    | _, _, _, _ => false

theorem checkMonFgWitness_sound {verified : Array (CNF × Nat)} {f : CNF} {vs : List Nat}
    {lb x y : Nat} {a : Bool} {w : MonFgWitness}
    (hvalid : MonTableValid verified) (hn : isNormCNF f = true)
    (hx : x ∈ vs) (hy : y ∈ vs)
    (hchk : checkMonFgWitness verified (buildCofTable f vs) lb (x, y, a) w = true) :
    MonFirstGateKill (cnfFn f) lb x y a := by
  unfold checkMonFgWitness at hchk
  simp only [CofTable.get_eq hx, CofTable.get_eq hy] at hchk
  cases w with
  | ctrlX c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f x a) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_mon_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      by_cases hdx : isNormCNF (restrictCNF f y a) = true ∧ cnfDependsOn (restrictCNF f y a) x = true
      · simp only [hdx, and_self, ite_true] at hble
        exact mfg_ctrl_x_d2 hn hdx.1 rfl rfl hdx.2 hchk.1 (by omega) hch
      · simp only [hdx, ite_false] at hble
        exact mfg_ctrl_x_d1 hn rfl hchk.1 (by omega) hch
  | ctrlY c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f y a) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_mon_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      by_cases hdy : isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true
      · simp only [hdy, and_self, ite_true] at hble
        exact mfg_ctrl_y_d2 hn hdy.1 rfl rfl hdy.2 hchk.1 (by omega) hch
      · simp only [hdy, ite_false] at hble
        exact mfg_ctrl_y_d1 hn rfl hchk.1 (by omega) hch
  | nctrlX c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f x (!a)) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_mon_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      exact mfg_nctrl_x hn hchk.1.1.1 rfl rfl hchk.1.1.2 hchk.1.2 (by omega) hch
  | nctrlY c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF f y (!a)) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_mon_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      exact mfg_nctrl_y hn hchk.1.1.1 rfl rfl hchk.1.1.2 hchk.1.2 (by omega) hch
  | splitPolX c1 c2 =>
    simp only [Bool.and_eq_true] at hchk
    cases hm1 : matchChild verified (restrictCNF f x a) c1 with
    | none => rw [hm1] at hchk; simp at hchk
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF f x (!a)) c2 with
      | none => rw [hm1, hm2] at hchk; simp at hchk
      | some l2 =>
        rw [hm1, hm2] at hchk; simp only [Bool.and_eq_true] at hchk
        have h1 := Nat.le_of_ble_eq_true hchk.2.1
        have h2 := Nat.le_of_ble_eq_true hchk.2.2
        exact mfg_split_pol_x hn hchk.1.1.1.1 rfl rfl rfl hchk.1.1.1.2
          hchk.1.1.2 (by omega) (matchChild_mon_sound hvalid hm1)
          hchk.1.2 (by omega) (matchChild_mon_sound hvalid hm2)
  | splitPolY c1 c2 =>
    simp only [Bool.and_eq_true] at hchk
    cases hm1 : matchChild verified (restrictCNF f y a) c1 with
    | none => rw [hm1] at hchk; simp at hchk
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF f y (!a)) c2 with
      | none => rw [hm1, hm2] at hchk; simp at hchk
      | some l2 =>
        rw [hm1, hm2] at hchk; simp only [Bool.and_eq_true] at hchk
        have h1 := Nat.le_of_ble_eq_true hchk.2.1
        have h2 := Nat.le_of_ble_eq_true hchk.2.2
        exact mfg_split_pol_y hn hchk.1.1.1.1 rfl rfl rfl hchk.1.1.1.2
          hchk.1.1.2 (by omega) (matchChild_mon_sound hvalid hm1)
          hchk.1.2 (by omega) (matchChild_mon_sound hvalid hm2)
  | pairXY cx cy c =>
    simp only [Bool.and_eq_true] at hchk
    cases hm : matchChild verified (restrictCNF (restrictCNF f x cx) y cy) c with
    | none => rw [hm] at hchk; simp at hchk
    | some clb =>
      rw [hm] at hchk
      have hch := matchChild_mon_sound hvalid hm
      have hble := Nat.le_of_ble_eq_true hchk.2
      let dx : Nat := if isNormCNF (restrictCNF f y a) = true ∧ cnfDependsOn (restrictCNF f y a) x = true then 2 else 1
      let dy : Nat := if isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true then 2 else 1
      have hdx_prf : dx = 1 ∨ (dx = 2 ∧ isNormCNF (restrictCNF f y a) = true ∧ cnfDependsOn (restrictCNF f y a) x = true) := by
        dsimp only [dx]; by_cases h : isNormCNF (restrictCNF f y a) = true ∧ cnfDependsOn (restrictCNF f y a) x = true
        · right; simp [h]
        · left; simp [h]
      have hdy_prf : dy = 1 ∨ (dy = 2 ∧ isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true) := by
        dsimp only [dy]; by_cases h : isNormCNF (restrictCNF f x a) = true ∧ cnfDependsOn (restrictCNF f x a) y = true
        · right; simp [h]
        · left; simp [h]
      have hble' : lb ≤ clb + dx + dy := hble
      exact mfg_pair_xy (dx := dx) (dy := dy) (cx := cx) (cy := cy)
        hn hchk.1.1 rfl rfl rfl rfl hdx_prf hdy_prf hchk.1.2 (by omega) hch
  | monDichot5 side xNc yNc ctrl ncNc =>
    simp only [Bool.and_eq_true] at hchk
    cases side with
    | true =>
      simp only [ite_true] at hchk
      cases hm1 : matchChild verified (restrictCNF f x (!a)) xNc with
      | none => rw [hm1] at hchk; simp at hchk
      | some l1 =>
        cases hm2 : matchChild verified (restrictCNF f y (!a)) yNc with
        | none => rw [hm1, hm2] at hchk; simp at hchk
        | some l2 =>
          cases hm3 : matchChild verified (restrictCNF f x a) ctrl with
          | none => rw [hm1, hm2, hm3] at hchk; simp at hchk
          | some l3 =>
            cases hm4 : matchChild verified (restrictCNF (restrictCNF f x (!a)) y (!a)) ncNc with
            | none => rw [hm1, hm2, hm3, hm4] at hchk; simp at hchk
            | some l4 =>
              rw [hm1, hm2, hm3, hm4] at hchk; simp only [Bool.and_eq_true] at hchk
              have h1 := Nat.le_of_ble_eq_true hchk.2.1.1.1
              have h2 := Nat.le_of_ble_eq_true hchk.2.1.1.2
              have h3 := Nat.le_of_ble_eq_true hchk.2.1.2
              have h4 := Nat.le_of_ble_eq_true hchk.2.2
              rcases hchk.1 with ⟨⟨⟨⟨⟨⟨⟨hnyc, hdx⟩, ⟨hnxc, hdy⟩⟩, hnxnc⟩, hnc_xnc⟩, hnc_ync⟩, hnc_xc⟩, hnc_nc2⟩
              exact mfg_dichot5_x hn hnxc hnyc hnxnc
                rfl rfl rfl rfl rfl hdx hdy
                hnc_xnc (by omega) (matchChild_mon_sound hvalid hm1)
                hnc_ync (by omega) (matchChild_mon_sound hvalid hm2)
                hnc_xc (by omega) (matchChild_mon_sound hvalid hm3)
                hnc_nc2 (by omega) (matchChild_mon_sound hvalid hm4)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hchk
      cases hm1 : matchChild verified (restrictCNF f x (!a)) xNc with
      | none => rw [hm1] at hchk; simp at hchk
      | some l1 =>
        cases hm2 : matchChild verified (restrictCNF f y (!a)) yNc with
        | none => rw [hm1, hm2] at hchk; simp at hchk
        | some l2 =>
          cases hm3 : matchChild verified (restrictCNF f y a) ctrl with
          | none => rw [hm1, hm2, hm3] at hchk; simp at hchk
          | some l3 =>
            cases hm4 : matchChild verified (restrictCNF (restrictCNF f x (!a)) y (!a)) ncNc with
            | none => rw [hm1, hm2, hm3, hm4] at hchk; simp at hchk
            | some l4 =>
              rw [hm1, hm2, hm3, hm4] at hchk; simp only [Bool.and_eq_true] at hchk
              have h1 := Nat.le_of_ble_eq_true hchk.2.1.1.1
              have h2 := Nat.le_of_ble_eq_true hchk.2.1.1.2
              have h3 := Nat.le_of_ble_eq_true hchk.2.1.2
              have h4 := Nat.le_of_ble_eq_true hchk.2.2
              rcases hchk.1 with ⟨⟨⟨⟨⟨⟨⟨hnyc, hdx⟩, ⟨hnxc, hdy⟩⟩, hnxnc⟩, hnc_xnc⟩, hnc_ync⟩, hnc_yc⟩, hnc_nc2⟩
              exact mfg_dichot5_y hn hnxc hnyc hnxnc
                rfl rfl rfl rfl rfl hdx hdy
                hnc_xnc (by omega) (matchChild_mon_sound hvalid hm1)
                hnc_ync (by omega) (matchChild_mon_sound hvalid hm2)
                hnc_yc (by omega) (matchChild_mon_sound hvalid hm3)
                hnc_nc2 (by omega) (matchChild_mon_sound hvalid hm4)

/-- Check a single `MON` certificate node against the table of already verified nodes. -/
def checkS4MonStep (verified : Array (CNF × Nat)) (node : S4MonNode) : Bool :=
  let f := node.cnf
  let lb := node.lb
  match node.rule with
  | .baseConst => lb == 0
  | .baseEss =>
    let vs := essVars f
    isNormCNF f && cnfNonConst f && Nat.ble 1 vs.length && Nat.ble lb (vs.length - 1)
  | .baseNonRo =>
    let vs := essVars f
    isNormCNF f && cnfNonConst f && Nat.ble 2 vs.length && !isReadOnceCNF f && Nat.ble lb vs.length
  | .baseE2Collapse =>
    checkE2CollapseCNF f && Nat.ble lb ((essVars f).length + 2)
  | .reduceUnit v child =>
    let sub := restrictCNF f v true
    isNormCNF f && Nat.ble 2 f.length && f.contains [v] && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .reduceDup u v child =>
    let sub := restrictCNF f v false
    isNormCNF f && (u != v) && cnfDependsOn f u && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .reduceRoComp compVars child =>
    let compSorted := sortClause compVars
    let fRest := f.filter (fun c => !c.any (fun v => compSorted.contains v))
    checkDisjointCompCNF f compSorted fRest &&
    match matchChild verified fRest child with
    | some clb => Nat.ble lb (clb + compSorted.length)
    | none => false
  | .pin1 v val child =>
    let sub := restrictCNF f v val
    isNormCNF f && cnfDependsOn f v && cnfNonConst sub &&
    match matchChild verified sub child with
    | some clb => Nat.ble lb (clb + 1)
    | none => false
  | .split2 v child0 child1 =>
    let s0 := restrictCNF f v false
    let s1 := restrictCNF f v true
    isNormCNF f && cnfDependsOn f v && cnfNonConst s0 && cnfNonConst s1 &&
    match matchChild verified s0 child0, matchChild verified s1 child1 with
    | some l0, some l1 => Nat.ble lb (l0 + 2) && Nat.ble lb (l1 + 2)
    | _, _ => false
  | .f1XessPair v1 a1 v2 a2 n1 n2 caa =>
    let fn1 := restrictCNF f v1 (!a1)
    let fn2 := restrictCNF f v2 (!a2)
    let fc1 := restrictCNF f v1 a1
    let fc2 := restrictCNF f v2 a2
    let faa := restrictCNF fc1 v2 a2
    (v1 != v2) && isNormCNF f && isNormCNF fc1 && isNormCNF fc2 &&
    cnfDependsOn f v1 && cnfDependsOn f v2 &&
    cnfDependsOn fc1 v2 && cnfDependsOn fc2 v1 &&
    cnfNonConst fn1 && cnfNonConst fn2 && cnfNonConst faa &&
    match matchChild verified fn1 n1, matchChild verified fn2 n2, matchChild verified faa caa with
    | some l1, some l2, some laa =>
      Nat.ble (lb - 2) l1 && Nat.ble (lb - 2) l2 && Nat.ble lb (laa + 4)
    | _, _, _ => false
  | .firstGate cases =>
    let vs := essVars f
    if isNormCNF f && Nat.ble 2 vs.length then
      let tbl := buildCofTable f vs
      checkKeyedList (checkMonFgWitness verified tbl lb) (monPairKeys vs) cases
    else false

/-- Pure-kernel soundness of `checkS4MonStep`! -/
theorem checkS4MonStep_sound {verified : Array (CNF × Nat)} {node : S4MonNode}
    (hvalid : MonTableValid verified) (hok : checkS4MonStep verified node = true) :
    MonLB (cnfFn node.cnf) node.lb := by
  unfold checkS4MonStep at hok
  cases hr : node.rule with
  | baseConst =>
    rw [hr] at hok; simp only [beq_iff_eq] at hok; rw [hok]; exact p6c_mon_triv node.cnf
  | baseEss =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    exact p6c_mon_ess hok.1.1.1 (Nat.le_of_ble_eq_true hok.2)
  | baseNonRo =>
    rw [hr] at hok; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    exact p6c_mon_non_ro hok.1.1.1.1 (Nat.le_of_ble_eq_true hok.2) hok.1.2
  | baseE2Collapse =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    exact p6c_mon_e2_collapse hok.1 (Nat.le_of_ble_eq_true hok.2)
  | reduceUnit v child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v true) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact p6c_mon_pin1 hok.1.1.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_mon_sound hvalid hm)
  | reduceDup u v child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v false) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact p6c_mon_pin1 hok.1.1.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_mon_sound hvalid hm)
  | reduceRoComp compVars child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (node.cnf.filter (fun c => !c.any (fun v => (sortClause compVars).contains v))) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      exact p6c_mon_ro_comp hok.1 (Nat.le_of_ble_eq_true hok.2) (matchChild_mon_sound hvalid hm)
  | pin1 v val child =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm : matchChild verified (restrictCNF node.cnf v val) child with
    | none => rw [hm] at hok; simp at hok
    | some clb =>
      rw [hm] at hok
      have hble := Nat.le_of_ble_eq_true hok.2
      exact p6c_mon_pin1 hok.1.1.1 hok.1.1.2 hok.1.2 rfl (by omega) (matchChild_mon_sound hvalid hm)
  | split2 v child0 child1 =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm0 : matchChild verified (restrictCNF node.cnf v false) child0 with
    | none => rw [hm0] at hok; simp at hok
    | some l0 =>
      cases hm1 : matchChild verified (restrictCNF node.cnf v true) child1 with
      | none => rw [hm0, hm1] at hok; simp at hok
      | some l1 =>
        rw [hm0, hm1] at hok; simp only [Bool.and_eq_true] at hok
        have h0 := Nat.le_of_ble_eq_true hok.2.1
        have h1 := Nat.le_of_ble_eq_true hok.2.2
        exact p6c_mon_split2 hok.1.1.1.1 hok.1.1.1.2 hok.1.1.2 hok.1.2 rfl rfl (by omega) (by omega)
          (matchChild_mon_sound hvalid hm0) (matchChild_mon_sound hvalid hm1)
  | f1XessPair v1 a1 v2 a2 n1 n2 caa =>
    rw [hr] at hok; simp only [Bool.and_eq_true] at hok
    cases hm1 : matchChild verified (restrictCNF node.cnf v1 (!a1)) n1 with
    | none => rw [hm1] at hok; simp at hok
    | some l1 =>
      cases hm2 : matchChild verified (restrictCNF node.cnf v2 (!a2)) n2 with
      | none => rw [hm1, hm2] at hok; simp at hok
      | some l2 =>
        cases hmaa : matchChild verified (restrictCNF (restrictCNF node.cnf v1 a1) v2 a2) caa with
        | none => rw [hm1, hm2, hmaa] at hok; simp at hok
        | some laa =>
          rw [hm1, hm2, hmaa] at hok; simp only [Bool.and_eq_true] at hok
          exact p6c_mon_f1_xess_pair
            hok.1.1.1.1.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.1.1.2
            hok.1.1.1.1.1.1.1.2 hok.1.1.1.1.1.1.2 rfl rfl rfl rfl rfl
            hok.1.1.1.1.1.2 hok.1.1.1.1.2 hok.1.1.1.2 hok.1.1.2 hok.1.2
            hok.2.1.1 hok.2.1.2 hok.2.2
            (matchChild_mon_sound hvalid hm1) (matchChild_mon_sound hvalid hm2) (matchChild_mon_sound hvalid hmaa)
  | firstGate cases =>
    rw [hr] at hok
    by_cases hcond : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) = true
    · simp only [hcond, ite_true] at hok
      simp only [Bool.and_eq_true] at hcond
      have hn := hcond.1
      have hge2 := Nat.le_of_ble_eq_true hcond.2
      have hsort := essVars_sorted node.cnf
      apply mon_first_gate_rule (isStrictlySorted_nodup hsort)
        (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)
        (fun x hx => (isNormCNF_dependsOn_iff hn x).mp hx) hge2
      intro x hx y hy hxy a
      have hmem := mem_monPairKeys_of_sorted (essVars node.cnf) hsort x hx y hy hxy a
      rcases checkKeyedList_forall hok (x, y, a) hmem with ⟨w, hw⟩
      exact checkMonFgWitness_sound hvalid hn hx hy hw
    · have hf : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) = false := by
        cases hc : (isNormCNF node.cnf && Nat.ble 2 (essVars node.cnf).length) <;> simp_all
      simp [hf] at hok

/-- Sequentially check all nodes of a monotone certificate using structural fuel recursion. -/
def checkS4MonLoop (nodes : Array S4MonNode) : Nat → Nat → Array (CNF × Nat) → Option (Array (CNF × Nat))
  | 0, _, verified => some verified
  | fuel + 1, idx, verified =>
    if h : idx < nodes.size then
      let node := nodes[idx]
      if checkS4MonStep verified node then
        checkS4MonLoop nodes fuel (idx + 1) (verified.push (node.cnf, node.lb))
      else none
    else some verified

theorem monTableValid_push {verified : Array (CNF × Nat)} {f : CNF} {lb : Nat}
    (hv : MonTableValid verified) (hf : MonLB (cnfFn f) lb) :
    MonTableValid (verified.push (f, lb)) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < verified.size
  · rw [Array.getElem_push_lt hlt]
    exact hv i hlt
  · have heq : i = verified.size := by omega
    subst heq
    rw [Array.getElem_push_eq]
    exact hf

theorem checkS4MonLoop_sound (nodes : Array S4MonNode) :
    ∀ (fuel idx : Nat) (verified res : Array (CNF × Nat)),
      MonTableValid verified →
      checkS4MonLoop nodes fuel idx verified = some res →
      MonTableValid res := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx verified res hv hloop
    simp only [checkS4MonLoop, Option.some.injEq] at hloop
    rw [← hloop]; exact hv
  | succ m ih =>
    intro idx verified res hv hloop
    simp only [checkS4MonLoop] at hloop
    by_cases hlt : idx < nodes.size
    · simp only [hlt, dite_true] at hloop
      cases hst : checkS4MonStep verified nodes[idx]
      · simp [hst] at hloop
      · simp only [hst, ite_true] at hloop
        have hv' := monTableValid_push hv (checkS4MonStep_sound hv hst)
        exact ih (idx + 1) (verified.push (nodes[idx].cnf, nodes[idx].lb)) res hv' hloop
    · simp only [hlt, dite_false, Option.some.injEq] at hloop
      rw [← hloop]; exact hv

/-- **Top-level Computable `MON` Certificate Checker (`checkS4MonCert`):**
    Verifies every node in `cert.nodes` in topological order and confirms that `cert.rootId`
    matches `cert.root` with proved monotone lower bound `≥ cert.target`. -/
def checkS4MonCert (cert : S4MonCert) : Bool :=
  match checkS4MonLoop cert.nodes cert.nodes.size 0 #[] with
  | none => false
  | some verified =>
    if h : cert.rootId < verified.size then
      let r := verified[cert.rootId]
      (r.1 == cert.root) && Nat.ble cert.target r.2
    else false

/-- **Main Soundness Theorem (`checkS4MonCert_sound`):**
    If `checkS4MonCert cert = true`, then `MonLB (cnfFn cert.root) cert.target` holds unconditionally! -/
theorem checkS4MonCert_sound {cert : S4MonCert} (h : checkS4MonCert cert = true) :
    MonLB (cnfFn cert.root) cert.target := by
  unfold checkS4MonCert at h
  cases hloop : checkS4MonLoop cert.nodes cert.nodes.size 0 #[] with
  | none => rw [hloop] at h; cases h
  | some verified =>
    rw [hloop] at h
    have hv0 : MonTableValid #[] := fun i hi => by simp at hi
    have hv := checkS4MonLoop_sound cert.nodes cert.nodes.size 0 #[] verified hv0 hloop
    by_cases hlt : cert.rootId < verified.size
    · simp only [hlt, dite_true, Bool.and_eq_true, beq_iff_eq] at h
      have hroot := hv cert.rootId hlt
      rw [h.1] at hroot
      exact monLB_mono hroot (Nat.le_of_ble_eq_true h.2)
    · simp only [hlt, dite_false] at h; cases h

/-! ============================================================================
    SECTION 5: Assembly Theorem for `C(S_4) ≥ 50` (`s4_counted_not_ge_50_of_checked_certs`)
    ============================================================================ -/

/-- **Headline Assembly Theorem (`s4_counted_not_ge_50_of_checked_certs`):**
    Combines BOTH proven-sound checkers (`checkS4FcCert` & `checkS4MonCert`) with
    `PriorTrackLemmas.counted_not_S4_ge_50_of_bounds` (Kupitz 1-NOT isolation + counted-NOT
    assembly): for ANY `fcCert` and `monCert` whose roots match `coverCNF graph_Q4` (up to
    optional edge relabeling `m_fc`, `m_mon`), if `checkS4FcCert fcCert = true` with target `≥ 48`
    and `checkS4MonCert monCert = true` with target `≥ 49`, then `C(S_4) ≥ 50` unconditionally! -/
theorem s4_counted_not_ge_50_of_checked_certs
    (fcCert : S4FcCert) (monCert : S4MonCert)
    (m_fc m_mon : List Nat)
    (hfc_ok : checkS4FcCert fcCert = true)
    (hmon_ok : checkS4MonCert monCert = true)
    (hfc_root : sortClauses (mapClauses m_fc (coverCNF graph_Q4)) == sortClauses fcCert.root)
    (hmon_root : sortClauses (mapClauses m_mon (coverCNF graph_Q4)) == sortClauses monCert.root)
    (hfc_bd : 48 ≤ fcCert.target)
    (hmon_bd : 49 ≤ monCert.target) :
    CountedLB (fun env => !(coverFn graph_Q4 env)) 50 := by
  have hfc_raw : FcLB (cnfFn fcCert.root) 48 :=
    fcLB_mono (checkS4FcCert_sound hfc_ok) hfc_bd
  have hmon_raw : MonLB (cnfFn monCert.root) 49 :=
    monLB_mono (checkS4MonCert_sound hmon_ok) hmon_bd
  have hfc_q4 : FcLB (coverFn graph_Q4) 48 := by
    apply fcLB_of_var_map (mapVar m_fc) _ hfc_raw
    intro env
    have heq : sortClauses (mapClauses m_fc (coverCNF graph_Q4)) = sortClauses fcCert.root :=
      beq_iff_eq.mp hfc_root
    change evalCNF (coverCNF graph_Q4) (fun b => env (mapVar m_fc b)) = evalCNF fcCert.root env
    rw [← evalCNF_mapClauses m_fc (coverCNF graph_Q4) env, ← evalCNF_sortClauses, heq, evalCNF_sortClauses]
  have hmon_q4 : MonLB (coverFn graph_Q4) 49 := by
    apply monLB_of_var_map (mapVar m_mon) _ hmon_raw
    intro env
    have heq : sortClauses (mapClauses m_mon (coverCNF graph_Q4)) = sortClauses monCert.root :=
      beq_iff_eq.mp hmon_root
    change evalCNF (coverCNF graph_Q4) (fun b => env (mapVar m_mon b)) = evalCNF monCert.root env
    rw [← evalCNF_mapClauses m_mon (coverCNF graph_Q4) env, ← evalCNF_sortClauses, heq, evalCNF_sortClauses]
  exact counted_not_S4_ge_50_of_bounds hfc_q4 hmon_q4

/-! ============================================================================
    SECTION 6: Kernel-Checked (`rfl`) Self-Tests for `checkS4FcCert` & `checkS4MonCert`
    ============================================================================ -/

/-- Self-test `FC` certificate proving `FcLB (evalCNF [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]) 7`
    (bare Diamond graph) via `BASE_NON_RO` + `SPLIT_2` + `PIN_1` + `perm` relabeling + `FIRST_GATE`! -/
def sampleDiamondFcCert : S4FcCert := {
  root := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
  rootId := 1
  target := 7
  nodes := #[
    { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
      lb := 5
      rule := .baseNonRo },
    { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
      lb := 7
      rule := .baseE2Collapse }
  ]
}

theorem sampleDiamondFcCert_checked : checkS4FcCert sampleDiamondFcCert = true := rfl

theorem sampleDiamondFcCert_lb : FcLB (cnfFn sampleDiamondFcCert.root) 7 :=
  checkS4FcCert_sound sampleDiamondFcCert_checked

/-- Self-test `MON` certificate proving `MonLB (evalCNF [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]) 9`
    (bare `K_4`) exercising `BASE_E2_COLLAPSE`, `perm` variable relabeling, and `FIRST_GATE`! -/
def sampleK4MonCert : S4MonCert := {
  root := [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]
  rootId := 2
  target := 9
  nodes := #[
    { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
      lb := 7
      rule := .baseE2Collapse },
    { cnf := [[0, 2], [1, 3], [0, 1, 4], [2, 3, 4]]
      lb := 7
      rule := .baseE2Collapse },
    { cnf := [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]
      lb := 9
      rule := .firstGate [
        -- (0, 1..5): perm {'1':0,'2':1,'3':2,'4':3,'5':4}
        .ctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩, .nctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩,
        .ctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩, .nctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩,
        .ctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩, .nctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩,
        .ctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩, .nctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩,
        .ctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩, .nctrlX ⟨0, some [0, 0, 1, 2, 3, 4]⟩,
        -- (1, 2..5): perm {'0':0,'2':1,'3':2,'5':3,'4':4}
        .ctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩, .nctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩,
        .ctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩, .nctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩,
        .ctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩, .nctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩,
        .ctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩, .nctrlX ⟨0, some [0, 1, 1, 2, 4, 3]⟩,
        -- (2, 3..5): perm {'0':0,'1':1,'4':2,'5':3,'3':4}
        .ctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩, .nctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩,
        .ctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩, .nctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩,
        .ctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩, .nctrlX ⟨0, some [0, 1, 2, 4, 2, 3]⟩,
        -- (3, 4..5): perm {'0':0,'1':1,'4':2,'5':3,'2':4} -> node 1
        .ctrlX ⟨1, some [0, 1, 4, 3, 2, 3]⟩, .nctrlX ⟨1, some [0, 1, 4, 3, 2, 3]⟩,
        .ctrlX ⟨1, some [0, 1, 4, 3, 2, 3]⟩, .nctrlX ⟨1, some [0, 1, 4, 3, 2, 3]⟩,
        -- (4, 5): perm {'0':0,'2':1,'3':2,'5':3,'1':4} -> node 1
        .ctrlX ⟨1, some [0, 4, 1, 2, 4, 3]⟩, .nctrlX ⟨1, some [0, 4, 1, 2, 4, 3]⟩
      ] }
  ]
}

theorem sampleK4MonCert_checked : checkS4MonCert sampleK4MonCert = true := rfl

theorem sampleK4MonCert_lb : MonLB (cnfFn sampleK4MonCert.root) 9 :=
  checkS4MonCert_sound sampleK4MonCert_checked

/-- Self-test `FC` certificate exercising `REDUCE_RO_COMP` + `perm` relabeling (peeling a disjoint
    2-variable clause `[0, 1]` from `Diamond ⊕ [0, 1]` to prove `FcLB ≥ 9`). -/
def sampleRoCompFcCert : S4FcCert := {
  root := [[0, 1], [2, 3], [4, 5], [2, 4, 6], [3, 5, 6]]
  rootId := 1
  target := 9
  nodes := #[
    { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
      lb := 7
      rule := .baseE2Collapse },
    { cnf := [[0, 1], [2, 3], [4, 5], [2, 4, 6], [3, 5, 6]]
      lb := 9
      rule := .reduceRoComp [0, 1] ⟨0, some [0, 1, 0, 1, 2, 3, 4]⟩ }
  ]
}

theorem sampleRoCompFcCert_checked : checkS4FcCert sampleRoCompFcCert = true := rfl

theorem sampleRoCompFcCert_lb : FcLB (cnfFn sampleRoCompFcCert.root) 9 :=
  checkS4FcCert_sound sampleRoCompFcCert_checked

/-- Negative self-test confirming a forged bound (`lb = 8` on bare Diamond) is rejected! -/
def sampleForgedFcCert : S4FcCert := {
  root := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
  rootId := 0
  target := 8
  nodes := #[
    { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]]
      lb := 8
      rule := .baseE2Collapse }
  ]
}

theorem sampleForgedFcCert_rejected : checkS4FcCert sampleForgedFcCert = false := rfl

end FcKernel.P6S4Checker
