/-
  FcKernel/CNF.lean
  Canonical monotone CNF representation (List (List Nat)), evaluation, restriction,
  normalization, exact read-once decision procedure `isReadOnceCNF`, and complete
  soundness proofs bridging CNF kernel operations directly to `FcKernel/Rules.lean`.
  Zero sorry, zero native_decide, zero extra axioms.
-/

import FcKernel.Rules

namespace FcKernel

abbrev Clause := List Nat
abbrev CNF := List Clause

/-! ### Pure-Lean List Helpers -/

theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons a r ih =>
    intro ys hnd hsub
    rw [List.nodup_cons] at hnd
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    let ys' := ys.erase a
    have hlen_er : ys'.length + 1 = ys.length := by
      have h1 : ys.length = ys'.length + 1 := by
        clear ih hnd hsub
        induction ys with
        | nil => simp at ha_in
        | cons b t iht =>
          rw [List.mem_cons] at ha_in
          by_cases hba : b = a
          · subst hba; simp [ys']
          · have hbeq : (b == a) = false := beq_false_of_ne hba
            have hat : a ∈ t := by rcases ha_in with h | h; exact (hba h.symm).elim; exact h
            have := iht hat
            simp [ys', hbeq] at this ⊢
            omega
      omega
    have hsub' : ∀ x ∈ r, x ∈ ys' := by
      intro x hxr
      have hxa : x ≠ a := fun e => hnd.1 (e ▸ hxr)
      have hx_in : x ∈ ys := hsub x (List.mem_cons_of_mem _ hxr)
      clear ih hnd hsub ha_in hlen_er hxr
      induction ys with
      | nil => simp at hx_in
      | cons b t iht =>
        rw [List.mem_cons] at hx_in
        by_cases hba : b = a
        · subst hba
          simp only [ys', List.erase, beq_self_eq_true]
          rcases hx_in with rfl | ht; exact (hxa rfl).elim; exact ht
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [ys', List.erase, hbeq, List.mem_cons]
          rcases hx_in with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr (iht ht)
    have hih := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-! ### Core Computable CNF Operations (Fast Kernel Reduction) -/

def evalClause (c : Clause) (env : Nat → Bool) : Bool :=
  c.any env

def evalCNF (f : CNF) (env : Nat → Bool) : Bool :=
  f.all (fun c => evalClause c env)

def clauseContains (c : Clause) (v : Nat) : Bool :=
  match c with
  | [] => false
  | x :: xs => if x == v then true else if v < x then false else clauseContains xs v

def clauseErase (c : Clause) (v : Nat) : Clause :=
  match c with
  | [] => []
  | x :: xs => if x == v then xs else if v < x then c else x :: clauseErase xs v

def clauseSubset (a b : Clause) : Bool :=
  match a, b with
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then clauseSubset xs ys
    else if y < x then clauseSubset (x :: xs) ys
    else false

def insertVar (v : Nat) : Clause → Clause
  | [] => [v]
  | x :: xs =>
    if v == x then x :: xs
    else if v < x then v :: x :: xs
    else x :: insertVar v xs

def mergeClause (a b : Clause) : Clause :=
  a.foldl (fun acc v => insertVar v acc) b

def clauseLt (a b : Clause) : Bool :=
  let la := a.length
  let lb := b.length
  if la != lb then la < lb
  else
    let rec lex : Clause → Clause → Bool
      | [], _ => false
      | _, [] => false
      | x :: xs, y :: ys => if x != y then x < y else lex xs ys
    lex a b

def insertClause (c : Clause) : CNF → CNF
  | [] => [c]
  | x :: xs =>
    if c == x then x :: xs
    else if clauseLt c x then c :: x :: xs
    else x :: insertClause c xs

def sortClauses (cs : CNF) : CNF :=
  cs.foldl (fun acc c => insertClause c acc) []

def filterSubsumed (cs : CNF) (kept : CNF) : CNF :=
  match cs with
  | [] => kept.reverse
  | c :: rest =>
    if kept.any (fun k => clauseSubset k c) then
      filterSubsumed rest kept
    else
      filterSubsumed rest (c :: kept)

def normalizeCNF (cs : CNF) : CNF :=
  if cs.any (fun c => c.isEmpty) then [[]]
  else filterSubsumed (sortClauses cs) []

def restrictCNF (f : CNF) (v : Nat) (val : Bool) : CNF :=
  if val then
    f.filter (fun c => !clauseContains c v)
  else
    normalizeCNF (f.map (fun c => clauseErase c v))

def essVars (f : CNF) : List Nat :=
  f.foldl (fun acc c => mergeClause c acc) []

def cnfDependsOn (f : CNF) (v : Nat) : Bool :=
  f.any (fun c => clauseContains c v)

def cnfNonConst (f : CNF) : Bool :=
  !f.isEmpty && f.all (fun c => !c.isEmpty)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x < y && isStrictlySorted (y :: rest)

def isIrredundantAux : CNF → CNF → Bool
  | [], _ => true
  | c :: rest, prev =>
    !(prev.any (fun k => clauseSubset k c)) &&
    !(rest.any (fun k => clauseSubset k c)) &&
    isIrredundantAux rest (c :: prev)

/-- Decidable check that `f` is a non-trivial normalized irredundant CNF (all clauses non-empty,
    strictly sorted, and no clause is a subset of another distinct clause). -/
def isNormCNF (f : CNF) : Bool :=
  f.all (fun c => !c.isEmpty && isStrictlySorted c) && isIrredundantAux f []

/-! ### Basic Semantic Correctness Lemmas for Sorted Clauses & Normalization -/

theorem isStrictlySorted_tail {x : Nat} {xs : List Nat}
    (h : isStrictlySorted (x :: xs) = true) : isStrictlySorted xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest =>
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    exact h.2

theorem isStrictlySorted_lt_mem {x : Nat} {xs : List Nat}
    (h : isStrictlySorted (x :: xs) = true) : ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons a rest ih =>
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hmem)

theorem isStrictlySorted_nodup {c : Clause} (h : isStrictlySorted c = true) : c.Nodup := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => Nat.lt_irrefl x (isStrictlySorted_lt_mem h x hmem),
            ih (isStrictlySorted_tail h)⟩

theorem clauseContains_iff_mem {c : Clause} (hs : isStrictlySorted c = true) (v : Nat) :
    clauseContains c v = true ↔ v ∈ c := by
  induction c with
  | nil => simp [clauseContains]
  | cons x xs ih =>
    simp only [clauseContains, List.mem_cons]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : v < x
      · simp only [hlt, ite_true, Bool.false_eq_true, false_iff]
        intro hmem
        rcases hmem with rfl | hrest
        · exact Nat.lt_irrefl v hlt
        · have := isStrictlySorted_lt_mem hs v hrest; omega
      · simp only [hlt, ite_false]
        rw [ih (isStrictlySorted_tail hs)]
        constructor
        · exact Or.inr
        · rintro (rfl | h); exact (hxv rfl).elim; exact h

theorem clauseErase_sorted {c : Clause} (hs : isStrictlySorted c = true) (v : Nat) :
    isStrictlySorted (clauseErase c v) = true := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [clauseErase]
    by_cases hxv : x = v
    · subst hxv; simp [isStrictlySorted_tail hs]
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : v < x
      · simp [hlt, hs]
      · simp only [hlt, ite_false]
        have htail := ih (isStrictlySorted_tail hs)
        have hmem_sub : ∀ y ∈ clauseErase xs v, y ∈ xs := by
          clear ih htail hlt hbeq hxv hs
          induction xs with
          | nil => intro y hy; simp [clauseErase] at hy
          | cons a rest ihr =>
            intro y hy
            simp only [clauseErase] at hy
            split at hy
            · exact List.mem_cons_of_mem a hy
            · split at hy
              · exact hy
              · rw [List.mem_cons] at hy ⊢
                rcases hy with rfl | h; exact Or.inl rfl; exact Or.inr (ihr y h)
        cases hce : clauseErase xs v with
        | nil => rfl
        | cons y rest =>
          rw [hce] at htail
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨isStrictlySorted_lt_mem hs y (hmem_sub y (by rw [hce]; exact List.mem_cons_self ..)), htail⟩

theorem mem_clauseErase_iff {c : Clause} (hs : isStrictlySorted c = true) (v y : Nat) :
    y ∈ clauseErase c v ↔ y ∈ c ∧ y ≠ v := by
  induction c with
  | nil => simp [clauseErase]
  | cons x xs ih =>
    simp only [clauseErase, List.mem_cons]
    by_cases hxv : x = v
    · subst hxv
      simp only [beq_self_eq_true, ite_true]
      constructor
      · intro hy
        exact ⟨Or.inr hy, Nat.ne_of_gt (isStrictlySorted_lt_mem hs y hy)⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact (hne rfl).elim
        · exact hy
    · have hbeq : (x == v) = false := beq_false_of_ne hxv
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : v < x
      · simp only [hlt, ite_true, List.mem_cons]
        constructor
        · rintro (rfl | hy)
          · exact ⟨Or.inl rfl, hxv⟩
          · exact ⟨Or.inr hy, by have := isStrictlySorted_lt_mem hs y hy; omega⟩
        · exact And.left
      · simp only [hlt, ite_false, List.mem_cons]
        rw [ih (isStrictlySorted_tail hs)]
        constructor
        · rintro (rfl | ⟨hy, hne⟩)
          · exact ⟨Or.inl rfl, hxv⟩
          · exact ⟨Or.inr hy, hne⟩
        · rintro ⟨rfl | hy, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hne⟩

theorem clauseSubset_iff {a b : Clause} (ha : isStrictlySorted a = true) (hb : isStrictlySorted b = true) :
    clauseSubset a b = true ↔ ∀ x ∈ a, x ∈ b := by
  induction a generalizing b with
  | nil => simp [clauseSubset]
  | cons x xs iha =>
    induction b with
    | nil =>
      simp only [clauseSubset, Bool.false_eq_true, false_iff]
      intro h; exact List.not_mem_nil (h x (List.mem_cons_self ..))
    | cons y ys ihb =>
      simp only [clauseSubset]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ite_true]
        rw [iha (isStrictlySorted_tail ha) (isStrictlySorted_tail hb)]
        constructor
        · intro h z hz
          rw [List.mem_cons] at hz ⊢
          rcases hz with rfl | hz'
          · exact Or.inl rfl
          · exact Or.inr (h z hz')
        · intro h z hz
          have hmem := h z (List.mem_cons_of_mem x hz)
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact (Nat.lt_irrefl z (isStrictlySorted_lt_mem ha z hz)).elim
          · exact hmem'
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ite_false]
        by_cases hyx : y < x
        · simp only [hyx, ite_true]
          rw [ihb (isStrictlySorted_tail hb)]
          constructor
          · intro h z hz; exact List.mem_cons_of_mem y (h z hz)
          · intro h z hz
            have hmem := h z hz
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · rw [List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact (Nat.lt_irrefl z hyx).elim
              · have := isStrictlySorted_lt_mem ha z hz'; omega
            · exact hmem'
        · simp only [hyx, ite_false, Bool.false_eq_true, false_iff]
          intro h
          have hxmem := h x (List.mem_cons_self ..)
          rw [List.mem_cons] at hxmem
          rcases hxmem with rfl | hx'
          · exact hxy rfl
          · have := isStrictlySorted_lt_mem hb x hx'; omega

theorem sorted_eq_of_subset {a b : Clause}
    (ha : isStrictlySorted a = true) (hb : isStrictlySorted b = true)
    (hab : ∀ x ∈ a, x ∈ b) (hba : ∀ x ∈ b, x ∈ a) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil (hba y (List.mem_cons_self ..))).elim
  | cons x xs ih =>
    cases b with
    | nil => exact (List.not_mem_nil (hab x (List.mem_cons_self ..))).elim
    | cons y ys =>
      have hxy : x = y := by
        have hx := hab x (List.mem_cons_self ..)
        have hy := hba y (List.mem_cons_self ..)
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx'
        · rfl
        · rcases hy with rfl | hy'
          · rfl
          · have h1 := isStrictlySorted_lt_mem hb x hx'
            have h2 := isStrictlySorted_lt_mem ha y hy'
            omega
      subst hxy
      congr 1
      apply ih (isStrictlySorted_tail ha) (isStrictlySorted_tail hb)
      · intro z hz
        have hmem := hab z (List.mem_cons_of_mem x hz)
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | h; exact (Nat.lt_irrefl z (isStrictlySorted_lt_mem ha z hz)).elim; exact h
      · intro z hz
        have hmem := hba z (List.mem_cons_of_mem x hz)
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | h; exact (Nat.lt_irrefl z (isStrictlySorted_lt_mem hb z hz)).elim; exact h

theorem insertVar_sorted {c : Clause} (hs : isStrictlySorted c = true) (v : Nat) :
    isStrictlySorted (insertVar v c) = true := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertVar]
    by_cases hvx : v = x
    · subst hvx; simp [hs]
    · have hbeq : (v == x) = false := beq_false_of_ne hvx
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : v < x
      · simp [hlt, isStrictlySorted, hs]
      · simp only [hlt, ite_false]
        have htail := ih (isStrictlySorted_tail hs)
        have hgt : x < v := by omega
        have hmem_ins : ∀ y ∈ insertVar v xs, y = v ∨ y ∈ xs := by
          clear ih htail hlt hbeq hvx hs hgt
          induction xs with
          | nil => intro y hy; simp [insertVar] at hy; exact Or.inl hy
          | cons a r ihr =>
            intro y hy; simp only [insertVar] at hy
            split at hy
            · exact Or.inr hy
            · split at hy
              · rw [List.mem_cons] at hy; rcases hy with rfl | h; exact Or.inl rfl; exact Or.inr h
              · rw [List.mem_cons] at hy
                rcases hy with rfl | h
                · exact Or.inr (List.mem_cons_self ..)
                · rcases ihr y h with rfl | h'; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ h')
        cases hi : insertVar v xs with
        | nil => rfl
        | cons y rest =>
          rw [hi] at htail
          simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, htail⟩
          rcases hmem_ins y (by rw [hi]; exact List.mem_cons_self ..) with rfl | hyxs
          · exact hgt
          · exact isStrictlySorted_lt_mem hs y hyxs

theorem mem_insertVar_iff (v : Nat) (c : Clause) (y : Nat) :
    y ∈ insertVar v c ↔ y = v ∨ y ∈ c := by
  induction c with
  | nil => simp [insertVar]
  | cons x xs ih =>
    simp only [insertVar]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hbeq : (v == x) = false := beq_false_of_ne hvx
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : v < x
      · simp [hlt]
      · simp only [hlt, ite_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem mergeClause_sorted {a b : Clause} (hb : isStrictlySorted b = true) :
    isStrictlySorted (mergeClause a b) = true := by
  unfold mergeClause
  induction a generalizing b with
  | nil => exact hb
  | cons v rest ih => exact ih (insertVar_sorted hb v)

theorem mem_mergeClause_iff (a b : Clause) (y : Nat) :
    y ∈ mergeClause a b ↔ y ∈ a ∨ y ∈ b := by
  unfold mergeClause
  induction a generalizing b with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, mem_insertVar_iff]
    constructor
    · rintro (hr | rfl | hb)
      · exact Or.inl (Or.inr hr)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hb
    · rintro ((rfl | hr) | hb)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hr
      · exact Or.inr (Or.inr hb)

theorem essVars_sorted (f : CNF) : isStrictlySorted (essVars f) = true := by
  unfold essVars
  suffices ∀ (acc : Clause), isStrictlySorted acc = true →
      isStrictlySorted (f.foldl (fun acc c => mergeClause c acc) acc) = true from
    this [] rfl
  induction f with
  | nil => intro acc h; exact h
  | cons c rest ih => intro acc h; exact ih (mergeClause c acc) (mergeClause_sorted h)

theorem essVars_nodup (f : CNF) : (essVars f).Nodup :=
  isStrictlySorted_nodup (essVars_sorted f)

theorem mem_essVars_iff (f : CNF) (v : Nat) :
    v ∈ essVars f ↔ ∃ c ∈ f, v ∈ c := by
  unfold essVars
  suffices ∀ (acc : Clause), v ∈ f.foldl (fun acc c => mergeClause c acc) acc ↔ v ∈ acc ∨ ∃ c ∈ f, v ∈ c by
    simpa using this []
  induction f with
  | nil => intro acc; simp
  | cons c rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_mergeClause_iff, List.mem_cons]
    constructor
    · rintro ((hvc | hva) | ⟨c', hc', hvc'⟩)
      · exact Or.inr ⟨c, Or.inl rfl, hvc⟩
      · exact Or.inl hva
      · exact Or.inr ⟨c', Or.inr hc', hvc'⟩
    · rintro (hva | ⟨c', rfl | hc', hvc'⟩)
      · exact Or.inl (Or.inr hva)
      · exact Or.inl (Or.inl hvc')
      · exact Or.inr ⟨c', hc', hvc'⟩

/-! ### Semantics of `evalCNF`, `normalizeCNF`, and `restrictCNF` -/

theorem evalClause_iff (c : Clause) (env : Nat → Bool) :
    evalClause c env = true ↔ ∃ v ∈ c, env v = true := by
  simp [evalClause, List.any_eq_true]

theorem evalCNF_iff (f : CNF) (env : Nat → Bool) :
    evalCNF f env = true ↔ ∀ c ∈ f, evalClause c env = true := by
  simp [evalCNF, List.all_eq_true]

theorem evalCNF_monotone (f : CNF) {e1 e2 : Nat → Bool}
    (hle : ∀ v, e1 v = true → e2 v = true) :
    evalCNF f e1 = true → evalCNF f e2 = true := by
  rw [evalCNF_iff, evalCNF_iff]
  intro h c hc
  have h1 := (evalClause_iff c e1).mp (h c hc)
  rw [evalClause_iff]
  rcases h1 with ⟨v, hvc, hv1⟩
  exact ⟨v, hvc, hle v hv1⟩

theorem evalClause_subset {a b : Clause} (hsub : ∀ v ∈ a, v ∈ b) (env : Nat → Bool) :
    evalClause a env = true → evalClause b env = true := by
  rw [evalClause_iff, evalClause_iff]
  rintro ⟨v, hva, hv⟩
  exact ⟨v, hsub v hva, hv⟩

theorem clauseSubset_imp_mem {a b : Clause} :
    clauseSubset a b = true → ∀ v ∈ a, v ∈ b := by
  induction a generalizing b with
  | nil => intro _ v hv; simp at hv
  | cons x xs iha =>
    induction b with
    | nil => intro h; simp [clauseSubset] at h
    | cons y ys ihb =>
      intro h v hv
      simp only [clauseSubset] at h
      split at h
      · next hxy =>
        have hxy' : x = y := beq_iff_eq.mp hxy
        rw [List.mem_cons] at hv ⊢
        rcases hv with rfl | hv'
        · exact Or.inl hxy'
        · exact Or.inr (iha h v hv')
      · split at h
        · exact List.mem_cons_of_mem y (ihb h v hv)
        · simp at h

theorem mem_insertClause_iff (c : Clause) (cs : CNF) (k : Clause) :
    k ∈ insertClause c cs ↔ k = c ∨ k ∈ cs := by
  induction cs with
  | nil => simp [insertClause]
  | cons x xs ih =>
    simp only [insertClause]
    by_cases hcx : c = x
    · subst hcx; simp
    · have hbeq : (c == x) = false := beq_false_of_ne hcx
      simp only [hbeq, Bool.false_eq_true, ite_false]
      by_cases hlt : clauseLt c x = true
      · simp [hlt]
      · have hltf : clauseLt c x = false := by cases h : clauseLt c x <;> simp_all
        simp only [hltf, Bool.false_eq_true, ite_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem mem_sortClauses_iff (cs : CNF) (k : Clause) :
    k ∈ sortClauses cs ↔ k ∈ cs := by
  unfold sortClauses
  suffices ∀ acc, k ∈ cs.foldl (fun acc c => insertClause c acc) acc ↔ k ∈ acc ∨ k ∈ cs by
    simpa using this []
  induction cs with
  | nil => intro acc; simp
  | cons c rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_insertClause_iff, List.mem_cons]
    constructor
    · rintro ((rfl | ha) | hr)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inr hr)
    · rintro (ha | rfl | hr)
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr

theorem evalCNF_filterSubsumed (cs kept : CNF) (env : Nat → Bool) :
    evalCNF (filterSubsumed cs kept) env = (evalCNF cs env && evalCNF kept env) := by
  induction cs generalizing kept with
  | nil =>
    simp only [filterSubsumed, evalCNF, List.all_nil, Bool.true_and]
    rw [List.all_reverse]
  | cons c rest ih =>
    simp only [filterSubsumed]
    by_cases hsub : kept.any (fun k => clauseSubset k c) = true
    · simp only [hsub, ite_true]
      rw [ih kept]
      rw [List.any_eq_true] at hsub
      rcases hsub with ⟨k, hk_mem, hk_sub⟩
      cases hkept : evalCNF kept env
      · simp
      · have hkc : evalClause k env = true := (evalCNF_iff kept env).mp hkept k hk_mem
        have hcc : evalClause c env = true := evalClause_subset (clauseSubset_imp_mem hk_sub) env hkc
        simp [evalCNF, hcc]
    · have hsubf : kept.any (fun k => clauseSubset k c) = false := by cases h : kept.any (fun k => clauseSubset k c) <;> simp_all
      simp only [hsubf, Bool.false_eq_true, ite_false]
      rw [ih (c :: kept)]
      simp only [evalCNF, List.all_cons]
      cases evalClause c env <;> cases (rest.all fun c => evalClause c env) <;> cases (kept.all fun c => evalClause c env) <;> rfl

theorem evalCNF_normalizeCNF (cs : CNF) (env : Nat → Bool) :
    evalCNF (normalizeCNF cs) env = evalCNF cs env := by
  unfold normalizeCNF
  by_cases hemp : cs.any (fun c => c.isEmpty) = true
  · simp only [hemp, ite_true]
    rw [List.any_eq_true] at hemp
    rcases hemp with ⟨c, hc_mem, hc_emp⟩
    have hnil : c = [] := List.isEmpty_iff.mp hc_emp
    subst hnil
    have hfalse : evalCNF cs env = false := by
      cases h : evalCNF cs env
      · rfl
      · have := (evalCNF_iff cs env).mp h [] hc_mem; simp [evalClause] at this
    rw [hfalse]; rfl
  · have hempf : cs.any (fun c => c.isEmpty) = false := by cases h : cs.any (fun c => c.isEmpty) <;> simp_all
    simp only [hempf, Bool.false_eq_true, ite_false]
    rw [evalCNF_filterSubsumed]
    simp only [evalCNF, List.all_nil, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem_sortClauses_iff]

theorem evalCNF_restrictCNF {f : CNF} (hsorted : ∀ c ∈ f, isStrictlySorted c = true)
    (v : Nat) (val : Bool) (env : Nat → Bool) :
    evalCNF (restrictCNF f v val) env = restrictFn (evalCNF f) v val env := by
  unfold restrictCNF restrictFn
  cases val
  · simp only [Bool.false_eq_true, ite_false, evalCNF_normalizeCNF]
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    constructor
    · intro h c hc
      have hce := h (clauseErase c v) (List.mem_map_of_mem hc)
      rw [evalClause_iff] at hce ⊢
      rcases hce with ⟨y, hy_ce, hy_ev⟩
      rw [mem_clauseErase_iff (hsorted c hc) v y] at hy_ce
      exact ⟨y, hy_ce.1, by rw [update_other env hy_ce.2]; exact hy_ev⟩
    · intro h c' hc'
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hcc := h c hc
      rw [evalClause_iff] at hcc ⊢
      rcases hcc with ⟨y, hyc, hy_ev⟩
      have hyv : y ≠ v := by
        intro heq; subst heq; simp [update_same] at hy_ev
      rw [update_other env hyv] at hy_ev
      exact ⟨y, (mem_clauseErase_iff (hsorted c hc) v y).mpr ⟨hyc, hyv⟩, hy_ev⟩
  · simp only [ite_true]
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    constructor
    · intro h c hc
      by_cases hv : v ∈ c
      · rw [evalClause_iff]; exact ⟨v, hv, update_same env v true⟩
      · have hfilt : c ∈ f.filter (fun c => !clauseContains c v) := by
          rw [List.mem_filter]
          refine ⟨hc, ?_⟩
          cases hcc : clauseContains c v
          · rfl
          · exact (hv ((clauseContains_iff_mem (hsorted c hc) v).mp hcc)).elim
        have hce := h c hfilt
        rw [evalClause_iff] at hce ⊢
        rcases hce with ⟨y, hyc, hy_ev⟩
        have hyv : y ≠ v := fun heq => hv (heq ▸ hyc)
        exact ⟨y, hyc, by rw [update_other env hyv]; exact hy_ev⟩
    · intro h c hc
      rw [List.mem_filter] at hc
      rcases hc with ⟨hcf, hnotv⟩
      have hv_notin : v ∉ c := by
        intro hv
        have := (clauseContains_iff_mem (hsorted c hcf) v).mpr hv
        simp [this] at hnotv
      have hcc := h c hcf
      rw [evalClause_iff] at hcc ⊢
      rcases hcc with ⟨y, hyc, hy_ev⟩
      have hyv : y ≠ v := fun heq => hv_notin (heq ▸ hyc)
      rw [update_other env hyv] at hy_ev
      exact ⟨y, hyc, hy_ev⟩

/-! ### Normalized CNF Properties (`NonConst` and `DependsOn ↔ v ∈ essVars`) -/

theorem cnfNonConst_sound {f : CNF} (h : cnfNonConst f = true) : NonConst (evalCNF f) := by
  simp only [cnfNonConst, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have h1 : evalCNF f (fun _ => true) = true := by
    rw [evalCNF_iff]
    intro c hc
    have hne : c ≠ [] := by
      have := h.2 c hc
      cases c with | nil => simp at this | cons _ _ => simp
    cases c with
    | nil => exact (hne rfl).elim
    | cons v _ => rw [evalClause_iff]; exact ⟨v, List.mem_cons_self .., rfl⟩
  have h0 : evalCNF f (fun _ => false) = false := by
    cases hf : f with
    | nil => simp [hf] at h
    | cons c rest =>
      have hc0 : evalClause c (fun _ => false) = false := by
        cases hcc : evalClause c (fun _ => false)
        · rfl
        · rcases (evalClause_iff c _).mp hcc with ⟨_, _, hv⟩; simp at hv
      simp [evalCNF, hc0]
  rw [h0, h1]; simp

theorem isNormCNF_clauses {f : CNF} (hn : isNormCNF f = true) :
    ∀ c ∈ f, c ≠ [] ∧ isStrictlySorted c = true := by
  simp only [isNormCNF, Bool.and_eq_true, List.all_eq_true] at hn
  intro c hc
  have h1 := hn.1 c hc
  simp only [Bool.not_eq_true'] at h1
  exact ⟨by cases c with | nil => simp at h1 | cons _ _ => simp, h1.2⟩

theorem isIrredundantAux_sound : ∀ (cs prev : CNF),
    isIrredundantAux cs prev = true →
    (∀ c ∈ cs, isStrictlySorted c = true) →
    (∀ c ∈ prev, isStrictlySorted c = true) →
    (∀ c ∈ cs, ∀ k ∈ prev, ¬ (∀ v ∈ k, v ∈ c)) ∧
    (∀ c ∈ cs, ∀ k ∈ cs, k ≠ c → ¬ (∀ v ∈ k, v ∈ c)) := by
  intro cs
  induction cs with
  | nil => intro prev _ _ _; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons c rest ih =>
    intro prev hirr hcs hprev
    simp only [isIrredundantAux, Bool.and_eq_true, Bool.not_eq_true'] at hirr
    rcases hirr with ⟨⟨hnp, hnr⟩, hrest⟩
    have hc_s : isStrictlySorted c = true := hcs c (List.mem_cons_self ..)
    have hrest_s : ∀ k ∈ rest, isStrictlySorted k = true := fun k hk => hcs k (List.mem_cons_of_mem _ hk)
    have hprev'_s : ∀ k ∈ c :: prev, isStrictlySorted k = true := by
      intro k hk; rw [List.mem_cons] at hk; rcases hk with rfl | hk'; exact hc_s; exact hprev k hk'
    have ⟨h_rp, h_rr⟩ := ih (c :: prev) hrest hrest_s hprev'_s
    constructor
    · intro a ha k hk hsub
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · have htrue : clauseSubset k a = true := (clauseSubset_iff (hprev k hk) hc_s).mpr hsub
        have hany : prev.any (fun k => clauseSubset k a) = true := List.any_eq_true.mpr ⟨k, hk, htrue⟩
        simp_all
      · exact h_rp a ha' k (List.mem_cons_of_mem c hk) hsub
    · intro a ha k hk hne hsub
      rw [List.mem_cons] at ha hk
      rcases ha with rfl | ha' <;> rcases hk with rfl | hk'
      · exact hne rfl
      · have htrue : clauseSubset k a = true := (clauseSubset_iff (hrest_s k hk') hc_s).mpr hsub
        have hany : rest.any (fun k => clauseSubset k a) = true := List.any_eq_true.mpr ⟨k, hk', htrue⟩
        simp_all
      · exact h_rp a ha' k (List.mem_cons_self ..) hsub
      · exact h_rr a ha' k hk' hne hsub

theorem isNormCNF_irredundant {f : CNF} (hn : isNormCNF f = true) :
    ∀ c ∈ f, ∀ k ∈ f, k ≠ c → ¬ (∀ v ∈ k, v ∈ c) := by
  have h1 := (Bool.and_eq_true _ _).mp hn |>.2
  have hcs : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  exact (isIrredundantAux_sound f [] h1 hcs (fun _ h => by simp at h)).2

/-- For any normalized CNF `f`, `DependsOn (evalCNF f) v ↔ v ∈ essVars f`! -/
theorem isNormCNF_dependsOn_iff {f : CNF} (hn : isNormCNF f = true) (v : Nat) :
    DependsOn (evalCNF f) v ↔ v ∈ essVars f := by
  rw [mem_essVars_iff]
  constructor
  · rintro ⟨env, hne⟩
    apply Classical.byContradiction
    intro hno
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    have hcl : ∀ c ∈ f, evalClause c (update env v false) = evalClause c (update env v true) := by
      intro c hc
      have hnv : v ∉ c := fun hv => hno ⟨c, hc, hv⟩
      apply Bool.eq_iff_iff.mpr
      rw [evalClause_iff, evalClause_iff]
      constructor
      · rintro ⟨y, hyc, hyv⟩
        have hyne : y ≠ v := fun e => hnv (e ▸ hyc)
        rw [update_other env hyne] at hyv
        exact ⟨y, hyc, by rw [update_other env hyne]; exact hyv⟩
      · rintro ⟨y, hyc, hyv⟩
        have hyne : y ≠ v := fun e => hnv (e ▸ hyc)
        rw [update_other env hyne] at hyv
        exact ⟨y, hyc, by rw [update_other env hyne]; exact hyv⟩
    constructor
    · intro h c hc; rw [← hcl c hc]; exact h c hc
    · intro h c hc; rw [hcl c hc]; exact h c hc
  · rintro ⟨c, hc_mem, hv_mem⟩
    have hc_s := (isNormCNF_clauses hn c hc_mem).2
    let env : Nat → Bool := fun z => !clauseContains c z
    refine ⟨env, ?_⟩
    have hfalse : evalCNF f (update env v false) = false := by
      cases h : evalCNF f (update env v false)
      · rfl
      · exfalso
        have hce := (evalCNF_iff f _).mp h c hc_mem
        rcases (evalClause_iff c _).mp hce with ⟨y, hyc, hyv⟩
        by_cases hyv' : y = v
        · subst hyv'; simp [update_same] at hyv
        · rw [update_other env hyv'] at hyv
          have hcc := (clauseContains_iff_mem hc_s y).mpr hyc
          simp [env, hcc] at hyv
    have htrue : evalCNF f (update env v true) = true := by
      rw [evalCNF_iff]
      intro k hk_mem
      rw [evalClause_iff]
      by_cases hkc : k = c
      · subst hkc; exact ⟨v, hv_mem, update_same env v true⟩
      · have hnot_sub := isNormCNF_irredundant hn c hc_mem k hk_mem hkc
        have hex : ∃ w ∈ k, w ∉ c :=
          Classical.byContradiction fun hno => hnot_sub fun w hwk =>
            Classical.byContradiction fun hwnc => hno ⟨w, hwk, hwnc⟩
        rcases hex with ⟨w, hwk, hwnc⟩
        have hwv : w ≠ v := fun e => hwnc (e ▸ hv_mem)
        have hcc : clauseContains c w = false := by
          cases h : clauseContains c w
          · rfl
          · exact (hwnc ((clauseContains_iff_mem hc_s w).mp h)).elim
        exact ⟨w, hwk, by rw [update_other env hwv]; simp [env, hcc]⟩
    rw [hfalse, htrue]; simp

theorem cnfDependsOn_iff_mem_essVars {f : CNF} (hsorted : ∀ c ∈ f, isStrictlySorted c = true) (v : Nat) :
    cnfDependsOn f v = true ↔ v ∈ essVars f := by
  rw [mem_essVars_iff]
  simp only [cnfDependsOn, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hcc⟩; exact ⟨c, hc, (clauseContains_iff_mem (hsorted c hc) v).mp hcc⟩
  · rintro ⟨c, hc, hv⟩; exact ⟨c, hc, (clauseContains_iff_mem (hsorted c hc) v).mpr hv⟩

/-! ### Exact Read-Once Decision Procedure `isReadOnceCNF` & Complete Soundness Proof -/

/-- BFS reachability in a graph over `vars` given adjacency predicate `edge`. -/
def bfsLoop (vars : List Nat) (edge : Nat → Nat → Bool) : Nat → List Nat → List Nat → List Nat
  | 0, vis, _ => vis
  | _ + 1, vis, [] => vis
  | fuel + 1, vis, u :: q =>
    let nbrs := vars.filter (fun w => w != u && !vis.contains w && edge u w)
    bfsLoop vars edge fuel (nbrs ++ vis) (q ++ nbrs)

def cooccur (f : CNF) (u w : Nat) : Bool :=
  f.any (fun c => clauseContains c u && clauseContains c w)

def clauseFilter (c : Clause) (keep : List Nat) : Clause :=
  c.filter (fun v => keep.contains v)

def dedupClauses : CNF → CNF
  | [] => []
  | c :: rest =>
    let r := dedupClauses rest
    if r.contains c then r else c :: r

/-- Computable read-once test matching `verify_fc_kernel.py` (`is_read_once`) verbatim! -/
def isReadOnceAux : Nat → CNF → Bool
  | 0, _ => true
  | fuel + 1, f =>
    let vars := essVars f
    if vars.length ≤ 1 then true
    else
      match vars with
      | [] => true
      | v0 :: _ =>
        let vis := bfsLoop vars (cooccur f) vars.length [v0] [v0]
        if vis.length < vars.length then
          let cA := f.filter (fun c => c.any (fun v => vis.contains v))
          let cB := f.filter (fun c => !c.any (fun v => vis.contains v))
          isReadOnceAux fuel cA && isReadOnceAux fuel cB
        else
          let cvis := bfsLoop vars (fun u w => !cooccur f u w) vars.length [v0] [v0]
          if cvis.length == vars.length then false
          else
            let rest := vars.filter (fun v => !cvis.contains v)
            let ok := f.all (fun c => !(clauseFilter c cvis).isEmpty && !(clauseFilter c rest).isEmpty)
            if !ok then false
            else
              let cA := dedupClauses (f.map (fun c => clauseFilter c cvis))
              let cB := dedupClauses (f.map (fun c => clauseFilter c rest))
              if cA.length * cB.length != f.length then false
              else isReadOnceAux fuel cA && isReadOnceAux fuel cB

def isReadOnceCNF (f : CNF) : Bool :=
  isReadOnceAux (essVars f).length f

/-! #### Soundness Proof: `IsNormalized f → f ≠ [] → IsReadOnce (evalCNF f) (essVars f) → isReadOnceCNF f = true` -/

/-- Monotone (positive-literal-only) read-once formula tree. -/
inductive MonRO where
  | var (x : Nat)
  | and (l r : MonRO)
  | or  (l r : MonRO)
deriving DecidableEq, Repr

def MonRO.eval (env : Nat → Bool) : MonRO → Bool
  | .var x => env x
  | .and l r => l.eval env && r.eval env
  | .or  l r => l.eval env || r.eval env

def MonRO.vars : MonRO → List Nat
  | .var x => [x]
  | .and l r => l.vars ++ r.vars
  | .or  l r => l.vars ++ r.vars

/-- Negation-normal-form (signed-leaf) formula tree. -/
inductive NNF where
  | lit (x : Nat) (neg : Bool)
  | and (l r : NNF)
  | or  (l r : NNF)

def NNF.eval (env : Nat → Bool) : NNF → Bool
  | .lit x neg => xor (env x) neg
  | .and l r => l.eval env && r.eval env
  | .or  l r => l.eval env || r.eval env

def NNF.vars : NNF → List Nat
  | .lit x _ => [x]
  | .and l r => l.vars ++ r.vars
  | .or  l r => l.vars ++ r.vars

def DMFormula.toNNF : DMFormula Nat → Bool → NNF
  | .var x b, flip => .lit x (xor b flip)
  | .op .and l r b, flip =>
    if xor b flip then .or (l.toNNF true) (r.toNNF true)
    else .and (l.toNNF false) (r.toNNF false)
  | .op .or l r b, flip =>
    if xor b flip then .and (l.toNNF true) (r.toNNF true)
    else .or (l.toNNF false) (r.toNNF false)

theorem DMFormula.toNNF_eval (T : DMFormula Nat) (flip : Bool) (env : Nat → Bool) :
    (T.toNNF flip).eval env = xor (T.eval env) flip := by
  induction T generalizing flip with
  | var x b =>
    simp only [DMFormula.toNNF, NNF.eval, DMFormula.eval]
    cases env x <;> cases b <;> cases flip <;> rfl
  | op g l r b ihl ihr =>
    cases g <;> simp only [DMFormula.toNNF, DMFormula.eval, GateOp.eval]
    · cases h : xor b flip
      · simp only [Bool.false_eq_true, ite_false, NNF.eval, ihl false, ihr false, Bool.xor_false]
        cases l.eval env <;> cases r.eval env <;> cases b <;> cases flip <;> simp_all
      · simp only [ite_true, NNF.eval, ihl true, ihr true]
        cases l.eval env <;> cases r.eval env <;> cases b <;> cases flip <;> simp_all
    · cases h : xor b flip
      · simp only [Bool.false_eq_true, ite_false, NNF.eval, ihl false, ihr false, Bool.xor_false]
        cases l.eval env <;> cases r.eval env <;> cases b <;> cases flip <;> simp_all
      · simp only [ite_true, NNF.eval, ihl true, ihr true]
        cases l.eval env <;> cases r.eval env <;> cases b <;> cases flip <;> simp_all

theorem DMFormula.toNNF_vars (T : DMFormula Nat) (flip : Bool) :
    (T.toNNF flip).vars = T.vars := by
  induction T generalizing flip with
  | var x b => rfl
  | op g l r b ihl ihr =>
    cases g <;> simp only [DMFormula.toNNF, DMFormula.vars] <;> split <;> simp [NNF.vars, ihl, ihr]

def NNF.hasNeg : NNF → Prop
  | .lit _ neg => neg = true
  | .and l r => l.hasNeg ∨ r.hasNeg
  | .or  l r => l.hasNeg ∨ r.hasNeg

def NNF.toMonRO : NNF → MonRO
  | .lit x _ => .var x
  | .and l r => .and l.toMonRO r.toMonRO
  | .or  l r => .or  l.toMonRO r.toMonRO

theorem NNF.toMonRO_eval {S : NNF} (hpos : ¬ S.hasNeg) (env : Nat → Bool) :
    S.toMonRO.eval env = S.eval env := by
  induction S with
  | lit x neg =>
    have hf : neg = false := by cases neg; rfl; exact (hpos rfl).elim
    simp [NNF.toMonRO, MonRO.eval, NNF.eval, hf]
  | and l r ihl ihr =>
    simp [NNF.toMonRO, MonRO.eval, NNF.eval, ihl (fun h => hpos (Or.inl h)), ihr (fun h => hpos (Or.inr h))]
  | or l r ihl ihr =>
    simp [NNF.toMonRO, MonRO.eval, NNF.eval, ihl (fun h => hpos (Or.inl h)), ihr (fun h => hpos (Or.inr h))]

theorem NNF.toMonRO_vars (S : NNF) : S.toMonRO.vars = S.vars := by
  induction S with
  | lit _ _ => rfl
  | and l r ihl ihr => simp [NNF.toMonRO, MonRO.vars, NNF.vars, ihl, ihr]
  | or l r ihl ihr => simp [NNF.toMonRO, MonRO.vars, NNF.vars, ihl, ihr]

/-- If `x` does not occur in `S.vars`, `S.eval` ignores `x`. -/
theorem NNF.eval_indep {S : NNF} {x : Nat} (h : x ∉ S.vars) (env : Nat → Bool) (b : Bool) :
    S.eval (update env x b) = S.eval env := by
  induction S with
  | lit y neg =>
    have hyx : y ≠ x := fun e => h (by simp [NNF.vars, e])
    simp [NNF.eval, update_other env hyx]
  | and l r ihl ihr =>
    simp only [NNF.vars, List.mem_append, not_or] at h
    simp [NNF.eval, ihl h.1, ihr h.2]
  | or l r ihl ihr =>
    simp only [NNF.vars, List.mem_append, not_or] at h
    simp [NNF.eval, ihl h.1, ihr h.2]

/-- If `S.vars.Nodup` and `S` has a negated leaf `.lit x true`, then `S` is antitone in `x`! -/
theorem NNF.antitone_of_neg {S : NNF} (hnd : S.vars.Nodup) (hneg : S.hasNeg) :
    ∃ x ∈ S.vars, ∀ env, S.eval (update env x true) = true → S.eval (update env x false) = true := by
  induction S with
  | lit x neg =>
    have ht : neg = true := hneg
    refine ⟨x, List.mem_cons_self .., fun env h => ?_⟩
    simp [NNF.eval, ht, update_same] at h
  | and l r ihl ihr =>
    simp only [NNF.vars, List.nodup_append] at hnd
    rcases hneg with hl | hr
    · rcases ihl hnd.1 hl with ⟨x, hxl, hant⟩
      have hxr : x ∉ r.vars := fun h => hnd.2.2 x hxl x h rfl
      refine ⟨x, List.mem_append_left _ hxl, fun env h => ?_⟩
      simp only [NNF.eval, Bool.and_eq_true] at h ⊢
      rw [NNF.eval_indep hxr env true] at h
      rw [NNF.eval_indep hxr env false]
      exact ⟨hant env h.1, h.2⟩
    · rcases ihr hnd.2.1 hr with ⟨x, hxr, hant⟩
      have hxl : x ∉ l.vars := fun h => hnd.2.2 x h x hxr rfl
      refine ⟨x, List.mem_append_right _ hxr, fun env h => ?_⟩
      simp only [NNF.eval, Bool.and_eq_true] at h ⊢
      rw [NNF.eval_indep hxl env true] at h
      rw [NNF.eval_indep hxl env false]
      exact ⟨h.1, hant env h.2⟩
  | or l r ihl ihr =>
    simp only [NNF.vars, List.nodup_append] at hnd
    rcases hneg with hl | hr
    · rcases ihl hnd.1 hl with ⟨x, hxl, hant⟩
      have hxr : x ∉ r.vars := fun h => hnd.2.2 x hxl x h rfl
      refine ⟨x, List.mem_append_left _ hxl, fun env h => ?_⟩
      simp only [NNF.eval, Bool.or_eq_true] at h ⊢
      rw [NNF.eval_indep hxr env true] at h
      rw [NNF.eval_indep hxr env false]
      rcases h with h1 | h2
      · exact Or.inl (hant env h1)
      · exact Or.inr h2
    · rcases ihr hnd.2.1 hr with ⟨x, hxr, hant⟩
      have hxl : x ∉ l.vars := fun h => hnd.2.2 x h x hxr rfl
      refine ⟨x, List.mem_append_right _ hxr, fun env h => ?_⟩
      simp only [NNF.eval, Bool.or_eq_true] at h ⊢
      rw [NNF.eval_indep hxl env true] at h
      rw [NNF.eval_indep hxl env false]
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hant env h2)

theorem monRO_of_isReadOnce {f : CNF} (hn : isNormCNF f = true)
    (hro : IsReadOnce (evalCNF f) (essVars f)) :
    ∃ M : MonRO, (∀ env, M.eval env = evalCNF f env) ∧ M.vars.Nodup ∧
      (∀ x, x ∈ M.vars ↔ x ∈ essVars f) := by
  rcases hro with ⟨T, hTev, hTnd, hTsub⟩
  let S := T.toNNF false
  have hSev : ∀ env, S.eval env = evalCNF f env := fun env => by
    rw [DMFormula.toNNF_eval, Bool.xor_false, hTev env]
  have hSnd : S.vars.Nodup := by rw [DMFormula.toNNF_vars]; exact hTnd
  have hSsub : ∀ x ∈ S.vars, x ∈ essVars f := by rw [DMFormula.toNNF_vars]; exact hTsub
  have hno_neg : ¬ S.hasNeg := by
    intro hneg
    rcases NNF.antitone_of_neg hSnd hneg with ⟨x, hxS, hant⟩
    have hdep : DependsOn (evalCNF f) x := (isNormCNF_dependsOn_iff hn x).mpr (hSsub x hxS)
    rcases hdep with ⟨env, hne⟩
    have hmon : evalCNF f (update env x false) = true → evalCNF f (update env x true) = true :=
      evalCNF_monotone f (fun z hz => by
        by_cases hzx : z = x
        · subst hzx; exact update_same env z true
        · rw [update_other env hzx] at hz ⊢; exact hz)
    have hant' : evalCNF f (update env x true) = true → evalCNF f (update env x false) = true := by
      rw [← hSev, ← hSev]; exact hant env
    cases h0 : evalCNF f (update env x false) <;> cases h1 : evalCNF f (update env x true)
    · exact hne (by rw [h0, h1])
    · have := hant' h1; simp_all
    · have := hmon h0; simp_all
    · exact hne (by rw [h0, h1])
  refine ⟨S.toMonRO, fun env => by rw [NNF.toMonRO_eval hno_neg, hSev],
          by rw [NNF.toMonRO_vars]; exact hSnd, fun x => ?_⟩
  rw [NNF.toMonRO_vars]
  constructor
  · exact hSsub x
  · intro hx
    apply Classical.byContradiction
    intro hnx
    have hdep : DependsOn (evalCNF f) x := (isNormCNF_dependsOn_iff hn x).mpr hx
    rcases hdep with ⟨env, hne⟩
    rw [← hSev, ← hSev, NNF.eval_indep hnx env false, NNF.eval_indep hnx env true] at hne
    exact hne rfl

/-! #### Prime Implicates of `MonRO` and Uniqueness of Irredundant Monotone CNFs -/

def MonRO.clauses : MonRO → CNF
  | .var x => [[x]]
  | .and l r => l.clauses ++ r.clauses
  | .or  l r => l.clauses.flatMap (fun c1 => r.clauses.map (fun c2 => mergeClause c1 c2))

theorem MonRO.clauses_eval (M : MonRO) (env : Nat → Bool) :
    evalCNF M.clauses env = M.eval env := by
  induction M with
  | var x => simp [MonRO.clauses, evalCNF, evalClause, MonRO.eval]
  | and l r ihl ihr =>
    simp only [MonRO.clauses, MonRO.eval, evalCNF, List.all_append]
    rw [← evalCNF, ← evalCNF, ihl, ihr]
  | or l r ihl ihr =>
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, MonRO.eval, Bool.or_eq_true, ← ihl, ← ihr, evalCNF_iff, evalCNF_iff]
    constructor
    · intro h
      by_cases hl : ∀ c1 ∈ l.clauses, evalClause c1 env = true
      · exact Or.inl hl
      · right
        have hex : ∃ c1 ∈ l.clauses, evalClause c1 env = false :=
          Classical.byContradiction fun hno => hl fun c1 hc1 =>
            Classical.byContradiction fun hne => hno ⟨c1, hc1, by cases hv : evalClause c1 env <;> simp_all⟩
        rcases hex with ⟨c1, hc1, hc1f⟩
        intro c2 hc2
        have hm := h (mergeClause c1 c2) (List.mem_flatMap.mpr ⟨c1, hc1, List.mem_map_of_mem hc2⟩)
        rw [evalClause_iff] at hm ⊢
        rcases hm with ⟨v, hvm, hv⟩
        rw [mem_mergeClause_iff] at hvm
        rcases hvm with hv1 | hv2
        · have : evalClause c1 env = true := (evalClause_iff c1 env).mpr ⟨v, hv1, hv⟩
          simp_all
        · exact ⟨v, hv2, hv⟩
    · intro h c hc
      rcases List.mem_flatMap.mp hc with ⟨c1, hc1, hc2m⟩
      rcases List.mem_map.mp hc2m with ⟨c2, hc2, rfl⟩
      rcases h with hl | hr
      · exact evalClause_subset (fun v hv => (mem_mergeClause_iff c1 c2 v).mpr (Or.inl hv)) env (hl c1 hc1)
      · exact evalClause_subset (fun v hv => (mem_mergeClause_iff c1 c2 v).mpr (Or.inr hv)) env (hr c2 hc2)

theorem MonRO.clauses_props (M : MonRO) (hnd : M.vars.Nodup) :
    (M.clauses ≠ []) ∧
    (∀ c ∈ M.clauses, c ≠ [] ∧ isStrictlySorted c = true ∧ ∀ v ∈ c, v ∈ M.vars) ∧
    (∀ v ∈ M.vars, ∃ c ∈ M.clauses, v ∈ c) ∧
    (∀ c1 ∈ M.clauses, ∀ c2 ∈ M.clauses, (∀ v ∈ c1, v ∈ c2) → c1 = c2) := by
  induction M with
  | var x =>
    refine ⟨by simp [MonRO.clauses], ?_, ?_, ?_⟩
    · intro c hc; simp [MonRO.clauses] at hc; subst hc; simp [isStrictlySorted, MonRO.vars]
    · intro v hv; simp [MonRO.vars] at hv; subst hv; exact ⟨[v], by simp [MonRO.clauses], List.mem_cons_self ..⟩
    · intro c1 h1 c2 h2 _; simp [MonRO.clauses] at h1 h2; rw [h1, h2]
  | and l r ihl ihr =>
    simp only [MonRO.vars, List.nodup_append] at hnd
    have ⟨hlne, hlp, hlv, hlirr⟩ := ihl hnd.1
    have ⟨hrne, hrp, hrv, hrirr⟩ := ihr hnd.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [MonRO.clauses]; intro h; exact hlne (List.append_eq_nil_iff.mp h).1
    · intro c hc
      simp only [MonRO.clauses, List.mem_append] at hc
      rcases hc with h | h
      · have ⟨h1, h2, h3⟩ := hlp c h
        exact ⟨h1, h2, fun v hv => List.mem_append_left _ (h3 v hv)⟩
      · have ⟨h1, h2, h3⟩ := hrp c h
        exact ⟨h1, h2, fun v hv => List.mem_append_right _ (h3 v hv)⟩
    · intro v hv
      simp only [MonRO.vars, List.mem_append] at hv
      rcases hv with h | h
      · rcases hlv v h with ⟨c, hc, hvc⟩; exact ⟨c, List.mem_append_left _ hc, hvc⟩
      · rcases hrv v h with ⟨c, hc, hvc⟩; exact ⟨c, List.mem_append_right _ hc, hvc⟩
    · intro c1 h1 c2 h2 hsub
      simp only [MonRO.clauses, List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hlirr c1 h1 c2 h2 hsub
      · exfalso
        have ⟨hne, _, hvars1⟩ := hlp c1 h1
        have ⟨_, _, hvars2⟩ := hrp c2 h2
        cases hc1 : c1 with
        | nil => exact hne hc1
        | cons v _ =>
          have hv1 : v ∈ l.vars := hvars1 v (by rw [hc1]; exact List.mem_cons_self ..)
          have hv2 : v ∈ r.vars := hvars2 v (hsub v (by rw [hc1]; exact List.mem_cons_self ..))
          exact hnd.2.2 v hv1 v hv2 rfl
      · exfalso
        have ⟨hne, _, hvars1⟩ := hrp c1 h1
        have ⟨_, _, hvars2⟩ := hlp c2 h2
        cases hc1 : c1 with
        | nil => exact hne hc1
        | cons v _ =>
          have hv1 : v ∈ r.vars := hvars1 v (by rw [hc1]; exact List.mem_cons_self ..)
          have hv2 : v ∈ l.vars := hvars2 v (hsub v (by rw [hc1]; exact List.mem_cons_self ..))
          exact hnd.2.2 v hv2 v hv1 rfl
      · exact hrirr c1 h1 c2 h2 hsub
  | or l r ihl ihr =>
    simp only [MonRO.vars, List.nodup_append] at hnd
    have ⟨hlne, hlp, hlv, hlirr⟩ := ihl hnd.1
    have ⟨hrne, hrp, hrv, hrirr⟩ := ihr hnd.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hlc : l.clauses with
      | nil => exact (hlne hlc).elim
      | cons c1 _ =>
        cases hrc : r.clauses with
        | nil => exact (hrne hrc).elim
        | cons c2 _ =>
          simp [MonRO.clauses, hlc, hrc]
    · intro c hc
      rcases List.mem_flatMap.mp hc with ⟨c1, hc1, hm⟩
      rcases List.mem_map.mp hm with ⟨c2, hc2, rfl⟩
      have ⟨hne1, hs1, hv1⟩ := hlp c1 hc1
      have ⟨hne2, hs2, hv2⟩ := hrp c2 hc2
      refine ⟨?_, mergeClause_sorted hs2, fun v hv => ?_⟩
      · intro hemp
        cases h1 : c1 with
        | nil => exact hne1 h1
        | cons v _ =>
          have hmem : v ∈ mergeClause c1 c2 := (mem_mergeClause_iff c1 c2 v).mpr (Or.inl (by rw [h1]; exact List.mem_cons_self ..))
          rw [hemp] at hmem; simp at hmem
      · rw [mem_mergeClause_iff] at hv
        rcases hv with h | h
        · exact List.mem_append_left _ (hv1 v h)
        · exact List.mem_append_right _ (hv2 v h)
    · intro v hv
      simp only [MonRO.vars, List.mem_append] at hv
      rcases hv with h | h
      · rcases hlv v h with ⟨c1, hc1, hvc1⟩
        cases hrc : r.clauses with
        | nil => exact (hrne hrc).elim
        | cons c2 _ =>
          refine ⟨mergeClause c1 c2, List.mem_flatMap.mpr ⟨c1, hc1, List.mem_map_of_mem (by rw [hrc]; exact List.mem_cons_self ..)⟩,
                  (mem_mergeClause_iff c1 c2 v).mpr (Or.inl hvc1)⟩
      · rcases hrv v h with ⟨c2, hc2, hvc2⟩
        cases hlc : l.clauses with
        | nil => exact (hlne hlc).elim
        | cons c1 _ =>
          refine ⟨mergeClause c1 c2, List.mem_flatMap.mpr ⟨c1, by rw [hlc]; exact List.mem_cons_self .., List.mem_map_of_mem hc2⟩,
                  (mem_mergeClause_iff c1 c2 v).mpr (Or.inr hvc2)⟩
    · intro ca ha cb hb hsub
      rcases List.mem_flatMap.mp ha with ⟨a1, ha1, hma⟩
      rcases List.mem_map.mp hma with ⟨a2, ha2, rfl⟩
      rcases List.mem_flatMap.mp hb with ⟨b1, hb1, hmb⟩
      rcases List.mem_map.mp hmb with ⟨b2, hb2, rfl⟩
      have h1sub : ∀ v ∈ a1, v ∈ b1 := by
        intro v hv
        have hm := hsub v ((mem_mergeClause_iff a1 a2 v).mpr (Or.inl hv))
        rw [mem_mergeClause_iff] at hm
        rcases hm with h | h
        · exact h
        · exact (hnd.2.2 v ((hlp a1 ha1).2.2 v hv) v ((hrp b2 hb2).2.2 v h) rfl).elim
      have h2sub : ∀ v ∈ a2, v ∈ b2 := by
        intro v hv
        have hm := hsub v ((mem_mergeClause_iff a1 a2 v).mpr (Or.inr hv))
        rw [mem_mergeClause_iff] at hm
        rcases hm with h | h
        · exact (hnd.2.2 v ((hlp b1 hb1).2.2 v h) v ((hrp a2 ha2).2.2 v hv) rfl).elim
        · exact h
      rw [hlirr a1 ha1 b1 hb1 h1sub, hrirr a2 ha2 b2 hb2 h2sub]

/-- **Uniqueness of Irredundant Monotone CNFs:** two semantically equivalent irredundant CNFs
    with strictly sorted non-empty clauses have the EXACT same set of clauses! -/
theorem irredundant_cnf_same_clauses {f1 f2 : CNF}
    (hs1 : ∀ c ∈ f1, isStrictlySorted c = true)
    (hs2 : ∀ c ∈ f2, isStrictlySorted c = true)
    (hirr1 : ∀ c1 ∈ f1, ∀ c2 ∈ f1, (∀ v ∈ c1, v ∈ c2) → c1 = c2)
    (hirr2 : ∀ c1 ∈ f2, ∀ c2 ∈ f2, (∀ v ∈ c1, v ∈ c2) → c1 = c2)
    (heq : ∀ env, evalCNF f1 env = evalCNF f2 env) :
    ∀ c, c ∈ f1 ↔ c ∈ f2 := by
  have hdir : ∀ (g1 g2 : CNF),
      (∀ c ∈ g1, isStrictlySorted c = true) →
      (∀ c ∈ g2, isStrictlySorted c = true) →
      (∀ c1 ∈ g1, ∀ c2 ∈ g1, (∀ v ∈ c1, v ∈ c2) → c1 = c2) →
      (∀ env, evalCNF g1 env = evalCNF g2 env) →
      ∀ c ∈ g1, c ∈ g2 := by
    intro g1 g2 hgs1 hgs2 hgirr1 hgeq c hc
    let env : Nat → Bool := fun z => !clauseContains c z
    have h1f : evalCNF g1 env = false := by
      cases h : evalCNF g1 env
      · rfl
      · exfalso
        have hce := (evalCNF_iff g1 env).mp h c hc
        rcases (evalClause_iff c env).mp hce with ⟨v, hvc, hv⟩
        simp [env, (clauseContains_iff_mem (hgs1 c hc) v).mpr hvc] at hv
    have h2f : evalCNF g2 env = false := by rw [← hgeq env, h1f]
    have hex2 : ∃ k ∈ g2, evalClause k env = false :=
      Classical.byContradiction fun hno => by
        have ht : evalCNF g2 env = true := (evalCNF_iff g2 env).mpr fun k hk =>
          Classical.byContradiction fun hne => hno ⟨k, hk, by cases hv : evalClause k env <;> simp_all⟩
        simp_all
    rcases hex2 with ⟨k, hk2, hkf⟩
    have hkc : ∀ v ∈ k, v ∈ c := by
      intro v hvk
      apply Classical.byContradiction
      intro hvnc
      have hcc : clauseContains c v = false := by
        cases h : clauseContains c v
        · rfl
        · exact (hvnc ((clauseContains_iff_mem (hgs1 c hc) v).mp h)).elim
      have hkt : evalClause k env = true := (evalClause_iff k env).mpr ⟨v, hvk, by simp [env, hcc]⟩
      simp_all
    -- Symmetrically, find `c' ∈ g1` with `c' ⊆ k`!
    let envk : Nat → Bool := fun z => !clauseContains k z
    have h2kf : evalCNF g2 envk = false := by
      cases h : evalCNF g2 envk
      · rfl
      · exfalso
        have hce := (evalCNF_iff g2 envk).mp h k hk2
        rcases (evalClause_iff k envk).mp hce with ⟨v, hvk, hv⟩
        simp [envk, (clauseContains_iff_mem (hgs2 k hk2) v).mpr hvk] at hv
    have h1kf : evalCNF g1 envk = false := by rw [hgeq envk, h2kf]
    have hex1 : ∃ c' ∈ g1, evalClause c' envk = false :=
      Classical.byContradiction fun hno => by
        have ht : evalCNF g1 envk = true := (evalCNF_iff g1 envk).mpr fun c' hc' =>
          Classical.byContradiction fun hne => hno ⟨c', hc', by cases hv : evalClause c' envk <;> simp_all⟩
        simp_all
    rcases hex1 with ⟨c', hc'1, hc'f⟩
    have hc'k : ∀ v ∈ c', v ∈ k := by
      intro v hvc'
      apply Classical.byContradiction
      intro hvnk
      have hcc : clauseContains k v = false := by
        cases h : clauseContains k v
        · rfl
        · exact (hvnk ((clauseContains_iff_mem (hgs2 k hk2) v).mp h)).elim
      have hct : evalClause c' envk = true := (evalClause_iff c' envk).mpr ⟨v, hvc', by simp [envk, hcc]⟩
      simp_all
    have heqc' : c' = c := hgirr1 c' hc'1 c hc (fun v hv => hkc v (hc'k v hv))
    subst heqc'
    have heqk : k = c' := sorted_eq_of_subset (hgs2 k hk2) (hgs1 c' hc) hkc hc'k
    subst heqk
    exact hk2
  intro c
  exact ⟨hdir f1 f2 hs1 hs2 hirr1 heq c, hdir f2 f1 hs2 hs1 hirr2 (fun env => (heq env).symm) c⟩

/-! #### BFS Graph-Connectivity Properties for `isReadOnceCNF` -/

theorem bfsLoop_subset {vars : List Nat} {edge : Nat → Nat → Bool} :
    ∀ fuel vis q, (∀ v ∈ vis, v ∈ vars) →
      (∀ v ∈ bfsLoop vars edge fuel vis q, v ∈ vars) ∧
      (∀ v ∈ vis, v ∈ bfsLoop vars edge fuel vis q) := by
  intro fuel
  induction fuel with
  | zero => intro vis q hv; exact ⟨hv, fun v h => h⟩
  | succ fuel ih =>
    intro vis q hv
    cases q with
    | nil => exact ⟨hv, fun v h => h⟩
    | cons u rest =>
      simp only [bfsLoop]
      let nbrs := vars.filter (fun w => w != u && !vis.contains w && edge u w)
      have hsub : ∀ v ∈ nbrs ++ vis, v ∈ vars := by
        intro v hmem
        rw [List.mem_append] at hmem
        rcases hmem with hn | hvis
        · exact (List.mem_filter.mp hn).1
        · exact hv v hvis
      have ⟨h1, h2⟩ := ih (nbrs ++ vis) (rest ++ nbrs) hsub
      exact ⟨h1, fun v h => h2 v (List.mem_append_right _ h)⟩

theorem bfsLoop_nodup {vars : List Nat} {edge : Nat → Nat → Bool} (hnd_vars : vars.Nodup) :
    ∀ fuel vis q, vis.Nodup → (bfsLoop vars edge fuel vis q).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro vis q h; exact h
  | succ fuel ih =>
    intro vis q h
    cases q with
    | nil => exact h
    | cons u rest =>
      simp only [bfsLoop]
      apply ih
      rw [List.nodup_append]
      refine ⟨nodup_filter _ hnd_vars, h, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hfilt := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
      have hc : vis.contains x = true := List.contains_iff_mem.mpr hy
      simp_all

/-- If no edge crosses out of `A ⊆ vars` (`∀ u ∈ A, ∀ w ∈ vars, edge u w = true → w ∈ A`)
    and `vis, q ⊆ A`, then `bfsLoop` stays inside `A`! -/
theorem bfsLoop_closed {vars : List Nat} {edge : Nat → Nat → Bool} {A : List Nat}
    (hclosed : ∀ u ∈ A, ∀ w ∈ vars, edge u w = true → w ∈ A) :
    ∀ fuel vis q, (∀ v ∈ vis, v ∈ A) → (∀ v ∈ q, v ∈ A) →
      ∀ v ∈ bfsLoop vars edge fuel vis q, v ∈ A := by
  intro fuel
  induction fuel with
  | zero => intro vis q hv _; exact hv
  | succ fuel ih =>
    intro vis q hv hq
    cases q with
    | nil => exact hv
    | cons u rest =>
      simp only [bfsLoop]
      have huA : u ∈ A := hq u (List.mem_cons_self ..)
      have hnbrs : ∀ w ∈ vars.filter (fun w => w != u && !vis.contains w && edge u w), w ∈ A := by
        intro w hw
        have ⟨hwv, hpred⟩ := List.mem_filter.mp hw
        simp only [Bool.and_eq_true] at hpred
        exact hclosed u huA w hwv hpred.2
      apply ih
      · intro v h; rw [List.mem_append] at h; rcases h with h | h; exact hnbrs v h; exact hv v h
      · intro v h; rw [List.mem_append] at h; rcases h with h | h
        · exact hq v (List.mem_cons_of_mem u h)
        · exact hnbrs v h

/-- After `fuel ≥ vars.length` steps starting from `[v0], [v0]` (when `vars.Nodup`, `v0 ∈ vars`),
    `vis = bfsLoop vars edge vars.length [v0] [v0]` is CLOSED under `edge`!
    Proof: At every step where `q` is non-empty, either `q` shrinks by 1 or `vis` grows by `≥ 1`
    with distinct elements of `vars`; more simply, every element popped from `q` adds ALL its
    unvisited neighbors to BOTH `vis` and `q`, so `|vis| + (number of popped elements) ≤ 2|vars|`,
    Wait: `q` starts with 1 element, and each new element added to `vis` is added to `q` ONCE,
    so total pushes to `q` = `|vis| ≤ vars.length`! Thus after `vars.length` pops, `q` MUST be `[]`!! -/
theorem bfsLoop_terminates_closed {vars : List Nat} {edge : Nat → Nat → Bool}
    (hnd : vars.Nodup) :
    ∀ fuel vis q,
      vis.Nodup → q.Nodup →
      (∀ v ∈ vis, v ∈ vars) →
      (∀ v ∈ q, v ∈ vis) →
      (∀ u ∈ vis, u ∉ q → ∀ w ∈ vars, edge u w = true → w ∈ vis) →
      vars.length - vis.length + q.length ≤ fuel →
      let res := bfsLoop vars edge fuel vis q
      ∀ u ∈ res, ∀ w ∈ vars, edge u w = true → w ∈ res := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis q hndv _ hsub hqv hcl hle
    have hq0 : q = [] := by
      have : vis.length ≤ vars.length := nodup_length_le_of_subset hndv hsub
      have : q.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    subst hq0
    dsimp only
    simp only [bfsLoop]
    intro u hu w hw he
    exact hcl u hu (by simp) w hw he
  | succ fuel ih =>
    intro vis q hndv hndq hsub hqv hcl hle
    cases q with
    | nil =>
      simp only [bfsLoop]
      intro u hu w hw he
      exact hcl u hu (by simp) w hw he
    | cons u rest =>
      simp only [bfsLoop]
      let nbrs := vars.filter (fun w => w != u && !vis.contains w && edge u w)
      have hnd_nbrs : nbrs.Nodup := nodup_filter _ hnd
      have hdisj : ∀ x ∈ nbrs, x ∉ vis := by
        intro x hx hxv
        have hpred := (List.mem_filter.mp hx).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
        have hc : vis.contains x = true := List.contains_iff_mem.mpr hxv
        simp_all
      have hnd_vis' : (nbrs ++ vis).Nodup :=
        List.nodup_append.mpr ⟨hnd_nbrs, hndv, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
      have hnd_q' : (rest ++ nbrs).Nodup := by
        rw [List.nodup_cons] at hndq
        exact List.nodup_append.mpr ⟨hndq.2, hnd_nbrs, fun x hx y hy hxy =>
          hdisj y hy (hxy ▸ hqv x (List.mem_cons_of_mem u hx))⟩
      have hsub' : ∀ v ∈ nbrs ++ vis, v ∈ vars := by
        intro v h; rw [List.mem_append] at h
        rcases h with h | h; exact (List.mem_filter.mp h).1; exact hsub v h
      have hqv' : ∀ v ∈ rest ++ nbrs, v ∈ nbrs ++ vis := by
        intro v h; rw [List.mem_append] at h ⊢
        rcases h with h | h; exact Or.inr (hqv v (List.mem_cons_of_mem u h)); exact Or.inl h
      have hcl' : ∀ a ∈ nbrs ++ vis, a ∉ rest ++ nbrs → ∀ w ∈ vars, edge a w = true → w ∈ nbrs ++ vis := by
        intro a ha hanot w hw he
        rw [List.mem_append] at ha
        have hanot_r : a ∉ rest := fun h => hanot (List.mem_append_left _ h)
        have hanot_n : a ∉ nbrs := fun h => hanot (List.mem_append_right _ h)
        have havis : a ∈ vis := by rcases ha with h | h; exact (hanot_n h).elim; exact h
        by_cases hau : a = u
        · subst hau
          by_cases hwu : w = a
          · subst hwu; exact List.mem_append_right _ havis
          · by_cases hwv : w ∈ vis
            · exact List.mem_append_right _ hwv
            · apply List.mem_append_left
              rw [List.mem_filter]
              have h1 : (w != a) = true := bne_iff_ne.mpr hwu
              have h2 : (!vis.contains w) = true := by
                cases hc : vis.contains w
                · rfl
                · exact (hwv (List.contains_iff_mem.mp hc)).elim
              simp only [hw, h1, h2, he, Bool.and_true, and_self]
        · have hanot_q : a ∉ u :: rest := by
            intro h; rw [List.mem_cons] at h; rcases h with h | h; exact hau h; exact hanot_r h
          exact List.mem_append_right _ (hcl a havis hanot_q w hw he)
      have hlen_sub : (nbrs ++ vis).length ≤ vars.length :=
        nodup_length_le_of_subset hnd_vis' hsub'
      have hle' : vars.length - (nbrs ++ vis).length + (rest ++ nbrs).length ≤ fuel := by
        simp only [List.length_append, List.length_cons] at hlen_sub hle ⊢
        omega
      exact ih (nbrs ++ vis) (rest ++ nbrs) hnd_vis' hnd_q' hsub' hqv' hcl' hle'

/-- Helper: if `vars.Nodup`, `v0 ∈ vars`, and `∀ u ∈ vars, ∀ w ∈ vars, u ≠ w → ...`
    Wait: for any graph `(vars, edge)` where `edge` is symmetric and `v0 ∈ vars`,
    if there is a path of length ≤ 2 from `v0` to every `w ∈ vars` (e.g. a complete bipartite
    spanning subgraph!), then `bfsLoop` visits ALL of `vars` (`vis.length = vars.length`)! -/
theorem bfsLoop_visits_all_of_bipartite {vars A B : List Nat} {edge : Nat → Nat → Bool}
    (hnd : vars.Nodup) {v0 : Nat} (hv0 : v0 ∈ vars)
    (hAB : ∀ v ∈ vars, v ∈ A ∨ v ∈ B)
    (hA_ne : ∃ a ∈ vars, a ∈ A) (hB_ne : ∃ b ∈ vars, b ∈ B)
    (hbip : ∀ a ∈ vars, a ∈ A → ∀ b ∈ vars, b ∈ B → edge a b = true ∧ edge b a = true) :
    (bfsLoop vars edge vars.length [v0] [v0]).length = vars.length := by
  let res := bfsLoop vars edge vars.length [v0] [v0]
  have hsub : ∀ v ∈ res, v ∈ vars :=
    (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact hv0)).1
  have hv0_res : v0 ∈ res :=
    (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact hv0)).2 v0 (List.mem_cons_self ..)
  have hnd_res : res.Nodup := bfsLoop_nodup hnd vars.length [v0] [v0] (nodup_singleton v0)
  have hcl : ∀ u ∈ res, ∀ w ∈ vars, edge u w = true → w ∈ res := by
    apply bfsLoop_terminates_closed hnd vars.length [v0] [v0] (nodup_singleton v0) (nodup_singleton v0)
      (fun v h => by simp at h; subst h; exact hv0) (fun v h => h) (fun u hu hnu => (hnu hu).elim)
    have hpos : 1 ≤ vars.length := by cases vars with | nil => simp at hv0 | cons _ _ => simp
    simp; omega
  have hall : ∀ v ∈ vars, v ∈ res := by
    intro v hv
    rcases hAB v0 hv0 with h0A | h0B
    · rcases hB_ne with ⟨b0, hb0v, hb0B⟩
      have hb0_res : b0 ∈ res := hcl v0 hv0_res b0 hb0v (hbip v0 hv0 h0A b0 hb0v hb0B).1
      rcases hAB v hv with hvA | hvB
      · exact hcl b0 hb0_res v hv (hbip v hv hvA b0 hb0v hb0B).2
      · exact hcl v0 hv0_res v hv (hbip v0 hv0 h0A v hv hvB).1
    · rcases hA_ne with ⟨a0, ha0v, ha0A⟩
      have ha0_res : a0 ∈ res := hcl v0 hv0_res a0 ha0v (hbip a0 ha0v ha0A v0 hv0 h0B).2
      rcases hAB v hv with hvA | hvB
      · exact hcl v0 hv0_res v hv (hbip v hv hvA v0 hv0 h0B).2
      · exact hcl a0 ha0_res v hv (hbip a0 ha0v ha0A v hv hvB).1
  have hle1 := nodup_length_le_of_subset hnd_res hsub
  have hle2 := nodup_length_le_of_subset hnd hall
  change res.length = vars.length
  omega

/-- Restricting a `MonRO` by setting all variables NOT satisfying `keep` to `true`
    returns either `none` (constant `true`) or `some M'`! -/
def MonRO.restrictKeep (keep : Nat → Bool) : MonRO → Option MonRO
  | .var x => if keep x then some (.var x) else none
  | .and l r =>
    match l.restrictKeep keep, r.restrictKeep keep with
    | none, mr => mr
    | ml, none => ml
    | some ml, some mr => some (.and ml mr)
  | .or l r =>
    match l.restrictKeep keep, r.restrictKeep keep with
    | some ml, some mr => some (.or ml mr)
    | _, _ => none

theorem MonRO.restrictKeep_eval (keep : Nat → Bool) (M : MonRO) (env : Nat → Bool) :
    (match M.restrictKeep keep with | none => true | some M' => M'.eval env) =
    M.eval (fun v => if keep v then env v else true) := by
  induction M with
  | var x =>
    simp only [MonRO.restrictKeep, MonRO.eval]
    cases keep x <;> rfl
  | and l r ihl ihr =>
    simp only [MonRO.restrictKeep, MonRO.eval, ← ihl, ← ihr]
    cases l.restrictKeep keep <;> cases r.restrictKeep keep <;> simp [MonRO.eval]
  | or l r ihl ihr =>
    simp only [MonRO.restrictKeep, MonRO.eval, ← ihl, ← ihr]
    cases l.restrictKeep keep <;> cases r.restrictKeep keep <;> simp [MonRO.eval]

theorem MonRO.restrictKeep_vars (keep : Nat → Bool) (M : MonRO) :
    match M.restrictKeep keep with
    | none => True
    | some M' => (∀ x ∈ M'.vars, x ∈ M.vars ∧ keep x = true) ∧ (M.vars.Nodup → M'.vars.Nodup) := by
  induction M with
  | var x =>
    simp only [MonRO.restrictKeep]
    cases hkx : keep x
    · trivial
    · refine ⟨fun y hy => ?_, fun h => h⟩
      simp only [MonRO.vars, List.mem_singleton] at hy; subst hy; exact ⟨List.mem_cons_self .., hkx⟩
  | and l r ihl ihr =>
    simp only [MonRO.restrictKeep]
    cases hl : l.restrictKeep keep <;> cases hr : r.restrictKeep keep <;> rw [hl] at ihl <;> rw [hr] at ihr
    · trivial
    · refine ⟨fun x hx => ⟨List.mem_append_right _ (ihr.1 x hx).1, (ihr.1 x hx).2⟩,
              fun hnd => ihr.2 (List.nodup_append.mp hnd).2.1⟩
    · refine ⟨fun x hx => ⟨List.mem_append_left _ (ihl.1 x hx).1, (ihl.1 x hx).2⟩,
              fun hnd => ihl.2 (List.nodup_append.mp hnd).1⟩
    · refine ⟨fun x hx => ?_, fun hnd => ?_⟩
      · simp only [MonRO.vars, List.mem_append] at hx
        rcases hx with h | h
        · exact ⟨List.mem_append_left _ (ihl.1 x h).1, (ihl.1 x h).2⟩
        · exact ⟨List.mem_append_right _ (ihr.1 x h).1, (ihr.1 x h).2⟩
      · simp only [MonRO.vars, List.nodup_append] at hnd ⊢
        exact ⟨ihl.2 hnd.1, ihr.2 hnd.2.1, fun x hxl y hyr hxy =>
          hnd.2.2 x (ihl.1 x hxl).1 y (ihr.1 y hyr).1 hxy⟩
  | or l r ihl ihr =>
    simp only [MonRO.restrictKeep]
    cases hl : l.restrictKeep keep <;> cases hr : r.restrictKeep keep <;> rw [hl] at ihl <;> rw [hr] at ihr
    · trivial
    · trivial
    · trivial
    · refine ⟨fun x hx => ?_, fun hnd => ?_⟩
      · simp only [MonRO.vars, List.mem_append] at hx
        rcases hx with h | h
        · exact ⟨List.mem_append_left _ (ihl.1 x h).1, (ihl.1 x h).2⟩
        · exact ⟨List.mem_append_right _ (ihr.1 x h).1, (ihr.1 x h).2⟩
      · simp only [MonRO.vars, List.nodup_append] at hnd ⊢
        exact ⟨ihl.2 hnd.1, ihr.2 hnd.2.1, fun x hxl y hyr hxy =>
          hnd.2.2 x (ihl.1 x hxl).1 y (ihr.1 y hyr).1 hxy⟩

/-- Helper: flatten top-level `OR` summands of a `MonRO`. -/
def MonRO.orSummands : MonRO → List MonRO
  | .or l r => l.orSummands ++ r.orSummands
  | M => [M]

def MonRO.joinOr : List MonRO → Option MonRO
  | [] => none
  | [m] => some m
  | m :: ms => match joinOr ms with | none => some m | some r => some (.or m r)

theorem MonRO.orSummands_not_or (M : MonRO) :
    ∀ S ∈ M.orSummands, ∀ l r, S ≠ .or l r := by
  induction M with
  | var _ => intro S h l r; simp [MonRO.orSummands] at h; subst h; simp
  | and _ _ => intro S h l r; simp [MonRO.orSummands] at h; subst h; simp
  | or a b iha ihb =>
    intro S h l r
    simp only [MonRO.orSummands, List.mem_append] at h
    rcases h with h | h; exact iha S h l r; exact ihb S h l r

theorem MonRO.orSummands_eval (M : MonRO) (env : Nat → Bool) :
    M.eval env = M.orSummands.any (fun S => S.eval env) := by
  induction M with
  | var x => simp [MonRO.orSummands, MonRO.eval]
  | and l r => simp [MonRO.orSummands, MonRO.eval]
  | or l r ihl ihr => simp [MonRO.orSummands, MonRO.eval, List.any_append, ihl, ihr]

theorem MonRO.orSummands_vars (M : MonRO) :
    M.vars = M.orSummands.flatMap MonRO.vars := by
  induction M with
  | var x => simp [MonRO.orSummands, MonRO.vars]
  | and l r => simp [MonRO.orSummands, MonRO.vars]
  | or l r ihl ihr => simp [MonRO.orSummands, MonRO.vars, List.flatMap_append, ihl, ihr]

theorem MonRO.joinOr_eval (ms : List MonRO) (env : Nat → Bool) :
    (match MonRO.joinOr ms with | none => false | some M => M.eval env) =
    ms.any (fun S => S.eval env) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases rest with
    | nil => simp [MonRO.joinOr]
    | cons m2 rest2 =>
      simp only [MonRO.joinOr]
      cases hj : MonRO.joinOr (m2 :: rest2) with
      | none =>
        rw [hj] at ih
        simp only [List.any_cons, Bool.false_eq, Bool.or_eq_false_iff] at ih
        -- Wait: `joinOr (m2 :: rest2)` is NEVER `none`!
        exfalso
        clear ih
        induction rest2 generalizing m2 with
        | nil => simp [MonRO.joinOr] at hj
        | cons m3 r3 ih3 =>
          simp only [MonRO.joinOr] at hj
          cases h' : MonRO.joinOr (m3 :: r3) <;> simp [h'] at hj
      | some R =>
        rw [hj] at ih
        simp [MonRO.eval, ih]

theorem MonRO.joinOr_some {m : MonRO} {ms : List MonRO} :
    ∃ M : MonRO, MonRO.joinOr (m :: ms) = some M ∧
      (∀ env, M.eval env = (m :: ms).any (fun S => S.eval env)) ∧
      M.vars = (m :: ms).flatMap MonRO.vars := by
  induction ms generalizing m with
  | nil => exact ⟨m, rfl, fun env => by simp, by simp⟩
  | cons m2 r2 ih =>
    rcases ih (m := m2) with ⟨R, hR, hRev, hRvars⟩
    refine ⟨.or m R, by simp [MonRO.joinOr, hR], fun env => ?_, ?_⟩
    · simp [MonRO.eval, hRev env]
    · simp [MonRO.vars, hRvars]

theorem isNormCNF_filter {f : CNF} (hn : isNormCNF f = true) (p : Clause → Bool) :
    isNormCNF (f.filter p) = true := by
  -- Use `isNormCNF` characterization!
  have hcl := isNormCNF_clauses hn
  have hirr := isNormCNF_irredundant hn
  simp only [isNormCNF, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun c hc => ?_, ?_⟩
  · have hcf := (List.mem_filter.mp hc).1
    have ⟨hne, hs⟩ := hcl c hcf
    have hne' : (!c.isEmpty) = true := by cases c with | nil => exact (hne rfl).elim | cons _ _ => rfl
    simp [hne', hs]
  · -- Prove `isIrredundantAux (f.filter p) prev = true` whenever `prev ⊆ f`, `prev` disjoint from `f.filter p`...
    -- Even simpler: prove `isIrredundantAux cs prev = true` whenever `cs ++ prev` is Nodup and irredundant!
    have hnd_f : f.Nodup := by
      -- Two equal clauses at different positions would violate `isIrredundantAux`!
      have haux : ∀ cs prev, isIrredundantAux cs prev = true → (∀ c ∈ cs, isStrictlySorted c = true) → cs.Nodup := by
        intro cs
        induction cs with
        | nil => intro _ _ _; simp
        | cons a r ihr =>
          intro prev hi hs
          simp only [isIrredundantAux, Bool.and_eq_true, Bool.not_eq_true'] at hi
          rw [List.nodup_cons]
          refine ⟨fun hmem => ?_, ihr (a :: prev) hi.2 (fun c hc => hs c (List.mem_cons_of_mem _ hc))⟩
          have hsub : clauseSubset a a = true := (clauseSubset_iff (hs a (List.mem_cons_self ..)) (hs a (List.mem_cons_self ..))).mpr (fun _ h => h)
          have hany : r.any (fun k => clauseSubset k a) = true := List.any_eq_true.mpr ⟨a, hmem, hsub⟩
          simp_all
      exact haux f [] ((Bool.and_eq_true _ _).mp hn).2 (fun c hc => (hcl c hc).2)
    have hnd_fp : (f.filter p).Nodup := nodup_filter p hnd_f
    have haux_build : ∀ cs prev,
        (∀ c ∈ cs, c ∈ f) → (∀ c ∈ prev, c ∈ f) →
        (cs ++ prev).Nodup → isIrredundantAux cs prev = true := by
      intro cs
      induction cs with
      | nil => intro _ _ _ _; rfl
      | cons a r ihr =>
        intro prev hcs hprev hnd
        rw [List.cons_append, List.nodup_cons] at hnd
        have hnot_r : a ∉ r := fun h => hnd.1 (List.mem_append_left _ h)
        have hnot_p : a ∉ prev := fun h => hnd.1 (List.mem_append_right _ h)
        have ha_f : a ∈ f := hcs a (List.mem_cons_self ..)
        have h1 : prev.any (fun k => clauseSubset k a) = false := by
          cases h : prev.any (fun k => clauseSubset k a)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨k, hkp, hksub⟩
            have hne : k ≠ a := fun e => hnot_p (e ▸ hkp)
            exact hirr a ha_f k (hprev k hkp) hne (clauseSubset_imp_mem hksub)
        have h2 : r.any (fun k => clauseSubset k a) = false := by
          cases h : r.any (fun k => clauseSubset k a)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨k, hkr, hksub⟩
            have hne : k ≠ a := fun e => hnot_r (e ▸ hkr)
            exact hirr a ha_f k (hcs k (List.mem_cons_of_mem _ hkr)) hne (clauseSubset_imp_mem hksub)
        have hnd' : (r ++ a :: prev).Nodup := by
          rw [List.nodup_append] at hnd ⊢
          have hnd_r : r.Nodup := hnd.2.1
          have hnd_p : prev.Nodup := hnd.2.2.1
          have hdisj := hnd.2.2.2
          refine ⟨hnd_r, List.nodup_cons.mpr ⟨hnot_p, hnd_p⟩, fun x hx y hy hxy => ?_⟩
          subst hxy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hyp
          · exact hnot_r hx
          · exact hdisj x hx x hyp rfl
        have h3 := ihr (a :: prev) (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
          (fun c hc => by rw [List.mem_cons] at hc; rcases hc with rfl | h; exact ha_f; exact hprev c h) hnd'
        simp [isIrredundantAux, h1, h2, h3]
    exact haux_build (f.filter p) [] (fun c hc => (List.mem_filter.mp hc).1)
      (fun _ h => by simp at h) (by simpa using hnd_fp)

theorem dedupClauses_mem_iff (cs : CNF) :
    ∀ c : Clause, c ∈ dedupClauses cs ↔ c ∈ cs := by
  induction cs with
  | nil => intro c; simp [dedupClauses]
  | cons a rest ih =>
    intro c
    simp only [dedupClauses]
    cases hc : (dedupClauses rest).contains a
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
    · simp only [ite_true, ih, List.mem_cons]
      have ha_in : a ∈ rest := (ih a).mp (List.contains_iff_mem.mp hc)
      constructor
      · exact Or.inr
      · rintro (rfl | h); exact ha_in; exact h

theorem dedupClauses_nodup (cs : CNF) : (dedupClauses cs).Nodup := by
  induction cs with
  | nil => simp [dedupClauses]
  | cons a rest ih =>
    simp only [dedupClauses]
    cases hc : (dedupClauses rest).contains a
    · simp only [Bool.false_eq_true, ite_false, List.nodup_cons]
      refine ⟨fun h => ?_, ih⟩
      have := List.contains_iff_mem.mpr h
      simp_all
    · simp only [ite_true]; exact ih

/-- Helper: build `isNormCNF` from non-empty sorted clauses + Nodup + irredundancy! -/
theorem isNormCNF_of_props {cs : CNF} (hnd : cs.Nodup)
    (hcl : ∀ c ∈ cs, c ≠ [] ∧ isStrictlySorted c = true)
    (hirr : ∀ c1 ∈ cs, ∀ c2 ∈ cs, (∀ v ∈ c1, v ∈ c2) → c1 = c2) :
    isNormCNF cs = true := by
  simp only [isNormCNF, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun c hc => ?_, ?_⟩
  · have ⟨hne, hs⟩ := hcl c hc
    have hne' : (!c.isEmpty) = true := by cases c with | nil => exact (hne rfl).elim | cons _ _ => rfl
    simp [hne', hs]
  · have haux : ∀ xs prev, (∀ c ∈ xs, c ∈ cs) → (∀ c ∈ prev, c ∈ cs) →
        (xs ++ prev).Nodup → isIrredundantAux xs prev = true := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons a r ihr =>
        intro prev hxs hprev hnd'
        rw [List.cons_append, List.nodup_cons] at hnd'
        have hnot_r : a ∉ r := fun h => hnd'.1 (List.mem_append_left _ h)
        have hnot_p : a ∉ prev := fun h => hnd'.1 (List.mem_append_right _ h)
        have ha : a ∈ cs := hxs a (List.mem_cons_self ..)
        have h1 : prev.any (fun k => clauseSubset k a) = false := by
          cases h : prev.any (fun k => clauseSubset k a)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨k, hkp, hksub⟩
            have heq := hirr k (hprev k hkp) a ha (clauseSubset_imp_mem hksub)
            exact hnot_p (heq ▸ hkp)
        have h2 : r.any (fun k => clauseSubset k a) = false := by
          cases h : r.any (fun k => clauseSubset k a)
          · rfl
          · exfalso
            rcases List.any_eq_true.mp h with ⟨k, hkr, hksub⟩
            have heq := hirr k (hxs k (List.mem_cons_of_mem _ hkr)) a ha (clauseSubset_imp_mem hksub)
            exact hnot_r (heq ▸ hkr)
        have hnd2 : (r ++ a :: prev).Nodup := by
          rw [List.nodup_append] at hnd' ⊢
          have hnd_r := hnd'.2.1
          have hnd_p := hnd'.2.2.1
          have hdisj := hnd'.2.2.2
          refine ⟨hnd_r, List.nodup_cons.mpr ⟨hnot_p, hnd_p⟩, fun x hx y hy hxy => ?_⟩
          subst hxy; rw [List.mem_cons] at hy
          rcases hy with rfl | hyp; exact hnot_r hx; exact hdisj x hx x hyp rfl
        have h3 := ihr (a :: prev) (fun c hc => hxs c (List.mem_cons_of_mem _ hc))
          (fun c hc => by rw [List.mem_cons] at hc; rcases hc with rfl | h; exact ha; exact hprev c h) hnd2
        simp [isIrredundantAux, h1, h2, h3]
    exact haux cs [] (fun _ h => h) (fun _ h => by simp at h) (by simpa using hnd)

/-- Length of a Nodup list equals length of any Nodup list with the same elements. -/
theorem nodup_length_eq {α : Type} [DecidableEq α] {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length := by
  have ha := nodup_length_le_of_subset h1 (fun x hx => (heq x).mp hx)
  have hb := nodup_length_le_of_subset h2 (fun x hx => (heq x).mpr hx)
  omega

/-- Cardinality of Cartesian product `A × B` (as merged clauses on disjoint variable sets). -/
theorem merged_product_length {A B : CNF} (hndA : A.Nodup) (hndB : B.Nodup)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ a, v ∉ b)
    (hsortedA : ∀ a ∈ A, isStrictlySorted a = true)
    (hsortedB : ∀ b ∈ B, isStrictlySorted b = true)
    {F : CNF} (hndF : F.Nodup)
    (hF : ∀ c, c ∈ F ↔ ∃ a ∈ A, ∃ b ∈ B, c = mergeClause a b) :
    A.length * B.length = F.length := by
  let P := A.flatMap (fun a => B.map (fun b => mergeClause a b))
  have hP_len : P.length = A.length * B.length := by
    clear hndA hndB hdisj hsortedA hsortedB F hndF hF
    induction A with
    | nil => simp [P]
    | cons a rest ih =>
      simp only [P, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have : (rest.flatMap (fun a => B.map (fun b => mergeClause a b))).length = rest.length * B.length := ih
      rw [this, Nat.add_mul, Nat.one_mul]; omega
  have hP_mem : ∀ c, c ∈ P ↔ c ∈ F := by
    intro c
    rw [hF]
    simp only [P, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have hP_nd : P.Nodup := by
    -- Injectivity of `(a, b) ↦ mergeClause a b` on disjoint sorted clauses!
    have hinj : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
        mergeClause a1 b1 = mergeClause a2 b2 → a1 = a2 ∧ b1 = b2 := by
      intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 hmeq
      have ha_eq : a1 = a2 := by
        apply sorted_eq_of_subset (hsortedA a1 ha1) (hsortedA a2 ha2)
        · intro v hv
          have h1 : v ∈ mergeClause a2 b2 := hmeq ▸ (mem_mergeClause_iff a1 b1 v).mpr (Or.inl hv)
          rw [mem_mergeClause_iff] at h1
          rcases h1 with h | h; exact h; exact (hdisj a1 ha1 b2 hb2 v hv h).elim
        · intro v hv
          have h1 : v ∈ mergeClause a1 b1 := hmeq.symm ▸ (mem_mergeClause_iff a2 b2 v).mpr (Or.inl hv)
          rw [mem_mergeClause_iff] at h1
          rcases h1 with h | h; exact h; exact (hdisj a2 ha2 b1 hb1 v hv h).elim
      have hb_eq : b1 = b2 := by
        apply sorted_eq_of_subset (hsortedB b1 hb1) (hsortedB b2 hb2)
        · intro v hv
          have h1 : v ∈ mergeClause a2 b2 := hmeq ▸ (mem_mergeClause_iff a1 b1 v).mpr (Or.inr hv)
          rw [mem_mergeClause_iff] at h1
          rcases h1 with h | h; exact (hdisj a2 ha2 b1 hb1 v h hv).elim; exact h
        · intro v hv
          have h1 : v ∈ mergeClause a1 b1 := hmeq.symm ▸ (mem_mergeClause_iff a2 b2 v).mpr (Or.inr hv)
          rw [mem_mergeClause_iff] at h1
          rcases h1 with h | h; exact (hdisj a1 ha1 b2 hb2 v h hv).elim; exact h
      exact ⟨ha_eq, hb_eq⟩
    clear hP_len hP_mem F hndF hF
    induction A with
    | nil => simp [P]
    | cons a rest ih =>
      rw [List.nodup_cons] at hndA
      simp only [P, List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hndA.2 (fun a' ha' => hdisj a' (List.mem_cons_of_mem _ ha'))
                   (fun a' ha' => hsortedA a' (List.mem_cons_of_mem _ ha'))
                   (fun a1 h1 a2 h2 => hinj a1 (List.mem_cons_of_mem _ h1) a2 (List.mem_cons_of_mem _ h2)),
              fun c1 hc1 c2 hc2 hce => ?_⟩
      · -- `(B.map (mergeClause a)).Nodup`
        clear ih
        have ha_mem : a ∈ a :: rest := List.mem_cons_self ..
        have hmap_nd : ∀ (bs : CNF), bs.Nodup → (∀ b ∈ bs, b ∈ B) → (bs.map (fun b => mergeClause a b)).Nodup := by
          intro bs
          induction bs with
          | nil => intro _ _; simp
          | cons b br ihb =>
            intro hndbs hsubbs
            rw [List.nodup_cons] at hndbs
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, ihb hndbs.2 (fun b' hb' => hsubbs b' (List.mem_cons_of_mem _ hb'))⟩
            rcases List.mem_map.mp hmem with ⟨b', hb'r, heq⟩
            have hb_eq := (hinj a ha_mem a ha_mem b' (hsubbs b' (List.mem_cons_of_mem _ hb'r))
                                b (hsubbs b (List.mem_cons_self ..)) heq).2
            exact hndbs.1 (hb_eq ▸ hb'r)
        exact hmap_nd B hndB (fun _ h => h)
      · subst hce
        rcases List.mem_map.mp hc1 with ⟨b1, hb1, rfl⟩
        rcases List.mem_flatMap.mp hc2 with ⟨a2, ha2, hm2⟩
        rcases List.mem_map.mp hm2 with ⟨b2, hb2, heq⟩
        have ha_eq := (hinj a2 (List.mem_cons_of_mem _ ha2) a (List.mem_cons_self ..) b2 hb2 b1 hb1 heq).1
        exact hndA.1 (ha_eq ▸ ha2)
  rw [← hP_len]
  exact nodup_length_eq hP_nd hndF hP_mem

theorem clauseFilter_sorted {c : Clause} (hs : isStrictlySorted c = true) (keep : List Nat) :
    isStrictlySorted (clauseFilter c keep) = true := by
  unfold clauseFilter
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    split
    · have htail := ih (isStrictlySorted_tail hs)
      cases hf : xs.filter (fun v => keep.contains v) with
      | nil => rfl
      | cons y rest =>
        rw [hf] at htail
        have hym : y ∈ xs := (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)).1
        simp [isStrictlySorted, isStrictlySorted_lt_mem hs y hym, htail]
    · exact ih (isStrictlySorted_tail hs)

theorem MonRO.vars_nonempty (M : MonRO) : 0 < M.vars.length := by
  induction M with
  | var _ => simp [MonRO.vars]
  | and _ _ ihl _ => simp [MonRO.vars]; omega
  | or _ _ ihl _ => simp [MonRO.vars]; omega

theorem clauseFilter_merge_left' {a b keep : List Nat}
    (ha : isStrictlySorted a = true) (hb : isStrictlySorted b = true)
    (ha_in : ∀ v ∈ a, v ∈ keep) (hb_out : ∀ v ∈ b, v ∉ keep) :
    clauseFilter (mergeClause a b) keep = a := by
  apply sorted_eq_of_subset (clauseFilter_sorted (mergeClause_sorted hb) keep) ha
  · intro v hv
    have ⟨hvm, hvk⟩ := List.mem_filter.mp hv
    rw [mem_mergeClause_iff] at hvm
    rcases hvm with h | h
    · exact h
    · exact (hb_out v h (List.contains_iff_mem.mp hvk)).elim
  · intro v hv
    rw [clauseFilter, List.mem_filter]
    exact ⟨(mem_mergeClause_iff a b v).mpr (Or.inl hv), List.contains_iff_mem.mpr (ha_in v hv)⟩

theorem clauseFilter_merge_right' {a b keep : List Nat}
    (hb : isStrictlySorted b = true)
    (ha_out : ∀ v ∈ a, v ∉ keep) (hb_in : ∀ v ∈ b, v ∈ keep) :
    clauseFilter (mergeClause a b) keep = b := by
  apply sorted_eq_of_subset (clauseFilter_sorted (mergeClause_sorted hb) keep) hb
  · intro v hv
    have ⟨hvm, hvk⟩ := List.mem_filter.mp hv
    rw [mem_mergeClause_iff] at hvm
    rcases hvm with h | h
    · exact (ha_out v h (List.contains_iff_mem.mp hvk)).elim
    · exact h
  · intro v hv
    rw [clauseFilter, List.mem_filter]
    exact ⟨(mem_mergeClause_iff a b v).mpr (Or.inr hv), List.contains_iff_mem.mpr (hb_in v hv)⟩

theorem isNormCNF_nodup {f : CNF} (hn : isNormCNF f = true) : f.Nodup := by
  have hcl := isNormCNF_clauses hn
  have haux : ∀ cs prev, isIrredundantAux cs prev = true → (∀ c ∈ cs, isStrictlySorted c = true) → cs.Nodup := by
    intro cs
    induction cs with
    | nil => intro _ _ _; simp
    | cons a r ihr =>
      intro prev hi hs
      simp only [isIrredundantAux, Bool.and_eq_true, Bool.not_eq_true'] at hi
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ihr (a :: prev) hi.2 (fun c hc => hs c (List.mem_cons_of_mem _ hc))⟩
      have hsub : clauseSubset a a = true := (clauseSubset_iff (hs a (List.mem_cons_self ..)) (hs a (List.mem_cons_self ..))).mpr (fun _ h => h)
      have hany : r.any (fun k => clauseSubset k a) = true := List.any_eq_true.mpr ⟨a, hmem, hsub⟩
      simp_all
  exact haux f [] ((Bool.and_eq_true _ _).mp hn).2 (fun c hc => (hcl c hc).2)

/-- Helper: partition a list of `MonRO` summands whose flattened vars are `Nodup` into
    the unique summand containing `v0` and the remaining summands. -/
theorem split_orSummands {ms : List MonRO} (hnd : (ms.flatMap MonRO.vars).Nodup)
    {v0 : Nat} (hv0 : v0 ∈ ms.flatMap MonRO.vars) :
    ∃ (S0 : MonRO) (others : List MonRO),
      S0 ∈ ms ∧ v0 ∈ S0.vars ∧
      (∀ S ∈ others, S ∈ ms) ∧
      (∀ env, ms.any (fun S => S.eval env) = (S0.eval env || others.any (fun S => S.eval env))) ∧
      (∀ x, x ∈ ms.flatMap MonRO.vars ↔ x ∈ S0.vars ∨ x ∈ others.flatMap MonRO.vars) ∧
      (S0.vars ++ others.flatMap MonRO.vars).Nodup ∧
      others.length + 1 = ms.length := by
  induction ms with
  | nil => simp at hv0
  | cons m rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    simp only [List.flatMap_cons, List.mem_append] at hv0
    rcases hv0 with hm | hrest
    · refine ⟨m, rest, List.mem_cons_self .., hm, fun S h => List.mem_cons_of_mem _ h,
              fun env => by simp, fun x => by simp, ?_, by simp⟩
      exact List.nodup_append.mpr hnd
    · rcases ih hnd.2.1 hrest with ⟨S0, others, hS0m, hv0S, hoth_sub, hev, hvars, hnd', hlen⟩
      refine ⟨S0, m :: others, List.mem_cons_of_mem _ hS0m, hv0S,
              fun S h => by rw [List.mem_cons] at h; rcases h with rfl | h'; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (hoth_sub S h'),
              fun env => ?_, fun x => ?_, ?_, by simp; omega⟩
      · simp only [List.any_cons, hev env]
        cases m.eval env <;> cases S0.eval env <;> cases others.any (fun S => S.eval env) <;> rfl
      · simp only [List.flatMap_cons, List.mem_append, hvars x]
        constructor
        · rintro (hm | hS | ho)
          · exact Or.inr (Or.inl hm)
          · exact Or.inl hS
          · exact Or.inr (Or.inr ho)
        · rintro (hS | hm | ho)
          · exact Or.inr (Or.inl hS)
          · exact Or.inl hm
          · exact Or.inr (Or.inr ho)
      · rw [List.nodup_append] at hnd'
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hnd'.1, List.nodup_append.mpr ⟨hnd.1, hnd'.2.1, fun x hxm y hyo hxy => ?_⟩,
                fun x hxS y hyMO hxy => ?_⟩
        · exact hnd.2.2 x hxm y ((hvars y).mpr (Or.inr hyo)) hxy
        · rw [List.mem_append] at hyMO
          rcases hyMO with hym | hyo
          · exact hnd.2.2 y hym x ((hvars x).mpr (Or.inl hxS)) hxy.symm
          · exact hnd'.2.2 x hxS y hyo hxy

/-- **Main Soundness Theorem for `isReadOnceAux`** (ZERO sorry!). -/
theorem isReadOnceAux_of_monRO :
    ∀ fuel (f : CNF) (M : MonRO),
      isNormCNF f = true →
      M.vars.Nodup →
      (∀ env, evalCNF f env = M.eval env) →
      (essVars f).length ≤ fuel →
      isReadOnceAux fuel f = true := by
  intro fuel
  induction fuel with
  | zero => intro f M _ _ _ _; rfl
  | succ fuel ih =>
    intro f M hn hnd hev hle
    have hcl_f := isNormCNF_clauses hn
    have hnd_f : f.Nodup := isNormCNF_nodup hn
    have hirr_f : ∀ c1 ∈ f, ∀ c2 ∈ f, (∀ v ∈ c1, v ∈ c2) → c1 = c2 := by
      intro c1 h1 c2 h2 hsub
      apply Classical.byContradiction
      intro hne
      exact isNormCNF_irredundant hn c2 h2 c1 h1 hne hsub
    have ⟨hMne, hMp, hMv, hMirr⟩ := M.clauses_props hnd
    have hsame_cl : ∀ c, c ∈ f ↔ c ∈ M.clauses :=
      irredundant_cnf_same_clauses (fun c hc => (hcl_f c hc).2) (fun c hc => (hMp c hc).2.1)
        hirr_f hMirr (fun env => by rw [hev env, M.clauses_eval env])
    have hsame_vars : ∀ v, v ∈ essVars f ↔ v ∈ M.vars := by
      intro v
      rw [mem_essVars_iff]
      constructor
      · rintro ⟨c, hc, hvc⟩; exact (hMp c ((hsame_cl c).mp hc)).2.2 v hvc
      · intro hv; rcases hMv v hv with ⟨c, hc, hvc⟩; exact ⟨c, (hsame_cl c).mpr hc, hvc⟩
    have hvars_nd : (essVars f).Nodup := essVars_nodup f
    have hlen_eq : (essVars f).length = M.vars.length := nodup_length_eq hvars_nd hnd hsame_vars
    unfold isReadOnceAux
    dsimp only
    by_cases hle1 : (essVars f).length ≤ 1
    · simp [hle1]
    · simp only [hle1, ite_false]
      cases hvs : essVars f with
      | nil => simp [hvs] at hle1
      | cons v0 vrest =>
        have hv0_mem : v0 ∈ essVars f := by rw [hvs]; exact List.mem_cons_self ..
        let vars := v0 :: vrest
        have hvars_eq : essVars f = vars := hvs
        have hvars_nd' : vars.Nodup := hvars_eq ▸ hvars_nd
        have hco : ∀ u w, cooccur f u w = true ↔ ∃ c ∈ M.clauses, u ∈ c ∧ w ∈ c := by
          intro u w
          simp only [cooccur, List.any_eq_true, Bool.and_eq_true]
          constructor
          · rintro ⟨c, hcf, hu, hw⟩
            have hs := (hcl_f c hcf).2
            exact ⟨c, (hsame_cl c).mp hcf, (clauseContains_iff_mem hs u).mp hu, (clauseContains_iff_mem hs w).mp hw⟩
          · rintro ⟨c, hcM, hu, hw⟩
            have hcf := (hsame_cl c).mpr hcM
            have hs := (hcl_f c hcf).2
            exact ⟨c, hcf, (clauseContains_iff_mem hs u).mpr hu, (clauseContains_iff_mem hs w).mpr hw⟩
        cases hM : M with
        | var x =>
          rw [hM] at hlen_eq; simp [MonRO.vars] at hlen_eq; omega
        | and Ml Mr =>
          rw [hM] at hnd hsame_cl hsame_vars hlen_eq hco hev
          simp only [MonRO.vars, List.nodup_append] at hnd
          have hno_cross : ∀ u ∈ Ml.vars, ∀ w ∈ Mr.vars, cooccur f u w = false := by
            intro u hu w hw
            cases hc : cooccur f u w
            · rfl
            · exfalso
              rcases (hco u w).mp hc with ⟨c, hcM, huc, hwc⟩
              simp only [MonRO.clauses, List.mem_append] at hcM
              rcases hcM with hcl | hcr
              · have hwl := (Ml.clauses_props hnd.1).2.1 c hcl |>.2.2 w hwc
                exact hnd.2.2 w hwl w hw rfl
              · have hur := (Mr.clauses_props hnd.2.1).2.1 c hcr |>.2.2 u huc
                exact hnd.2.2 u hu u hur rfl
          let vis := bfsLoop vars (cooccur f) vars.length [v0] [v0]
          have hvis_sub : ∀ v ∈ vis, v ∈ vars :=
            (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact List.mem_cons_self ..)).1
          have hv0_vis : v0 ∈ vis :=
            (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact List.mem_cons_self ..)).2 v0 (List.mem_cons_self ..)
          have hvis_nd : vis.Nodup := bfsLoop_nodup hvars_nd' vars.length [v0] [v0] (nodup_singleton v0)
          have hvis_closed : ∀ u ∈ vis, ∀ w ∈ vars, cooccur f u w = true → w ∈ vis := by
            apply bfsLoop_terminates_closed hvars_nd' vars.length [v0] [v0] (nodup_singleton v0) (nodup_singleton v0)
              (fun v h => by simp at h; subst h; exact List.mem_cons_self ..) (fun v h => h) (fun u hu hnu => (hnu hu).elim)
            simp [vars]
          have hvis_lt : vis.length < vars.length := by
            have hv0_lr : v0 ∈ Ml.vars ∨ v0 ∈ Mr.vars := by
              have := (hsame_vars v0).mp hv0_mem
              simp only [MonRO.vars, List.mem_append] at this; exact this
            have hl_pos := Ml.vars_nonempty
            have hr_pos := Mr.vars_nonempty
            have hvars_len : vars.length = Ml.vars.length + Mr.vars.length := by
              rw [← hvars_eq, hlen_eq]; simp [MonRO.vars]
            rcases hv0_lr with hv0l | hv0r
            · have hstay : ∀ v ∈ vis, v ∈ Ml.vars := by
                apply bfsLoop_closed (A := Ml.vars)
                · intro u hu w hw he
                  have hwm : w ∈ Ml.vars ∨ w ∈ Mr.vars := by
                    have := (hsame_vars w).mp (hvars_eq ▸ hw)
                    simp only [MonRO.vars, List.mem_append] at this; exact this
                  rcases hwm with h | h; exact h; have := hno_cross u hu w h; simp_all
                · intro v h; simp at h; subst h; exact hv0l
                · intro v h; simp at h; subst h; exact hv0l
              have hle_l := nodup_length_le_of_subset hvis_nd hstay
              omega
            · have hstay : ∀ v ∈ vis, v ∈ Mr.vars := by
                apply bfsLoop_closed (A := Mr.vars)
                · intro u hu w hw he
                  have hwm : w ∈ Ml.vars ∨ w ∈ Mr.vars := by
                    have := (hsame_vars w).mp (hvars_eq ▸ hw)
                    simp only [MonRO.vars, List.mem_append] at this; exact this
                  rcases hwm with h | h
                  · have hco_sym : cooccur f w u = true := by
                      rcases (hco u w).mp he with ⟨c, hcM, huc, hwc⟩
                      exact (hco w u).mpr ⟨c, hcM, hwc, huc⟩
                    have := hno_cross w h u hu; simp_all
                  · exact h
                · intro v h; simp at h; subst h; exact hv0r
                · intro v h; simp at h; subst h; exact hv0r
              have hle_r := nodup_length_le_of_subset hvis_nd hstay
              omega
          change (if vis.length < vars.length then _ else _) = true
          simp only [hvis_lt, ite_true, Bool.and_eq_true]
          let cA := f.filter (fun c => c.any (fun v => vis.contains v))
          let cB := f.filter (fun c => !c.any (fun v => vis.contains v))
          -- No clause crosses between `vis` and `vars \ vis`!
          have hno_split_cl : ∀ c ∈ f, (∀ v ∈ c, v ∈ vis) ∨ (∀ v ∈ c, v ∉ vis) := by
            intro c hcf
            by_cases hex : ∃ u ∈ c, u ∈ vis
            · left
              rcases hex with ⟨u, huc, huv⟩
              intro w hwc
              have hwv : w ∈ vars := hvars_eq ▸ (mem_essVars_iff f w).mpr ⟨c, hcf, hwc⟩
              exact hvis_closed u huv w hwv ((hco u w).mpr ⟨c, (hsame_cl c).mp hcf, huc, hwc⟩)
            · right; intro v hvc hvv; exact hex ⟨v, hvc, hvv⟩
          -- Prove both `isReadOnceAux fuel cA = true` and `isReadOnceAux fuel cB = true` via `restrictKeep`!
          have hsub_proof : ∀ (keep : Nat → Bool) (sub : CNF),
              (∀ c, c ∈ sub ↔ c ∈ f ∧ ∀ v ∈ c, keep v = true) →
              (∀ c ∈ f, (∀ v ∈ c, keep v = true) ∨ (∀ v ∈ c, keep v = false)) →
              isNormCNF sub = true →
              (∃ v ∈ vars, keep v = true) →
              (∃ v ∈ vars, keep v = false) →
              isReadOnceAux fuel sub = true := by
            intro keep sub hsub_iff hpart hns ⟨v1, hv1_vars, hv1_k⟩ ⟨v2, hv2_vars, hv2_k⟩
            have hsub_eval : ∀ env, evalCNF sub env = (MonRO.and Ml Mr).eval (fun v => if keep v then env v else true) := by
              intro env
              rw [← hev]
              apply Bool.eq_iff_iff.mpr
              rw [evalCNF_iff, evalCNF_iff]
              constructor
              · intro h c hcf
                rcases hpart c hcf with hallT | hallF
                · have hcs := h c ((hsub_iff c).mpr ⟨hcf, hallT⟩)
                  rw [evalClause_iff] at hcs ⊢
                  rcases hcs with ⟨v, hvc, hv⟩
                  exact ⟨v, hvc, by simp [hallT v hvc, hv]⟩
                · have ⟨hne, _⟩ := hcl_f c hcf
                  cases hc : c with
                  | nil => exact (hne hc).elim
                  | cons u _ =>
                    have huF := hallF u (by rw [hc]; exact List.mem_cons_self ..)
                    rw [evalClause_iff]; exact ⟨u, List.mem_cons_self .., by simp [huF]⟩
              · intro h c hcs
                have ⟨hcf, hallT⟩ := (hsub_iff c).mp hcs
                have hce := h c hcf
                rw [evalClause_iff] at hce ⊢
                rcases hce with ⟨v, hvc, hv⟩
                simp only [hallT v hvc, ite_true] at hv
                exact ⟨v, hvc, hv⟩
            -- `restrictKeep` cannot return `none` because `v1 ∈ vars` is in some `c ∈ sub`, so `evalCNF sub (fun _ => false) = false`!
            cases hrk : (MonRO.and Ml Mr).restrictKeep keep with
            | none =>
              exfalso
              rcases (mem_essVars_iff f v1).mp (hvars_eq ▸ hv1_vars) with ⟨c1, hc1f, hv1c⟩
              have hc1_allT : ∀ v ∈ c1, keep v = true := by
                rcases hpart c1 hc1f with h | h
                · exact h
                · have := h v1 hv1c; simp_all
              have hc1_sub : c1 ∈ sub := (hsub_iff c1).mpr ⟨hc1f, hc1_allT⟩
              have hrev := MonRO.restrictKeep_eval keep (MonRO.and Ml Mr) (fun _ => false)
              rw [hrk, ← hsub_eval (fun _ => false)] at hrev
              have := (evalCNF_iff sub _).mp hrev.symm c1 hc1_sub
              rcases (evalClause_iff c1 _).mp this with ⟨_, _, hf⟩; simp at hf
            | some Msub =>
              have hMsub_ev : ∀ env, evalCNF sub env = Msub.eval env := fun env => by
                rw [hsub_eval env, ← MonRO.restrictKeep_eval keep (MonRO.and Ml Mr) env, hrk]
              have hMsub_nd : Msub.vars.Nodup := by
                have hrp := MonRO.restrictKeep_vars keep (MonRO.and Ml Mr)
                rw [hrk] at hrp
                exact hrp.2 (List.nodup_append.mpr hnd)
              have hess_lt : (essVars sub).length < vars.length := by
                have hsub_v : ∀ v ∈ essVars sub, v ∈ vars ∧ v ≠ v2 := by
                  intro v hv
                  rcases (mem_essVars_iff sub v).mp hv with ⟨c, hcs, hvc⟩
                  have ⟨hcf, hallT⟩ := (hsub_iff c).mp hcs
                  refine ⟨hvars_eq ▸ (mem_essVars_iff f v).mpr ⟨c, hcf, hvc⟩, fun heq => ?_⟩
                  subst heq; have := hallT v hvc; simp_all
                have hnd_sub' : (v2 :: essVars sub).Nodup :=
                  List.nodup_cons.mpr ⟨fun hm => (hsub_v v2 hm).2 rfl, essVars_nodup sub⟩
                have hle_len := nodup_length_le_of_subset hnd_sub' (fun v hv => by
                  rw [List.mem_cons] at hv; rcases hv with rfl | h; exact hv2_vars; exact (hsub_v v h).1)
                simp only [List.length_cons] at hle_len
                omega
              have hfuel_le : (essVars sub).length ≤ fuel := by rw [hvars_eq] at hle; omega
              exact ih sub Msub hns hMsub_nd hMsub_ev hfuel_le
          have hex_out : ∃ v ∈ vars, v ∉ vis := by
            apply Classical.byContradiction
            intro hno
            have hall : ∀ v ∈ vars, v ∈ vis := fun v hv =>
              Classical.byContradiction fun hnv => hno ⟨v, hv, hnv⟩
            have := nodup_length_le_of_subset hvars_nd' hall
            omega
          rcases hex_out with ⟨v_out, hv_out_vars, hv_out_nvis⟩
          have hv_out_c : vis.contains v_out = false := by
            cases h : vis.contains v_out
            · rfl
            · exact (hv_out_nvis (List.contains_iff_mem.mp h)).elim
          constructor
          · apply hsub_proof (fun v => vis.contains v) cA
            · intro c; simp only [cA, List.mem_filter, List.any_eq_true]
              constructor
              · rintro ⟨hcf, ⟨u, huc, huc_v⟩⟩
                refine ⟨hcf, fun v hvc => ?_⟩
                rcases hno_split_cl c hcf with h | h
                · exact List.contains_iff_mem.mpr (h v hvc)
                · exact (h u huc (List.contains_iff_mem.mp huc_v)).elim
              · rintro ⟨hcf, hallT⟩
                have ⟨hne, _⟩ := hcl_f c hcf
                cases hc : c with
                | nil => exact (hne hc).elim
                | cons u _ => exact ⟨hc ▸ hcf, u, List.mem_cons_self .., hallT u (by rw [hc]; exact List.mem_cons_self ..)⟩
            · intro c hcf
              rcases hno_split_cl c hcf with h | h
              · exact Or.inl (fun v hv => List.contains_iff_mem.mpr (h v hv))
              · exact Or.inr (fun v hv => by cases hc : vis.contains v; rfl; exact (h v hv (List.contains_iff_mem.mp hc)).elim)
            · exact isNormCNF_filter hn _
            · exact ⟨v0, List.mem_cons_self .., List.contains_iff_mem.mpr hv0_vis⟩
            · exact ⟨v_out, hv_out_vars, hv_out_c⟩
          · apply hsub_proof (fun v => !vis.contains v) cB
            · intro c; simp only [cB, List.mem_filter, Bool.not_eq_true']
              constructor
              · rintro ⟨hcf, hna⟩
                refine ⟨hcf, fun v hvc => ?_⟩
                cases h : vis.contains v
                · rfl
                · exfalso
                  have h1 : c.any (fun v => vis.contains v) = true := List.any_eq_true.mpr ⟨v, hvc, h⟩
                  rw [h1] at hna; cases hna
              · rintro ⟨hcf, hallF⟩
                refine ⟨hcf, ?_⟩
                cases h : c.any (fun v => vis.contains v)
                · rfl
                · exfalso
                  rcases List.any_eq_true.mp h with ⟨u, huc, hucv⟩
                  have hu := hallF u huc
                  rw [hucv] at hu; cases hu
            · intro c hcf
              rcases hno_split_cl c hcf with h | h
              · exact Or.inr (fun v hv => by simp [h v hv])
              · exact Or.inl (fun v hv => by cases hc : vis.contains v; rfl; exact (h v hv (List.contains_iff_mem.mp hc)).elim)
            · exact isNormCNF_filter hn _
            · exact ⟨v_out, hv_out_vars, by simp [hv_out_nvis]⟩
            · exact ⟨v0, List.mem_cons_self .., by simp [hv0_vis]⟩
        | or Ml Mr =>
          -- Step 1: Co-occurrence graph IS connected (`vis.length = vars.length`)!
          rw [hM] at hnd hsame_cl hsame_vars hlen_eq hco hev
          have hnd_lr := List.nodup_append.mp hnd
          have hbip_co : ∀ a ∈ vars, a ∈ Ml.vars → ∀ b ∈ vars, b ∈ Mr.vars →
              cooccur f a b = true ∧ cooccur f b a = true := by
            intro a _ ha b _ hb
            rcases (Ml.clauses_props hnd_lr.1).2.2.1 a ha with ⟨ca, hca, haca⟩
            rcases (Mr.clauses_props hnd_lr.2.1).2.2.1 b hb with ⟨cb, hcb, hbcb⟩
            have hm : mergeClause ca cb ∈ (MonRO.or Ml Mr).clauses :=
              List.mem_flatMap.mpr ⟨ca, hca, List.mem_map_of_mem hcb⟩
            have ham : a ∈ mergeClause ca cb := (mem_mergeClause_iff ca cb a).mpr (Or.inl haca)
            have hbm : b ∈ mergeClause ca cb := (mem_mergeClause_iff ca cb b).mpr (Or.inr hbcb)
            exact ⟨(hco a b).mpr ⟨_, hm, ham, hbm⟩, (hco b a).mpr ⟨_, hm, hbm, ham⟩⟩
          have hA_ne : ∃ a ∈ vars, a ∈ Ml.vars := by
            cases hml : Ml.vars with
            | nil => have := Ml.vars_nonempty; simp [hml] at this
            | cons a _ =>
              have ham : a ∈ Ml.vars := by rw [hml]; exact List.mem_cons_self ..
              have haM : a ∈ (MonRO.or Ml Mr).vars := List.mem_append_left _ ham
              exact ⟨a, hvars_eq ▸ (hsame_vars a).mpr haM, List.mem_cons_self ..⟩
          have hB_ne : ∃ b ∈ vars, b ∈ Mr.vars := by
            cases hmr : Mr.vars with
            | nil => have := Mr.vars_nonempty; simp [hmr] at this
            | cons b _ =>
              have hbm : b ∈ Mr.vars := by rw [hmr]; exact List.mem_cons_self ..
              have hbM : b ∈ (MonRO.or Ml Mr).vars := List.mem_append_right _ hbm
              exact ⟨b, hvars_eq ▸ (hsame_vars b).mpr hbM, List.mem_cons_self ..⟩
          have hvis_full : (bfsLoop vars (cooccur f) vars.length [v0] [v0]).length = vars.length :=
            bfsLoop_visits_all_of_bipartite hvars_nd' (List.mem_cons_self ..)
              (fun v hv => List.mem_append.mp ((hsame_vars v).mp (hvars_eq ▸ hv))) hA_ne hB_ne hbip_co
          have hnot_lt : ¬ ((bfsLoop vars (cooccur f) vars.length [v0] [v0]).length < vars.length) := by omega
          change (if (bfsLoop vars (cooccur f) vars.length [v0] [v0]).length < vars.length then _ else _) = true
          simp only [hnot_lt, ite_false]
          -- Step 2: Flatten top-level OR summands of `MonRO.or Ml Mr`!
          let M0 := MonRO.or Ml Mr
          have hms_nd : (M0.orSummands.flatMap MonRO.vars).Nodup := by
            rw [← MonRO.orSummands_vars]; exact hnd
          have hv0_ms : v0 ∈ M0.orSummands.flatMap MonRO.vars := by
            rw [← MonRO.orSummands_vars]; exact (hsame_vars v0).mp hv0_mem
          rcases split_orSummands hms_nd hv0_ms with
            ⟨S0, others, hS0_in, hv0_S0, hoth_in, hms_ev, hms_vars, hS0_oth_nd, hlen_oth⟩
          have hoth_ne : others ≠ [] := by
            intro hemp
            have hor_pos : ∀ X : MonRO, 1 ≤ X.orSummands.length := by
              intro X; induction X with
              | var _ => simp [MonRO.orSummands]
              | and _ _ => simp [MonRO.orSummands]
              | or _ _ ihl _ => simp [MonRO.orSummands]; omega
            have hge2 : 2 ≤ M0.orSummands.length := by
              simp only [M0, MonRO.orSummands, List.length_append]
              have h1 := hor_pos Ml
              have h2 := hor_pos Mr
              omega
            simp [hemp] at hlen_oth; omega
          cases hoth_cons : others with
          | nil => exact (hoth_ne hoth_cons).elim
          | cons o1 orest =>
            rcases MonRO.joinOr_some (m := o1) (ms := orest) with ⟨MB, _, hMB_ev, hMB_vars⟩
            rw [hoth_cons] at hms_ev hms_vars hS0_oth_nd
            rw [← hMB_vars] at hms_vars hS0_oth_nd
            have hM0_eq_or : ∀ env, evalCNF f env = (MonRO.or S0 MB).eval env := fun env => by
              rw [hev env, MonRO.orSummands_eval M0 env, hms_ev env, ← hMB_ev env]; rfl
            have hnd_S0MB : (MonRO.or S0 MB).vars.Nodup := hS0_oth_nd
            have hnd_S0MB_split := List.nodup_append.mp hnd_S0MB
            have ⟨hS0_ne, hS0_p, hS0_v, hS0_irr⟩ := S0.clauses_props hnd_S0MB_split.1
            have ⟨hMB_ne, hMB_p, hMB_v, hMB_irr⟩ := MB.clauses_props hnd_S0MB_split.2.1
            have ⟨_, hOr_p, _, hOr_irr⟩ := (MonRO.or S0 MB).clauses_props hnd_S0MB
            have hsame_cl2 : ∀ c, c ∈ f ↔ c ∈ (MonRO.or S0 MB).clauses :=
              irredundant_cnf_same_clauses (fun c hc => (hcl_f c hc).2) (fun c hc => (hOr_p c hc).2.1)
                hirr_f hOr_irr (fun env => by rw [hM0_eq_or env, (MonRO.or S0 MB).clauses_eval env])
            have hsame_vars2 : ∀ v, v ∈ vars ↔ v ∈ S0.vars ∨ v ∈ MB.vars := fun v => by
              rw [← hvars_eq, hsame_vars v, MonRO.orSummands_vars M0]; exact hms_vars v
            -- Step 3: Complement-graph BFS `cvis` equals `S0.vars`!
            let cvis := bfsLoop vars (fun u w => !cooccur f u w) vars.length [v0] [v0]
            have hcvis_sub : ∀ v ∈ cvis, v ∈ vars :=
              (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact List.mem_cons_self ..)).1
            have hv0_cvis : v0 ∈ cvis :=
              (bfsLoop_subset vars.length [v0] [v0] (fun v h => by simp at h; subst h; exact List.mem_cons_self ..)).2 v0 (List.mem_cons_self ..)
            have hcvis_nd : cvis.Nodup := bfsLoop_nodup hvars_nd' vars.length [v0] [v0] (nodup_singleton v0)
            have hcvis_closed : ∀ u ∈ cvis, ∀ w ∈ vars, (!cooccur f u w) = true → w ∈ cvis := by
              apply bfsLoop_terminates_closed hvars_nd' vars.length [v0] [v0] (nodup_singleton v0) (nodup_singleton v0)
                (fun v h => by simp at h; subst h; exact List.mem_cons_self ..) (fun v h => h) (fun u hu hnu => (hnu hu).elim)
              simp [vars]
            -- Co-occurrence between `S0.vars` and `MB.vars` is ALWAYS true (so complement edge is FALSE)!
            have hcross_co : ∀ a ∈ S0.vars, ∀ b ∈ MB.vars, cooccur f a b = true := by
              intro a ha b hb
              rcases hS0_v a ha with ⟨ca, hca, haca⟩
              rcases hMB_v b hb with ⟨cb, hcb, hbcb⟩
              have hcf : mergeClause ca cb ∈ f :=
                (hsame_cl2 _).mpr (List.mem_flatMap.mpr ⟨ca, hca, List.mem_map_of_mem hcb⟩)
              have hs := (hcl_f _ hcf).2
              simp only [cooccur, List.any_eq_true, Bool.and_eq_true]
              exact ⟨mergeClause ca cb, hcf,
                (clauseContains_iff_mem hs a).mpr ((mem_mergeClause_iff ca cb a).mpr (Or.inl haca)),
                (clauseContains_iff_mem hs b).mpr ((mem_mergeClause_iff ca cb b).mpr (Or.inr hbcb))⟩
            have hcvis_in_S0 : ∀ v ∈ cvis, v ∈ S0.vars := by
              apply bfsLoop_closed (A := S0.vars)
              · intro u hu w hw hne
                rcases (hsame_vars2 w).mp hw with h | h
                · exact h
                · rw [hcross_co u hu w h] at hne; cases hne
              · intro v h; simp only [List.mem_singleton] at h; subst h; exact hv0_S0
              · intro v h; simp only [List.mem_singleton] at h; subst h; exact hv0_S0
            have hS0_in_cvis : ∀ v ∈ S0.vars, v ∈ cvis := by
              have hnot_or := MonRO.orSummands_not_or M0 S0 hS0_in
              cases hS0 : S0 with
              | or l r => exact (hnot_or l r hS0).elim
              | var x =>
                intro v hv
                rw [hS0] at hv0_S0
                simp only [MonRO.vars, List.mem_singleton] at hv0_S0 hv
                subst hv0_S0; subst hv; exact hv0_cvis
              | and Sa Sb =>
                rw [hS0] at hv0_S0 hnd_S0MB_split hS0_p hsame_cl2 hsame_vars2
                have hnd_ab := List.nodup_append.mp hnd_S0MB_split.1
                -- No clause of `f` contains BOTH `a ∈ Sa.vars` and `b ∈ Sb.vars`!
                have hno_co_ab : ∀ a ∈ Sa.vars, ∀ b ∈ Sb.vars, cooccur f a b = false := by
                  intro a ha b hb
                  cases hc : cooccur f a b
                  · rfl
                  · exfalso
                    simp only [cooccur, List.any_eq_true, Bool.and_eq_true] at hc
                    rcases hc with ⟨c, hcf, hac, hbc⟩
                    have hs := (hcl_f c hcf).2
                    have ham := (clauseContains_iff_mem hs a).mp hac
                    have hbm := (clauseContains_iff_mem hs b).mp hbc
                    have hcM := (hsame_cl2 c).mp hcf
                    rcases List.mem_flatMap.mp hcM with ⟨c1, hc1, hm⟩
                    rcases List.mem_map.mp hm with ⟨c2, hc2, rfl⟩
                    rw [mem_mergeClause_iff] at ham hbm
                    have ha1 : a ∈ c1 := by
                      rcases ham with h | h; exact h
                      exact (hnd_S0MB_split.2.2 a (List.mem_append_left _ ha) a ((hMB_p c2 hc2).2.2 a h) rfl).elim
                    have hb1 : b ∈ c1 := by
                      rcases hbm with h | h; exact h
                      exact (hnd_S0MB_split.2.2 b (List.mem_append_right _ hb) b ((hMB_p c2 hc2).2.2 b h) rfl).elim
                    simp only [MonRO.clauses, List.mem_append] at hc1
                    rcases hc1 with hca | hcb
                    · exact hnd_ab.2.2 b ((Sa.clauses_props hnd_ab.1).2.1 c1 hca |>.2.2 b hb1) b hb rfl
                    · exact hnd_ab.2.2 a ha a ((Sb.clauses_props hnd_ab.2.1).2.1 c1 hcb |>.2.2 a ha1) rfl
                have hno_co_ba : ∀ a ∈ Sa.vars, ∀ b ∈ Sb.vars, cooccur f b a = false := by
                  intro a ha b hb
                  cases hc : cooccur f b a
                  · rfl
                  · exfalso
                    simp only [cooccur, List.any_eq_true, Bool.and_eq_true] at hc
                    rcases hc with ⟨c, hcf, hbc, hac⟩
                    have hab_t : cooccur f a b = true := by
                      simp only [cooccur, List.any_eq_true, Bool.and_eq_true]; exact ⟨c, hcf, hac, hbc⟩
                    have hab_f := hno_co_ab a ha b hb
                    rw [hab_f] at hab_t; cases hab_t
                have ha_ex : ∃ a ∈ Sa.vars, True := by
                  cases hsa : Sa.vars with
                  | nil => have := Sa.vars_nonempty; simp [hsa] at this
                  | cons a _ => exact ⟨a, List.mem_cons_self .., trivial⟩
                have hb_ex : ∃ b ∈ Sb.vars, True := by
                  cases hsb : Sb.vars with
                  | nil => have := Sb.vars_nonempty; simp [hsb] at this
                  | cons b _ => exact ⟨b, List.mem_cons_self .., trivial⟩
                rcases ha_ex with ⟨a0, ha0, _⟩
                rcases hb_ex with ⟨b0, hb0, _⟩
                intro v hv
                simp only [MonRO.vars, List.mem_append] at hv0_S0 hv
                have ha0_v : a0 ∈ vars := (hsame_vars2 a0).mpr (Or.inl (List.mem_append_left _ ha0))
                have hb0_v : b0 ∈ vars := (hsame_vars2 b0).mpr (Or.inl (List.mem_append_right _ hb0))
                have hv_v : v ∈ vars := (hsame_vars2 v).mpr (Or.inl (List.mem_append.mpr hv))
                rcases hv0_S0 with h0a | h0b
                · have hb0_c : b0 ∈ cvis := hcvis_closed v0 hv0_cvis b0 hb0_v (by simp [hno_co_ab v0 h0a b0 hb0])
                  rcases hv with hva | hvb
                  · exact hcvis_closed b0 hb0_c v hv_v (by simp [hno_co_ba v hva b0 hb0])
                  · exact hcvis_closed v0 hv0_cvis v hv_v (by simp [hno_co_ab v0 h0a v hvb])
                · have ha0_c : a0 ∈ cvis := hcvis_closed v0 hv0_cvis a0 ha0_v (by simp [hno_co_ba a0 ha0 v0 h0b])
                  rcases hv with hva | hvb
                  · exact hcvis_closed v0 hv0_cvis v hv_v (by simp [hno_co_ba v hva v0 h0b])
                  · exact hcvis_closed a0 ha0_c v hv_v (by simp [hno_co_ab a0 ha0 v hvb])
            have hcvis_iff : ∀ v, v ∈ cvis ↔ v ∈ S0.vars := fun v => ⟨hcvis_in_S0 v, hS0_in_cvis v⟩
            have hcvis_len : cvis.length = S0.vars.length := nodup_length_eq hcvis_nd hnd_S0MB_split.1 hcvis_iff
            have hvars_len2 : vars.length = S0.vars.length + MB.vars.length := by
              have := nodup_length_eq hvars_nd' hnd_S0MB (fun v => by rw [hsame_vars2 v, MonRO.vars, List.mem_append])
              simpa [MonRO.vars] using this
            have hcvis_ne_len : (cvis.length == vars.length) = false := by
              have hposB := MB.vars_nonempty
              exact beq_false_of_ne (by omega)
            change (if (cvis.length == vars.length) then false else _) = true
            simp only [hcvis_ne_len, Bool.false_eq_true, ite_false]
            let rest := vars.filter (fun v => !cvis.contains v)
            have hrest_iff : ∀ v, v ∈ rest ↔ v ∈ MB.vars := by
              intro v
              simp only [rest, List.mem_filter, Bool.not_eq_true']
              constructor
              · rintro ⟨hv, hnc⟩
                rcases (hsame_vars2 v).mp hv with hS | hB
                · have hc := List.contains_iff_mem.mpr (hS0_in_cvis v hS)
                  rw [hc] at hnc; cases hnc
                · exact hB
              · intro hB
                refine ⟨(hsame_vars2 v).mpr (Or.inr hB), ?_⟩
                cases hc : cvis.contains v
                · rfl
                · exact (hnd_S0MB_split.2.2 v (hcvis_in_S0 v (List.contains_iff_mem.mp hc)) v hB rfl).elim
            -- Every `c ∈ f` splits into `a ∈ S0.clauses` and `b ∈ MB.clauses`!
            have hsplit_c : ∀ c ∈ f, ∃ a ∈ S0.clauses, ∃ b ∈ MB.clauses,
                c = mergeClause a b ∧ clauseFilter c cvis = a ∧ clauseFilter c rest = b := by
              intro c hcf
              rcases List.mem_flatMap.mp ((hsame_cl2 c).mp hcf) with ⟨a, ha, hm⟩
              rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
              have ha_s := (hS0_p a ha).2.1
              have hb_s := (hMB_p b hb).2.1
              have ha_in : ∀ v ∈ a, v ∈ cvis := fun v hv => hS0_in_cvis v ((hS0_p a ha).2.2 v hv)
              have hb_out : ∀ v ∈ b, v ∉ cvis := fun v hv hvc =>
                hnd_S0MB_split.2.2 v (hcvis_in_S0 v hvc) v ((hMB_p b hb).2.2 v hv) rfl
              have ha_out : ∀ v ∈ a, v ∉ rest := fun v hv hvr =>
                hnd_S0MB_split.2.2 v ((hS0_p a ha).2.2 v hv) v ((hrest_iff v).mp hvr) rfl
              have hb_in : ∀ v ∈ b, v ∈ rest := fun v hv => (hrest_iff v).mpr ((hMB_p b hb).2.2 v hv)
              exact ⟨a, ha, b, hb, rfl,
                clauseFilter_merge_left' ha_s hb_s ha_in hb_out,
                clauseFilter_merge_right' hb_s ha_out hb_in⟩
            have hok : f.all (fun c => !(clauseFilter c cvis).isEmpty && !(clauseFilter c rest).isEmpty) = true := by
              rw [List.all_eq_true]
              intro c hcf
              rcases hsplit_c c hcf with ⟨a, ha, b, hb, _, hfa, hfb⟩
              rw [hfa, hfb]
              have ha_ne := (hS0_p a ha).1
              have hb_ne := (hMB_p b hb).1
              have h1 : (!a.isEmpty) = true := by cases a with | nil => exact (ha_ne rfl).elim | cons _ _ => rfl
              have h2 : (!b.isEmpty) = true := by cases b with | nil => exact (hb_ne rfl).elim | cons _ _ => rfl
              simp [h1, h2]
            change (if !(f.all (fun c => !(clauseFilter c cvis).isEmpty && !(clauseFilter c rest).isEmpty)) then false else _) = true
            simp only [hok, Bool.not_true, Bool.false_eq_true, ite_false]
            let cA := dedupClauses (f.map (fun c => clauseFilter c cvis))
            let cB := dedupClauses (f.map (fun c => clauseFilter c rest))
            have hcA_iff : ∀ a, a ∈ cA ↔ a ∈ S0.clauses := by
              intro a
              simp only [cA, dedupClauses_mem_iff, List.mem_map]
              constructor
              · rintro ⟨c, hcf, rfl⟩
                rcases hsplit_c c hcf with ⟨a', ha', _, _, _, hfa, _⟩
                rw [hfa]; exact ha'
              · intro ha
                cases hmb : MB.clauses with
                | nil => exact (hMB_ne hmb).elim
                | cons b0 _ =>
                  have hb0 : b0 ∈ MB.clauses := by rw [hmb]; exact List.mem_cons_self ..
                  have hcf : mergeClause a b0 ∈ f :=
                    (hsame_cl2 _).mpr (List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb0⟩)
                  rcases hsplit_c (mergeClause a b0) hcf with ⟨a', ha', b', hb', hmeq, hfa, _⟩
                  have hsub1 : ∀ v ∈ a, v ∈ a' := by
                    intro v hv
                    have hm : v ∈ mergeClause a' b' := hmeq ▸ (mem_mergeClause_iff a b0 v).mpr (Or.inl hv)
                    rw [mem_mergeClause_iff] at hm
                    rcases hm with h | h; exact h
                    exact (hnd_S0MB_split.2.2 v ((hS0_p a ha).2.2 v hv) v ((hMB_p b' hb').2.2 v h) rfl).elim
                  have haeq : a = a' := hS0_irr a ha a' ha' hsub1
                  exact ⟨mergeClause a b0, hcf, by rw [hfa, haeq]⟩
            have hcB_iff : ∀ b, b ∈ cB ↔ b ∈ MB.clauses := by
              intro b
              simp only [cB, dedupClauses_mem_iff, List.mem_map]
              constructor
              · rintro ⟨c, hcf, rfl⟩
                rcases hsplit_c c hcf with ⟨_, _, b', hb', _, _, hfb⟩
                rw [hfb]; exact hb'
              · intro hb
                cases hs0 : S0.clauses with
                | nil => exact (hS0_ne hs0).elim
                | cons a0 _ =>
                  have ha0 : a0 ∈ S0.clauses := by rw [hs0]; exact List.mem_cons_self ..
                  have hcf : mergeClause a0 b ∈ f :=
                    (hsame_cl2 _).mpr (List.mem_flatMap.mpr ⟨a0, ha0, List.mem_map_of_mem hb⟩)
                  rcases hsplit_c (mergeClause a0 b) hcf with ⟨a', ha', b', hb', hmeq, _, hfb⟩
                  have hsub1 : ∀ v ∈ b, v ∈ b' := by
                    intro v hv
                    have hm : v ∈ mergeClause a' b' := hmeq ▸ (mem_mergeClause_iff a0 b v).mpr (Or.inr hv)
                    rw [mem_mergeClause_iff] at hm
                    rcases hm with h | h
                    · exact (hnd_S0MB_split.2.2 v ((hS0_p a' ha').2.2 v h) v ((hMB_p b hb).2.2 v hv) rfl).elim
                    · exact h
                  have hbeq : b = b' := hMB_irr b hb b' hb' hsub1
                  exact ⟨mergeClause a0 b, hcf, by rw [hfb, hbeq]⟩
            have hprod_len : cA.length * cB.length = f.length := by
              apply merged_product_length (dedupClauses_nodup _) (dedupClauses_nodup _)
              · intro a ha b hb v hva hvb
                exact hnd_S0MB_split.2.2 v ((hS0_p a ((hcA_iff a).mp ha)).2.2 v hva)
                  v ((hMB_p b ((hcB_iff b).mp hb)).2.2 v hvb) rfl
              · intro a ha; exact (hS0_p a ((hcA_iff a).mp ha)).2.1
              · intro b hb; exact (hMB_p b ((hcB_iff b).mp hb)).2.1
              · exact hnd_f
              · intro c
                rw [hsame_cl2 c]
                simp only [MonRO.clauses, List.mem_flatMap, List.mem_map]
                constructor
                · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, (hcA_iff a).mpr ha, b, (hcB_iff b).mpr hb, rfl⟩
                · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, (hcA_iff a).mp ha, b, (hcB_iff b).mp hb, rfl⟩
            change (if (cA.length * cB.length != f.length) then false else isReadOnceAux fuel cA && isReadOnceAux fuel cB) = true
            have hnot_neq : (cA.length * cB.length != f.length) = false := by simp [hprod_len]
            simp only [hnot_neq, Bool.false_eq_true, ite_false, Bool.and_eq_true]
            have hcA_norm : isNormCNF cA = true :=
              isNormCNF_of_props (dedupClauses_nodup _)
                (fun a ha => ⟨(hS0_p a ((hcA_iff a).mp ha)).1, (hS0_p a ((hcA_iff a).mp ha)).2.1⟩)
                (fun a1 h1 a2 h2 hsub => hS0_irr a1 ((hcA_iff a1).mp h1) a2 ((hcA_iff a2).mp h2) hsub)
            have hcB_norm : isNormCNF cB = true :=
              isNormCNF_of_props (dedupClauses_nodup _)
                (fun b hb => ⟨(hMB_p b ((hcB_iff b).mp hb)).1, (hMB_p b ((hcB_iff b).mp hb)).2.1⟩)
                (fun b1 h1 b2 h2 hsub => hMB_irr b1 ((hcB_iff b1).mp h1) b2 ((hcB_iff b2).mp h2) hsub)
            have hcA_ev : ∀ env, evalCNF cA env = S0.eval env := fun env => by
              rw [← S0.clauses_eval env]
              apply Bool.eq_iff_iff.mpr
              rw [evalCNF_iff, evalCNF_iff]
              constructor
              · intro h a ha; exact h a ((hcA_iff a).mpr ha)
              · intro h a ha; exact h a ((hcA_iff a).mp ha)
            have hcB_ev : ∀ env, evalCNF cB env = MB.eval env := fun env => by
              rw [← MB.clauses_eval env]
              apply Bool.eq_iff_iff.mpr
              rw [evalCNF_iff, evalCNF_iff]
              constructor
              · intro h b hb; exact h b ((hcB_iff b).mpr hb)
              · intro h b hb; exact h b ((hcB_iff b).mp hb)
            have hcA_vars : (essVars cA).length ≤ fuel := by
              have hlenA : (essVars cA).length = S0.vars.length :=
                nodup_length_eq (essVars_nodup cA) hnd_S0MB_split.1 (fun v => by
                  rw [mem_essVars_iff]
                  constructor
                  · rintro ⟨a, ha, hva⟩; exact (hS0_p a ((hcA_iff a).mp ha)).2.2 v hva
                  · intro hv; rcases hS0_v v hv with ⟨a, ha, hva⟩; exact ⟨a, (hcA_iff a).mpr ha, hva⟩)
              have hposB := MB.vars_nonempty
              rw [hvars_eq] at hle; omega
            have hcB_vars : (essVars cB).length ≤ fuel := by
              have hlenB : (essVars cB).length = MB.vars.length :=
                nodup_length_eq (essVars_nodup cB) hnd_S0MB_split.2.1 (fun v => by
                  rw [mem_essVars_iff]
                  constructor
                  · rintro ⟨b, hb, hvb⟩; exact (hMB_p b ((hcB_iff b).mp hb)).2.2 v hvb
                  · intro hv; rcases hMB_v v hv with ⟨b, hb, hvb⟩; exact ⟨b, (hcB_iff b).mpr hb, hvb⟩)
              have hposA := S0.vars_nonempty
              rw [hvars_eq] at hle; omega
            exact ⟨ih cA S0 hcA_norm hnd_S0MB_split.1 hcA_ev hcA_vars,
                   ih cB MB hcB_norm hnd_S0MB_split.2.1 hcB_ev hcB_vars⟩

/-- **Complete Soundness of `isReadOnceCNF` (`NON_RO`):**
    If `isNormCNF f = true` and `isReadOnceCNF f = false`, then `FcLB (evalCNF f) (essVars f).length`! -/
theorem cnf_non_ro_sound {f : CNF} (hn : isNormCNF f = true) (hro : isReadOnceCNF f = false) :
    FcLB (evalCNF f) (essVars f).length := by
  apply non_ro_rule (essVars_nodup f) (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)
  intro hIsRO
  rcases monRO_of_isReadOnce hn hIsRO with ⟨M, hMev, hMnd, _⟩
  have ht := isReadOnceAux_of_monRO (essVars f).length f M hn hMnd (fun env => (hMev env).symm) (Nat.le_refl _)
  unfold isReadOnceCNF at hro
  simp_all

/-! ### Fast Kernel-Replay Rule Wrappers for Certificate Verification (ZERO `native_decide`!) -/

theorem cnf_triv (f : CNF) : FcLB (evalCNF f) 0 :=
  fcLB_zero (evalCNF f)

theorem cnf_ess {f : CNF} {need : Nat}
    (hn : isNormCNF f = true) (hle : need ≤ (essVars f).length - 1) :
    FcLB (evalCNF f) need :=
  fcLB_mono (ess_rule (essVars_nodup f) (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr hx)) hle

theorem cnf_non_ro {f : CNF} {need : Nat}
    (hn : isNormCNF f = true) (hle : need ≤ (essVars f).length) (hro : isReadOnceCNF f = false) :
    FcLB (evalCNF f) need :=
  fcLB_mono (cnf_non_ro_sound hn hro) hle

theorem cnf_pin1 {f f' : CNF} {v : Nat} {val : Bool} {need n' : Nat}
    (hn : isNormCNF f = true)
    (hdep : cnfDependsOn f v = true)
    (hnc : cnfNonConst f' = true)
    (hreq : restrictCNF f v val = f')
    (hle : need - 1 ≤ n')
    (hsub : FcLB (evalCNF f') n') :
    FcLB (evalCNF f) need := by
  have hs : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq_fn : restrictFn (evalCNF f) v val = evalCNF f' := by
    funext env; rw [← hreq, evalCNF_restrictCNF hs v val env]
  apply pin1_rule ((isNormCNF_dependsOn_iff hn v).mpr ((cnfDependsOn_iff_mem_essVars hs v).mp hdep))
  · rw [heq_fn]; exact cnfNonConst_sound hnc
  · rw [heq_fn]; exact fcLB_mono hsub hle

theorem cnf_split2 {f f0 f1 : CNF} {v : Nat} {need n0 n1 : Nat}
    (hn : isNormCNF f = true)
    (hdep : cnfDependsOn f v = true)
    (hnc0 : cnfNonConst f0 = true) (hnc1 : cnfNonConst f1 = true)
    (hr0 : restrictCNF f v false = f0) (hr1 : restrictCNF f v true = f1)
    (hle0 : need - 2 ≤ n0) (hle1 : need - 2 ≤ n1)
    (hsub0 : FcLB (evalCNF f0) n0) (hsub1 : FcLB (evalCNF f1) n1) :
    FcLB (evalCNF f) need := by
  have hs : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq0 : restrictFn (evalCNF f) v false = evalCNF f0 := by
    funext env; rw [← hr0, evalCNF_restrictCNF hs v false env]
  have heq1 : restrictFn (evalCNF f) v true = evalCNF f1 := by
    funext env; rw [← hr1, evalCNF_restrictCNF hs v true env]
  apply split2_rule ((isNormCNF_dependsOn_iff hn v).mpr ((cnfDependsOn_iff_mem_essVars hs v).mp hdep))
  · rw [heq0]; exact cnfNonConst_sound hnc0
  · rw [heq1]; exact cnfNonConst_sound hnc1
  · rw [heq0]; exact fcLB_mono hsub0 hle0
  · rw [heq1]; exact fcLB_mono hsub1 hle1

/-- Helper: `restrictCNF f v a = f'` lifts `evalCNF f'` to `restrictFn (evalCNF f) v a`. -/
theorem restrictFn_eq_evalCNF {f f' : CNF} (hn : isNormCNF f = true) {v : Nat} {a : Bool}
    (h : restrictCNF f v a = f') : restrictFn (evalCNF f) v a = evalCNF f' := by
  have hs : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  funext env; rw [← h, evalCNF_restrictCNF hs v a env]

theorem cnf_f1_pair_cc {f fn1 fn2 fc1 fc2 fcc : CNF} {v1 v2 : Nat} {a1 a2 : Bool}
    {need n_n1 n_n2 n_c1 n_c2 n_cc : Nat}
    (hvne : v1 ≠ v2)
    (hn : isNormCNF f = true) (hnc1_n : isNormCNF fc1 = true) (hnc2_n : isNormCNF fc2 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrc2 : restrictCNF f v2 a2 = fc2)
    (hrcc : restrictCNF fc1 v2 a2 = fcc)
    (hg1 : cnfDependsOn fc1 v2 = true) (hg2 : cnfDependsOn fc2 v1 = true)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true)
    (hnc_c1 : cnfNonConst fc1 = true) (hnc_c2 : cnfNonConst fc2 = true) (hnc_cc : cnfNonConst fcc = true)
    (hlen1 : need - 2 ≤ n_n1) (hlen2 : need - 2 ≤ n_n2)
    (hlec1 : need - 3 ≤ n_c1) (hlec2 : need - 3 ≤ n_c2) (hlecc : need - 4 ≤ n_cc)
    (hpr1 : FcLB (evalCNF fn1) n_n1) (hpr2 : FcLB (evalCNF fn2) n_n2)
    (hc1 : FcLB (evalCNF fc1) n_c1) (hc2 : FcLB (evalCNF fc2) n_c2)
    (hcc : FcLB (evalCNF fcc) n_cc) :
    FcLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hs1 := fun c hc => (isNormCNF_clauses hnc1_n c hc).2
  have hs2 := fun c hc => (isNormCNF_clauses hnc2_n c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_c1 := restrictFn_eq_evalCNF hn hrc1
  have heq_c2 := restrictFn_eq_evalCNF hn hrc2
  have heq_cc : restrictFn (restrictFn (evalCNF f) v1 a1) v2 a2 = evalCNF fcc := by
    rw [heq_c1]; exact restrictFn_eq_evalCNF hnc1_n hrcc
  apply f1_pair_cc_rule hvne
    ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hdep1))
    ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hdep2))
  · rw [heq_n1]; exact cnfNonConst_sound hnc_n1
  · rw [heq_n1]; exact fcLB_mono hpr1 hlen1
  · rw [heq_n2]; exact cnfNonConst_sound hnc_n2
  · rw [heq_n2]; exact fcLB_mono hpr2 hlen2
  · rw [heq_c1]; exact (isNormCNF_dependsOn_iff hnc1_n v2).mpr ((cnfDependsOn_iff_mem_essVars hs1 v2).mp hg1)
  · rw [heq_c2]; exact (isNormCNF_dependsOn_iff hnc2_n v1).mpr ((cnfDependsOn_iff_mem_essVars hs2 v1).mp hg2)
  · rw [heq_c1]; exact cnfNonConst_sound hnc_c1
  · rw [heq_c1]; exact fcLB_mono hc1 hlec1
  · rw [heq_c2]; exact cnfNonConst_sound hnc_c2
  · rw [heq_c2]; exact fcLB_mono hc2 hlec2
  · rw [heq_cc]; exact cnfNonConst_sound hnc_cc
  · rw [heq_cc]; exact fcLB_mono hcc hlecc

/-- CNF wrapper for `F1_PAIR_NN` (when `f|v1=!a1,v2=!a2` already has LB `≥ need - 2`). -/
theorem cnf_f1_pair_nn {f fn1 fn2 fnn : CNF} {v1 v2 : Nat} {a1 a2 : Bool}
    {need n_n1 n_n2 n_nn : Nat}
    (hvne : v1 ≠ v2)
    (hn : isNormCNF f = true) (hnn1_n : isNormCNF fn1 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrnn : restrictCNF fn1 v2 (!a2) = fnn)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true) (hnc_nn : cnfNonConst fnn = true)
    (hlen1 : need - 2 ≤ n_n1) (hlen2 : need - 2 ≤ n_n2) (hlenn : need - 2 ≤ n_nn)
    (hpr1 : FcLB (evalCNF fn1) n_n1) (hpr2 : FcLB (evalCNF fn2) n_n2)
    (hnn : FcLB (evalCNF fnn) n_nn) :
    FcLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_nn : restrictFn (restrictFn (evalCNF f) v1 (!a1)) v2 (!a2) = evalCNF fnn := by
    rw [heq_n1]; exact restrictFn_eq_evalCNF hnn1_n hrnn
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases fanout1_of_restrict_lb hmin hsz
      ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hdep1))
      (by rw [heq_n1]; exact cnfNonConst_sound hnc_n1)
      (by rw [heq_n1]; exact fcLB_mono hpr1 hlen1) with ⟨_, _, hfo1, _, _, _⟩
  rcases fanout1_of_restrict_lb hmin hsz
      ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hdep2))
      (by rw [heq_n2]; exact cnfNonConst_sound hnc_n2)
      (by rw [heq_n2]; exact fcLB_mono hpr2 hlen2) with ⟨_, _, hfo2, _, _, _⟩
  have hwc := master_wire_count_lb hmin (assign2 v1 (!a1) v2 (!a2))
    (by rw [restrictPartial_assign2 (evalCNF f) hvne, heq_nn]; exact cnfNonConst_sound hnc_nn)
    [v1, v2] (by simp [hvne])
    (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> simp [assign2, Ne.symm hvne])
    (by rw [restrictPartial_assign2 (evalCNF f) hvne, heq_nn]; exact fcLB_mono hnn hlenn)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-- CNF wrapper for `F1_PAIR_CN` (sharing ruled out because `fc1 ≠ fc2` or `fc1` LB `≥ need - 2` or `fnn` LB `≥ need - 2`). -/
theorem cnf_f1_pair_cn {f fn1 fn2 fc1 fcn : CNF} {v1 v2 : Nat} {a1 a2 : Bool}
    {need n_n1 n_n2 n_cn : Nat}
    (hvne : v1 ≠ v2)
    (hn : isNormCNF f = true) (hnc1_n : isNormCNF fc1 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrcn : restrictCNF fc1 v2 (!a2) = fcn)
    (hshare : F1ShareKilled (evalCNF f) need v1 a1 v2 a2)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true) (hnc_cn : cnfNonConst fcn = true)
    (hlen1 : need - 2 ≤ n_n1) (hlen2 : need - 2 ≤ n_n2) (hlecn : need - 3 ≤ n_cn)
    (hpr1 : FcLB (evalCNF fn1) n_n1) (hpr2 : FcLB (evalCNF fn2) n_n2)
    (hcn : FcLB (evalCNF fcn) n_cn) :
    FcLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_c1 := restrictFn_eq_evalCNF hn hrc1
  have heq_cn : restrictFn (restrictFn (evalCNF f) v1 a1) v2 (!a2) = evalCNF fcn := by
    rw [heq_c1]; exact restrictFn_eq_evalCNF hnc1_n hrcn
  apply f1_pair_cn_rule hvne
    ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hdep1))
    ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hdep2))
  · rw [heq_n1]; exact cnfNonConst_sound hnc_n1
  · rw [heq_n1]; exact fcLB_mono hpr1 hlen1
  · rw [heq_n2]; exact cnfNonConst_sound hnc_n2
  · rw [heq_n2]; exact fcLB_mono hpr2 hlen2
  · exact hshare
  · rw [heq_cn]; exact cnfNonConst_sound hnc_cn
  · rw [heq_cn]; exact fcLB_mono hcn hlecn

/-- CNF wrapper for `F1_PAIR_NC`. -/
theorem cnf_f1_pair_nc {f fn1 fn2 fnc : CNF} {v1 v2 : Nat} {a1 a2 : Bool}
    {need n_n1 n_n2 n_nc : Nat}
    (hvne : v1 ≠ v2)
    (hn : isNormCNF f = true) (hnn1_n : isNormCNF fn1 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrnc : restrictCNF fn1 v2 a2 = fnc)
    (hshare : F1ShareKilled (evalCNF f) need v1 a1 v2 a2)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true) (hnc_nc : cnfNonConst fnc = true)
    (hlen1 : need - 2 ≤ n_n1) (hlen2 : need - 2 ≤ n_n2) (hlenc : need - 3 ≤ n_nc)
    (hpr1 : FcLB (evalCNF fn1) n_n1) (hpr2 : FcLB (evalCNF fn2) n_n2)
    (hnc_lb : FcLB (evalCNF fnc) n_nc) :
    FcLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_nc : restrictFn (restrictFn (evalCNF f) v1 (!a1)) v2 a2 = evalCNF fnc := by
    rw [heq_n1]; exact restrictFn_eq_evalCNF hnn1_n hrnc
  apply f1_pair_nc_rule hvne
    ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hdep1))
    ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hdep2))
  · rw [heq_n1]; exact cnfNonConst_sound hnc_n1
  · rw [heq_n1]; exact fcLB_mono hpr1 hlen1
  · rw [heq_n2]; exact cnfNonConst_sound hnc_n2
  · rw [heq_n2]; exact fcLB_mono hpr2 hlen2
  · exact hshare
  · rw [heq_nc]; exact cnfNonConst_sound hnc_nc
  · rw [heq_nc]; exact fcLB_mono hnc_lb hlenc

/-- Fast `FIRST_GATE` structural-induction helper over a sorted variable list `vs`!
    Eliminates `O(k^2)` membership checks by peeling `x :: rest` once! -/
def AllPairsKilled (f : BoolFn Nat) (need : Nat) : List Nat → Prop
  | [] => True
  | x :: rest =>
    (∀ y ∈ rest, ∀ a b : Bool, FirstGateKill f need x y a b) ∧ AllPairsKilled f need rest

theorem allPairsKilled_to_forall {f : BoolFn Nat} {need : Nat} :
    ∀ vs : List Nat, isStrictlySorted vs = true → AllPairsKilled f need vs →
      ∀ x ∈ vs, ∀ y ∈ vs, x < y → ∀ a b : Bool, FirstGateKill f need x y a b := by
  intro vs
  induction vs with
  | nil => intro _ _ x hx; simp at hx
  | cons v rest ih =>
    intro hs ⟨hhead, htail⟩ x hx y hy hxy a b
    rw [List.mem_cons] at hx hy
    rcases hx with hx1 | hxr <;> rcases hy with hy1 | hyr
    · rw [hx1, hy1] at hxy; exact (Nat.lt_irrefl v hxy).elim
    · rw [hx1]; exact hhead y hyr a b
    · rw [hy1] at hxy; have := isStrictlySorted_lt_mem hs x hxr; omega
    · exact ih (isStrictlySorted_tail hs) htail x hxr y hyr hxy a b

theorem cnf_first_gate {f : CNF} {need : Nat} {vs : List Nat}
    (hn : isNormCNF f = true)
    (hvs : essVars f = vs)
    (hge2 : 2 ≤ vs.length)
    (hall : AllPairsKilled (evalCNF f) need vs) :
    FcLB (evalCNF f) need := by
  have hs : isStrictlySorted vs = true := hvs ▸ essVars_sorted f
  apply first_gate_rule (isStrictlySorted_nodup hs)
    (fun x hx => (isNormCNF_dependsOn_iff hn x).mpr (hvs.symm ▸ hx))
    (fun x hx => hvs ▸ (isNormCNF_dependsOn_iff hn x).mp hx)
    hge2
  exact allPairsKilled_to_forall vs hs hall

/-- Compact constructors for `FirstGateKill` on CNF restrictions (pre-computed `f0, f1`!) -/
theorem fg_km1_d1 {f fxc : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hr : restrictCNF f x a = fxc)
    (hnc : cnfNonConst fxc = true) (hle : need - 2 ≤ nc) (hlb : FcLB (evalCNF fxc) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  apply FirstGateKill.km1 1 (Or.inl rfl)
  · rw [restrictFn_eq_evalCNF hn hr]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hr]; exact fcLB_mono hlb hle

theorem fg_km1_d2 {f fxc fyc : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y b = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc : cnfNonConst fxc = true) (hle : need - 3 ≤ nc) (hlb : FcLB (evalCNF fxc) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply FirstGateKill.km1 2 (Or.inr ⟨rfl, by rw [restrictFn_eq_evalCNF hn hry]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx)⟩)
  · rw [restrictFn_eq_evalCNF hn hrx]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hrx]; exact fcLB_mono hlb hle

theorem fg_km2_d1 {f fyc : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hr : restrictCNF f y b = fyc)
    (hnc : cnfNonConst fyc = true) (hle : need - 2 ≤ nc) (hlb : FcLB (evalCNF fyc) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  apply FirstGateKill.km2 1 (Or.inl rfl)
  · rw [restrictFn_eq_evalCNF hn hr]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hr]; exact fcLB_mono hlb hle

theorem fg_km2_d2 {f fxc fyc : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y b = fyc)
    (hdy : cnfDependsOn fxc y = true)
    (hnc : cnfNonConst fyc = true) (hle : need - 3 ≤ nc) (hlb : FcLB (evalCNF fyc) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply FirstGateKill.km2 2 (Or.inr ⟨rfl, by rw [restrictFn_eq_evalCNF hn hrx]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy)⟩)
  · rw [restrictFn_eq_evalCNF hn hry]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hry]; exact fcLB_mono hlb hle

theorem fg_km3 {f fxnc fyc : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrx : restrictCNF f x (!a) = fxnc) (hry : restrictCNF f y b = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc : cnfNonConst fxnc = true) (hle : need - 2 ≤ nc) (hlb : FcLB (evalCNF fxnc) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply FirstGateKill.km3
    (by rw [restrictFn_eq_evalCNF hn hry]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
  · rw [restrictFn_eq_evalCNF hn hrx]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hrx]; exact fcLB_mono hlb hle

theorem fg_km4 {f fxc fync : CNF} {need nc x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrx : restrictCNF f x a = fxc) (hry : restrictCNF f y (!b) = fync)
    (hdy : cnfDependsOn fxc y = true)
    (hnc : cnfNonConst fync = true) (hle : need - 2 ≤ nc) (hlb : FcLB (evalCNF fync) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply FirstGateKill.km4
    (by rw [restrictFn_eq_evalCNF hn hrx]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hry]; exact cnfNonConst_sound hnc
  · rw [restrictFn_eq_evalCNF hn hry]; exact fcLB_mono hlb hle

theorem fg_km5 {f fxc fxnc fyc : CNF} {need n1 n2 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnyc : isNormCNF fyc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc) (hryc : restrictCNF f y b = fyc)
    (hdx : cnfDependsOn fyc x = true)
    (hnc1 : cnfNonConst fxc = true) (hle1 : need - 4 ≤ n1) (hlb1 : FcLB (evalCNF fxc) n1)
    (hnc2 : cnfNonConst fxnc = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fxnc) n2) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  apply FirstGateKill.km5
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
  · rw [restrictFn_eq_evalCNF hn hrxc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hrxc]; exact fcLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact fcLB_mono hlb2 hle2

theorem fg_km6 {f fxc fyc fync : CNF} {need n1 n2 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true)
    (hrxc : restrictCNF f x a = fxc) (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fyc = true) (hle1 : need - 4 ≤ n1) (hlb1 : FcLB (evalCNF fyc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  apply FirstGateKill.km6
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hryc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hryc]; exact fcLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrync]; exact fcLB_mono hlb2 hle2

theorem fg_km7 {f fxc fxnc fyc fync fab : CNF} {need n1 n2 n3 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true) (hnyc : isNormCNF fyc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrab : restrictCNF fxc y (!b) = fab)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fab = true) (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fab) n3) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  have heq_ab : restrictFn (restrictFn (evalCNF f) x a) y (!b) = evalCNF fab := by
    rw [restrictFn_eq_evalCNF hn hrxc]; exact restrictFn_eq_evalCNF hnxc hrab
  apply FirstGateKill.km7
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact fcLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrync]; exact fcLB_mono hlb2 hle2
  · rw [heq_ab]; exact cnfNonConst_sound hnc3
  · rw [heq_ab]; exact fcLB_mono hlb3 hle3

theorem fg_km8 {f fxc fxnc fyc fync fba : CNF} {need n1 n2 n3 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true) (hnyc : isNormCNF fyc = true) (hnxnc : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrba : restrictCNF fxnc y b = fba)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fba = true) (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fba) n3) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  have heq_ba : restrictFn (restrictFn (evalCNF f) x (!a)) y b = evalCNF fba := by
    rw [restrictFn_eq_evalCNF hn hrxnc]; exact restrictFn_eq_evalCNF hnxnc hrba
  apply FirstGateKill.km8
    (by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hdx))
    (by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hdy))
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact cnfNonConst_sound hnc1
  · rw [restrictFn_eq_evalCNF hn hrxnc]; exact fcLB_mono hlb1 hle1
  · rw [restrictFn_eq_evalCNF hn hrync]; exact cnfNonConst_sound hnc2
  · rw [restrictFn_eq_evalCNF hn hrync]; exact fcLB_mono hlb2 hle2
  · rw [heq_ba]; exact cnfNonConst_sound hnc3
  · rw [heq_ba]; exact fcLB_mono hlb3 hle3

theorem fg_km9 {f fxc fyc fc fcd : CNF} {need nc x y dx dy : Nat} {a b cv dv : Bool}
    (hn : isNormCNF f = true) (hnxc : isNormCNF fxc = true) (hnyc : isNormCNF fyc = true) (hnc_n : isNormCNF fc = true)
    (hrxc : restrictCNF f x a = fxc) (hryc : restrictCNF f y b = fyc)
    (hrc : restrictCNF f x cv = fc) (hrcd : restrictCNF fc y dv = fcd)
    (hdx : dx = 1 ∨ (dx = 2 ∧ cnfDependsOn fyc x = true))
    (hdy : dy = 1 ∨ (dy = 2 ∧ cnfDependsOn fxc y = true))
    (hnc : cnfNonConst fcd = true) (hle : need - (dx + dy) ≤ nc) (hlb : FcLB (evalCNF fcd) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
  have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
  have heq_cd : restrictFn (restrictFn (evalCNF f) x cv) y dv = evalCNF fcd := by
    rw [restrictFn_eq_evalCNF hn hrc]; exact restrictFn_eq_evalCNF hnc_n hrcd
  apply FirstGateKill.km9 dx dy
    (by rcases hdx with rfl | ⟨rfl, hd⟩; exact Or.inl rfl; exact Or.inr ⟨rfl, by rw [restrictFn_eq_evalCNF hn hryc]; exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hd)⟩)
    (by rcases hdy with rfl | ⟨rfl, hd⟩; exact Or.inl rfl; exact Or.inr ⟨rfl, by rw [restrictFn_eq_evalCNF hn hrxc]; exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hd)⟩)
    cv dv
  · rw [heq_cd]; exact cnfNonConst_sound hnc
  · rw [heq_cd]; exact fcLB_mono hlb hle

end FcKernel
