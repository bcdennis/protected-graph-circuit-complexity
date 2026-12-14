/-
  BswWidthSize.lean
  Pure Init/Std Lean 4.36.0 formalization of:
  1. Resolution refutations, clause width, and soundness (`resProof_sound`).
  2. Exact finite integer Ben-Sasson–Wigderson (2001) Width-Size Theorem
     (`bsw_width_size_nat`) and exponential size lower bound corollary
     (`bsw_exp_size_lower_bound`), unconditional over all resolution refutations.
  3. Computable resolution proof checker (`checkResProof`), soundness theorem
     (`checkResProof_sound`), and kernel-checked valid and invalid proof tests.
-/

namespace UniverseMcsp

/-! ### Section 1: Literals, Clauses, CNFs, and Semantics -/

structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

def Lit.neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.pos then α l.var else !(α l.var)

@[simp] theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

theorem Lit.neg_ne_self (l : Lit) : l.neg ≠ l := by
  cases l with
  | mk v p => cases p <;> intro h <;> cases h

theorem Lit.neg_inj {l1 l2 : Lit} (h : l1.neg = l2.neg) : l1 = l2 := by
  have h' := congrArg Lit.neg h
  simpa using h'

@[simp] theorem Lit.var_neg (l : Lit) : l.neg.var = l.var := rfl

theorem Lit.eval_neg (α : Nat → Bool) (l : Lit) : l.neg.eval α = !(l.eval α) := by
  cases l with
  | mk v p =>
    cases p <;> simp [Lit.neg, Lit.eval]

abbrev Clause := List Lit
abbrev Cnf := List Clause

def Clause.width (c : Clause) : Nat := c.length

def Clause.sat (α : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, l.eval α = true

def Cnf.sat (α : Nat → Bool) (F : Cnf) : Prop :=
  ∀ c ∈ F, Clause.sat α c

def Unsatisfiable (F : Cnf) : Prop :=
  ∀ α, ¬ Cnf.sat α F

theorem Clause.not_sat_nil (α : Nat → Bool) : ¬ Clause.sat α [] := by
  rintro ⟨l, hl, _⟩
  cases hl

def SameSet (c1 c2 : Clause) : Prop :=
  ∀ l, l ∈ c1 ↔ l ∈ c2

def SubClause (c1 c2 : Clause) : Prop :=
  ∀ l, l ∈ c1 → l ∈ c2

theorem SameSet.refl (c : Clause) : SameSet c c := fun _ => Iff.rfl

theorem SameSet.symm {c1 c2 : Clause} (h : SameSet c1 c2) : SameSet c2 c1 :=
  fun l => (h l).symm

theorem SameSet.trans {c1 c2 c3 : Clause} (h1 : SameSet c1 c2) (h2 : SameSet c2 c3) :
    SameSet c1 c3 :=
  fun l => (h1 l).trans (h2 l)

theorem Clause.sat_of_sameSet {α : Nat → Bool} {c1 c2 : Clause}
    (hs : SameSet c1 c2) (h1 : Clause.sat α c1) : Clause.sat α c2 := by
  rcases h1 with ⟨l, hl, he⟩
  exact ⟨l, (hs l).mp hl, he⟩

/-! ### Section 2: General List & Nodup Helpers (Pure Init) -/

def dedupList [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupList [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split
    · rename_i h
      constructor
      · intro hx; exact List.mem_cons_of_mem y (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hys
        · exact h
        · exact ih.mpr hys
    · rename_i h
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mpr hys)

theorem nodup_dedupList [DecidableEq α] (xs : List α) : (dedupList xs).Nodup := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

theorem dedupList_length_le [DecidableEq α] (xs : List α) :
    (dedupList xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList, List.length_cons]
    split
    · omega
    · simp only [List.length_cons]
      omega

theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    have ⟨hx_not_xs, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_l2 : x ∈ l2 := hsub x List.mem_cons_self
    have hxs_sub : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := nodup_length_le_of_subset hxs_nd hxs_sub
    have hlen : (l2.erase x).length + 1 = l2.length := by
      have h1 := List.length_erase_of_mem hx_l2
      have h2 : 0 < l2.length := List.length_pos_of_mem hx_l2
      omega
    simp only [List.length_cons]
    omega

theorem nodup_filter_preserve {α : Type _} {p : α → Bool} {xs : List α}
    (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases hp : p x
    · exact ih hxs
    · refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

theorem sum_map_le_sum_map {α : Type _} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sum_map_const {α : Type _} (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sum_map_swap {α β : Type _} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ihy
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem exists_ge_average {α : Type _} (xs : List α) (f : α → Nat) (M d : Nat)
    (hne : xs ≠ [])
    (hsum : M * d ≤ (xs.map f).sum) :
    ∃ x ∈ xs, M * d ≤ xs.length * f x := by
  have hmax : ∀ (l : List α), l ≠ [] → ∃ z ∈ l, ∀ w ∈ l, f w ≤ f z := by
    intro l hl
    induction l with
    | nil => contradiction
    | cons a as iha =>
      cases as with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hnil
          · exact Nat.le_refl _
          · cases hnil⟩
      | cons b bs =>
        rcases iha (by simp) with ⟨z, hz, hzm⟩
        by_cases hfa : f a ≤ f z
        · refine ⟨z, List.mem_cons_of_mem a hz, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hfa
          · exact hzm w hw'
        · refine ⟨a, List.mem_cons_self, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Nat.le_refl _
          · have := hzm w hw'; omega
  rcases hmax xs hne with ⟨z, hz, hzm⟩
  refine ⟨z, hz, ?_⟩
  have hle : (xs.map f).sum ≤ (xs.map (fun _ => f z)).sum :=
    sum_map_le_sum_map xs f (fun _ => f z) hzm
  rw [sum_map_const] at hle
  omega

/-! ### Section 3: Resolution Derivations, Refutations, and Soundness -/

def IsResolvent (c1 c2 : Clause) (v : Nat) (c : Clause) : Prop :=
  ⟨v, true⟩ ∈ c1 ∧ ⟨v, false⟩ ∈ c2 ∧ c.Nodup ∧
  (∀ l, l ∈ c ↔ (l ∈ c1 ∧ l ≠ ⟨v, true⟩) ∨ (l ∈ c2 ∧ l ≠ ⟨v, false⟩))

theorem isResolvent_sound {α : Nat → Bool} {c1 c2 c : Clause} {v : Nat}
    (hr : IsResolvent c1 c2 v c) (h1 : Clause.sat α c1) (h2 : Clause.sat α c2) :
    Clause.sat α c := by
  rcases h1 with ⟨l1, hl1, he1⟩
  rcases h2 with ⟨l2, hl2, he2⟩
  cases hv : α v
  · have hne : l1 ≠ ⟨v, true⟩ := by
      intro heq; subst heq; simp [Lit.eval, hv] at he1
    exact ⟨l1, (hr.2.2.2 l1).mpr (Or.inl ⟨hl1, hne⟩), he1⟩
  · have hne : l2 ≠ ⟨v, false⟩ := by
      intro heq; subst heq; simp [Lit.eval, hv] at he2
    exact ⟨l2, (hr.2.2.2 l2).mpr (Or.inr ⟨hl2, hne⟩), he2⟩

def ResDeriv (F : Cnf) (pf : List Clause) : Prop :=
  ∀ (i : Nat) (hi : i < pf.length),
    (∃ a ∈ F, SameSet pf[i] a ∧ pf[i].Nodup) ∨
    (∃ (j : Nat) (hj : j < i) (k : Nat) (hk : k < i) (v : Nat),
      IsResolvent pf[j] pf[k] v pf[i])

def ResProof (F : Cnf) (pf : List Clause) : Prop :=
  ResDeriv F pf ∧ [] ∈ pf

theorem resDeriv_nodup {F : Cnf} {pf : List Clause} (hpf : ResDeriv F pf) :
    ∀ c ∈ pf, c.Nodup := by
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  rcases hpf i hi with ⟨_, _, _, hnd⟩ | ⟨_, _, _, _, _, _, _, hnd, _⟩
  · exact hnd
  · exact hnd

theorem resDeriv_lits_preserve {F : Cnf} {pf : List Clause} {P : Lit → Prop}
    (hpf : ResDeriv F pf) (hF : ∀ a ∈ F, ∀ x ∈ a, P x) :
    ∀ c ∈ pf, ∀ x ∈ c, P x := by
  have haux : ∀ (i : Nat) (hi : i < pf.length), ∀ x ∈ pf[i], P x := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi x hx
      rcases hpf i hi with ⟨a, haF, hsame, _⟩ | ⟨j, hj, k, hk, v, hres⟩
      · exact hF a haF x ((hsame x).mp hx)
      · rcases (hres.2.2.2 x).mp hx with ⟨hxj, _⟩ | ⟨hxk, _⟩
        · exact ih j hj (Nat.lt_trans hj hi) x hxj
        · exact ih k hk (Nat.lt_trans hk hi) x hxk
  intro c hc x hx
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  exact haux i hi x hx

theorem resDeriv_sound {F : Cnf} {pf : List Clause} {α : Nat → Bool}
    (hpf : ResDeriv F pf) (hF : Cnf.sat α F) :
    ∀ c ∈ pf, Clause.sat α c := by
  have haux : ∀ (i : Nat) (hi : i < pf.length), Clause.sat α pf[i] := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      rcases hpf i hi with ⟨a, haF, hsame, _⟩ | ⟨j, hj, k, hk, v, hres⟩
      · exact Clause.sat_of_sameSet hsame.symm (hF a haF)
      · exact isResolvent_sound hres
          (ih j hj (Nat.lt_trans hj hi))
          (ih k hk (Nat.lt_trans hk hi))
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  exact haux i hi

theorem resProof_sound {F : Cnf} {pf : List Clause} (hpf : ResProof F pf) :
    Unsatisfiable F := by
  intro α hsat
  exact Clause.not_sat_nil α (resDeriv_sound hpf.1 hsat [] hpf.2)

theorem resDeriv_nil (F : Cnf) : ResDeriv F [] := by
  intro i hi; simp at hi

theorem resDeriv_append_axiom {F : Cnf} {pf : List Clause} {c a : Clause}
    (hpf : ResDeriv F pf) (ha : a ∈ F) (hs : SameSet c a) (hnd : c.Nodup) :
    ResDeriv F (pf ++ [c]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < pf.length
  · rcases hpf i hlt with ⟨a', ha', hs', hnd'⟩ | ⟨j, hj, k, hk, v, hres⟩
    · left
      refine ⟨a', ha', ?_, ?_⟩
      · simpa [List.getElem_append_left hlt] using hs'
      · simpa [List.getElem_append_left hlt] using hnd'
    · right
      refine ⟨j, hj, k, hk, v, ?_⟩
      simpa [List.getElem_append_left hlt,
             List.getElem_append_left (Nat.lt_trans hj hlt),
             List.getElem_append_left (Nat.lt_trans hk hlt)] using hres
  · have heq : i = pf.length := by omega
    subst heq
    left
    refine ⟨a, ha, ?_, ?_⟩
    · simpa [List.getElem_append_right (Nat.le_refl _)] using hs
    · simpa [List.getElem_append_right (Nat.le_refl _)] using hnd

theorem resDeriv_append_resolvent {F : Cnf} {pf : List Clause} {c1 c2 c : Clause} {v : Nat}
    (hpf : ResDeriv F pf) (h1 : c1 ∈ pf) (h2 : c2 ∈ pf) (hres : IsResolvent c1 c2 v c) :
    ResDeriv F (pf ++ [c]) := by
  rcases List.mem_iff_getElem.mp h1 with ⟨j0, hj0, rfl⟩
  rcases List.mem_iff_getElem.mp h2 with ⟨k0, hk0, rfl⟩
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < pf.length
  · rcases hpf i hlt with ⟨a', ha', hs', hnd'⟩ | ⟨j, hj, k, hk, v', hres'⟩
    · left
      refine ⟨a', ha', ?_, ?_⟩
      · simpa [List.getElem_append_left hlt] using hs'
      · simpa [List.getElem_append_left hlt] using hnd'
    · right
      refine ⟨j, hj, k, hk, v', ?_⟩
      simpa [List.getElem_append_left hlt,
             List.getElem_append_left (Nat.lt_trans hj hlt),
             List.getElem_append_left (Nat.lt_trans hk hlt)] using hres'
  · have heq : i = pf.length := by omega
    subst heq
    right
    refine ⟨j0, hj0, k0, hk0, v, ?_⟩
    simpa [List.getElem_append_left hj0,
           List.getElem_append_left hk0,
           List.getElem_append_right (Nat.le_refl _)] using hres

/-! ### Section 4: Width, Fat Clause Count, and CNF Predicates -/

def proofWidth (pf : List Clause) : Nat :=
  pf.foldl (fun acc c => max acc c.length) 0

def cnfMaxWidth (F : Cnf) : Nat :=
  F.foldl (fun acc c => max acc c.length) 0

def fatCount (pf : List Clause) (d : Nat) : Nat :=
  (pf.filter (fun c => decide (d < c.length))).length

def countFatWith (pf : List Clause) (d : Nat) (l : Lit) : Nat :=
  (pf.filter (fun c => decide (d < c.length) && decide (l ∈ c))).length

def HasResWidthAtMost (F : Cnf) (w : Nat) : Prop :=
  ∃ pf, ResProof F pf ∧ proofWidth pf ≤ w

def minResWidthGt (F : Cnf) (w : Nat) : Prop :=
  ∀ pf, ResProof F pf → w < proofWidth pf

theorem minResWidthGt_iff_not_hasResWidthAtMost (F : Cnf) (w : Nat) :
    minResWidthGt F w ↔ ¬ HasResWidthAtMost F w := by
  constructor
  · rintro h ⟨pf, hpf, hw⟩
    have := h pf hpf
    omega
  · intro h pf hpf
    by_cases hle : proofWidth pf ≤ w
    · exact absurd ⟨pf, hpf, hle⟩ h
    · omega

theorem foldl_max_ge_init (pf : List Clause) (init : Nat) :
    init ≤ pf.foldl (fun acc c => max acc c.length) init := by
  induction pf generalizing init with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init c.length))

theorem foldl_max_le_iff (pf : List Clause) (init w : Nat) :
    pf.foldl (fun acc c => max acc c.length) init ≤ w ↔
    init ≤ w ∧ ∀ c ∈ pf, c.length ≤ w := by
  induction pf generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    constructor
    · rintro ⟨⟨hi, hc⟩, hcs⟩
      refine ⟨hi, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact hc
      · exact hcs x hx
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall c (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩

theorem proofWidth_le_iff {pf : List Clause} {w : Nat} :
    proofWidth pf ≤ w ↔ ∀ c ∈ pf, c.length ≤ w := by
  unfold proofWidth
  rw [foldl_max_le_iff]
  simp

theorem proofWidth_le_of_fatCount_zero {pf : List Clause} {d : Nat}
    (h : fatCount pf d = 0) : proofWidth pf ≤ d := by
  rw [proofWidth_le_iff]
  intro c hc
  by_cases hle : c.length ≤ d
  · exact hle
  · have hgt' : d < c.length := by omega
    have hmem : c ∈ pf.filter (fun c => decide (d < c.length)) :=
      List.mem_filter.mpr ⟨hc, by simp [hgt']⟩
    have hpos : 0 < fatCount pf d := List.length_pos_of_mem hmem
    omega

theorem fatCount_le_length (pf : List Clause) (d : Nat) :
    fatCount pf d ≤ pf.length := by
  unfold fatCount
  exact List.length_filter_le _ _

theorem countFatWith_le_fatCount (pf : List Clause) (d : Nat) (l : Lit) :
    countFatWith pf d l ≤ fatCount pf d := by
  unfold countFatWith fatCount
  induction pf with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    cases decide (d < c.length) <;> cases decide (l ∈ c) <;> simp <;> omega

def IsKCnfOnVars (F : Cnf) (N k : Nat) : Prop :=
  ∀ a ∈ F, a.Nodup ∧ a.length ≤ k ∧ ∀ l ∈ a, l.var < N

def IsKCnfOnVarList (F : Cnf) (V : List Nat) (k : Nat) : Prop :=
  ∀ a ∈ F, a.Nodup ∧ a.length ≤ k ∧ ∀ l ∈ a, l.var ∈ V

theorem isKCnfOnVars_iff_range {F : Cnf} {N k : Nat} :
    IsKCnfOnVars F N k ↔ IsKCnfOnVarList F (List.range N) k := by
  constructor <;> intro h a ha
  · rcases h a ha with ⟨hnd, hlen, hvars⟩
    exact ⟨hnd, hlen, fun l hl => List.mem_range.mpr (hvars l hl)⟩
  · rcases h a ha with ⟨hnd, hlen, hvars⟩
    exact ⟨hnd, hlen, fun l hl => List.mem_range.mp (hvars l hl)⟩

/-! ### Section 5: Restriction of Clauses, CNFs, and Resolution Proofs -/

def restrictClause (c : Clause) (l : Lit) : Clause :=
  c.filter (fun x => decide (x ≠ l.neg))

def restrictCnf (F : Cnf) (l : Lit) : Cnf :=
  (F.filter (fun c => decide (l ∉ c))).map (fun c => restrictClause c l)

theorem mem_restrictClause {c : Clause} {l x : Lit} :
    x ∈ restrictClause c l ↔ x ∈ c ∧ x ≠ l.neg := by
  simp [restrictClause]

theorem nodup_restrictClause {c : Clause} {l : Lit} (h : c.Nodup) :
    (restrictClause c l).Nodup :=
  nodup_filter_preserve h

theorem length_restrictClause_le (c : Clause) (l : Lit) :
    (restrictClause c l).length ≤ c.length :=
  List.length_filter_le _ _

theorem isKCnfOnVarList_restrictCnf {F : Cnf} {V : List Nat} {k : Nat} {l : Lit}
    (hF : IsKCnfOnVarList F V k) :
    IsKCnfOnVarList (restrictCnf F l) (V.erase l.var) k := by
  intro a' ha'
  rcases List.mem_map.mp ha' with ⟨a, ha_filt, rfl⟩
  rcases List.mem_filter.mp ha_filt with ⟨haF, hnotl⟩
  have hnotl' : l ∉ a := by simpa using hnotl
  rcases hF a haF with ⟨hnd, hlen, hvars⟩
  refine ⟨nodup_restrictClause hnd, Nat.le_trans (length_restrictClause_le a l) hlen, ?_⟩
  intro x hx
  rcases mem_restrictClause.mp hx with ⟨hxa, hne_neg⟩
  have hne_l : x ≠ l := fun h => hnotl' (h ▸ hxa)
  have hne_var : x.var ≠ l.var := by
    intro hveq
    cases x with
    | mk xv xp =>
      cases l with
      | mk lv lp =>
        simp only at hveq
        subst hveq
        cases xp <;> cases lp
        · exact hne_l rfl
        · exact hne_neg rfl
        · exact hne_neg rfl
        · exact hne_l rfl
  exact (List.mem_erase_of_ne hne_var).mpr (hvars x hxa)

/-- Construct a concrete deduplicated resolvent of `c1` and `c2` on variable `v`. -/
def makeResolvent (c1 c2 : Clause) (v : Nat) : Clause :=
  dedupList (c1.filter (fun x => decide (x ≠ ⟨v, true⟩)) ++
             c2.filter (fun x => decide (x ≠ ⟨v, false⟩)))

theorem makeResolvent_isResolvent {c1 c2 : Clause} {v : Nat}
    (h1 : ⟨v, true⟩ ∈ c1) (h2 : ⟨v, false⟩ ∈ c2) :
    IsResolvent c1 c2 v (makeResolvent c1 c2 v) := by
  refine ⟨h1, h2, nodup_dedupList _, ?_⟩
  intro l
  simp [makeResolvent, mem_dedupList]

/-- Helper for `restrictProof`: inductively process a prefix `pf.take m` of `pf`. -/
private theorem restrictProof_prefix {F : Cnf} {pf : List Clause} (l : Lit) (d : Nat)
    (hpf : ResDeriv F pf) :
    ∀ (m : Nat) (hm : m ≤ pf.length),
      ∃ pf' : List Clause,
        ResDeriv (restrictCnf F l) pf' ∧
        fatCount pf' d ≤ ((pf.take m).filter (fun c => decide (d < c.length) && decide (l ∉ c))).length ∧
        ∀ (i : Nat) (hi : i < m),
          l ∉ pf[i]'(Nat.lt_of_lt_of_le hi hm) →
          ∃ c' ∈ pf', SubClause c' (restrictClause (pf[i]'(Nat.lt_of_lt_of_le hi hm)) l) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], resDeriv_nil _, by simp [fatCount], fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < pf.length := by omega
    rcases ih (Nat.le_of_lt hm_lt) with ⟨pf', hpf'deriv, hpf'fat, hpf'cov⟩
    let c := pf[m]'hm_lt
    have htake : pf.take (m + 1) = pf.take m ++ [c] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]
      simp [c]
    have hfilt_eq :
        ((pf.take (m + 1)).filter (fun x => decide (d < x.length) && decide (l ∉ x))).length =
        ((pf.take m).filter (fun x => decide (d < x.length) && decide (l ∉ x))).length +
        (if decide (d < c.length) && decide (l ∉ c) then 1 else 0) := by
      rw [htake, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp
    by_cases hlc : l ∈ c
    · -- Step `c` is satisfied by `l`: emit nothing
      refine ⟨pf', hpf'deriv, ?_, ?_⟩
      · rw [hfilt_eq]
        omega
      · intro i hi hnotl
        by_cases him : i < m
        · exact hpf'cov i him hnotl
        · have heq : i = m := by omega
          subst heq
          exact absurd hlc hnotl
    · -- `l ∉ c`: analyze whether `c` is an axiom or a resolvent
      rcases hpf m hm_lt with ⟨a, haF, hsame, hnd⟩ | ⟨j, hj, k, hk, v, hres⟩
      · -- Axiom step: emit `restrictClause c l`
        let c' := restrictClause c l
        have hnotl_a : l ∉ a := fun hla => hlc ((hsame l).mpr hla)
        have ha'_mem : restrictClause a l ∈ restrictCnf F l :=
          List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨haF, by simp [hnotl_a]⟩, rfl⟩
        have hsame' : SameSet c' (restrictClause a l) := by
          intro x
          simp only [c', mem_restrictClause]
          exact ⟨fun ⟨hx, hne⟩ => ⟨(hsame x).mp hx, hne⟩,
                 fun ⟨hx, hne⟩ => ⟨(hsame x).mpr hx, hne⟩⟩
        have hnd' : c'.Nodup := nodup_restrictClause hnd
        refine ⟨pf' ++ [c'], resDeriv_append_axiom hpf'deriv ha'_mem hsame' hnd', ?_, ?_⟩
        · rw [hfilt_eq]
          unfold fatCount
          rw [List.filter_append, List.length_append]
          have hlen_le : c'.length ≤ c.length := length_restrictClause_le c l
          have h_add : ([c'].filter (fun x => decide (d < x.length))).length ≤
              if decide (d < c.length) && decide (l ∉ c) then 1 else 0 := by
            simp only [List.filter_cons, List.filter_nil, hlc, not_false_eq_true, decide_true,
              Bool.and_true]
            by_cases h1 : d < c'.length
            · have h2 : d < c.length := Nat.lt_of_lt_of_le h1 hlen_le
              simp [h1, h2]
            · simp [h1]
          have hpf'fat' : (pf'.filter (fun x => decide (d < x.length))).length ≤
              ((pf.take m).filter (fun x => decide (d < x.length) && decide (l ∉ x))).length :=
            hpf'fat
          omega
        · intro i hi hnotl
          by_cases him : i < m
          · rcases hpf'cov i him hnotl with ⟨d', hd'mem, hd'sub⟩
            exact ⟨d', List.mem_append_left _ hd'mem, hd'sub⟩
          · have heq : i = m := by omega
            subst heq
            exact ⟨c', List.mem_append_right _ List.mem_cons_self, fun _ hx => hx⟩
      · -- Resolvent step: `IsResolvent pf[j] pf[k] v c`
        let cj := pf[j]'(Nat.lt_trans hj hm_lt)
        let ck := pf[k]'(Nat.lt_trans hk hm_lt)
        by_cases hlj : l ∈ cj
        · -- `l ∈ cj` and `l ∉ c` forces `l = ⟨v, true⟩`, hence `l ∉ ck`
          have hl_eq : l = ⟨v, true⟩ := by
            by_cases heq : l = ⟨v, true⟩
            · exact heq
            · exact absurd ((hres.2.2.2 l).mpr (Or.inl ⟨hlj, heq⟩)) hlc
          have hlk : l ∉ ck := by
            intro hlk
            have hne : l ≠ ⟨v, false⟩ := by rw [hl_eq]; intro h; cases h
            exact hlc ((hres.2.2.2 l).mpr (Or.inr ⟨hlk, hne⟩))
          rcases hpf'cov k hk hlk with ⟨dk, hdk_mem, hdk_sub⟩
          have hdk_sub_c : SubClause dk (restrictClause c l) := by
            intro x hx
            rcases mem_restrictClause.mp (hdk_sub x hx) with ⟨hxk, hne_neg⟩
            have hne_f : x ≠ ⟨v, false⟩ := by
              rw [hl_eq] at hne_neg
              exact hne_neg
            exact mem_restrictClause.mpr ⟨(hres.2.2.2 x).mpr (Or.inr ⟨hxk, hne_f⟩), hne_neg⟩
          refine ⟨pf', hpf'deriv, ?_, ?_⟩
          · rw [hfilt_eq]; omega
          · intro i hi hnotl
            by_cases him : i < m
            · exact hpf'cov i him hnotl
            · have heq : i = m := by omega
              subst heq
              exact ⟨dk, hdk_mem, hdk_sub_c⟩
        · by_cases hlk : l ∈ ck
          · -- `l ∈ ck` and `l ∉ c` forces `l = ⟨v, false⟩`, reuse `dj`
            have hl_eq : l = ⟨v, false⟩ := by
              by_cases heq : l = ⟨v, false⟩
              · exact heq
              · exact absurd ((hres.2.2.2 l).mpr (Or.inr ⟨hlk, heq⟩)) hlc
            rcases hpf'cov j hj hlj with ⟨dj, hdj_mem, hdj_sub⟩
            have hdj_sub_c : SubClause dj (restrictClause c l) := by
              intro x hx
              rcases mem_restrictClause.mp (hdj_sub x hx) with ⟨hxj, hne_neg⟩
              have hne_t : x ≠ ⟨v, true⟩ := by
                rw [hl_eq] at hne_neg
                exact hne_neg
              exact mem_restrictClause.mpr ⟨(hres.2.2.2 x).mpr (Or.inl ⟨hxj, hne_t⟩), hne_neg⟩
            refine ⟨pf', hpf'deriv, ?_, ?_⟩
            · rw [hfilt_eq]; omega
            · intro i hi hnotl
              by_cases him : i < m
              · exact hpf'cov i him hnotl
              · have heq : i = m := by omega
                subst heq
                exact ⟨dj, hdj_mem, hdj_sub_c⟩
          · -- Neither `cj` nor `ck` contains `l`
            rcases hpf'cov j hj hlj with ⟨dj, hdj_mem, hdj_sub⟩
            rcases hpf'cov k hk hlk with ⟨dk, hdk_mem, hdk_sub⟩
            by_cases hpt : ⟨v, true⟩ ∈ dj
            · by_cases hpf : ⟨v, false⟩ ∈ dk
              · -- Both pivots present: emit `makeResolvent dj dk v`
                let c' := makeResolvent dj dk v
                have hres' : IsResolvent dj dk v c' := makeResolvent_isResolvent hpt hpf
                have hc'_sub : SubClause c' (restrictClause c l) := by
                  intro x hx
                  rcases (hres'.2.2.2 x).mp hx with ⟨hxj, hne_t⟩ | ⟨hxk, hne_f⟩
                  · rcases mem_restrictClause.mp (hdj_sub x hxj) with ⟨hx_cj, hne_neg⟩
                    exact mem_restrictClause.mpr
                      ⟨(hres.2.2.2 x).mpr (Or.inl ⟨hx_cj, hne_t⟩), hne_neg⟩
                  · rcases mem_restrictClause.mp (hdk_sub x hxk) with ⟨hx_ck, hne_neg⟩
                    exact mem_restrictClause.mpr
                      ⟨(hres.2.2.2 x).mpr (Or.inr ⟨hx_ck, hne_f⟩), hne_neg⟩
                have hc'_len : c'.length ≤ c.length := by
                  have hsub_c : ∀ x ∈ c', x ∈ c := fun x hx => (mem_restrictClause.mp (hc'_sub x hx)).1
                  exact nodup_length_le_of_subset hres'.2.2.1 hsub_c
                refine ⟨pf' ++ [c'], resDeriv_append_resolvent hpf'deriv hdj_mem hdk_mem hres', ?_, ?_⟩
                · rw [hfilt_eq]
                  unfold fatCount
                  rw [List.filter_append, List.length_append]
                  have h_add : ([c'].filter (fun x => decide (d < x.length))).length ≤
                      if decide (d < c.length) && decide (l ∉ c) then 1 else 0 := by
                    simp only [List.filter_cons, List.filter_nil, hlc, not_false_eq_true, decide_true,
                      Bool.and_true]
                    by_cases h1 : d < c'.length
                    · have h2 : d < c.length := Nat.lt_of_lt_of_le h1 hc'_len
                      simp [h1, h2]
                    · simp [h1]
                  have hpf'fat' : (pf'.filter (fun x => decide (d < x.length))).length ≤
                      ((pf.take m).filter (fun x => decide (d < x.length) && decide (l ∉ x))).length :=
                    hpf'fat
                  omega
                · intro i hi hnotl
                  by_cases him : i < m
                  · rcases hpf'cov i him hnotl with ⟨d', hd'mem, hd'sub⟩
                    exact ⟨d', List.mem_append_left _ hd'mem, hd'sub⟩
                  · have heq : i = m := by omega
                    subst heq
                    exact ⟨c', List.mem_append_right _ List.mem_cons_self, hc'_sub⟩
              · -- `⟨v, false⟩ ∉ dk`: reuse `dk`
                have hdk_sub_c : SubClause dk (restrictClause c l) := by
                  intro x hx
                  have hne_f : x ≠ ⟨v, false⟩ := fun h => hpf (h ▸ hx)
                  rcases mem_restrictClause.mp (hdk_sub x hx) with ⟨hx_ck, hne_neg⟩
                  exact mem_restrictClause.mpr
                    ⟨(hres.2.2.2 x).mpr (Or.inr ⟨hx_ck, hne_f⟩), hne_neg⟩
                refine ⟨pf', hpf'deriv, ?_, ?_⟩
                · rw [hfilt_eq]; omega
                · intro i hi hnotl
                  by_cases him : i < m
                  · exact hpf'cov i him hnotl
                  · have heq : i = m := by omega
                    subst heq
                    exact ⟨dk, hdk_mem, hdk_sub_c⟩
            · -- `⟨v, true⟩ ∉ dj`: reuse `dj`
              have hdj_sub_c : SubClause dj (restrictClause c l) := by
                intro x hx
                have hne_t : x ≠ ⟨v, true⟩ := fun h => hpt (h ▸ hx)
                rcases mem_restrictClause.mp (hdj_sub x hx) with ⟨hx_cj, hne_neg⟩
                exact mem_restrictClause.mpr
                  ⟨(hres.2.2.2 x).mpr (Or.inl ⟨hx_cj, hne_t⟩), hne_neg⟩
              refine ⟨pf', hpf'deriv, ?_, ?_⟩
              · rw [hfilt_eq]; omega
              · intro i hi hnotl
                by_cases him : i < m
                · exact hpf'cov i him hnotl
                · have heq : i = m := by omega
                  subst heq
                  exact ⟨dj, hdj_mem, hdj_sub_c⟩

private theorem filter_not_mem_length_eq (pf : List Clause) (d : Nat) (l : Lit) :
    (pf.filter (fun c => decide (d < c.length) && decide (l ∉ c))).length +
    countFatWith pf d l = fatCount pf d := by
  unfold countFatWith fatCount
  induction pf with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    by_cases hd : d < c.length <;> by_cases hl : l ∈ c
    · simp only [hd, hl, decide_true, not_true_eq_false, decide_false, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [hd, hl, decide_true, not_false_eq_true, decide_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [hd, hl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [hd, hl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem restrictProof_exists {F : Cnf} {pf : List Clause} (l : Lit) (d : Nat)
    (hpf : ResProof F pf) :
    ∃ pf', ResProof (restrictCnf F l) pf' ∧
      fatCount pf' d + countFatWith pf d l ≤ fatCount pf d := by
  rcases restrictProof_prefix l d hpf.1 pf.length (Nat.le_refl _) with ⟨pf', hderiv, hfat, hcov⟩
  rw [List.take_length] at hfat
  have hnil_mem : [] ∈ pf' := by
    rcases List.mem_iff_getElem.mp hpf.2 with ⟨i, hi, hPi⟩
    have hnotl : l ∉ pf[i] := by rw [hPi]; simp
    rcases hcov i hi hnotl with ⟨c', hc'mem, hc'sub⟩
    have hc'nil : c' = [] := by
      cases c' with
      | nil => rfl
      | cons x xs =>
        have hx := hc'sub x List.mem_cons_self
        rw [hPi] at hx
        simp [restrictClause] at hx
    exact hc'nil ▸ hc'mem
  have hsum := filter_not_mem_length_eq pf d l
  exact ⟨pf', ⟨hderiv, hnil_mem⟩, by omega⟩

/-! ### Section 6: Lifting Refutations & Combining with Unit Derivations -/

/-- Lift a refutation `pf1` of `restrictCnf F l` (width `≤ w`) back to `F` (width `≤ w + 1`):
    produces either a refutation of `F` or a derivation of `[l.neg]` from `F`. -/
private theorem liftProof_prefix {F : Cnf} {pf1 : List Clause} {l : Lit} {w : Nat}
    (hpf1 : ResDeriv (restrictCnf F l) pf1)
    (hw : proofWidth pf1 ≤ w) :
    ∀ (m : Nat) (hm : m ≤ pf1.length),
      ∃ pf' : List Clause,
        ResDeriv F pf' ∧
        proofWidth pf' ≤ w + 1 ∧
        ∀ (i : Nat) (hi : i < m),
          ∃ d' ∈ pf', SameSet d' (pf1[i]'(Nat.lt_of_lt_of_le hi hm)) ∨
                     SameSet d' (l.neg :: (pf1[i]'(Nat.lt_of_lt_of_le hi hm))) := by
  have hno_lvar : ∀ c ∈ pf1, ∀ x ∈ c, x ≠ l ∧ x ≠ l.neg := by
    apply resDeriv_lits_preserve (P := fun x => x ≠ l ∧ x ≠ l.neg) hpf1
    intro a' ha' x hx
    rcases List.mem_map.mp ha' with ⟨a, ha_filt, rfl⟩
    rcases List.mem_filter.mp ha_filt with ⟨_, hnotl⟩
    have hnotl' : l ∉ a := by simpa using hnotl
    rcases mem_restrictClause.mp hx with ⟨hxa, hne_neg⟩
    exact ⟨fun h => hnotl' (h ▸ hxa), hne_neg⟩
  have hlen_w : ∀ c ∈ pf1, c.length ≤ w := proofWidth_le_iff.mp hw
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], resDeriv_nil _, by simp [proofWidth], fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < pf1.length := by omega
    rcases ih (Nat.le_of_lt hm_lt) with ⟨pf', hpf'deriv, hpf'w, hpf'cov⟩
    let c := pf1[m]'hm_lt
    have hc_mem : c ∈ pf1 := List.getElem_mem hm_lt
    have hc_len : c.length ≤ w := hlen_w c hc_mem
    have hpf'w_all : ∀ x ∈ pf', x.length ≤ w + 1 := proofWidth_le_iff.mp hpf'w
    rcases hpf1 m hm_lt with ⟨a', ha'F, hsame, hnd⟩ | ⟨j, hj, k, hk, v, hres⟩
    · -- Axiom of `restrictCnf F l`
      rcases List.mem_map.mp ha'F with ⟨a, ha_filt, rfl⟩
      rcases List.mem_filter.mp ha_filt with ⟨haF, _⟩
      by_cases hneg_a : l.neg ∈ a
      · -- `l.neg ∈ a`: emit `l.neg :: c` as an axiom of `F`
        have hneg_not_c : l.neg ∉ c := fun h => (hno_lvar c hc_mem l.neg h).2 rfl
        have hnd' : (l.neg :: c).Nodup := List.nodup_cons.mpr ⟨hneg_not_c, hnd⟩
        have hsame' : SameSet (l.neg :: c) a := by
          intro x
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hxc)
            · exact hneg_a
            · exact (mem_restrictClause.mp ((hsame x).mp hxc)).1
          · intro hxa
            by_cases hx : x = l.neg
            · exact Or.inl hx
            · exact Or.inr ((hsame x).mpr (mem_restrictClause.mpr ⟨hxa, hx⟩))
        refine ⟨pf' ++ [l.neg :: c], resDeriv_append_axiom hpf'deriv haF hsame' hnd', ?_, ?_⟩
        · rw [proofWidth_le_iff]
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hpf'w_all x hx'
          · rcases List.mem_singleton.mp hx' with rfl
            simp only [List.length_cons]; omega
        · intro i hi
          by_cases him : i < m
          · rcases hpf'cov i him with ⟨d', hd'mem, hd's⟩
            exact ⟨d', List.mem_append_left _ hd'mem, hd's⟩
          · have heq : i = m := by omega
            subst heq
            exact ⟨l.neg :: c, List.mem_append_right _ List.mem_cons_self, Or.inr (SameSet.refl _)⟩
      · -- `l.neg ∉ a`: emit `c` itself as an axiom of `F`
        have hsame' : SameSet c a := by
          intro x
          constructor
          · intro hxc; exact (mem_restrictClause.mp ((hsame x).mp hxc)).1
          · intro hxa
            have hne : x ≠ l.neg := fun h => hneg_a (h ▸ hxa)
            exact (hsame x).mpr (mem_restrictClause.mpr ⟨hxa, hne⟩)
        refine ⟨pf' ++ [c], resDeriv_append_axiom hpf'deriv haF hsame' hnd, ?_, ?_⟩
        · rw [proofWidth_le_iff]
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hpf'w_all x hx'
          · rcases List.mem_singleton.mp hx' with rfl
            omega
        · intro i hi
          by_cases him : i < m
          · rcases hpf'cov i him with ⟨d', hd'mem, hd's⟩
            exact ⟨d', List.mem_append_left _ hd'mem, hd's⟩
          · have heq : i = m := by omega
            subst heq
            exact ⟨c, List.mem_append_right _ List.mem_cons_self, Or.inl (SameSet.refl _)⟩
    · -- Resolvent step in `pf1`: `IsResolvent pf1[j] pf1[k] v c`
      let cj := pf1[j]'(Nat.lt_trans hj hm_lt)
      let ck := pf1[k]'(Nat.lt_trans hk hm_lt)
      have hcj_mem : cj ∈ pf1 := List.getElem_mem (Nat.lt_trans hj hm_lt)
      have hck_mem : ck ∈ pf1 := List.getElem_mem (Nat.lt_trans hk hm_lt)
      have hvt_ne_neg : (⟨v, true⟩ : Lit) ≠ l.neg := (hno_lvar cj hcj_mem ⟨v, true⟩ hres.1).2
      have hvf_ne_neg : (⟨v, false⟩ : Lit) ≠ l.neg := (hno_lvar ck hck_mem ⟨v, false⟩ hres.2.1).2
      rcases hpf'cov j hj with ⟨dj, hdj_mem, hdj_s⟩
      rcases hpf'cov k hk with ⟨dk, hdk_mem, hdk_s⟩
      have hpt : ⟨v, true⟩ ∈ dj := by
        rcases hdj_s with hs | hs
        · exact (hs _).mpr hres.1
        · exact (hs _).mpr (List.mem_cons_of_mem _ hres.1)
      have hpf : ⟨v, false⟩ ∈ dk := by
        rcases hdk_s with hs | hs
        · exact (hs _).mpr hres.2.1
        · exact (hs _).mpr (List.mem_cons_of_mem _ hres.2.1)
      let d' := makeResolvent dj dk v
      have hres' : IsResolvent dj dk v d' := makeResolvent_isResolvent hpt hpf
      have hd'_same : SameSet d' c ∨ SameSet d' (l.neg :: c) := by
        rcases hdj_s with hsj | hsj <;> rcases hdk_s with hsk | hsk
        · left
          intro x
          rw [hres'.2.2.2 x, hres.2.2.2 x, hsj x, hsk x]
        · right
          intro x
          rw [hres'.2.2.2 x, List.mem_cons, hres.2.2.2 x, hsj x, hsk x, List.mem_cons]
          constructor
          · rintro (⟨hxj, hne⟩ | ⟨rfl | hxk, hne⟩)
            · exact Or.inr (Or.inl ⟨hxj, hne⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hxk, hne⟩)
          · rintro (rfl | ⟨hxj, hne⟩ | ⟨hxk, hne⟩)
            · exact Or.inr ⟨Or.inl rfl, hvf_ne_neg.symm⟩
            · exact Or.inl ⟨hxj, hne⟩
            · exact Or.inr ⟨Or.inr hxk, hne⟩
        · right
          intro x
          rw [hres'.2.2.2 x, List.mem_cons, hres.2.2.2 x, hsj x, hsk x, List.mem_cons]
          constructor
          · rintro (⟨rfl | hxj, hne⟩ | ⟨hxk, hne⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hxj, hne⟩)
            · exact Or.inr (Or.inr ⟨hxk, hne⟩)
          · rintro (rfl | ⟨hxj, hne⟩ | ⟨hxk, hne⟩)
            · exact Or.inl ⟨Or.inl rfl, hvt_ne_neg.symm⟩
            · exact Or.inl ⟨Or.inr hxj, hne⟩
            · exact Or.inr ⟨hxk, hne⟩
        · right
          intro x
          rw [hres'.2.2.2 x, List.mem_cons, hres.2.2.2 x, hsj x, hsk x, List.mem_cons, List.mem_cons]
          constructor
          · rintro (⟨rfl | hxj, hne⟩ | ⟨rfl | hxk, hne⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hxj, hne⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hxk, hne⟩)
          · rintro (rfl | ⟨hxj, hne⟩ | ⟨hxk, hne⟩)
            · exact Or.inl ⟨Or.inl rfl, hvt_ne_neg.symm⟩
            · exact Or.inl ⟨Or.inr hxj, hne⟩
            · exact Or.inr ⟨Or.inr hxk, hne⟩
      have hd'_len : d'.length ≤ w + 1 := by
        rcases hd'_same with hs | hs
        · have h1 := nodup_length_le_of_subset hres'.2.2.1 (fun x hx => (hs x).mp hx)
          omega
        · have h1 := nodup_length_le_of_subset hres'.2.2.1 (fun x hx => (hs x).mp hx)
          simp only [List.length_cons] at h1
          omega
      refine ⟨pf' ++ [d'], resDeriv_append_resolvent hpf'deriv hdj_mem hdk_mem hres', ?_, ?_⟩
      · rw [proofWidth_le_iff]
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hpf'w_all x hx'
        · rcases List.mem_singleton.mp hx' with rfl
          exact hd'_len
      · intro i hi
        by_cases him : i < m
        · rcases hpf'cov i him with ⟨e', he'mem, he's⟩
          exact ⟨e', List.mem_append_left _ he'mem, he's⟩
        · have heq : i = m := by omega
          subst heq
          exact ⟨d', List.mem_append_right _ List.mem_cons_self, hd'_same⟩

theorem liftProof_exists {F : Cnf} {pf1 : List Clause} {l : Lit} {w : Nat}
    (hpf1 : ResProof (restrictCnf F l) pf1)
    (hw : proofWidth pf1 ≤ w) :
    HasResWidthAtMost F (w + 1) ∨
    ∃ pf_unit, ResDeriv F pf_unit ∧ [l.neg] ∈ pf_unit ∧ proofWidth pf_unit ≤ w + 1 := by
  rcases liftProof_prefix hpf1.1 hw pf1.length (Nat.le_refl _) with ⟨pf', hderiv, hpw, hcov⟩
  rcases List.mem_iff_getElem.mp hpf1.2 with ⟨i, hi, hPi⟩
  rcases hcov i hi with ⟨d', hd'mem, hsame | hsame⟩
  · have hd'nil : d' = [] := by
      cases d' with
      | nil => rfl
      | cons x xs =>
        have hx := (hsame x).mp List.mem_cons_self
        rw [hPi] at hx; cases hx
    exact Or.inl ⟨pf', ⟨hderiv, hd'nil ▸ hd'mem⟩, hpw⟩
  · have hd'nd : d'.Nodup := resDeriv_nodup hderiv d' hd'mem
    have hd'unit : d' = [l.neg] := by
      rw [hPi] at hsame
      cases d' with
      | nil =>
        have := (hsame l.neg).mpr List.mem_cons_self
        cases this
      | cons x xs =>
        have hx : x = l.neg := List.mem_singleton.mp ((hsame x).mp List.mem_cons_self)
        subst hx
        cases xs with
        | nil => rfl
        | cons y ys =>
          have hy : y = l.neg :=
            List.mem_singleton.mp ((hsame y).mp (List.mem_cons_of_mem _ List.mem_cons_self))
          subst hy
          have hnot := (List.nodup_cons.mp hd'nd).1
          exact absurd List.mem_cons_self hnot
    exact Or.inr ⟨pf', hderiv, hd'unit ▸ hd'mem, hpw⟩

/-- Combine a derivation `pf_unit` of `[l.neg]` from `F` with a refutation `pf2`
    of `restrictCnf F l.neg`, keeping width `≤ w`. -/
private theorem combineWithUnit_prefix {F : Cnf} {pf_unit pf2 : List Clause} {l : Lit} {k w : Nat}
    (hF_k : ∀ a ∈ F, a.Nodup ∧ a.length ≤ k)
    (hkw : k ≤ w)
    (hU : ResDeriv F pf_unit)
    (hU_mem : [l.neg] ∈ pf_unit)
    (hUw : proofWidth pf_unit ≤ w)
    (hpf2 : ResDeriv (restrictCnf F l.neg) pf2)
    (hpf2w : proofWidth pf2 ≤ w) :
    ∀ (m : Nat) (hm : m ≤ pf2.length),
      ∃ pf' : List Clause,
        ResDeriv F pf' ∧
        [l.neg] ∈ pf' ∧
        proofWidth pf' ≤ w ∧
        ∀ (i : Nat) (hi : i < m), (pf2[i]'(Nat.lt_of_lt_of_le hi hm)) ∈ pf' := by
  have h2_all : ∀ c ∈ pf2, c.length ≤ w := proofWidth_le_iff.mp hpf2w
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨pf_unit, hU, hU_mem, hUw, fun i hi => by omega⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < pf2.length := by omega
    rcases ih (Nat.le_of_lt hm_lt) with ⟨pf', hpf'deriv, hpf'unit, hpf'w, hpf'cov⟩
    let c := pf2[m]'hm_lt
    have hc_len : c.length ≤ w := h2_all c (List.getElem_mem hm_lt)
    have hpf'w_all : ∀ x ∈ pf', x.length ≤ w := proofWidth_le_iff.mp hpf'w
    rcases hpf2 m hm_lt with ⟨a', ha'F, hsame, hnd⟩ | ⟨j, hj, k', hk', v, hres⟩
    · -- Axiom of `restrictCnf F l.neg`
      rcases List.mem_map.mp ha'F with ⟨a, ha_filt, rfl⟩
      rcases List.mem_filter.mp ha_filt with ⟨haF, _⟩
      rcases hF_k a haF with ⟨ha_nd, ha_len⟩
      by_cases hla : l ∈ a
      · -- `l ∈ a`: emit `a` as axiom of `F`, then resolve `a` with `[l.neg]` to get `c`
        have hderiv1 : ResDeriv F (pf' ++ [a]) :=
          resDeriv_append_axiom hpf'deriv haF (SameSet.refl a) ha_nd
        have ha_in1 : a ∈ pf' ++ [a] := List.mem_append_right _ List.mem_cons_self
        have hu_in1 : [l.neg] ∈ pf' ++ [a] := List.mem_append_left _ hpf'unit
        have hderiv2 : ResDeriv F ((pf' ++ [a]) ++ [c]) := by
          cases hl : l with
          | mk lv lp =>
            cases lp
            · -- `l = ⟨lv, false⟩`, `l.neg = ⟨lv, true⟩`
              have hres_ac : IsResolvent [l.neg] a lv c := by
                refine ⟨by simp [Lit.neg, hl], by simpa [hl] using hla, hnd, ?_⟩
                intro x
                rw [hsame x, mem_restrictClause, Lit.neg_neg]
                simp only [List.mem_singleton, Lit.neg, hl, Bool.not_false]
                constructor
                · rintro ⟨hxa, hne⟩; exact Or.inr ⟨hxa, hne⟩
                · rintro (⟨rfl, hne⟩ | ⟨hxa, hne⟩)
                  · exact absurd rfl hne
                  · exact ⟨hxa, hne⟩
              exact resDeriv_append_resolvent hderiv1 hu_in1 ha_in1 hres_ac
            · -- `l = ⟨lv, true⟩`, `l.neg = ⟨lv, false⟩`
              have hres_ac : IsResolvent a [l.neg] lv c := by
                refine ⟨by simpa [hl] using hla, by simp [Lit.neg, hl], hnd, ?_⟩
                intro x
                rw [hsame x, mem_restrictClause, Lit.neg_neg]
                simp only [List.mem_singleton, Lit.neg, hl, Bool.not_true]
                constructor
                · rintro ⟨hxa, hne⟩; exact Or.inl ⟨hxa, hne⟩
                · rintro (⟨hxa, hne⟩ | ⟨rfl, hne⟩)
                  · exact ⟨hxa, hne⟩
                  · exact absurd rfl hne
              exact resDeriv_append_resolvent hderiv1 ha_in1 hu_in1 hres_ac
        refine ⟨(pf' ++ [a]) ++ [c], hderiv2, List.mem_append_left _ hu_in1, ?_, ?_⟩
        · rw [proofWidth_le_iff]
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases List.mem_append.mp hx1 with hx' | hx'
            · exact hpf'w_all x hx'
            · rcases List.mem_singleton.mp hx' with rfl; omega
          · rcases List.mem_singleton.mp hx2 with rfl; exact hc_len
        · intro i hi
          by_cases him : i < m
          · exact List.mem_append_left _ (List.mem_append_left _ (hpf'cov i him))
          · have heq : i = m := by omega
            subst heq
            exact List.mem_append_right _ List.mem_cons_self
      · -- `l ∉ a`: `restrictClause a l.neg` has the same literals as `a`
        have hsame' : SameSet c a := by
          intro x
          rw [hsame x, mem_restrictClause, Lit.neg_neg]
          exact ⟨fun ⟨hxa, _⟩ => hxa, fun hxa => ⟨hxa, fun h => hla (h ▸ hxa)⟩⟩
        refine ⟨pf' ++ [c], resDeriv_append_axiom hpf'deriv haF hsame' hnd,
          List.mem_append_left _ hpf'unit, ?_, ?_⟩
        · rw [proofWidth_le_iff]
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hpf'w_all x hx'
          · rcases List.mem_singleton.mp hx' with rfl; exact hc_len
        · intro i hi
          by_cases him : i < m
          · exact List.mem_append_left _ (hpf'cov i him)
          · have heq : i = m := by omega
            subst heq
            exact List.mem_append_right _ List.mem_cons_self
    · -- Resolvent step in `pf2`
      have h1 : pf2[j]'(Nat.lt_trans hj hm_lt) ∈ pf' := hpf'cov j hj
      have h2 : pf2[k']'(Nat.lt_trans hk' hm_lt) ∈ pf' := hpf'cov k' hk'
      refine ⟨pf' ++ [c], resDeriv_append_resolvent hpf'deriv h1 h2 hres,
        List.mem_append_left _ hpf'unit, ?_, ?_⟩
      · rw [proofWidth_le_iff]
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hpf'w_all x hx'
        · rcases List.mem_singleton.mp hx' with rfl; exact hc_len
      · intro i hi
        by_cases him : i < m
        · exact List.mem_append_left _ (hpf'cov i him)
        · have heq : i = m := by omega
          subst heq
          exact List.mem_append_right _ List.mem_cons_self

theorem combineWithUnit_exists {F : Cnf} {pf_unit pf2 : List Clause} {l : Lit} {k w : Nat}
    (hF_k : ∀ a ∈ F, a.Nodup ∧ a.length ≤ k)
    (hkw : k ≤ w)
    (hU : ResDeriv F pf_unit)
    (hU_mem : [l.neg] ∈ pf_unit)
    (hUw : proofWidth pf_unit ≤ w)
    (hpf2 : ResProof (restrictCnf F l.neg) pf2)
    (hpf2w : proofWidth pf2 ≤ w) :
    HasResWidthAtMost F w := by
  rcases combineWithUnit_prefix hF_k hkw hU hU_mem hUw hpf2.1 hpf2w pf2.length (Nat.le_refl _)
    with ⟨pf', hderiv, _, hpw, hcov⟩
  rcases List.mem_iff_getElem.mp hpf2.2 with ⟨i, hi, hPi⟩
  exact ⟨pf', ⟨hderiv, hPi ▸ hcov i hi⟩, hpw⟩

/-! ### Section 7: Pigeonhole on `2 * N` Literals and Pure-Nat Monotonicity -/

def allLits (V : List Nat) : List Lit :=
  V.flatMap (fun v => [⟨v, true⟩, ⟨v, false⟩])

theorem length_allLits (V : List Nat) : (allLits V).length = 2 * V.length := by
  induction V with
  | nil => simp [allLits]
  | cons v vs ih =>
    simp only [allLits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem mem_allLits {V : List Nat} {l : Lit} :
    l ∈ allLits V ↔ l.var ∈ V := by
  unfold allLits
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact hv
  · intro hv
    refine ⟨l.var, hv, ?_⟩
    cases l with
    | mk v p => cases p <;> simp

theorem nodup_allLits {V : List Nat} (hV : V.Nodup) : (allLits V).Nodup := by
  induction V with
  | nil => simp [allLits]
  | cons v vs ih =>
    have ⟨hv, hvs⟩ := List.nodup_cons.mp hV
    simp only [allLits, List.flatMap_cons, List.cons_append, List.nil_append]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih hvs⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h1 | h2
      · cases h1
      · exact hv (mem_allLits.mp h2)
    · intro h
      exact hv (mem_allLits.mp h)

theorem clause_length_le_two_mul_vars {c : Clause} {V : List Nat}
    (hnd : c.Nodup) (hvars : ∀ l ∈ c, l.var ∈ V) :
    c.length ≤ 2 * V.length := by
  rw [← length_allLits V]
  exact nodup_length_le_of_subset hnd (fun l hl => mem_allLits.mpr (hvars l hl))

private theorem count_lits_in_clause (L : List Lit) (c : Clause)
    (_hL : L.Nodup) (hsub : ∀ x ∈ c, x ∈ L) (hc : c.Nodup) :
    c.length ≤ (L.map (fun l => if decide (l ∈ c) then 1 else 0)).sum := by
  have hfilt : ∀ M : List Lit, (M.map (fun l => if decide (l ∈ c) then 1 else 0)).sum =
      (M.filter (fun l => decide (l ∈ c))).length := by
    intro M
    induction M with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hx : x ∈ c
      · simp only [hx, decide_true, ↓reduceIte, List.length_cons, ih]; omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
  rw [hfilt L]
  exact nodup_length_le_of_subset hc (fun x hx => List.mem_filter.mpr ⟨hsub x hx, by simp [hx]⟩)

private theorem countFatWith_eq_sum_indicator (pf : List Clause) (d : Nat) (l : Lit) :
    countFatWith pf d l =
    ((pf.filter (fun c => decide (d < c.length))).map (fun c => if decide (l ∈ c) then 1 else 0)).sum := by
  unfold countFatWith
  induction pf with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    by_cases hd : d < c.length <;> by_cases hl : l ∈ c <;> simp [hd, hl, ih] <;> omega

theorem bsw_pigeonhole {V : List Nat} {pf : List Clause} {d : Nat}
    (hV : V.Nodup)
    (hpf_nd : ∀ c ∈ pf, c.Nodup)
    (hpf_vars : ∀ c ∈ pf, ∀ l ∈ c, l.var ∈ V)
    (hfat_pos : 0 < fatCount pf d) :
    ∃ l : Lit, l.var ∈ V ∧ fatCount pf d * d ≤ (2 * V.length) * countFatWith pf d l := by
  let L := allLits V
  have hL_nd : L.Nodup := nodup_allLits hV
  have hL_len : L.length = 2 * V.length := length_allLits V
  have hL_ne : L ≠ [] := by
    intro hnil
    have hVlen0 : V.length = 0 := by
      have : L.length = 0 := by rw [hnil]; rfl
      omega
    have hmem_fat : ∃ c ∈ pf, d < c.length := by
      unfold fatCount at hfat_pos
      rcases List.exists_mem_of_length_pos hfat_pos with ⟨c, hc⟩
      rcases List.mem_filter.mp hc with ⟨hcpf, hcd⟩
      exact ⟨c, hcpf, by simpa using hcd⟩
    rcases hmem_fat with ⟨c, hcpf, hcd⟩
    have hle := clause_length_le_two_mul_vars (hpf_nd c hcpf) (hpf_vars c hcpf)
    omega
  let fatClauses := pf.filter (fun c => decide (d < c.length))
  have hsum_ge : fatCount pf d * d ≤ (L.map (fun l => countFatWith pf d l)).sum := by
    have hswap : (L.map (fun l => countFatWith pf d l)).sum =
        (fatClauses.map (fun c => (L.map (fun l => if decide (l ∈ c) then 1 else 0)).sum)).sum := by
      have h1 : L.map (fun l => countFatWith pf d l) =
          L.map (fun l => (fatClauses.map (fun c => if decide (l ∈ c) then 1 else 0)).sum) := by
        apply List.map_congr_left
        intro l _
        exact countFatWith_eq_sum_indicator pf d l
      rw [h1, sum_map_swap]
    rw [hswap]
    have hle_each : ∀ c ∈ fatClauses, d ≤ (L.map (fun l => if decide (l ∈ c) then 1 else 0)).sum := by
      intro c hc
      rcases List.mem_filter.mp hc with ⟨hcpf, hcd⟩
      have hcd' : d < c.length := by simpa using hcd
      have h1 := count_lits_in_clause L c hL_nd
        (fun x hx => mem_allLits.mpr (hpf_vars c hcpf x hx)) (hpf_nd c hcpf)
      omega
    have hbound := sum_map_le_sum_map fatClauses (fun _ => d)
      (fun c => (L.map (fun l => if decide (l ∈ c) then 1 else 0)).sum) hle_each
    rw [sum_map_const] at hbound
    exact hbound
  rcases exists_ge_average L (fun l => countFatWith pf d l) (fatCount pf d) d hL_ne hsum_ge
    with ⟨l, hlL, hineq⟩
  rw [hL_len] at hineq
  exact ⟨l, mem_allLits.mp hlL, hineq⟩

/-- Pure-Nat cross-multiplied monotonicity: `(a - d) * b ≤ (b - d) * a` when `d ≤ a ≤ b`. -/
private theorem sub_mul_le_mul_sub {a b d : Nat} (hda : d ≤ a) (hab : a ≤ b) :
    (a - d) * b ≤ (b - d) * a := by
  have hdb : d ≤ b := Nat.le_trans hda hab
  have h1 : (a - d) * b + d * b = a * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hda]
  have h2 : (b - d) * a + d * a = b * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hdb]
  have hda_db : d * a ≤ d * b := Nat.mul_le_mul_left d hab
  have hab_comm : a * b = b * a := Nat.mul_comm a b
  omega

private theorem pow_mul_pow_le {a b d r : Nat} (hda : d ≤ a) (hab : a ≤ b) :
    (a - d) ^ r * b ^ r ≤ (b - d) ^ r * a ^ r := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (sub_mul_le_mul_sub hda hab) r

/-! ### Section 8: Ben-Sasson–Wigderson (2001) Width-Size Theorem -/

private theorem bsw_width_size_varList :
    ∀ (N : Nat) (V : List Nat) (F : Cnf) (k d r : Nat) (pf : List Clause),
      V.length = N →
      V.Nodup →
      IsKCnfOnVarList F V k →
      ResProof F pf →
      (2 * N - d) ^ r * fatCount pf d < (2 * N) ^ r →
      HasResWidthAtMost F (max k d + r) := by
  intro N
  induction N with
  | zero =>
    intro V F k d r pf hVlen _ hF hpf _
    have hVnil : V = [] := List.eq_nil_of_length_eq_zero hVlen
    have hfat0 : fatCount pf d = 0 := by
      by_cases h0 : fatCount pf d = 0
      · exact h0
      · have hpos : 0 < fatCount pf d := Nat.pos_of_ne_zero h0
        unfold fatCount at hpos
        rcases List.exists_mem_of_length_pos hpos with ⟨c, hc⟩
        rcases List.mem_filter.mp hc with ⟨hcpf, hcd⟩
        have hcd' : d < c.length := by simpa using hcd
        have hvars : ∀ x ∈ c, x.var ∈ V :=
          resDeriv_lits_preserve hpf.1 (fun a ha x hx => (hF a ha).2.2 x hx) c hcpf
        have hle := clause_length_le_two_mul_vars (resDeriv_nodup hpf.1 c hcpf) hvars
        omega
    exact ⟨pf, hpf, Nat.le_trans (proofWidth_le_of_fatCount_zero hfat0) (by omega)⟩
  | succ N' ih =>
    intro V F k d r pf hVlen hVnd hF hpf hlt
    let M := fatCount pf d
    by_cases hM0 : M = 0
    · exact ⟨pf, hpf, Nat.le_trans (proofWidth_le_of_fatCount_zero hM0) (by omega)⟩
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      have hpf_nd : ∀ c ∈ pf, c.Nodup := resDeriv_nodup hpf.1
      have hpf_vars : ∀ c ∈ pf, ∀ x ∈ c, x.var ∈ V :=
        resDeriv_lits_preserve hpf.1 (fun a ha x hx => (hF a ha).2.2 x hx)
      -- Since `M > 0`, there is a fat clause, forcing `d < 2 * (N' + 1)`
      have hd_lt : d < 2 * (N' + 1) := by
        unfold fatCount at hMpos
        rcases List.exists_mem_of_length_pos hMpos with ⟨c, hc⟩
        rcases List.mem_filter.mp hc with ⟨hcpf, hcd⟩
        have hcd' : d < c.length := by simpa using hcd
        have hle := clause_length_le_two_mul_vars (hpf_nd c hcpf) (hpf_vars c hcpf)
        omega
      -- `r` must be `≥ 1`
      cases r with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at hlt
        omega
      | succ r' =>
        -- Pigeonhole picks a frequent literal `l` with `l.var ∈ V`
        rcases bsw_pigeonhole hVnd hpf_nd hpf_vars hMpos with ⟨l, hlV, hpig⟩
        rw [hVlen] at hpig
        let V' := V.erase l.var
        have hV'nd : V'.Nodup := List.Nodup.erase l.var hVnd
        have hV'len : V'.length = N' := by
          have h1 := List.length_erase_of_mem hlV
          simp only [V', h1, hVlen]
          omega
        -- Branch 1: restrict by `l`
        let F1 := restrictCnf F l
        have hF1 : IsKCnfOnVarList F1 V' k := isKCnfOnVarList_restrictCnf hF
        rcases restrictProof_exists l d hpf with ⟨pf1, hpf1, hfat1_le⟩
        have hW1 : HasResWidthAtMost F1 (max k d + r') := by
          let M1 := fatCount pf1 d
          by_cases hM10 : M1 = 0
          · exact ⟨pf1, hpf1, Nat.le_trans (proofWidth_le_of_fatCount_zero hM10) (by omega)⟩
          · have hM1pos : 0 < M1 := Nat.pos_of_ne_zero hM10
            have hpf1_vars : ∀ c ∈ pf1, ∀ x ∈ c, x.var ∈ V' :=
              resDeriv_lits_preserve hpf1.1 (fun a ha x hx => (hF1 a ha).2.2 x hx)
            have hd_lt' : d < 2 * N' := by
              unfold fatCount at hM1pos
              rcases List.exists_mem_of_length_pos hM1pos with ⟨c, hc⟩
              rcases List.mem_filter.mp hc with ⟨hcpf1, hcd⟩
              have hcd' : d < c.length := by simpa using hcd
              have hle := clause_length_le_two_mul_vars (resDeriv_nodup hpf1.1 c hcpf1) (hpf1_vars c hcpf1)
              omega
            -- Pure-Nat arithmetic showing `(2 * N' - d)^r' * M1 < (2 * N')^r'`
            have hstep1 : 2 * (N' + 1) * M1 ≤ (2 * (N' + 1) - d) * M := by
              have hm_le : countFatWith pf d l ≤ M := countFatWith_le_fatCount pf d l
              have h1 : 2 * (N' + 1) * M1 + 2 * (N' + 1) * countFatWith pf d l ≤
                  2 * (N' + 1) * M := by
                rw [← Nat.mul_add]
                exact Nat.mul_le_mul_left _ hfat1_le
              have h2 : (2 * (N' + 1) - d) * M + d * M = 2 * (N' + 1) * M := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hd_lt)]
              have h3 : d * M ≤ 2 * (N' + 1) * countFatWith pf d l := by
                rw [Nat.mul_comm]
                exact hpig
              omega
            have hmono : (2 * N' - d) ^ r' * (2 * (N' + 1)) ^ r' ≤
                (2 * (N' + 1) - d) ^ r' * (2 * N') ^ r' :=
              pow_mul_pow_le (Nat.le_of_lt hd_lt') (by omega)
            have h2N'_pos : 0 < (2 * N') ^ r' := Nat.pow_pos (by omega)
            have h2N_pos : 0 < (2 * (N' + 1)) ^ (r' + 1) := Nat.pow_pos (by omega)
            have hprod_lt :
                ((2 * N' - d) ^ r' * M1) * (2 * (N' + 1)) ^ (r' + 1) <
                (2 * N') ^ r' * (2 * (N' + 1)) ^ (r' + 1) := by
              calc
                ((2 * N' - d) ^ r' * M1) * (2 * (N' + 1)) ^ (r' + 1)
                    = ((2 * N' - d) ^ r' * (2 * (N' + 1)) ^ r') * (2 * (N' + 1) * M1) := by
                      rw [Nat.pow_succ]; ac_rfl
                _ ≤ ((2 * (N' + 1) - d) ^ r' * (2 * N') ^ r') * ((2 * (N' + 1) - d) * M) :=
                      Nat.mul_le_mul hmono hstep1
                _ = ((2 * (N' + 1) - d) ^ (r' + 1) * M) * (2 * N') ^ r' := by
                      rw [Nat.pow_succ]; ac_rfl
                _ < (2 * (N' + 1)) ^ (r' + 1) * (2 * N') ^ r' :=
                      Nat.mul_lt_mul_of_pos_right hlt h2N'_pos
                _ = (2 * N') ^ r' * (2 * (N' + 1)) ^ (r' + 1) := Nat.mul_comm _ _
            have hlt1 : (2 * N' - d) ^ r' * M1 < (2 * N') ^ r' :=
              Nat.lt_of_mul_lt_mul_right hprod_lt
            exact ih V' F1 k d r' pf1 hV'len hV'nd hF1 hpf1 hlt1
        -- Lift the narrow refutation of `F1` back to `F`
        rcases hW1 with ⟨pf1_s, hpf1_s, hpf1_sw⟩
        rcases liftProof_exists hpf1_s hpf1_sw with hDone | ⟨pf_unit, hUderiv, hUmem, hUw⟩
        · have heq : max k d + r' + 1 = max k d + (r' + 1) := by omega
          exact heq ▸ hDone
        · -- Branch 2: restrict by `l.neg` with the SAME `r = r' + 1`
          let F2 := restrictCnf F l.neg
          have hF2 : IsKCnfOnVarList F2 V' k := by
            have := isKCnfOnVarList_restrictCnf (l := l.neg) hF
            simpa [Lit.var_neg, V'] using this
          rcases restrictProof_exists l.neg d hpf with ⟨pf2, hpf2, hfat2_le⟩
          have hW2 : HasResWidthAtMost F2 (max k d + (r' + 1)) := by
            let M2 := fatCount pf2 d
            by_cases hM20 : M2 = 0
            · exact ⟨pf2, hpf2, Nat.le_trans (proofWidth_le_of_fatCount_zero hM20) (by omega)⟩
            · have hM2pos : 0 < M2 := Nat.pos_of_ne_zero hM20
              have hpf2_vars : ∀ c ∈ pf2, ∀ x ∈ c, x.var ∈ V' :=
                resDeriv_lits_preserve hpf2.1 (fun a ha x hx => (hF2 a ha).2.2 x hx)
              have hd_lt' : d < 2 * N' := by
                unfold fatCount at hM2pos
                rcases List.exists_mem_of_length_pos hM2pos with ⟨c, hc⟩
                rcases List.mem_filter.mp hc with ⟨hcpf2, hcd⟩
                have hcd' : d < c.length := by simpa using hcd
                have hle := clause_length_le_two_mul_vars (resDeriv_nodup hpf2.1 c hcpf2) (hpf2_vars c hcpf2)
                omega
              have hM2_le : M2 ≤ M := by omega
              have hmono2 : (2 * N' - d) ^ (r' + 1) * (2 * (N' + 1)) ^ (r' + 1) ≤
                  (2 * (N' + 1) - d) ^ (r' + 1) * (2 * N') ^ (r' + 1) :=
                pow_mul_pow_le (Nat.le_of_lt hd_lt') (by omega)
              have h2N'_pos : 0 < (2 * N') ^ (r' + 1) := Nat.pow_pos (by omega)
              have hprod_lt2 :
                  ((2 * N' - d) ^ (r' + 1) * M2) * (2 * (N' + 1)) ^ (r' + 1) <
                  (2 * N') ^ (r' + 1) * (2 * (N' + 1)) ^ (r' + 1) := by
                calc
                  ((2 * N' - d) ^ (r' + 1) * M2) * (2 * (N' + 1)) ^ (r' + 1)
                      = ((2 * N' - d) ^ (r' + 1) * (2 * (N' + 1)) ^ (r' + 1)) * M2 := by ac_rfl
                  _ ≤ ((2 * (N' + 1) - d) ^ (r' + 1) * (2 * N') ^ (r' + 1)) * M :=
                        Nat.mul_le_mul hmono2 hM2_le
                  _ = ((2 * (N' + 1) - d) ^ (r' + 1) * M) * (2 * N') ^ (r' + 1) := by ac_rfl
                  _ < (2 * (N' + 1)) ^ (r' + 1) * (2 * N') ^ (r' + 1) :=
                        Nat.mul_lt_mul_of_pos_right hlt h2N'_pos
                  _ = (2 * N') ^ (r' + 1) * (2 * (N' + 1)) ^ (r' + 1) := Nat.mul_comm _ _
              have hlt2 : (2 * N' - d) ^ (r' + 1) * M2 < (2 * N') ^ (r' + 1) :=
                Nat.lt_of_mul_lt_mul_right hprod_lt2
              exact ih V' F2 k d (r' + 1) pf2 hV'len hV'nd hF2 hpf2 hlt2
          rcases hW2 with ⟨pf2_s, hpf2_s, hpf2_sw⟩
          have hUw' : proofWidth pf_unit ≤ max k d + (r' + 1) := by omega
          exact combineWithUnit_exists (fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩)
            (by omega) hUderiv hUmem hUw' hpf2_s hpf2_sw

/-- Exact Finite Integer Ben-Sasson–Wigderson (2001) Width-Size Theorem.
    Applies unconditionally to EVERY resolution refutation `pf` of `F`. -/
theorem bsw_width_size_nat
    {F : Cnf} {N k d r : Nat} {pf : List Clause}
    (hF : IsKCnfOnVars F N k)
    (hpf : ResProof F pf)
    (hd : d ≤ 2 * N)
    (hlt : (2 * N - d) ^ r * fatCount pf d < (2 * N) ^ r) :
    HasResWidthAtMost F (max k d + r) := by
  have _ := hd
  exact bsw_width_size_varList N (List.range N) F k d r pf
    List.length_range List.nodup_range (isKCnfOnVars_iff_range.mp hF) hpf hlt

/-- Exponential Size Lower Bound Corollary of Ben-Sasson–Wigderson (2001). -/
theorem bsw_exp_size_lower_bound
    {F : Cnf} {N k w d r : Nat} {pf : List Clause}
    (hF : IsKCnfOnVars F N k)
    (hw : minResWidthGt F w)
    (hwr : max k d + r ≤ w)
    (hd : d ≤ 2 * N)
    (hpf : ResProof F pf) :
    (2 * N) ^ r ≤ (2 * N - d) ^ r * fatCount pf d ∧
    (2 * N) ^ r ≤ (2 * N - d) ^ r * pf.length := by
  have hfat : (2 * N) ^ r ≤ (2 * N - d) ^ r * fatCount pf d := by
    by_cases hle : (2 * N) ^ r ≤ (2 * N - d) ^ r * fatCount pf d
    · exact hle
    · have hlt' : (2 * N - d) ^ r * fatCount pf d < (2 * N) ^ r := by omega
      rcases bsw_width_size_nat hF hpf hd hlt' with ⟨pf', hpf', hpw⟩
      have hgt := hw pf' hpf'
      omega
  have hlen : (2 * N) ^ r ≤ (2 * N - d) ^ r * pf.length :=
    Nat.le_trans hfat (Nat.mul_le_mul_left _ (fatCount_le_length pf d))
  exact ⟨hfat, hlen⟩

/-! ### Section 9: Computable Resolution Proof Checker & Self-Tests -/

inductive ResStep where
  | ax (axiomIdx : Nat) (clause : Clause)
  | res (leftIdx rightIdx var : Nat) (clause : Clause)
  deriving DecidableEq, Repr

def ResStep.clause : ResStep → Clause
  | .ax _ c => c
  | .res _ _ _ c => c

def clauseSubsetB (c1 c2 : Clause) : Bool :=
  c1.all (fun l => c2.contains l)

def sameSetB (c1 c2 : Clause) : Bool :=
  clauseSubsetB c1 c2 && clauseSubsetB c2 c1

def nodupB : Clause → Bool
  | [] => true
  | l :: ls => !(ls.contains l) && nodupB ls

def isResolventB (c1 c2 : Clause) (v : Nat) (c : Clause) : Bool :=
  let lp : Lit := ⟨v, true⟩
  let ln : Lit := ⟨v, false⟩
  c1.contains lp &&
  c2.contains ln &&
  nodupB c &&
  (c1.all (fun l => l == lp || c.contains l)) &&
  (c2.all (fun l => l == ln || c.contains l)) &&
  (c.all (fun l => (c1.contains l && l != lp) || (c2.contains l && l != ln)))

def checkStepAt (F : Cnf) (steps : List ResStep) (i : Nat) (s : ResStep) : Bool :=
  match s with
  | .ax aIdx c =>
    match F[aIdx]? with
    | some a => sameSetB c a && nodupB c
    | none => false
  | .res j k v c =>
    decide (j < i) && decide (k < i) &&
    match steps[j]?, steps[k]? with
    | some sj, some sk => isResolventB sj.clause sk.clause v c
    | _, _ => false

def checkStepsAux (F : Cnf) (steps : List ResStep) : Nat → List ResStep → Bool
  | _, [] => true
  | i, s :: rest => checkStepAt F steps i s && checkStepsAux F steps (i + 1) rest

def checkResProof (F : Cnf) (steps : List ResStep) : Bool :=
  checkStepsAux F steps 0 steps && (steps.map ResStep.clause).contains []

private theorem mem_of_contains {α : Type _} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : xs.contains x = true) : x ∈ xs :=
  List.contains_iff_mem.mp h

private theorem contains_of_mem {α : Type _} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : x ∈ xs) : xs.contains x = true :=
  List.contains_iff_mem.mpr h

theorem clauseSubsetB_sound {c1 c2 : Clause} (h : clauseSubsetB c1 c2 = true) :
    SubClause c1 c2 := by
  intro l hl
  have hall := List.all_eq_true.mp h l hl
  exact mem_of_contains hall

theorem sameSetB_sound {c1 c2 : Clause} (h : sameSetB c1 c2 = true) :
    SameSet c1 c2 := by
  simp only [sameSetB, Bool.and_eq_true] at h
  intro l
  exact ⟨clauseSubsetB_sound h.1 l, clauseSubsetB_sound h.2 l⟩

theorem nodupB_sound {c : Clause} (h : nodupB c = true) : c.Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have := contains_of_mem hmem
    rw [h.1] at this
    cases this

theorem isResolventB_sound {c1 c2 c : Clause} {v : Nat}
    (h : isResolventB c1 c2 v c = true) :
    IsResolvent c1 c2 v c := by
  simp only [isResolventB, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, hnd⟩, hsub1⟩, hsub2⟩, hsubc⟩
  refine ⟨mem_of_contains h1, mem_of_contains h2, nodupB_sound hnd, ?_⟩
  intro l
  constructor
  · intro hlc
    have hmem := List.all_eq_true.mp hsubc l hlc
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hmem
    rcases hmem with ⟨hc1, hne1⟩ | ⟨hc2, hne2⟩
    · exact Or.inl ⟨mem_of_contains hc1, hne1⟩
    · exact Or.inr ⟨mem_of_contains hc2, hne2⟩
  · rintro (⟨hl1, hne1⟩ | ⟨hl2, hne2⟩)
    · have hmem := List.all_eq_true.mp hsub1 l hl1
      simp only [Bool.or_eq_true, beq_iff_eq] at hmem
      rcases hmem with heq | hct
      · exact absurd heq hne1
      · exact mem_of_contains hct
    · have hmem := List.all_eq_true.mp hsub2 l hl2
      simp only [Bool.or_eq_true, beq_iff_eq] at hmem
      rcases hmem with heq | hct
      · exact absurd heq hne2
      · exact mem_of_contains hct

private theorem checkStepsAux_sound (F : Cnf) (steps : List ResStep) :
    ∀ (offset : Nat) (rem : List ResStep),
      (∀ (r : Nat) (hr : r < rem.length),
        ∃ (hi : offset + r < steps.length), rem[r]'hr = steps[offset + r]'hi) →
      checkStepsAux F steps offset rem = true →
      ∀ (r : Nat) (hr : r < rem.length),
        checkStepAt F steps (offset + r) (rem[r]'hr) = true := by
  intro offset rem
  induction rem generalizing offset with
  | nil => intro _ _ r hr; simp at hr
  | cons s rest ih =>
    intro halign hchk r hr
    simp only [checkStepsAux, Bool.and_eq_true] at hchk
    cases r with
    | zero => simpa using hchk.1
    | succ r' =>
      have halign' : ∀ (r0 : Nat) (hr0 : r0 < rest.length),
          ∃ (hi : offset + 1 + r0 < steps.length), rest[r0]'hr0 = steps[offset + 1 + r0]'hi := by
        intro r0 hr0
        have hr0' : r0 + 1 < (s :: rest).length := by simp; omega
        rcases halign (r0 + 1) hr0' with ⟨hi, heq⟩
        have hidx : offset + (r0 + 1) = offset + 1 + r0 := by omega
        refine ⟨hidx ▸ hi, ?_⟩
        simpa [hidx] using heq
      have hres := ih (offset + 1) halign' hchk.2 r' (by simp at hr; omega)
      have hidx : offset + (r' + 1) = offset + 1 + r' := by omega
      simpa [hidx] using hres

theorem checkResProof_sound {F : Cnf} {steps : List ResStep}
    (h : checkResProof F steps = true) :
    ResProof F (steps.map ResStep.clause) := by
  simp only [checkResProof, Bool.and_eq_true] at h
  rcases h with ⟨hsteps, hnil⟩
  have hstep_at : ∀ (i : Nat) (hi : i < steps.length),
      checkStepAt F steps i (steps[i]'hi) = true := by
    intro i hi
    have halign : ∀ (r : Nat) (hr : r < steps.length),
        ∃ (hi' : 0 + r < steps.length), steps[r]'hr = steps[0 + r]'hi' := by
      intro r hr
      exact ⟨by simpa using hr, by simp⟩
    have := checkStepsAux_sound F steps 0 steps halign hsteps i hi
    simpa using this
  refine ⟨?_, mem_of_contains hnil⟩
  intro i hi
  have hi' : i < steps.length := by simpa using hi
  have hchk := hstep_at i hi'
  cases hs : steps[i]'hi' with
  | ax aIdx c =>
    rw [hs] at hchk
    simp only [checkStepAt] at hchk
    cases hFa : F[aIdx]? with
    | none => rw [hFa] at hchk; cases hchk
    | some a =>
      rw [hFa] at hchk
      simp only [Bool.and_eq_true] at hchk
      left
      refine ⟨a, List.mem_of_getElem? hFa, ?_, ?_⟩
      · simpa [hs, ResStep.clause] using sameSetB_sound hchk.1
      · simpa [hs, ResStep.clause] using nodupB_sound hchk.2
  | res j k v c =>
    rw [hs] at hchk
    simp only [checkStepAt, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hj, hk⟩, hresb⟩
    have hj_len : j < steps.length := Nat.lt_trans hj hi'
    have hk_len : k < steps.length := Nat.lt_trans hk hi'
    rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem hk_len] at hresb
    right
    refine ⟨j, hj, k, hk, v, ?_⟩
    simpa [hs, ResStep.clause] using isResolventB_sound hresb

theorem checkResProof_unsat {F : Cnf} {steps : List ResStep}
    (h : checkResProof F steps = true) :
    Unsatisfiable F :=
  resProof_sound (checkResProof_sound h)

/-! #### Kernel Self-Tests (Positive Refutation + Invalid Proof Rejection) -/

def sampleUnsatCnf : Cnf :=
  [ [⟨0, true⟩, ⟨1, true⟩],
    [⟨0, true⟩, ⟨1, false⟩],
    [⟨0, false⟩, ⟨1, true⟩],
    [⟨0, false⟩, ⟨1, false⟩] ]

def sampleValidSteps : List ResStep :=
  [ .ax 0 [⟨0, true⟩, ⟨1, true⟩],
    .ax 1 [⟨0, true⟩, ⟨1, false⟩],
    .ax 2 [⟨0, false⟩, ⟨1, true⟩],
    .ax 3 [⟨0, false⟩, ⟨1, false⟩],
    .res 0 1 1 [⟨0, true⟩],
    .res 2 3 1 [⟨0, false⟩],
    .res 4 5 0 [] ]

theorem sample_res_proof_valid :
    checkResProof sampleUnsatCnf sampleValidSteps = true := rfl

theorem sample_unsat_via_checker : Unsatisfiable sampleUnsatCnf :=
  checkResProof_unsat sample_res_proof_valid

/-- Forged resolvent dropping a non-pivot literal (`⟨0, true⟩` dropped). -/
def sampleForgedResolventSteps : List ResStep :=
  [ .ax 0 [⟨0, true⟩, ⟨1, true⟩],
    .ax 1 [⟨0, true⟩, ⟨1, false⟩],
    .res 0 1 1 [] ]

theorem invalid_res_proof_rejected :
    checkResProof sampleUnsatCnf sampleForgedResolventSteps = false := rfl

/-- Forged step resolving on a variable not present as pivot. -/
def sampleMissingPivotSteps : List ResStep :=
  [ .ax 0 [⟨0, true⟩, ⟨1, true⟩],
    .ax 2 [⟨0, false⟩, ⟨1, true⟩],
    .res 0 1 1 [⟨0, true⟩, ⟨0, false⟩],
    .res 0 1 0 [⟨1, true⟩] ]

theorem invalid_res_proof_missing_pivot_rejected :
    checkResProof sampleUnsatCnf sampleMissingPivotSteps = false := rfl

/-- Valid derivation that does NOT derive the empty clause. -/
def sampleNoEmptySteps : List ResStep :=
  [ .ax 0 [⟨0, true⟩, ⟨1, true⟩],
    .ax 1 [⟨0, true⟩, ⟨1, false⟩],
    .res 0 1 1 [⟨0, true⟩] ]

theorem invalid_res_proof_no_empty_rejected :
    checkResProof sampleUnsatCnf sampleNoEmptySteps = false := rfl

/-- Invalid forward reference (`j ≥ i`). -/
def sampleForwardRefSteps : List ResStep :=
  [ .res 1 2 0 [],
    .ax 0 [⟨0, true⟩, ⟨1, true⟩],
    .ax 1 [⟨0, true⟩, ⟨1, false⟩] ]

theorem invalid_res_proof_forward_ref_rejected :
    checkResProof sampleUnsatCnf sampleForwardRefSteps = false := rfl

end UniverseMcsp
