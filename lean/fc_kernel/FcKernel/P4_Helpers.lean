import FcKernel.CertHelpers

namespace FcKernel.P4

open FcKernel

/-!
# Phase 4 Pure-Kernel Helpers for Prior-Track JSONL & Batch 3 Certificate Replay

Zero `sorry`, zero `native_decide`, zero extra axioms.
Provides fast term-mode CNF variable relabeling (`cnf_relabel`), protected-graph switch-restriction
bridges (`fcLB_restrict_protected_of_cnf`), and `MonLB` (`fcLB_implies_monLB`).
-/

/-- Monotone circuit lower bound predicate `B_mon(f) ≥ n`. -/
def MonLB {α : Type} (f : BoolFn α) (n : Nat) : Prop :=
  ∀ C : Circuit α, C.WellFormed → C.IsMonotone → C.eval = f → n ≤ C.size

theorem fcLB_implies_monLB {α : Type} {f : BoolFn α} {n : Nat} (h : FcLB f n) : MonLB f n :=
  fun C hwf _ hev => h C hwf hev

/-- Fast lookup-table variable map (defaults to identity outside list bounds). -/
def mapVar (m : List Nat) (x : Nat) : Nat :=
  m.getD x x

/-- Sort and deduplicate a clause using `insertVar`. -/
def sortClause (c : Clause) : Clause :=
  c.foldl (fun acc v => insertVar v acc) []

/-- Map every variable in every clause via `mapVar m` and canonically sort each clause. -/
def mapClauses (m : List Nat) (f : CNF) : CNF :=
  f.map (fun c => sortClause (c.map (mapVar m)))

theorem mem_sortClause_iff (c : Clause) (y : Nat) :
    y ∈ sortClause c ↔ y ∈ c := by
  unfold sortClause
  suffices ∀ acc, y ∈ c.foldl (fun acc v => insertVar v acc) acc ↔ y ∈ acc ∨ y ∈ c by
    simpa using this []
  induction c with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_insertVar_iff, List.mem_cons]
    constructor
    · rintro ((rfl | ha) | hr)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inr hr)
    · rintro (ha | rfl | hr)
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr

theorem evalClause_sortClause (c : Clause) (env : Nat → Bool) :
    evalClause (sortClause c) env = evalClause c env := by
  apply Bool.eq_iff_iff.mpr
  rw [evalClause_iff, evalClause_iff]
  constructor
  · rintro ⟨v, hv, hev⟩; exact ⟨v, (mem_sortClause_iff c v).mp hv, hev⟩
  · rintro ⟨v, hv, hev⟩; exact ⟨v, (mem_sortClause_iff c v).mpr hv, hev⟩

theorem evalClause_map (φ : Nat → Nat) (c : Clause) (env : Nat → Bool) :
    evalClause (c.map φ) env = evalClause c (fun y => env (φ y)) := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalClause, List.any_cons]
    rw [← evalClause, ← evalClause, ih]

theorem evalCNF_mapClauses (m : List Nat) (f : CNF) (env : Nat → Bool) :
    evalCNF (mapClauses m f) env = evalCNF f (fun y => env (mapVar m y)) := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [mapClauses, List.map_cons, evalCNF, List.all_cons]
    rw [evalClause_sortClause, evalClause_map]
    change (evalClause c (fun y => env (mapVar m y)) && evalCNF (mapClauses m cs) env) =
           (evalClause c (fun y => env (mapVar m y)) && evalCNF cs (fun y => env (mapVar m y)))
    rw [ih]

/-- Pure-kernel CNF variable relabeling bridge:
    if mapping variables of `f_src` by `m` yields the exact same clause set as `f_tgt`,
    then `FcLB (evalCNF f_tgt) k` transfers to `FcLB (evalCNF f_src) k` via two `rfl`s! -/
theorem cnf_relabel {f_src f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m f_src).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m f_src).contains c) = true)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (evalCNF f_src) k := by
  apply fcLB_of_var_equiv (mapVar m) hlb
  intro env
  rw [← evalCNF_mapClauses m f_src env]
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  rw [List.all_eq_true] at h12 h21
  constructor
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h21 c hc))
  · intro h c hc; exact h c (List.contains_iff_mem.mp (h12 c hc))

/-- Bridge a CNF lower bound directly to `protectedFn G` up to variable relabeling `m`. -/
theorem fcLB_protected_of_cnf_relabel {G : FinGraph} {f_tgt : CNF} {k : Nat} (m : List Nat)
    (h12 : (mapClauses m (protectedCNF G)).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m (protectedCNF G)).contains c) = true)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (protectedFn G) k :=
  cnf_relabel m h12 h21 hlb

/-- Bridge a CNF lower bound directly to `restrictFn (protectedFn G) u false` via variable relabeling `m`. -/
theorem fcLB_restrict_protected_of_cnf {G : FinGraph} {u k : Nat} {f_tgt : CNF} (m : List Nat)
    (hn : isNormCNF (protectedCNF G) = true)
    (h12 : (mapClauses m (restrictCNF (protectedCNF G) u false)).all (fun c => f_tgt.contains c) = true)
    (h21 : f_tgt.all (fun c => (mapClauses m (restrictCNF (protectedCNF G) u false)).contains c) = true)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (restrictFn (protectedFn G) u false) k := by
  have heq : restrictFn (protectedFn G) u false =
             evalCNF (restrictCNF (protectedCNF G) u false) :=
    restrictFn_eq_evalCNF hn rfl
  rw [heq]
  exact cnf_relabel m h12 h21 hlb

/-- Bridge a CNF lower bound to `coverFn G` allowing clause permutation. -/
theorem fcLB_cover_of_cnf_perm {G : FinGraph} {f : CNF} {k : Nat}
    (h12 : f.all (fun c => (coverCNF G).contains c) = true)
    (h21 : (coverCNF G).all (fun c => f.contains c) = true)
    (hlb : FcLB (evalCNF f) k) :
    FcLB (coverFn G) k :=
  fcLB_of_cnf_perm h12 h21 hlb

end FcKernel.P4
