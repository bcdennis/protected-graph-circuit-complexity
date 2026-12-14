/-
  WidthGame.lean
  Pure Init/Std Lean 4.36.0 formalization of:
  1. Atserias–Dalmau (2008) w-Pebble Consistency Game (`atserias_dalmau_width_game`).
  2. Parameterized 3-regular Tseitin Expander width lower bound
     (`tseitin_expander_duplicator_wins`, `tseitin_expander_width_lb`),
     handshake unsatisfiability (`tseitin_unsat`), and exponential Resolution
     size lower bound (`tseitin_expander_exp_res_lb`) via Ben-Sasson–Wigderson.
  3. Concrete Petersen graph (10 vertices, 15 edges, 3-regular, expansion > 4)
     instantiation in 100% pure Lean kernel (`petersen_tseitin_width_lb`,
     `petersen_tseitin_res_lb`).
-/

import BswWidthSize

namespace UniverseMcsp

/-! ### Section 1: Partial Assignments & Atserias–Dalmau (2008) Pebble Width Game -/

structure PartialAssign where
  entries : List (Nat × Bool)
  nodup : (entries.map Prod.fst).Nodup

def PartialAssign.size (ρ : PartialAssign) : Nat := ρ.entries.length

def emptyAssign : PartialAssign := ⟨[], List.nodup_nil⟩

def SubAssign (σ ρ : PartialAssign) : Prop :=
  ∀ p, p ∈ σ.entries → p ∈ ρ.entries

private theorem map_fst_filter_nodup {entries : List (Nat × Bool)} {q : Nat × Bool → Bool}
    (h : (entries.map Prod.fst).Nodup) :
    ((entries.filter q).map Prod.fst).Nodup := by
  induction entries with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.filter_cons]
    cases q p
    · exact ih h.2
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨r, hr, hr1⟩
      have hrps : r ∈ ps := (List.mem_filter.mp hr).1
      exact h.1 (List.mem_map.mpr ⟨r, hrps, hr1⟩)

def PartialAssign.restrictTo (ρ : PartialAssign) (vars : List Nat) : PartialAssign :=
  ⟨ρ.entries.filter (fun p => vars.contains p.1), map_fst_filter_nodup ρ.nodup⟩

def PartialAssign.insert (ρ : PartialAssign) (v : Nat) (b : Bool) : PartialAssign :=
  ⟨(v, b) :: ρ.entries.filter (fun p => p.1 != v), by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, map_fst_filter_nodup ρ.nodup⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨r, hr, hr1⟩
    have hne := (List.mem_filter.mp hr).2
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne hr1⟩

def PartialAssign.falsifiesLit (ρ : PartialAssign) (l : Lit) : Prop :=
  (l.var, !l.pos) ∈ ρ.entries

def PartialAssign.falsifiesClause (ρ : PartialAssign) (c : Clause) : Prop :=
  ∀ l ∈ c, ρ.falsifiesLit l

def Extends (α : Nat → Bool) (ρ : PartialAssign) : Prop :=
  ∀ p ∈ ρ.entries, α p.1 = p.2

theorem PartialAssign.subAssign_restrictTo (ρ : PartialAssign) (vars : List Nat) :
    SubAssign (ρ.restrictTo vars) ρ := by
  intro p hp
  exact (List.mem_filter.mp hp).1

theorem PartialAssign.size_restrictTo_le (ρ : PartialAssign) (vars : List Nat) :
    (ρ.restrictTo vars).size ≤ vars.length := by
  unfold PartialAssign.size PartialAssign.restrictTo
  have hlen : ((ρ.entries.filter (fun p => vars.contains p.1)).map Prod.fst).length =
      (ρ.entries.filter (fun p => vars.contains p.1)).length := List.length_map _
  rw [← hlen]
  apply nodup_length_le_of_subset (map_fst_filter_nodup ρ.nodup)
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hct := (List.mem_filter.mp hp).2
  exact List.contains_iff_mem.mp hct

theorem PartialAssign.insert_entries_of_not_mem (ρ : PartialAssign) (v : Nat) (b : Bool)
    (hv : ∀ b', (v, b') ∉ ρ.entries) :
    (ρ.insert v b).entries = (v, b) :: ρ.entries := by
  unfold PartialAssign.insert
  simp only [List.cons.injEq, true_and]
  apply List.filter_eq_self.mpr
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  intro heq
  cases p with
  | mk pv pb =>
    simp only at heq
    subst heq
    exact hv pb hp

theorem PartialAssign.size_insert_of_not_mem (ρ : PartialAssign) (v : Nat) (b : Bool)
    (hv : ∀ b', (v, b') ∉ ρ.entries) :
    (ρ.insert v b).size = ρ.size + 1 := by
  unfold PartialAssign.size
  rw [ρ.insert_entries_of_not_mem v b hv, List.length_cons]

theorem PartialAssign.size_le_of_subAssign {σ ρ : PartialAssign} (h : SubAssign σ ρ) :
    σ.size ≤ ρ.size := by
  unfold PartialAssign.size
  have h1 : (σ.entries.map Prod.fst).length = σ.entries.length := List.length_map _
  have h2 : (ρ.entries.map Prod.fst).length = ρ.entries.length := List.length_map _
  rw [← h1, ← h2]
  apply nodup_length_le_of_subset σ.nodup
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  exact List.mem_map.mpr ⟨p, h p hp, rfl⟩

theorem PartialAssign.not_falsifiesClause_of_extends_sat {α : Nat → Bool} {ρ : PartialAssign}
    {c : Clause} (hext : Extends α ρ) (hsat : Clause.sat α c) :
    ¬ ρ.falsifiesClause c := by
  intro hfals
  rcases hsat with ⟨l, hlc, hev⟩
  have hmem : (l.var, !l.pos) ∈ ρ.entries := hfals l hlc
  have hval : α l.var = !l.pos := hext (l.var, !l.pos) hmem
  cases l with
  | mk v p =>
    simp only [Lit.eval] at hev
    simp only at hval
    cases p <;> simp [hval] at hev

def DuplicatorWins (F : Cnf) (w : Nat) : Prop :=
  ∃ H : PartialAssign → Prop,
    H emptyAssign ∧
    (∀ ρ σ, H ρ → SubAssign σ ρ → H σ) ∧
    (∀ ρ, H ρ → ρ.size ≤ w → ∀ v, (∀ b, (v, b) ∉ ρ.entries) → ∃ b, H (ρ.insert v b)) ∧
    (∀ ρ, H ρ → ∀ c ∈ F, ¬ ρ.falsifiesClause c)

/-- Atserias–Dalmau (2008) Pebble Width Game Theorem:
    if Duplicator wins the `w`-pebble consistency game on `F`, then every
    Resolution refutation of `F` has width strictly greater than `w`. -/
theorem atserias_dalmau_width_game {F : Cnf} {w : Nat}
    (hwin : DuplicatorWins F w) : minResWidthGt F w := by
  rcases hwin with ⟨H, H_empty, H_down, H_ext, H_cons⟩
  intro pf hpf
  by_cases hle : proofWidth pf ≤ w
  · have hno_fals : ∀ (i : Nat) (hi : i < pf.length),
        ∀ ρ, H ρ → ¬ ρ.falsifiesClause (pf[i]'hi) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi ρ hHρ hfals
        rcases hpf.1 i hi with ⟨a, haF, hsame, _⟩ | ⟨j, hj, k, hk, v, hres⟩
        · have hfals_a : ρ.falsifiesClause a :=
            fun l hla => hfals l ((hsame l).mpr hla)
          exact H_cons ρ hHρ a haF hfals_a
        · let ci := pf[i]'hi
          let vars := ci.map Lit.var
          let σ := ρ.restrictTo vars
          have hHσ : H σ := H_down ρ σ hHρ (ρ.subAssign_restrictTo vars)
          have hfals_σ : σ.falsifiesClause ci := by
            intro l hl
            have hmemρ : (l.var, !l.pos) ∈ ρ.entries := hfals l hl
            have hv_in : vars.contains l.var = true :=
              List.contains_iff_mem.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
            exact List.mem_filter.mpr ⟨hmemρ, hv_in⟩
          have hσ_size : σ.size ≤ w := by
            have h1 : σ.size ≤ vars.length := ρ.size_restrictTo_le vars
            have h2 : vars.length = ci.length := List.length_map _
            have h3 : ci.length ≤ w := (proofWidth_le_iff.mp hle) ci (List.getElem_mem hi)
            omega
          by_cases hv_t : (v, true) ∈ σ.entries
          · have hfals_k : σ.falsifiesClause (pf[k]'(Nat.lt_trans hk hi)) := by
              intro l hl
              by_cases hlf : l = ⟨v, false⟩
              · subst hlf; exact hv_t
              · exact hfals_σ l ((hres.2.2.2 l).mpr (Or.inr ⟨hl, hlf⟩))
            exact ih k hk (Nat.lt_trans hk hi) σ hHσ hfals_k
          · by_cases hv_f : (v, false) ∈ σ.entries
            · have hfals_j : σ.falsifiesClause (pf[j]'(Nat.lt_trans hj hi)) := by
                intro l hl
                by_cases hlt : l = ⟨v, true⟩
                · subst hlt; exact hv_f
                · exact hfals_σ l ((hres.2.2.2 l).mpr (Or.inl ⟨hl, hlt⟩))
              exact ih j hj (Nat.lt_trans hj hi) σ hHσ hfals_j
            · have hv_none : ∀ b, (v, b) ∉ σ.entries := by
                intro b; cases b <;> assumption
              rcases H_ext σ hHσ hσ_size v hv_none with ⟨b, hHτ⟩
              let τ := σ.insert v b
              have hτ_entries : τ.entries = (v, b) :: σ.entries :=
                σ.insert_entries_of_not_mem v b hv_none
              have hσ_sub_τ : SubAssign σ τ := by
                intro p hp; rw [hτ_entries]; exact List.mem_cons_of_mem _ hp
              have hvb_in_τ : (v, b) ∈ τ.entries := by
                rw [hτ_entries]; exact List.mem_cons_self
              cases b
              · -- `b = false`: falsifies `⟨v, true⟩`, so falsifies `pf[j]`
                have hfals_j : τ.falsifiesClause (pf[j]'(Nat.lt_trans hj hi)) := by
                  intro l hl
                  by_cases hlt : l = ⟨v, true⟩
                  · subst hlt; exact hvb_in_τ
                  · exact hσ_sub_τ _ (hfals_σ l ((hres.2.2.2 l).mpr (Or.inl ⟨hl, hlt⟩)))
                exact ih j hj (Nat.lt_trans hj hi) τ hHτ hfals_j
              · -- `b = true`: falsifies `⟨v, false⟩`, so falsifies `pf[k]`
                have hfals_k : τ.falsifiesClause (pf[k]'(Nat.lt_trans hk hi)) := by
                  intro l hl
                  by_cases hlf : l = ⟨v, false⟩
                  · subst hlf; exact hvb_in_τ
                  · exact hσ_sub_τ _ (hfals_σ l ((hres.2.2.2 l).mpr (Or.inr ⟨hl, hlf⟩)))
                exact ih k hk (Nat.lt_trans hk hi) τ hHτ hfals_k
    rcases List.mem_iff_getElem.mp hpf.2 with ⟨i, hi, hpi⟩
    have hcontra := hno_fals i hi emptyAssign H_empty
    exfalso
    apply hcontra
    intro l hl
    rw [hpi] at hl
    cases hl
  · omega

/-! ### Section 2: Finite Edge Graphs, Parity, Tseitin CNFs, and Handshake Unsat -/

def xorList (bs : List Bool) : Bool := bs.foldl xor false

theorem xorList_nil : xorList [] = false := rfl

private theorem foldl_xor_init (bs : List Bool) (init : Bool) :
    bs.foldl xor init = xor init (bs.foldl xor false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init b), ih (xor false b)]
    cases init <;> cases b <;> cases bs.foldl xor false <;> rfl

theorem xorList_cons (b : Bool) (bs : List Bool) :
    xorList (b :: bs) = xor b (xorList bs) := by
  unfold xorList
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init bs b

theorem xorList_append (bs1 bs2 : List Bool) :
    xorList (bs1 ++ bs2) = xor (xorList bs1) (xorList bs2) := by
  induction bs1 with
  | nil => simp [xorList_nil]
  | cons b bs ih =>
    rw [List.cons_append, xorList_cons, xorList_cons, ih]
    cases b <;> cases xorList bs <;> cases xorList bs2 <;> rfl

theorem xorList_map_false {α : Type _} (xs : List α) :
    xorList (xs.map (fun _ => false)) = false := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [List.map_cons, xorList_cons, ih]; rfl

theorem xorList_map_xor {α : Type _} (xs : List α) (f g : α → Bool) :
    xorList (xs.map (fun x => xor (f x) (g x))) =
    xor (xorList (xs.map f)) (xorList (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, xorList_cons, xorList_cons, xorList_cons, ih]
    cases f x <;> cases g x <;> cases xorList (xs.map f) <;> cases xorList (xs.map g) <;> rfl

theorem xorList_swap {α β : Type _} (xs : List α) (ys : List β) (f : α → β → Bool) :
    xorList (xs.map (fun x => xorList (ys.map (fun y => f x y)))) =
    xorList (ys.map (fun y => xorList (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, xorList_nil]
    rw [xorList_map_false]
  | cons x xs ih =>
    simp only [List.map_cons, xorList_cons, ih]
    have h := xorList_map_xor ys (fun y => f x y) (fun y => xorList (xs.map (fun x' => f x' y)))
    simpa [xorList_cons] using h.symm

theorem xorList_filter_eq_map_ite {α : Type _} (xs : List α) (p : α → Bool) (f : α → Bool) :
    xorList ((xs.filter p).map f) = xorList (xs.map (fun x => if p x then f x else false)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, xorList_cons, Bool.false_xor, ih]
    · simp only [↓reduceIte, List.map_cons, xorList_cons, ih]

theorem xorList_nodup_indicator {α : Type _} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (val : Bool) :
    xorList (xs.map (fun x => if x = a then val else false)) = if a ∈ xs then val else false := by
  induction xs with
  | nil => simp [xorList_nil]
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, xorList_cons, ih hxs_nd]
    by_cases hxa : x = a
    · subst hxa
      simp [hx_not]
    · have hmem : a ∈ x :: xs ↔ a ∈ xs := by
        simp [List.mem_cons, Ne.symm hxa]
      simp [hxa, hmem]

structure EdgeGraph (n : Nat) where
  edges : List (Fin n × Fin n)
  no_loops : ∀ e ∈ edges, e.1 ≠ e.2

def EdgeGraph.numEdges {n : Nat} (G : EdgeGraph n) : Nat := G.edges.length

def EdgeGraph.edgeIncident {n : Nat} (G : EdgeGraph n) (v : Fin n) (eIdx : Nat) : Bool :=
  match G.edges[eIdx]? with
  | some (u, w) => (u == v) || (w == v)
  | none => false

def EdgeGraph.incidentEdges {n : Nat} (G : EdgeGraph n) (v : Fin n) : List Nat :=
  (List.range G.numEdges).filter (fun eIdx => G.edgeIncident v eIdx)

def EdgeGraph.MaxDeg {n : Nat} (G : EdgeGraph n) (k : Nat) : Prop :=
  ∀ v : Fin n, (G.incidentEdges v).length ≤ k

def card {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

def EdgeGraph.isCutEdge {n : Nat} (G : EdgeGraph n) (S : Fin n → Bool) (eIdx : Nat) : Bool :=
  match G.edges[eIdx]? with
  | some (u, w) => xor (S u) (S w)
  | none => false

def EdgeGraph.cutSize {n : Nat} (G : EdgeGraph n) (S : Fin n → Bool) : Nat :=
  ((List.range G.numEdges).filter (fun e => G.isCutEdge S e)).length

def OddCharge {n : Nat} (χ : Fin n → Bool) : Prop :=
  xorList ((List.finRange n).map χ) = true

def vertexParity {n : Nat} (G : EdgeGraph n) (α : Nat → Bool) (v : Fin n) : Bool :=
  xorList ((G.incidentEdges v).map α)

def parityClauses : List Nat → Bool → Cnf
  | [], target => if target then [[]] else []
  | v :: vs, target =>
      (parityClauses vs target).map (fun c => ⟨v, true⟩ :: c) ++
      (parityClauses vs (!target)).map (fun c => ⟨v, false⟩ :: c)

def tseitinCnf {n : Nat} (G : EdgeGraph n) (χ : Fin n → Bool) : Cnf :=
  (List.finRange n).flatMap (fun v => parityClauses (G.incidentEdges v) (χ v))

theorem parityClauses_sat_iff (vars : List Nat) (target : Bool) (α : Nat → Bool) :
    Cnf.sat α (parityClauses vars target) ↔ xorList (vars.map α) = target := by
  induction vars generalizing target with
  | nil =>
    cases target <;> simp [parityClauses, Cnf.sat, Clause.not_sat_nil, xorList_nil]
  | cons v vs ih =>
    simp only [parityClauses, List.map_cons, xorList_cons]
    have happ : Cnf.sat α
        ((parityClauses vs target).map (fun c => ⟨v, true⟩ :: c) ++
         (parityClauses vs (!target)).map (fun c => ⟨v, false⟩ :: c)) ↔
        Cnf.sat α ((parityClauses vs target).map (fun c => ⟨v, true⟩ :: c)) ∧
        Cnf.sat α ((parityClauses vs (!target)).map (fun c => ⟨v, false⟩ :: c)) := by
      unfold Cnf.sat
      constructor
      · intro h
        exact ⟨fun c hc => h c (List.mem_append_left _ hc),
               fun c hc => h c (List.mem_append_right _ hc)⟩
      · rintro ⟨h1, h2⟩ c hc
        rcases List.mem_append.mp hc with hc1 | hc2
        · exact h1 c hc1
        · exact h2 c hc2
    rw [happ]
    cases hv : α v
    · -- `α v = false`: `⟨v, false⟩` is true, `⟨v, true⟩` is false
      have h2_true : Cnf.sat α ((parityClauses vs (!target)).map (fun c => ⟨v, false⟩ :: c)) := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨c0, _, rfl⟩
        exact ⟨⟨v, false⟩, List.mem_cons_self, by simp [Lit.eval, hv]⟩
      have h1_iff : Cnf.sat α ((parityClauses vs target).map (fun c => ⟨v, true⟩ :: c)) ↔
          Cnf.sat α (parityClauses vs target) := by
        constructor
        · intro h c hc
          rcases h (⟨v, true⟩ :: c) (List.mem_map.mpr ⟨c, hc, rfl⟩) with ⟨l, hl, hev⟩
          rcases List.mem_cons.mp hl with rfl | hlc
          · simp [Lit.eval, hv] at hev
          · exact ⟨l, hlc, hev⟩
        · intro h c hc
          rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
          rcases h c0 hc0 with ⟨l, hl, hev⟩
          exact ⟨l, List.mem_cons_of_mem _ hl, hev⟩
      simp [h2_true, h1_iff, ih target]
    · -- `α v = true`: `⟨v, true⟩` is true, `⟨v, false⟩` is false
      have h1_true : Cnf.sat α ((parityClauses vs target).map (fun c => ⟨v, true⟩ :: c)) := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨c0, _, rfl⟩
        exact ⟨⟨v, true⟩, List.mem_cons_self, by simp [Lit.eval, hv]⟩
      have h2_iff : Cnf.sat α ((parityClauses vs (!target)).map (fun c => ⟨v, false⟩ :: c)) ↔
          Cnf.sat α (parityClauses vs (!target)) := by
        constructor
        · intro h c hc
          rcases h (⟨v, false⟩ :: c) (List.mem_map.mpr ⟨c, hc, rfl⟩) with ⟨l, hl, hev⟩
          rcases List.mem_cons.mp hl with rfl | hlc
          · simp [Lit.eval, hv] at hev
          · exact ⟨l, hlc, hev⟩
        · intro h c hc
          rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
          rcases h c0 hc0 with ⟨l, hl, hev⟩
          exact ⟨l, List.mem_cons_of_mem _ hl, hev⟩
      rw [h2_iff, ih (!target)]
      simp only [h1_true, true_and, Bool.true_xor]
      cases xorList (vs.map α) <;> cases target <;> decide

theorem tseitinCnf_sat_iff {n : Nat} (G : EdgeGraph n) (χ : Fin n → Bool) (α : Nat → Bool) :
    Cnf.sat α (tseitinCnf G χ) ↔ ∀ v : Fin n, vertexParity G α v = χ v := by
  unfold tseitinCnf Cnf.sat vertexParity
  constructor
  · intro h v
    rw [← parityClauses_sat_iff]
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩)
  · intro h c hc
    rcases List.mem_flatMap.mp hc with ⟨v, _, hcv⟩
    exact (parityClauses_sat_iff _ _ _).mpr (h v) c hcv

theorem parityClauses_props :
    ∀ (vars : List Nat) (target : Bool), vars.Nodup →
      ∀ c ∈ parityClauses vars target,
        c.Nodup ∧ c.length = vars.length ∧ ∀ l ∈ c, l.var ∈ vars
  | [], target, _, c, hc => by
    cases target
    · simp [parityClauses] at hc
    · simp only [parityClauses, ↓reduceIte, List.mem_singleton] at hc
      subst hc
      exact ⟨List.nodup_nil, rfl, fun _ h => by cases h⟩
  | v :: vs, target, hnd, c, hc => by
    have ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
    simp only [parityClauses, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩
    · rcases parityClauses_props vs target hvs_nd c0 hc0 with ⟨hnd0, hlen0, hvars0⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hv_not (hvars0 _ hmem), hnd0⟩,
        by simp [hlen0], ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hlc0
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hvars0 l hlc0)
    · rcases parityClauses_props vs (!target) hvs_nd c0 hc0 with ⟨hnd0, hlen0, hvars0⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hv_not (hvars0 _ hmem), hnd0⟩,
        by simp [hlen0], ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hlc0
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hvars0 l hlc0)

theorem tseitinCnf_isKCnf {n k : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    (hdeg : G.MaxDeg k) :
    IsKCnfOnVars (tseitinCnf G χ) G.numEdges k := by
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨v, _, hcv⟩
  have hnd_inc : (G.incidentEdges v).Nodup := nodup_filter_preserve List.nodup_range
  rcases parityClauses_props (G.incidentEdges v) (χ v) hnd_inc c hcv with ⟨hnd, hlen, hvars⟩
  refine ⟨hnd, hlen ▸ hdeg v, ?_⟩
  intro l hl
  have hinc := hvars l hl
  exact List.mem_range.mp (List.mem_filter.mp hinc).1

/-- Handshake Parity Lemma: XOR of vertex parities over all vertices is always `false`. -/
theorem handshake_parity {n : Nat} (G : EdgeGraph n) (α : Nat → Bool) :
    xorList ((List.finRange n).map (vertexParity G α)) = false := by
  have h1 : (List.finRange n).map (vertexParity G α) =
      (List.finRange n).map (fun v =>
        xorList ((List.range G.numEdges).map (fun e => if G.edgeIncident v e then α e else false))) := by
    apply List.map_congr_left
    intro v _
    unfold vertexParity EdgeGraph.incidentEdges
    exact xorList_filter_eq_map_ite _ _ _
  rw [h1, xorList_swap]
  have h2 : (List.range G.numEdges).map (fun e =>
        xorList ((List.finRange n).map (fun v => if G.edgeIncident v e then α e else false))) =
      (List.range G.numEdges).map (fun _ => false) := by
    apply List.map_congr_left
    intro e he
    have he_lt : e < G.edges.length := List.mem_range.mp he
    cases hedge : G.edges[e]'he_lt with
    | mk u w =>
      have hne : u ≠ w := by
        have hmem : (u, w) ∈ G.edges := hedge ▸ List.getElem_mem he_lt
        exact G.no_loops (u, w) hmem
      have hsplit : ∀ v : Fin n,
          (if G.edgeIncident v e then α e else false) =
          xor (if v = u then α e else false) (if v = w then α e else false) := by
        intro v
        unfold EdgeGraph.edgeIncident
        rw [List.getElem?_eq_getElem he_lt, hedge]
        by_cases hvu : v = u
        · subst hvu
          have hvw : ¬ (v = w) := hne
          simp [hvw]
        · by_cases hvw : v = w
          · subst hvw
            simp [hvu]
          · have huv : ¬ (u = v) := fun h => hvu h.symm
            have hwv : ¬ (w = v) := fun h => hvw h.symm
            simp [huv, hwv, hvu, hvw]
      have hmap_eq : (List.finRange n).map (fun v => if G.edgeIncident v e then α e else false) =
          (List.finRange n).map (fun v => xor (if v = u then α e else false) (if v = w then α e else false)) :=
        List.map_congr_left (fun v _ => hsplit v)
      rw [hmap_eq, xorList_map_xor]
      rw [xorList_nodup_indicator (List.finRange n) (List.nodup_finRange n) u (α e)]
      rw [xorList_nodup_indicator (List.finRange n) (List.nodup_finRange n) w (α e)]
      simp [List.mem_finRange]
  rw [h2, xorList_map_false]

/-- Tseitin CNF on any odd-charged graph is unsatisfiable. -/
theorem tseitin_unsat {n : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    (hodd : OddCharge χ) : Unsatisfiable (tseitinCnf G χ) := by
  intro α hsat
  have hall := (tseitinCnf_sat_iff G χ α).mp hsat
  have heq : (List.finRange n).map (vertexParity G α) = (List.finRange n).map χ :=
    List.map_congr_left (fun v _ => hall v)
  have h1 := handshake_parity G α
  rw [heq] at h1
  unfold OddCharge at hodd
  rw [hodd] at h1
  cases h1

/-! ### Section 3: Walks, Edge-Flipping, Connected Components, and Cut Bounds -/

inductive Walk {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) : Fin n → Fin n → Type where
  | nil {u : Fin n} : Walk G D u u
  | cons {u x w : Fin n} (eIdx : Nat)
      (he_lt : eIdx < G.edges.length)
      (he_notD : D eIdx = false)
      (he_end : G.edges[eIdx]'he_lt = (u, x) ∨ G.edges[eIdx]'he_lt = (x, u))
      (rest : Walk G D x w) : Walk G D u w

def Walk.append {n : Nat} {G : EdgeGraph n} {D : Nat → Bool} {u x w : Fin n} :
    Walk G D u x → Walk G D x w → Walk G D u w
  | .nil, q => q
  | .cons e hlt hD hend rest, q => .cons e hlt hD hend (rest.append q)

def Walk.symm {n : Nat} {G : EdgeGraph n} {D : Nat → Bool} {u w : Fin n} :
    Walk G D u w → Walk G D w u
  | .nil => .nil
  | .cons e hlt hD hend rest =>
      rest.symm.append (.cons e hlt hD hend.symm .nil)

def Walk.mono {n : Nat} {G : EdgeGraph n} {D1 D2 : Nat → Bool}
    (hsub : ∀ e, D2 e = false → D1 e = false) :
    ∀ {u w : Fin n}, Walk G D2 u w → Walk G D1 u w
  | _, _, .nil => .nil
  | _, _, .cons e hlt hD hend rest => .cons e hlt (hsub e hD) hend (rest.mono hsub)

def EdgeGraph.Connected {n : Nat} (G : EdgeGraph n) : Prop :=
  ∀ u w : Fin n, Nonempty (Walk G (fun _ => false) u w)

def flipEdge (α : Nat → Bool) (eIdx : Nat) : Nat → Bool :=
  fun e => if e = eIdx then !(α e) else α e

theorem vertexParity_flipEdge {n : Nat} (G : EdgeGraph n) (α : Nat → Bool)
    (eIdx : Nat) (he_lt : eIdx < G.edges.length) {u x : Fin n}
    (hend : G.edges[eIdx]'he_lt = (u, x) ∨ G.edges[eIdx]'he_lt = (x, u)) (z : Fin n) :
    vertexParity G (flipEdge α eIdx) z =
    xor (xor (decide (z = u)) (decide (z = x))) (vertexParity G α z) := by
  have hne : u ≠ x := by
    rcases hend with h | h
    · exact G.no_loops (u, x) (h ▸ List.getElem_mem he_lt)
    · exact (G.no_loops (x, u) (h ▸ List.getElem_mem he_lt)).symm
  unfold vertexParity
  have hflip_map : (G.incidentEdges z).map (flipEdge α eIdx) =
      (G.incidentEdges z).map (fun e => xor (if e = eIdx then true else false) (α e)) := by
    apply List.map_congr_left
    intro e _
    unfold flipEdge
    by_cases h : e = eIdx
    · simp [h]
    · simp [h]
  rw [hflip_map, xorList_map_xor]
  rw [xorList_nodup_indicator (G.incidentEdges z) (nodup_filter_preserve List.nodup_range) eIdx true]
  have hinc_iff : eIdx ∈ G.incidentEdges z ↔ z = u ∨ z = x := by
    unfold EdgeGraph.incidentEdges EdgeGraph.edgeIncident
    rw [List.mem_filter, List.mem_range]
    rw [List.getElem?_eq_getElem he_lt]
    rcases hend with h | h <;> rw [h]
    · constructor
      · rintro ⟨_, hbv⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hbv
        rcases hbv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨he_lt, by simp⟩
        · exact ⟨he_lt, by simp⟩
    · constructor
      · rintro ⟨_, hbv⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hbv
        rcases hbv with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨he_lt, by simp⟩
        · exact ⟨he_lt, by simp⟩
  by_cases hzu : z = u
  · subst hzu
    have hzx : z ≠ x := hne
    have hmem : eIdx ∈ G.incidentEdges z := hinc_iff.mpr (Or.inl rfl)
    simp [hmem, hzx]
  · by_cases hzx : z = x
    · subst hzx
      have hmem : eIdx ∈ G.incidentEdges z := hinc_iff.mpr (Or.inr rfl)
      simp [hmem, hzu]
    · have hnot : eIdx ∉ G.incidentEdges z := fun h => by
        rcases hinc_iff.mp h with rfl | rfl
        · exact hzu rfl
        · exact hzx rfl
      simp [hnot, hzu, hzx]

def flipWalk {n : Nat} {G : EdgeGraph n} {D : Nat → Bool} {u w : Fin n}
    (α : Nat → Bool) : Walk G D u w → (Nat → Bool)
  | .nil => α
  | .cons e _ _ _ rest => flipWalk (flipEdge α e) rest

theorem flipWalk_preserves_D {n : Nat} {G : EdgeGraph n} {D : Nat → Bool}
    {u w : Fin n} (α : Nat → Bool) (p : Walk G D u w) :
    ∀ e, D e = true → flipWalk α p e = α e := by
  induction p generalizing α with
  | nil => intro _ _; rfl
  | cons eIdx _ hnotD _ rest ih =>
    intro e hDe
    rw [flipWalk, ih (flipEdge α eIdx) e hDe]
    unfold flipEdge
    have hne : e ≠ eIdx := fun heq => by rw [heq, hnotD] at hDe; cases hDe
    simp [hne]

theorem vertexParity_flipWalk {n : Nat} {G : EdgeGraph n} {D : Nat → Bool}
    {u w : Fin n} (α : Nat → Bool) (p : Walk G D u w) (z : Fin n) :
    vertexParity G (flipWalk α p) z =
    xor (xor (decide (z = u)) (decide (z = w))) (vertexParity G α z) := by
  induction p generalizing α with
  | nil => simp [flipWalk]
  | @cons u0 x0 w0 eIdx hlt _ hend rest ih =>
    rw [flipWalk, ih (flipEdge α eIdx), vertexParity_flipEdge G α eIdx hlt hend z]
    cases decide (z = u0) <;> cases decide (z = x0) <;>
      cases decide (z = w0) <;> cases vertexParity G α z <;> rfl

def SatisfiesExcept {n : Nat} (G : EdgeGraph n) (χ : Fin n → Bool)
    (α : Nat → Bool) (vStar : Fin n) : Prop :=
  ∀ u : Fin n, u ≠ vStar → vertexParity G α u = χ u

theorem move_defect {n : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    {D : Nat → Bool} {α : Nat → Bool} {vStar w : Fin n}
    (hsat : SatisfiesExcept G χ α vStar)
    (hwalk : Nonempty (Walk G D vStar w)) :
    ∃ α' : Nat → Bool,
      (∀ e, D e = true → α' e = α e) ∧
      SatisfiesExcept G χ α' w := by
  rcases hwalk with ⟨p⟩
  by_cases hv : vertexParity G α vStar = χ vStar
  · refine ⟨α, fun _ _ => rfl, ?_⟩
    intro u _
    by_cases huv : u = vStar
    · exact huv ▸ hv
    · exact hsat u huv
  · refine ⟨flipWalk α p, flipWalk_preserves_D α p, ?_⟩
    intro u huw
    rw [vertexParity_flipWalk α p u]
    by_cases huv : u = vStar
    · subst huv
      simp only [decide_true, huw, decide_false, Bool.xor_false, Bool.true_xor]
      cases hcur : vertexParity G α u <;> cases hchi : χ u
      · rw [hcur, hchi] at hv; exact absurd rfl hv
      · rfl
      · rfl
      · rw [hcur, hchi] at hv; exact absurd rfl hv
    · simp only [huv, decide_false, huw, Bool.xor_false, Bool.false_xor]
      exact hsat u huv

theorem exists_initial_assign {n : Nat} (G : EdgeGraph n) (χ : Fin n → Bool)
    (hconn : G.Connected) (vStar : Fin n) :
    ∃ α : Nat → Bool, SatisfiesExcept G χ α vStar := by
  have haux : ∀ (L : List (Fin n)), L.Nodup → vStar ∉ L →
      ∃ α : Nat → Bool, ∀ u ∈ L, vertexParity G α u = χ u := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨fun _ => false, fun _ h => by cases h⟩
    | cons u us ih =>
      intro hnd hv_not
      have ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      have huv : u ≠ vStar := fun h => hv_not (h ▸ List.mem_cons_self)
      have hv_not_us : vStar ∉ us := fun h => hv_not (List.mem_cons_of_mem u h)
      rcases ih hus_nd hv_not_us with ⟨α, hα⟩
      by_cases hu : vertexParity G α u = χ u
      · refine ⟨α, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact hα w hw'
      · rcases hconn u vStar with ⟨p⟩
        refine ⟨flipWalk α p, fun w hw => ?_⟩
        rw [vertexParity_flipWalk α p w]
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp only [decide_true, huv, decide_false, Bool.xor_false, Bool.true_xor]
          cases hcur : vertexParity G α w <;> cases hchi : χ w
          · rw [hcur, hchi] at hu; exact absurd rfl hu
          · rfl
          · rfl
          · rw [hcur, hchi] at hu; exact absurd rfl hu
        · have hwu : w ≠ u := fun h => hu_not (h ▸ hw')
          have hwv : w ≠ vStar := fun h => hv_not_us (h ▸ hw')
          simp only [hwu, decide_false, hwv, Bool.xor_false, Bool.false_xor]
          exact hα w hw'
  let L := (List.finRange n).filter (fun u => decide (u ≠ vStar))
  have hL_nd : L.Nodup := nodup_filter_preserve (List.nodup_finRange n)
  have hL_not : vStar ∉ L := by
    intro h; have := (List.mem_filter.mp h).2; simp at this
  rcases haux L hL_nd hL_not with ⟨α, hα⟩
  refine ⟨α, fun u huv => hα u (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [huv]⟩)⟩

/-! #### Computable Connected Components via Fixed-Point Relaxation -/

def stepReach {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (S : Fin n → Bool) : Fin n → Bool :=
  fun w => S w || (List.range G.numEdges).any (fun e =>
    !(D e) && match G.edges[e]? with
      | some (a, b) => (S a && (b == w)) || (S b && (a == w))
      | none => false)

def reachIter {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) :
    Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | k + 1, S => reachIter G D k (stepReach G D S)

def compOf {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v : Fin n) : Fin n → Bool :=
  reachIter G D n (fun w => w == v)

theorem card_le_n {n : Nat} (S : Fin n → Bool) : card S ≤ n := by
  unfold card
  have h1 := List.length_filter_le S (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

theorem card_mono {n : Nat} {S T : Fin n → Bool} (h : ∀ v, S v = true → T v = true) :
    card S ≤ card T := by
  unfold card
  have haux : ∀ (xs : List (Fin n)), (xs.filter S).length ≤ (xs.filter T).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hSx : S x
      · cases T x <;> simp <;> omega
      · rw [h x hSx]; simp; omega
  exact haux (List.finRange n)

theorem card_lt_of_strict_subset {n : Nat} {S T : Fin n → Bool}
    (hsub : ∀ v, S v = true → T v = true)
    (v0 : Fin n) (hS0 : S v0 = false) (hT0 : T v0 = true) :
    card S < card T := by
  unfold card
  have haux : ∀ (xs : List (Fin n)), v0 ∈ xs → (xs.filter S).length < (xs.filter T).length := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hS0, hT0]
        have hle : (xs.filter S).length ≤ (xs.filter T).length := by
          clear ih hS0 hT0 hmem
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.filter_cons]
            cases hSy : S y
            · cases T y
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihy
              · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · rw [hsub y hSy]
              simp only [↓reduceIte, List.length_cons]; omega
        simp; omega
      · have hlt := ih hmem'
        cases hSx : S x
        · cases T x <;> simp <;> omega
        · rw [hsub x hSx]; simp; omega
  exact haux (List.finRange n) (List.mem_finRange v0)

theorem card_singleton {n : Nat} (v : Fin n) : card (fun w => w == v) = 1 := by
  unfold card
  have hsub : ∀ x ∈ (List.finRange n).filter (fun w => w == v), x ∈ [v] := by
    intro x hx
    have hEq := (List.mem_filter.mp hx).2
    simp only [beq_iff_eq] at hEq
    exact List.mem_singleton.mpr hEq
  have hle : ((List.finRange n).filter (fun w => w == v)).length ≤ 1 := by
    have := nodup_length_le_of_subset
      (nodup_filter_preserve (List.nodup_finRange n)) hsub
    simpa using this
  have hmem : v ∈ (List.finRange n).filter (fun w => w == v) :=
    List.mem_filter.mpr ⟨List.mem_finRange v, by simp⟩
  have hpos : 0 < ((List.finRange n).filter (fun w => w == v)).length :=
    List.length_pos_of_mem hmem
  omega

theorem card_all_true (n : Nat) : card (fun _ : Fin n => true) = n := by
  unfold card
  have hfilt : (List.finRange n).filter (fun _ => true) = List.finRange n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [hfilt, List.length_finRange]

theorem card_congr {n : Nat} {S T : Fin n → Bool} (h : ∀ v, S v = T v) :
    card S = card T := by
  have hfun : S = T := funext h
  rw [hfun]

theorem card_disjoint_union {n : Nat} {K K1 K2 : Fin n → Bool}
    (hdisj : ∀ v, ¬ (K1 v = true ∧ K2 v = true))
    (hunion : ∀ v, K v = (K1 v || K2 v)) :
    card K = card K1 + card K2 := by
  unfold card
  have haux : ∀ (xs : List (Fin n)),
      (xs.filter K).length = (xs.filter K1).length + (xs.filter K2).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, hunion x]
      cases h1 : K1 x <;> cases h2 : K2 x
      · simp [ih]
      · simp; omega
      · simp; omega
      · exact absurd ⟨h1, h2⟩ (hdisj x)
  exact haux (List.finRange n)

private theorem stepReach_mono_self {n : Nat} (G : EdgeGraph n) (D : Nat → Bool)
    (S : Fin n → Bool) (w : Fin n) (hw : S w = true) :
    stepReach G D S w = true := by
  unfold stepReach
  simp [hw]

private theorem reachIter_fixed {n : Nat} (G : EdgeGraph n) (D : Nat → Bool)
    (k : Nat) (S : Fin n → Bool) (hfix : ∀ w, stepReach G D S w = S w) :
    ∀ w, reachIter G D k S w = S w := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    have hfun : stepReach G D S = S := funext hfix
    simp only [reachIter, hfun]
    exact ih w

private theorem reachIter_closed_of_budget {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) :
    ∀ (m : Nat) (S : Fin n → Bool), n < card S + m →
      ∀ w, stepReach G D (reachIter G D m S) w = reachIter G D m S w := by
  intro m
  induction m with
  | zero =>
    intro S hbud
    have := card_le_n S
    omega
  | succ m ih =>
    intro S hbud
    by_cases hfix : ∀ w, stepReach G D S w = S w
    · intro w
      have hfun : reachIter G D (m + 1) S = S :=
        funext (reachIter_fixed G D (m + 1) S hfix)
      rw [hfun, hfix]
    · have hex : ∃ v0, S v0 = false ∧ stepReach G D S v0 = true := by
        have hnot : ¬ ∀ w, stepReach G D S w = S w := hfix
        -- Use finite check over `List.finRange n`
        have hall_b : (List.finRange n).all (fun w => stepReach G D S w == S w) = false := by
          cases hb : (List.finRange n).all (fun w => stepReach G D S w == S w)
          · rfl
          · exfalso; apply hnot; intro w
            have := List.all_eq_true.mp hb w (List.mem_finRange w)
            exact beq_iff_eq.mp this
        have hany : (List.finRange n).any (fun w => stepReach G D S w != S w) = true := by
          have haux : ∀ (xs : List (Fin n)),
              xs.all (fun w => stepReach G D S w == S w) = false →
              xs.any (fun w => stepReach G D S w != S w) = true := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.all_cons, List.any_cons, Bool.and_eq_false_iff, Bool.or_eq_true]
              rintro (h1 | h2)
              · left; simp [bne, h1]
              · right; exact ihx h2
          exact haux (List.finRange n) hall_b
        rcases List.any_eq_true.mp hany with ⟨v0, _, hv0⟩
        simp only [bne_iff_ne, ne_eq] at hv0
        cases hS0 : S v0
        · cases hst : stepReach G D S v0
          · exact absurd (hst.trans hS0.symm) hv0
          · exact ⟨v0, hS0, hst⟩
        · exact absurd (stepReach_mono_self G D S v0 hS0) (by rw [hS0] at hv0; exact hv0)
      rcases hex with ⟨v0, hS0, hst0⟩
      have hlt : card S < card (stepReach G D S) :=
        card_lt_of_strict_subset (stepReach_mono_self G D S) v0 hS0 hst0
      exact ih (stepReach G D S) (by omega)

theorem compOf_closed {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v : Fin n) :
    ∀ w, stepReach G D (compOf G D v) w = compOf G D v w := by
  unfold compOf
  apply reachIter_closed_of_budget G D n (fun w => w == v)
  rw [card_singleton]
  omega

theorem compOf_self {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v : Fin n) :
    compOf G D v v = true := by
  have haux : ∀ (k : Nat) (S : Fin n → Bool), S v = true → reachIter G D k S v = true := by
    intro k
    induction k with
    | zero => intro S h; exact h
    | succ k ih => intro S h; exact ih (stepReach G D S) (stepReach_mono_self G D S v h)
  exact haux n (fun w => w == v) (by simp)

theorem compOf_step_edge {n : Nat} (G : EdgeGraph n) (D : Nat → Bool)
    (v u x : Fin n) (eIdx : Nat) (hlt : eIdx < G.edges.length)
    (hnotD : D eIdx = false)
    (hend : G.edges[eIdx]'hlt = (u, x) ∨ G.edges[eIdx]'hlt = (x, u))
    (hu : compOf G D v u = true) :
    compOf G D v x = true := by
  rw [← compOf_closed G D v x]
  unfold stepReach
  simp only [Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr
  refine ⟨eIdx, List.mem_range.mpr hlt, ?_⟩
  rw [hnotD, List.getElem?_eq_getElem hlt]
  rcases hend with h | h <;> rw [h] <;> simp [hu]

theorem compOf_of_walk {n : Nat} {G : EdgeGraph n} {D : Nat → Bool} {v w : Fin n}
    (p : Walk G D v w) : compOf G D v w = true := by
  have haux : ∀ {u w : Fin n}, Walk G D u w → compOf G D v u = true → compOf G D v w = true := by
    intro u w q
    induction q with
    | nil => intro h; exact h
    | cons e hlt hnotD hend rest ih =>
      intro hu
      exact ih (compOf_step_edge G D v _ _ e hlt hnotD hend hu)
  exact haux p (compOf_self G D v)

theorem walk_of_compOf {n : Nat} {G : EdgeGraph n} {D : Nat → Bool} {v w : Fin n}
    (h : compOf G D v w = true) : Nonempty (Walk G D v w) := by
  have haux : ∀ (k : Nat) (S : Fin n → Bool),
      (∀ z, S z = true → Nonempty (Walk G D v z)) →
      ∀ z, reachIter G D k S z = true → Nonempty (Walk G D v z) := by
    intro k
    induction k with
    | zero => intro S hS z hz; exact hS z hz
    | succ k ih =>
      intro S hS z hz
      apply ih (stepReach G D S) _ z hz
      intro y hy
      unfold stepReach at hy
      simp only [Bool.or_eq_true] at hy
      rcases hy with hSy | hany
      · exact hS y hSy
      · rcases List.any_eq_true.mp hany with ⟨e, he_rng, hcond⟩
        have he_lt : e < G.edges.length := List.mem_range.mp he_rng
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨hnotD, hmatch⟩
        rw [List.getElem?_eq_getElem he_lt] at hmatch
        cases hedge : G.edges[e]'he_lt with
        | mk a b =>
          rw [hedge] at hmatch
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with ⟨hSa, rfl⟩ | ⟨hSb, rfl⟩
          · rcases hS a hSa with ⟨pa⟩
            exact ⟨pa.append (.cons e he_lt hnotD (Or.inl hedge) .nil)⟩
          · rcases hS b hSb with ⟨pb⟩
            exact ⟨pb.append (.cons e he_lt hnotD (Or.inr hedge) .nil)⟩
  exact haux n (fun z => z == v) (fun z hz => by
    have hEq : z = v := beq_iff_eq.mp hz
    subst hEq; exact ⟨.nil⟩) w h

theorem compOf_iff_walk {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v w : Fin n) :
    compOf G D v w = true ↔ Nonempty (Walk G D v w) :=
  ⟨walk_of_compOf, fun ⟨p⟩ => compOf_of_walk p⟩

theorem compOf_symm {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v w : Fin n) :
    compOf G D v w = compOf G D w v := by
  cases h1 : compOf G D v w <;> cases h2 : compOf G D w v
  · rfl
  · rcases walk_of_compOf h2 with ⟨p⟩
    rw [compOf_of_walk p.symm] at h1; cases h1
  · rcases walk_of_compOf h1 with ⟨p⟩
    rw [compOf_of_walk p.symm] at h2; cases h2
  · rfl

theorem compOf_eq_of_mem {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) {v u : Fin n}
    (h : compOf G D v u = true) :
    ∀ x, compOf G D v x = compOf G D u x := by
  rcases walk_of_compOf h with ⟨p⟩
  intro x
  cases h1 : compOf G D v x <;> cases h2 : compOf G D u x
  · rfl
  · rcases walk_of_compOf h2 with ⟨q⟩
    rw [compOf_of_walk (p.append q)] at h1; cases h1
  · rcases walk_of_compOf h1 with ⟨q⟩
    rw [compOf_of_walk (p.symm.append q)] at h2; cases h2
  · rfl

theorem compOf_mono {n : Nat} (G : EdgeGraph n) {D1 D2 : Nat → Bool}
    (hsub : ∀ e, D2 e = false → D1 e = false) (v w : Fin n)
    (h : compOf G D2 v w = true) :
    compOf G D1 v w = true := by
  rcases walk_of_compOf h with ⟨p⟩
  exact compOf_of_walk (p.mono hsub)

/-- Every cut edge of `compOf G D v` must lie in `D`. -/
theorem cutEdge_compOf_in_D {n : Nat} (G : EdgeGraph n) (D : Nat → Bool) (v : Fin n)
    (e : Nat) (hcut : G.isCutEdge (compOf G D v) e = true) :
    D e = true := by
  unfold EdgeGraph.isCutEdge at hcut
  cases hge : G.edges[e]? with
  | none => rw [hge] at hcut; cases hcut
  | some p =>
    cases p with
    | mk a b =>
      rw [hge] at hcut
      simp only at hcut
      have he_lt : e < G.edges.length := by
        by_cases hlt : e < G.edges.length
        · exact hlt
        · rw [List.getElem?_eq_none (by omega)] at hge; cases hge
      have hedge : G.edges[e]'he_lt = (a, b) := by
        rw [List.getElem?_eq_getElem he_lt] at hge
        injection hge
      cases hDe : D e
      · exfalso
        cases ha : compOf G D v a
        · cases hb : compOf G D v b
          · rw [ha, hb] at hcut; cases hcut
          · have ha' := compOf_step_edge G D v b a e he_lt hDe (Or.inr hedge) hb
            rw [ha'] at ha; cases ha
        · have hb' := compOf_step_edge G D v a b e he_lt hDe (Or.inl hedge) ha
          rw [ha, hb'] at hcut; cases hcut
      · rfl

def domAssign (ρ : PartialAssign) (v : Nat) : Bool :=
  (ρ.entries.map Prod.fst).contains v

theorem domAssign_true_iff (ρ : PartialAssign) (v : Nat) :
    domAssign ρ v = true ↔ ∃ b, (v, b) ∈ ρ.entries := by
  unfold domAssign
  rw [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨u, b⟩, hmem, rfl⟩; exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩; exact ⟨(v, b), hmem, rfl⟩

theorem domAssign_empty : domAssign emptyAssign = fun _ => false := rfl

theorem domAssign_insert (ρ : PartialAssign) (e : Nat) (b : Bool) :
    domAssign (ρ.insert e b) = fun v => (v == e) || domAssign ρ v := by
  funext v
  unfold domAssign PartialAssign.insert
  cases hve : (v == e)
  · have hne : v ≠ e := fun h => by rw [h] at hve; simp at hve
    simp only [Bool.false_or]
    cases h1 : (List.map Prod.fst ((e, b) :: ρ.entries.filter (fun p => p.1 != e))).contains v <;>
    cases h2 : (List.map Prod.fst ρ.entries).contains v
    · rfl
    · exfalso
      rcases List.mem_map.mp (List.contains_iff_mem.mp h2) with ⟨p, hp, rfl⟩
      have hpf : p ∈ ρ.entries.filter (fun p => p.1 != e) :=
        List.mem_filter.mpr ⟨hp, by simp [hne]⟩
      have hmem : p.1 ∈ List.map Prod.fst ((e, b) :: ρ.entries.filter (fun p => p.1 != e)) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hpf, rfl⟩)
      rw [List.contains_iff_mem.mpr hmem] at h1; cases h1
    · exfalso
      rcases List.mem_cons.mp (List.contains_iff_mem.mp h1) with rfl | hrest
      · exact hne rfl
      · rcases List.mem_map.mp hrest with ⟨p, hp, rfl⟩
        have hmem : p.1 ∈ List.map Prod.fst ρ.entries :=
          List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩
        rw [List.contains_iff_mem.mpr hmem] at h2; cases h2
    · rfl
  · have heq : v = e := beq_iff_eq.mp hve
    subst heq
    simp only [Bool.true_or, List.map_cons]
    exact List.contains_iff_mem.mpr List.mem_cons_self

def compSize {n : Nat} (G : EdgeGraph n) (ρ : PartialAssign) (v : Fin n) : Nat :=
  card (compOf G (domAssign ρ) v)

theorem cutSize_compOf_le_size {n : Nat} (G : EdgeGraph n) (ρ : PartialAssign) (v : Fin n) :
    G.cutSize (compOf G (domAssign ρ) v) ≤ ρ.size := by
  unfold EdgeGraph.cutSize PartialAssign.size
  have hlen : (ρ.entries.map Prod.fst).length = ρ.entries.length := List.length_map _
  rw [← hlen]
  apply nodup_length_le_of_subset (nodup_filter_preserve List.nodup_range)
  intro e he
  have hcut : G.isCutEdge (compOf G (domAssign ρ) v) e = true := (List.mem_filter.mp he).2
  have hdom : domAssign ρ e = true := cutEdge_compOf_in_D G (domAssign ρ) v e hcut
  exact List.contains_iff_mem.mp hdom

/-- Splitting lemma: deleting a single edge `e = (a, b)` splits any walk in `G \ D`
    into a walk avoiding `e`, or a suffix from `a` or `b` avoiding `e`. -/
theorem walk_split_one_edge {n : Nat} {G : EdgeGraph n} {D : Nat → Bool}
    {e : Nat} (he : e < G.edges.length) {a b : Fin n} (hab : G.edges[e]'he = (a, b)) :
    ∀ {u x : Fin n}, Walk G D u x →
      Nonempty (Walk G (fun v => (v == e) || D v) u x) ∨
      Nonempty (Walk G (fun v => (v == e) || D v) a x) ∨
      Nonempty (Walk G (fun v => (v == e) || D v) b x)
  | _, _, .nil => Or.inl ⟨.nil⟩
  | _, _, .cons eIdx hlt hnotD hend rest => by
    rcases walk_split_one_edge he hab rest with h1 | ha | hb
    · rcases h1 with ⟨p'⟩
      by_cases heq : eIdx = e
      · subst heq
        rcases hend with h | h
        · rw [hab] at h
          injection h with _ hyb
          subst hyb
          exact Or.inr (Or.inr ⟨p'⟩)
        · rw [hab] at h
          injection h with hya _
          subst hya
          exact Or.inr (Or.inl ⟨p'⟩)
      · have hnotD' : ((eIdx == e) || D eIdx) = false := by
          simp [heq, hnotD]
        exact Or.inl ⟨.cons eIdx hlt hnotD' hend p'⟩
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb)

/-! ### Section 4: Parameterized 3-Regular Tseitin Expander Width & Size Lower Bounds -/

def HasSubcriticalExpansion {n : Nat} (G : EdgeGraph n) (c : Nat) : Prop :=
  ∀ S : Fin n → Bool, n / 3 < card S → card S ≤ 2 * (n / 3) → c < G.cutSize S

/-- Moving-Defect Duplicator Invariant for Tseitin on expanders. -/
def MovingDefectInv {n : Nat} (G : EdgeGraph n) (χ : Fin n → Bool) (c : Nat)
    (ρ : PartialAssign) : Prop :=
  ρ.size ≤ c + 1 ∧
  ∃ (α : Nat → Bool) (vStar : Fin n),
    Extends α ρ ∧
    SatisfiesExcept G χ α vStar ∧
    n / 3 < compSize G ρ vStar ∧
    (ρ.size ≤ c → 2 * (n / 3) < compSize G ρ vStar)

theorem tseitin_expander_duplicator_wins {n c : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    (hn : 3 ≤ n) (hconn : G.Connected) (hexp : HasSubcriticalExpansion G c) :
    DuplicatorWins (tseitinCnf G χ) c := by
  refine ⟨MovingDefectInv G χ c, ?_, ?_, ?_, ?_⟩
  · -- 1. Empty assignment
    let v0 : Fin n := ⟨0, by omega⟩
    rcases exists_initial_assign G χ hconn v0 with ⟨α, hα⟩
    have hcomp_all : compSize G emptyAssign v0 = n := by
      unfold compSize
      rw [domAssign_empty]
      have hall : ∀ w : Fin n, compOf G (fun _ => false) v0 w = true := fun w =>
        (compOf_iff_walk G (fun _ => false) v0 w).mpr (hconn v0 w)
      rw [card_congr hall, card_all_true]
    refine ⟨by simp [PartialAssign.size, emptyAssign], α, v0, (fun _ h => by cases h), hα, ?_, ?_⟩
    · rw [hcomp_all]; omega
    · intro _; rw [hcomp_all]; omega
  · -- 2. Downward closure
    intro ρ σ ⟨hρ_sz, α, vStar, hext, hsat, hgt_third, _⟩ hsub
    have hσ_le : σ.size ≤ ρ.size := PartialAssign.size_le_of_subAssign hsub
    have hdom_mono : ∀ e, domAssign ρ e = false → domAssign σ e = false := by
      intro e hρe
      cases hσe : domAssign σ e
      · rfl
      · rcases (domAssign_true_iff σ e).mp hσe with ⟨b, hb⟩
        have := (domAssign_true_iff ρ e).mpr ⟨b, hsub _ hb⟩
        rw [this] at hρe; cases hρe
    have hcomp_le : compSize G ρ vStar ≤ compSize G σ vStar :=
      card_mono (fun w hw => compOf_mono G hdom_mono vStar w hw)
    have hgt_third' : n / 3 < compSize G σ vStar := Nat.lt_of_lt_of_le hgt_third hcomp_le
    refine ⟨Nat.le_trans hσ_le hρ_sz, α, vStar, fun p hp => hext p (hsub p hp), hsat, hgt_third', ?_⟩
    intro hσ_c
    have hcut : G.cutSize (compOf G (domAssign σ) vStar) ≤ c :=
      Nat.le_trans (cutSize_compOf_le_size G σ vStar) hσ_c
    by_cases hle2 : compSize G σ vStar ≤ 2 * (n / 3)
    · have hlt := hexp (compOf G (domAssign σ) vStar) hgt_third' hle2
      omega
    · omega
  · -- 3. Extension (`ρ.size ≤ c`)
    intro ρ ⟨_, α, vStar, hext, hsat, _, hgt_two_thirds⟩ hρ_c e he_not
    have hK_gt : 2 * (n / 3) < compSize G ρ vStar := hgt_two_thirds hρ_c
    let D := domAssign ρ
    let D' : Nat → Bool := fun v => (v == e) || D v
    have hDe : D e = false := by
      cases h : D e
      · rfl
      · rcases (domAssign_true_iff ρ e).mp h with ⟨b, hb⟩
        exact absurd hb (he_not b)
    have hcomp_unchanged_case :
        (∀ x, compOf G D' vStar x = compOf G D vStar x) →
        ∃ b, MovingDefectInv G χ c (ρ.insert e b) := by
      intro hsame_comp
      refine ⟨α e, ?_, α, vStar, ?_, hsat, ?_, ?_⟩
      · rw [ρ.size_insert_of_not_mem e (α e) he_not]; omega
      · intro p hp
        rw [ρ.insert_entries_of_not_mem e (α e) he_not] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hext p hp'
      · unfold compSize
        rw [domAssign_insert, card_congr hsame_comp]
        change n / 3 < compSize G ρ vStar
        omega
      · intro _
        unfold compSize
        rw [domAssign_insert, card_congr hsame_comp]
        exact hK_gt
    by_cases he_lt : e < G.edges.length
    · cases hedge : G.edges[e]'he_lt with
      | mk a b =>
        by_cases haK : compOf G D vStar a = true
        · have hbK : compOf G D vStar b = true :=
            compOf_step_edge G D vStar a b e he_lt hDe (Or.inl hedge) haK
          let K := compOf G D vStar
          let K1 := compOf G D' a
          let K2 := compOf G D' b
          have hD'_sub : ∀ v, D' v = false → D v = false := by
            intro v hv
            simp only [D', Bool.or_eq_false_iff] at hv
            exact hv.2
          have hK_cover : ∀ x, K x = (K1 x || K2 x) := by
            intro x
            cases hKx : K x
            · cases h1 : K1 x
              · cases h2 : K2 x
                · rfl
                · exfalso
                  have h2D : compOf G D b x = true := compOf_mono G hD'_sub b x h2
                  have hKx' : K x = true := by
                    change compOf G D vStar x = true
                    rw [compOf_eq_of_mem G D hbK x]; exact h2D
                  rw [hKx'] at hKx; cases hKx
              · exfalso
                have h1D : compOf G D a x = true := compOf_mono G hD'_sub a x h1
                have hKx' : K x = true := by
                  change compOf G D vStar x = true
                  rw [compOf_eq_of_mem G D haK x]; exact h1D
                rw [hKx'] at hKx; cases hKx
            · have hax : compOf G D a x = true := by
                rw [← compOf_eq_of_mem G D haK x]; exact hKx
              rcases walk_of_compOf hax with ⟨p⟩
              rcases walk_split_one_edge he_lt hedge p with h1 | h2 | h3
              · rcases h1 with ⟨q⟩; have hq : K1 x = true := compOf_of_walk q; simp [hq]
              · rcases h2 with ⟨q⟩; have hq : K1 x = true := compOf_of_walk q; simp [hq]
              · rcases h3 with ⟨q⟩; have hq : K2 x = true := compOf_of_walk q; simp [hq]
          by_cases hconn_ab : K1 b = true
          · -- Deleting `e` did not disconnect `K`: `compOf G D' vStar = K`
            apply hcomp_unchanged_case
            have hK1_eq_K : ∀ x, K1 x = K x := by
              intro x
              rw [hK_cover x]
              cases h1 : K1 x
              · cases h2 : K2 x
                · rfl
                · exfalso
                  have h1x : K1 x = true := by
                    change compOf G D' a x = true
                    rw [compOf_eq_of_mem G D' hconn_ab x]; exact h2
                  rw [h1x] at h1; cases h1
              · rfl
            have hv_in_K1 : K1 vStar = true := by
              rw [hK1_eq_K vStar]; exact compOf_self G D vStar
            intro x
            rw [← compOf_eq_of_mem G D' hv_in_K1 x]
            exact hK1_eq_K x
          · -- `K` splits cleanly into disjoint `K1 ⊔ K2`
            have hdisj : ∀ x, ¬ (K1 x = true ∧ K2 x = true) := by
              rintro x ⟨h1, h2⟩
              rcases walk_of_compOf h1 with ⟨p1⟩
              rcases walk_of_compOf h2 with ⟨p2⟩
              have hreach : K1 b = true := compOf_of_walk (p1.append p2.symm)
              exact hconn_ab hreach
            have hcard_sum : card K = card K1 + card K2 :=
              card_disjoint_union hdisj hK_cover
            have hpick : ∃ wStar : Fin n,
                compOf G D vStar wStar = true ∧ n / 3 < card (compOf G D' wStar) := by
              by_cases h1 : n / 3 < card K1
              · exact ⟨a, haK, h1⟩
              · exact ⟨b, hbK, by
                  have hK_eq : card K = compSize G ρ vStar := rfl
                  change n / 3 < card K2
                  omega⟩
            rcases hpick with ⟨wStar, hwK, hw_gt_third⟩
            rcases move_defect hsat (walk_of_compOf hwK) with ⟨α', hα'_D, hα'_sat⟩
            let val := α' e
            let ρ' := ρ.insert e val
            have hρ'_sz : ρ'.size = ρ.size + 1 := ρ.size_insert_of_not_mem e val he_not
            have hcomp_eq : compSize G ρ' wStar = card (compOf G D' wStar) := by
              unfold compSize
              rw [domAssign_insert]
            refine ⟨val, by change ρ'.size ≤ c + 1; omega, α', wStar, ?_, hα'_sat, ?_, ?_⟩
            · intro p hp
              rw [ρ.insert_entries_of_not_mem e val he_not] at hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · rfl
              · have hpD : D p.1 = true := (domAssign_true_iff ρ p.1).mpr ⟨p.2, hp'⟩
                rw [hα'_D p.1 hpD]
                exact hext p hp'
            · rw [hcomp_eq]; exact hw_gt_third
            · intro hρ'_c
              rw [hcomp_eq]
              have hcut : G.cutSize (compOf G D' wStar) ≤ c := by
                have hcut0 : G.cutSize (compOf G (domAssign ρ') wStar) ≤ c :=
                  Nat.le_trans (cutSize_compOf_le_size G ρ' wStar) hρ'_c
                simpa [ρ', domAssign_insert, D', D] using hcut0
              by_cases hle2 : card (compOf G D' wStar) ≤ 2 * (n / 3)
              · have hlt := hexp (compOf G D' wStar) hw_gt_third hle2
                omega
              · omega
        · -- `a ∉ K`: neither endpoint of `e` is in `K`, so `compOf G D' vStar = K`
          have hbK : compOf G D vStar b = false := by
            cases hb : compOf G D vStar b
            · rfl
            · exfalso
              have := compOf_step_edge G D vStar b a e he_lt hDe (Or.inr hedge) hb
              exact haK this
          have haK' : compOf G D vStar a = false := by
            cases h : compOf G D vStar a
            · rfl
            · exact absurd h haK
          apply hcomp_unchanged_case
          intro x
          cases h1 : compOf G D' vStar x <;> cases h2 : compOf G D vStar x
          · rfl
          · exfalso
            rcases walk_of_compOf h2 with ⟨p⟩
            have havoid : ∀ {u y : Fin n}, Walk G D u y → compOf G D vStar u = true →
                Walk G D' u y := by
              intro u y q
              induction q with
              | nil => intro _; exact .nil
              | @cons u0 x0 w0 eIdx hlt hnotD hend rest ih =>
                intro hu0
                have hne : eIdx ≠ e := by
                  intro heq
                  subst heq
                  rcases hend with h | h
                  · rw [hedge] at h
                    injection h with hua _
                    subst hua; rw [haK'] at hu0; cases hu0
                  · rw [hedge] at h
                    injection h with _ hub
                    subst hub; rw [hbK] at hu0; cases hu0
                have hx0 : compOf G D vStar x0 = true :=
                  compOf_step_edge G D vStar u0 x0 eIdx hlt hnotD hend hu0
                exact .cons eIdx hlt (by simp [D', hne, hnotD]) hend (ih hx0)
            have p' := havoid p (compOf_self G D vStar)
            rw [compOf_of_walk p'] at h1; cases h1
          · exfalso
            have hD'_sub : ∀ v, D' v = false → D v = false := by
              intro v hv; simp only [D', Bool.or_eq_false_iff] at hv; exact hv.2
            rw [compOf_mono G hD'_sub vStar x h1] at h2; cases h2
          · rfl
    · -- `e ≥ G.edges.length`: no walk can ever use `e`
      apply hcomp_unchanged_case
      intro x
      cases h1 : compOf G D' vStar x <;> cases h2 : compOf G D vStar x
      · rfl
      · exfalso
        rcases walk_of_compOf h2 with ⟨p⟩
        have hlift : ∀ {u y : Fin n}, Walk G D u y → Walk G D' u y := by
          intro u y q
          induction q with
          | nil => exact .nil
          | cons eIdx hlt hnotD hend rest ih =>
            have hne : eIdx ≠ e := by omega
            exact .cons eIdx hlt (by simp [D', hne, hnotD]) hend ih
        rw [compOf_of_walk (hlift p)] at h1; cases h1
      · exfalso
        have hD'_sub : ∀ v, D' v = false → D v = false := by
          intro v hv; simp only [D', Bool.or_eq_false_iff] at hv; exact hv.2
        rw [compOf_mono G hD'_sub vStar x h1] at h2; cases h2
      · rfl
  · -- 4. Local consistency
    intro ρ ⟨_, α, vStar, hext, hsat, hgt_third, _⟩ cl hcl
    rcases List.mem_flatMap.mp hcl with ⟨u, _, hcu⟩
    by_cases huv : u = vStar
    · subst huv
      -- Since `3 ≤ n` and `n / 3 < compSize G ρ u`, `2 ≤ compSize G ρ u`,
      -- so there exists `w ≠ u` in `compOf G (domAssign ρ) u`.
      have hge2 : 2 ≤ compSize G ρ u := by omega
      have hex_w : ∃ w : Fin n, w ≠ u ∧ compOf G (domAssign ρ) u w = true := by
        let S := compOf G (domAssign ρ) u
        have hfilt_ge2 : 2 ≤ ((List.finRange n).filter S).length := hge2
        have haux : ∀ (xs : List (Fin n)), xs.Nodup → 2 ≤ xs.length →
            ∃ w ∈ xs, w ≠ u := by
          intro xs hnd hlen
          cases xs with
          | nil => simp at hlen
          | cons x1 rest =>
            cases rest with
            | nil => simp at hlen
            | cons x2 rest' =>
              have ⟨hx1_not, _⟩ := List.nodup_cons.mp hnd
              by_cases h1 : x1 = u
              · refine ⟨x2, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
                intro h2; subst h1; subst h2
                exact hx1_not List.mem_cons_self
              · exact ⟨x1, List.mem_cons_self, h1⟩
        rcases haux ((List.finRange n).filter S)
          (nodup_filter_preserve (List.nodup_finRange n)) hfilt_ge2 with ⟨w, hw, hwu⟩
        exact ⟨w, hwu, (List.mem_filter.mp hw).2⟩
      rcases hex_w with ⟨w, hwu, hw_comp⟩
      rcases move_defect hsat (walk_of_compOf hw_comp) with ⟨β, hβ_D, hβ_sat⟩
      have hβ_ext : Extends β ρ := by
        intro p hp
        have hpD : domAssign ρ p.1 = true := (domAssign_true_iff ρ p.1).mpr ⟨p.2, hp⟩
        rw [hβ_D p.1 hpD]
        exact hext p hp
      have hβ_u : vertexParity G β u = χ u := hβ_sat u hwu.symm
      have hcl_sat : Clause.sat β cl :=
        ((parityClauses_sat_iff (G.incidentEdges u) (χ u) β).mpr hβ_u) cl hcu
      exact PartialAssign.not_falsifiesClause_of_extends_sat hβ_ext hcl_sat
    · have hα_u : vertexParity G α u = χ u := hsat u huv
      have hcl_sat : Clause.sat α cl :=
        ((parityClauses_sat_iff (G.incidentEdges u) (χ u) α).mpr hα_u) cl hcu
      exact PartialAssign.not_falsifiesClause_of_extends_sat hext hcl_sat

/-- Parameterized Tseitin Expander Resolution Width Lower Bound. -/
theorem tseitin_expander_width_lb {n c : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    (hn : 3 ≤ n) (hconn : G.Connected) (hexp : HasSubcriticalExpansion G c) :
    minResWidthGt (tseitinCnf G χ) c :=
  atserias_dalmau_width_game (tseitin_expander_duplicator_wins hn hconn hexp)

/-- Parameterized 3-Regular Tseitin Expander Exponential Resolution Lower Bound.
    Combines `tseitin_expander_width_lb` with `bsw_exp_size_lower_bound`,
    holding unconditionally for EVERY Resolution refutation `pf`. -/
theorem tseitin_expander_exp_res_lb {n c d r : Nat} {G : EdgeGraph n} {χ : Fin n → Bool}
    {pf : List Clause}
    (hn : 3 ≤ n) (hdeg : G.MaxDeg 3) (hconn : G.Connected) (hexp : HasSubcriticalExpansion G c)
    (hd : d ≤ 2 * G.numEdges) (hwr : max 3 d + r ≤ c)
    (hpf : ResProof (tseitinCnf G χ) pf) :
    (2 * G.numEdges) ^ r ≤ (2 * G.numEdges - d) ^ r * fatCount pf d ∧
    (2 * G.numEdges) ^ r ≤ (2 * G.numEdges - d) ^ r * pf.length :=
  bsw_exp_size_lower_bound
    (tseitinCnf_isKCnf hdeg)
    (tseitin_expander_width_lb hn hconn hexp)
    hwr hd hpf

/-! ### Section 5: Concrete Petersen Graph Instantiation (100% Pure Kernel) -/

def petersenEdges : List (Fin 10 × Fin 10) :=
  [ -- Outer 5-cycle: 0-1-2-3-4-0
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    -- Inner 5-star: 5-7-9-6-8-5
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    -- Spokes: 0-5, 1-6, 2-7, 3-8, 4-9
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9) ]

def petersenGraph : EdgeGraph 10 where
  edges := petersenEdges
  no_loops := by decide

def petersenOddCharge : Fin 10 → Bool := fun v => v.val == 0

theorem petersen_odd_charge : OddCharge petersenOddCharge := rfl

theorem petersen_tseitin_unsat :
    Unsatisfiable (tseitinCnf petersenGraph petersenOddCharge) :=
  tseitin_unsat petersen_odd_charge

theorem petersen_max_deg_3 : petersenGraph.MaxDeg 3 := by
  intro v
  revert v
  decide

private theorem petersen_comp_all_true :
    ∀ u w : Fin 10, compOf petersenGraph (fun _ => false) u w = true := by
  decide

theorem petersen_connected : petersenGraph.Connected := by
  intro u w
  exact (compOf_iff_walk petersenGraph (fun _ => false) u w).mp (petersen_comp_all_true u w)

private theorem filter_length_eq_sum_ite {α : Type _} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
    · simp only [↓reduceIte, List.length_cons, ih]
      omega

private def petersenCardB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Nat :=
  (if b0 then 1 else 0) + ((if b1 then 1 else 0) + ((if b2 then 1 else 0) +
  ((if b3 then 1 else 0) + ((if b4 then 1 else 0) + ((if b5 then 1 else 0) +
  ((if b6 then 1 else 0) + ((if b7 then 1 else 0) + ((if b8 then 1 else 0) +
  ((if b9 then 1 else 0) + 0)))))))))

private def petersenCutB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Nat :=
  (if xor b0 b1 then 1 else 0) + ((if xor b1 b2 then 1 else 0) +
  ((if xor b2 b3 then 1 else 0) + ((if xor b3 b4 then 1 else 0) +
  ((if xor b4 b0 then 1 else 0) + ((if xor b5 b7 then 1 else 0) +
  ((if xor b7 b9 then 1 else 0) + ((if xor b9 b6 then 1 else 0) +
  ((if xor b6 b8 then 1 else 0) + ((if xor b8 b5 then 1 else 0) +
  ((if xor b0 b5 then 1 else 0) + ((if xor b1 b6 then 1 else 0) +
  ((if xor b2 b7 then 1 else 0) + ((if xor b3 b8 then 1 else 0) +
  ((if xor b4 b9 then 1 else 0) + 0))))))))))))))

private theorem petersen_card_eq (S : Fin 10 → Bool) :
    card S = petersenCardB (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7) (S 8) (S 9) := by
  unfold card
  rw [filter_length_eq_sum_ite]
  rfl

private theorem petersen_cut_eq (S : Fin 10 → Bool) :
    petersenGraph.cutSize S =
    petersenCutB (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7) (S 8) (S 9) := by
  unfold EdgeGraph.cutSize
  rw [filter_length_eq_sum_ite]
  rfl

private theorem petersen_expansion_bools :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      3 < petersenCardB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 →
      petersenCardB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ≤ 6 →
      4 < petersenCutB b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 := by
  decide

/-- Every subset of 4, 5, or 6 vertices of the Petersen graph has edge cut ≥ 5 > 4. -/
theorem petersen_expansion_4 : HasSubcriticalExpansion petersenGraph 4 := by
  intro S hgt hle
  rw [petersen_card_eq] at hgt hle
  rw [petersen_cut_eq]
  exact petersen_expansion_bools
    (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (S 7) (S 8) (S 9) hgt hle

/-- Every Resolution refutation of the Petersen Tseitin CNF has width ≥ 5 (`> 4`). -/
theorem petersen_tseitin_width_lb :
    minResWidthGt (tseitinCnf petersenGraph petersenOddCharge) 4 :=
  tseitin_expander_width_lb (by omega) petersen_connected petersen_expansion_4

/-- Concrete Ben-Sasson–Wigderson Resolution Lower Bound instantiated on the Petersen graph
    (`N = 15`, `d = 3`, `r = 1`): every refutation satisfies `30 ≤ 27 * fatCount pf 3`,
    hence `2 ≤ fatCount pf 3` and `2 ≤ pf.length`. -/
theorem petersen_tseitin_res_lb {pf : List Clause}
    (hpf : ResProof (tseitinCnf petersenGraph petersenOddCharge) pf) :
    30 ≤ 27 * fatCount pf 3 ∧ 2 ≤ fatCount pf 3 ∧ 2 ≤ pf.length := by
  have hbsw := tseitin_expander_exp_res_lb (c := 4) (d := 3) (r := 1)
    (by omega) petersen_max_deg_3 petersen_connected petersen_expansion_4
    (by decide) (by omega) hpf
  have hnum : petersenGraph.numEdges = 15 := rfl
  rw [hnum] at hbsw
  simp only [Nat.pow_one] at hbsw
  have h30 : 30 ≤ 27 * fatCount pf 3 := hbsw.1
  have h2fat : 2 ≤ fatCount pf 3 := by omega
  have h2len : 2 ≤ pf.length := Nat.le_trans h2fat (fatCount_le_length pf 3)
  exact ⟨h30, h2fat, h2len⟩

end UniverseMcsp
