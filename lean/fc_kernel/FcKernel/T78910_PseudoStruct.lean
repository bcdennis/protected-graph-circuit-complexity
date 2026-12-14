/-
  FcKernel/T78910_PseudoStruct.lean
  Graph-Structural Foundation for Theorems 8 and 9:
  1. Walks (`isWalk_reverse`, `isWalk_append`, `walk_to_simplePath`), `Reachable`,
     connected components (`compVerts`, `compGraph`), `numComponents`, `cycleCount`, `IsPseudoforest`.
  2. Exact `numComponents` & `cycleCount` laws under `deleteEdge`, `deleteVertex`, disjoint splits,
     and star peeling; `cycleCount G = 0 ↔ IsForest G`; hereditary `IsPseudoforest`.
  3. **Universal Hub-Leaf Matching Theorem (`nu_eq_hubs_add_rem`)**: for ANY `G` and `ValidPinnedSet G S`,
     removing `S` and all leaf neighbors of `S` drops `ν(G)` by EXACTLY `S.length`!
  4. **Unicyclic Structure Dichotomy (`pseudoforest_structure_dichotomy`)**:
     Every pseudoforest `G` (`1 ≤ G.n`, `1 ≤ cycleCount G`) EITHER has a tree component,
     OR has a non-cycle star witness `(p, u)` with `cycleCount G0 = cycleCount G` and `G0.n < G.n`,
     OR every component of `G` is a **Hairy Cycle** (`IsHairyCycle`).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_PinOps

namespace FcKernel

open Classical

/-! ## Section 1: Walks, Simple Paths, Reachability & Connected Components -/

theorem list_getLast?_append_of_ne_nil {α : Type} :
    ∀ (l1 l2 : List α), l2 ≠ [] → (l1 ++ l2).getLast? = l2.getLast? := by
  intro l1 l2 hne
  induction l1 with
  | nil => rfl
  | cons a r ih =>
    simp only [List.cons_append]
    have hne' : r ++ l2 ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
    rw [List.getLast?_cons_of_ne_nil hne', ih]

theorem nodup_reverse {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a r ih =>
    intro h; rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, fun x hx y hy hxy => ?_⟩
    simp at hy; subst hy; subst hxy
    exact h.1 (List.mem_reverse.mp hx)

/-- Well-ordering principle on `Nat` in pure `Init` (replaces `Nat.find`). -/
theorem nat_exists_min {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have haux : ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro n; induction n with
    | zero =>
      rintro ⟨k, hk0, hPk⟩
      have hk : k = 0 := by omega
      subst hk; exact ⟨0, hPk, fun j _ => Nat.zero_le j⟩
    | succ n ih =>
      rintro ⟨k, hkn, hPk⟩
      by_cases hex' : ∃ j ≤ n, P j
      · exact ih hex'
      · refine ⟨n + 1, ?_, fun j hPj => ?_⟩
        · have hk_eq : k = n + 1 := by
            apply Classical.byContradiction; intro hne
            exact hex' ⟨k, by omega, hPk⟩
          exact hk_eq ▸ hPk
        · apply Classical.byContradiction; intro hlt
          exact hex' ⟨j, by omega, hPj⟩
  rcases hex with ⟨n, hPn⟩
  exact haux n ⟨n, Nat.le_refl n, hPn⟩

theorem isWalk_reverse {G : FinGraph} : ∀ {p : List Nat}, IsWalk G p → IsWalk G p.reverse := by
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a r ih =>
    intro hw
    cases r with
    | nil => simp [IsWalk]
    | cons b t =>
      simp only [IsWalk] at hw
      have hrev := ih hw.2
      rw [List.reverse_cons]
      have hlast : (b :: t).reverse.getLast? = some b := by
        rw [List.reverse_cons, list_getLast?_append_singleton]
      exact isWalk_snoc hrev hlast (adj_symm hw.1)

theorem isWalk_append_of_adj {G : FinGraph} :
    ∀ {p1 p2 : List Nat} {u v : Nat},
      IsWalk G p1 → IsWalk G p2 → p1.getLast? = some u → p2.head? = some v → G.adj u v →
      IsWalk G (p1 ++ p2) := by
  intro p1
  induction p1 with
  | nil => intro _ _ _ _ _ hl; simp at hl
  | cons a r ih =>
    intro p2 u v hw1 hw2 hl hh huv
    cases r with
    | nil =>
      simp at hl; subst hl
      cases p2 with
      | nil => simp at hh
      | cons b t =>
        simp at hh; subst hh
        exact ⟨huv, hw2⟩
    | cons b t =>
      simp only [IsWalk] at hw1
      simp only [List.cons_append, IsWalk]
      refine ⟨hw1.1, ih hw1.2 hw2 ?_ hh huv⟩
      simpa using hl

theorem isWalk_concat_overlap {G : FinGraph} :
    ∀ {p1 p2 : List Nat} {v : Nat},
      IsWalk G p1 → IsWalk G p2 → p1.getLast? = some v → p2.head? = some v →
      IsWalk G (p1 ++ p2.tail) := by
  intro p1 p2 v hw1 hw2 hl hh
  cases p2 with
  | nil => simp at hh
  | cons x r =>
    simp at hh; subst hh
    cases r with
    | nil => simpa using hw1
    | cons y t =>
      simp only [IsWalk] at hw2
      exact isWalk_append_of_adj hw1 hw2.2 hl rfl hw2.1

/-- Every walk from `u` to `v` contains a simple path (`Nodup`) from `u` to `v` of length `≤ p.length`! -/
theorem walk_to_simplePath {G : FinGraph} :
    ∀ (n : Nat) (p : List Nat), p.length ≤ n →
      IsWalk G p → (∀ x ∈ p, x < G.n) →
      ∀ u v, p.head? = some u → p.getLast? = some v →
      ∃ q : List Nat, IsSimplePath G q ∧ q.head? = some u ∧ q.getLast? = some v ∧
        q.length ≤ p.length ∧ (∀ x ∈ q, x ∈ p) := by
  intro n
  induction n with
  | zero =>
    intro p hlen _ _ u _ hh
    cases p with
    | nil => simp at hh
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p hlen hw hlt u v hh hl
    cases p with
    | nil => simp at hh
    | cons a r =>
      simp at hh; subst hh
      by_cases ha_in : a ∈ r
      · rcases List.append_of_mem ha_in with ⟨l1, l2, rfl⟩
        have hw' : IsWalk G (a :: l2) := by
          have h1 : a :: (l1 ++ a :: l2) = (a :: l1) ++ (a :: l2) := rfl
          rw [h1] at hw; exact isWalk_append_right hw
        have hl' : (a :: l2).getLast? = some v := by
          have hne : a :: l2 ≠ [] := List.cons_ne_nil _ _
          have h1 : a :: (l1 ++ a :: l2) = (a :: l1) ++ (a :: l2) := rfl
          rw [h1, list_getLast?_append_of_ne_nil _ _ hne] at hl; exact hl
        rcases ih (a :: l2) (by simp at hlen ⊢; omega) hw'
          (fun x hx => hlt x (by simp at hx ⊢; rcases hx with rfl | h2; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr h2))))
          a v rfl hl' with ⟨q, hq_sp, hq_h, hq_l, hq_len, hq_sub⟩
        refine ⟨q, hq_sp, hq_h, hq_l, by simp at hq_len ⊢; omega, fun x hx => ?_⟩
        have := hq_sub x hx; simp at this ⊢; rcases this with rfl | h2; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr h2))
      · cases r with
        | nil =>
          simp at hl; subst hl
          exact ⟨[a], ⟨by simp, hlt, trivial⟩, rfl, rfl, Nat.le_refl _, fun _ h => h⟩
        | cons b t =>
          simp only [IsWalk] at hw
          have hl_r : (b :: t).getLast? = some v := by simpa using hl
          rcases ih (b :: t) (by simp at hlen ⊢; omega) hw.2
            (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) b v rfl hl_r
            with ⟨q, hq_sp, hq_h, hq_l, hq_len, hq_sub⟩
          have ha_not_q : a ∉ q := fun hm => ha_in (hq_sub a hm)
          have hq_ne : q ≠ [] := by intro e; rw [e] at hq_h; simp at hq_h
          have hw_aq : IsWalk G (a :: q) := by
            cases q with
            | nil => exact (hq_ne rfl).elim
            | cons x rest => simp at hq_h; subst hq_h; exact ⟨hw.1, hq_sp.2.2⟩
          refine ⟨a :: q, ⟨List.nodup_cons.mpr ⟨ha_not_q, hq_sp.1⟩, fun x hx => ?_, hw_aq⟩,
                  rfl, by rw [List.getLast?_cons_of_ne_nil hq_ne]; exact hq_l,
                  by simp at hq_len ⊢; omega, fun x hx => ?_⟩
          · rw [List.mem_cons] at hx; rcases hx with rfl | hxq; exact hlt x (List.mem_cons_self ..); exact hq_sp.2.1 x hxq
          · rw [List.mem_cons] at hx; rcases hx with rfl | hxq; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (hq_sub x hxq)

/-- Reachability in `G`: `u, v < G.n` connected by a walk. -/
def Reachable (G : FinGraph) (u v : Nat) : Prop :=
  u < G.n ∧ v < G.n ∧ ∃ p : List Nat, IsWalk G p ∧ (∀ x ∈ p, x < G.n) ∧ p.head? = some u ∧ p.getLast? = some v

theorem reachable_refl {G : FinGraph} {u : Nat} (hu : u < G.n) : Reachable G u u :=
  ⟨hu, hu, [u], trivial, fun x hx => by simp at hx; subst hx; exact hu, rfl, rfl⟩

theorem reachable_of_adj {G : FinGraph} {u v : Nat} (h : G.adj u v) : Reachable G u v :=
  ⟨(adj_lt h).1, (adj_lt h).2, [u, v], ⟨h, trivial⟩,
   fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (adj_lt h).1; exact (adj_lt h).2,
   rfl, rfl⟩

theorem reachable_symm {G : FinGraph} {u v : Nat} (h : Reachable G u v) : Reachable G v u := by
  rcases h with ⟨hu, hv, p, hw, hlt, hh, hl⟩
  refine ⟨hv, hu, p.reverse, isWalk_reverse hw, fun x hx => hlt x (List.mem_reverse.mp hx), ?_, ?_⟩
  · rw [List.head?_reverse]; exact hl
  · rw [List.getLast?_reverse]; exact hh

theorem reachable_trans {G : FinGraph} {u v w : Nat}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  rcases h1 with ⟨hu, _, p1, hw1, hlt1, hh1, hl1⟩
  rcases h2 with ⟨_, hw_lt, p2, hw2, hlt2, hh2, hl2⟩
  refine ⟨hu, hw_lt, p1 ++ p2.tail, isWalk_concat_overlap hw1 hw2 hl1 hh2, fun x hx => ?_, ?_, ?_⟩
  · rw [List.mem_append] at hx
    rcases hx with h | h; exact hlt1 x h; exact hlt2 x (List.mem_of_mem_tail h)
  · cases p1 with
    | nil => simp at hh1
    | cons a r => simpa using hh1
  · cases p2 with
    | nil => simp at hh2
    | cons b t =>
      cases t with
      | nil => simp at hh2 hl2; subst hh2; subst hl2; simpa using hl1
      | cons c rest =>
        simp only [List.tail_cons]
        rw [list_getLast?_append_of_ne_nil _ _ (List.cons_ne_nil _ _)]
        simpa using hl2

theorem reachable_iff_simplePath {G : FinGraph} {u v : Nat} :
    Reachable G u v ↔ ∃ q : List Nat, IsSimplePath G q ∧ q.head? = some u ∧ q.getLast? = some v := by
  constructor
  · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
    rcases walk_to_simplePath p.length p (Nat.le_refl _) hw hlt u v hh hl with ⟨q, hsp, hqh, hql, _, _⟩
    exact ⟨q, hsp, hqh, hql⟩
  · rintro ⟨q, hsp, hqh, hql⟩
    have hu : u ∈ q := List.mem_of_head? hqh
    have hv : v ∈ q := List.mem_of_getLast? hql
    exact ⟨hsp.2.1 u hu, hsp.2.1 v hv, q, hsp.2.2, hsp.2.1, hqh, hql⟩

/-- Connected component vertex list of `u` (sorted ascending!). -/
noncomputable def compVerts (G : FinGraph) (u : Nat) : List Nat :=
  (List.range G.n).filter (fun v => decide (Reachable G u v))

theorem compVerts_nodup (G : FinGraph) (u : Nat) : (compVerts G u).Nodup :=
  nodup_filter _ List.nodup_range

theorem compVerts_lt (G : FinGraph) (u : Nat) : ∀ v ∈ compVerts G u, v < G.n :=
  fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1

theorem compVerts_mem_iff (G : FinGraph) (u v : Nat) :
    v ∈ compVerts G u ↔ Reachable G u v := by
  simp only [compVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem compVerts_self_mem {G : FinGraph} {u : Nat} (hu : u < G.n) : u ∈ compVerts G u :=
  (compVerts_mem_iff G u u).mpr (reachable_refl hu)

theorem compVerts_closed (G : FinGraph) (u : Nat) :
    ∀ v ∈ compVerts G u, ∀ w, G.adj v w → w ∈ compVerts G u := fun v hv w hvw =>
  (compVerts_mem_iff G u w).mpr (reachable_trans ((compVerts_mem_iff G u v).mp hv) (reachable_of_adj hvw))

theorem compVerts_eq_of_reachable {G : FinGraph} {u v : Nat} (h : Reachable G u v) :
    compVerts G u = compVerts G v := by
  unfold compVerts
  congr 1; funext w; apply propext_iff_decide
  · exact ⟨fun huw => reachable_trans (reachable_symm h) huw, fun hvw => reachable_trans h hvw⟩
where
  propext_iff_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q := by
    by_cases hp : P
    · simp [hp, h.mp hp]
    · have hnq : ¬ Q := fun hq => hp (h.mpr hq)
      simp [hp, hnq]

/-- Connected component induced subgraph of `u`. -/
noncomputable def compGraph (G : FinGraph) (u : Nat) : FinGraph :=
  G.inducedSubgraph (compVerts G u) (compVerts_nodup G u) (compVerts_lt G u)

/-- **Pseudoforest:** every connected component has `|E_C| ≤ |V_C|`. -/
def IsPseudoforest (G : FinGraph) : Prop :=
  ∀ u < G.n, (compGraph G u).edges.length ≤ (compGraph G u).n

/-- Number of connected components: count minimum vertex of each component! -/
noncomputable def numComponents (G : FinGraph) : Nat :=
  ((List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable G u v))).length

/-- Cyclomatic number / cycle rank `|E(G)| + κ(G) - |V(G)|` (exact number of cycles in a pseudoforest!). -/
noncomputable def cycleCount (G : FinGraph) : Nat :=
  G.edges.length + numComponents G - G.n

/-- Helper: reachability in an adjacency-closed induced subgraph `G1 = G.inducedSubgraph V1`! -/
theorem inducedSubgraph_reachable_iff {G : FinGraph} {V1 : List Nat}
    {hnd : V1.Nodup} {hlt : ∀ v ∈ V1, v < G.n}
    (hclosed : ∀ v ∈ V1, ∀ w, G.adj v w → w ∈ V1)
    {i j : Nat} (hi : i < V1.length) (hj : j < V1.length) :
    Reachable (G.inducedSubgraph V1 hnd hlt) i j ↔ Reachable G (V1[i]'hi) (V1[j]'hj) := by
  let G1 := G.inducedSubgraph V1 hnd hlt
  constructor
  · rintro ⟨_, _, p, hw, hplt, hph, hpl⟩
    refine ⟨hlt _ (List.getElem_mem hi), hlt _ (List.getElem_mem hj), p.map (fun k => V1.getD k 0), ?_, ?_, ?_, ?_⟩
    · have hwalk : ∀ q : List Nat, IsWalk G1 q → (∀ k ∈ q, k < V1.length) → IsWalk G (q.map (fun k => V1.getD k 0)) := by
        intro q; induction q with
        | nil => intro _ _; trivial
        | cons a r ih =>
          intro hwq hltq
          cases r with
          | nil => trivial
          | cons b t =>
            simp only [IsWalk] at hwq
            simp only [List.map_cons, IsWalk]
            have ha := hltq a (List.mem_cons_self ..)
            have hb := hltq b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            refine ⟨?_, ih hwq.2 (fun x hx => hltq x (List.mem_cons_of_mem _ hx))⟩
            rw [getD_eq_getElem V1 a 0 ha, getD_eq_getElem V1 b 0 hb]
            exact (inducedSubgraph_adj ha hb).mp hwq.1
      exact hwalk p hw hplt
    · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rw [getD_eq_getElem V1 k 0 (hplt k hk)]; exact hlt _ (List.getElem_mem (hplt k hk))
    · cases p with
      | nil => simp at hph
      | cons a r =>
        simp at hph; subst hph
        simp only [List.map_cons, List.head?_cons, Option.some.injEq]
        exact getD_eq_getElem V1 a 0 hi
    · rw [List.getLast?_map, hpl]
      simp only [Option.map_some, Option.some.injEq]
      exact getD_eq_getElem V1 j 0 hj
  · rintro ⟨_, _, p, hw, hplt, hph, hpl⟩
    have hp_in_V1 : ∀ x ∈ p, x ∈ V1 := by
      have haux : ∀ q : List Nat, IsWalk G q → (∀ a, q.head? = some a → a ∈ V1) → ∀ x ∈ q, x ∈ V1 := by
        intro q; induction q with
        | nil => intro _ _ _ hx; simp at hx
        | cons a r ih =>
          intro hwq hha x hx
          have ha1 : a ∈ V1 := hha a rfl
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxr
          · exact ha1
          · cases r with
            | nil => simp at hxr
            | cons b t =>
              simp only [IsWalk] at hwq
              exact ih hwq.2 (fun z hz => by simp at hz; subst hz; exact hclosed a ha1 b hwq.1) x hxr
      exact haux p hw (fun a ha => by rw [hph] at ha; cases ha; exact List.getElem_mem hi)
    refine ⟨hi, hj, p.map (findPosAux V1 0), ?_, ?_, ?_, ?_⟩
    · have hwalk : ∀ q : List Nat, IsWalk G q → (∀ x ∈ q, x ∈ V1) → IsWalk G1 (q.map (findPosAux V1 0)) := by
        intro q; induction q with
        | nil => intro _ _; trivial
        | cons a r ih =>
          intro hwq hsub
          cases r with
          | nil => trivial
          | cons b t =>
            simp only [IsWalk] at hwq
            simp only [List.map_cons, IsWalk]
            have ha1 := hsub a (List.mem_cons_self ..)
            have hb1 := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rcases List.getElem_of_mem ha1 with ⟨ia, hia, rfl⟩
            rcases List.getElem_of_mem hb1 with ⟨ib, hib, rfl⟩
            have hpa : findPosAux V1 0 (V1[ia]'hia) = ia := by simpa using findPosAux_get hnd 0 ia hia
            have hpb : findPosAux V1 0 (V1[ib]'hib) = ib := by simpa using findPosAux_get hnd 0 ib hib
            refine ⟨?_, ih hwq.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
            rw [hpa, hpb]
            exact (inducedSubgraph_adj hia hib).mpr hwq.1
      exact hwalk p hw hp_in_V1
    · intro k hk; rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩
      rcases List.getElem_of_mem (hp_in_V1 x hx) with ⟨ix, hix, rfl⟩
      change findPosAux V1 0 (V1[ix]'hix) < V1.length
      rw [findPosAux_get hnd 0 ix hix]; omega
    · cases p with
      | nil => simp at hph
      | cons a r =>
        simp at hph; subst hph
        simp only [List.map_cons, List.head?_cons, Option.some.injEq]
        simpa using findPosAux_get hnd 0 i hi
    · rw [List.getLast?_map, hpl]
      simp only [Option.map_some, Option.some.injEq]
      simpa using findPosAux_get hnd 0 j hj

/-- Exact additivity of `numComponents` across a sorted adjacency-closed split! -/
theorem numComponents_disjoint_split_sorted {G : FinGraph} {p : Nat → Bool}
    (_hV1_pos : 1 ≤ ((List.range G.n).filter p).length)
    (_hV1_lt_n : ((List.range G.n).filter p).length < G.n)
    (hV1_closed : ∀ v ∈ (List.range G.n).filter p, ∀ w, G.adj v w → w ∈ (List.range G.n).filter p) :
    let V1 := (List.range G.n).filter p
    let hV1_nd : V1.Nodup := nodup_filter _ List.nodup_range
    let hV1_lt : ∀ v ∈ V1, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let V2 := (List.range G.n).filter (fun v => !V1.contains v)
    let hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
    let hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let G1 := G.inducedSubgraph V1 hV1_nd hV1_lt
    let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
    numComponents G = numComponents G1 + numComponents G2 := by
  intro V1 hV1_nd hV1_lt V2 hV2_nd hV2_lt G1 G2
  have hV2_mem : ∀ v, v ∈ V2 ↔ v < G.n ∧ v ∉ V1 := fun v => by simp [V2]
  have hV2_closed : ∀ v ∈ V2, ∀ w, G.adj v w → w ∈ V2 := fun v hv w hvw =>
    (hV2_mem w).mpr ⟨(adj_lt hvw).2, fun hw1 => ((hV2_mem v).mp hv).2 (hV1_closed w hw1 v (adj_symm hvw))⟩
  have hsm1 := filter_range_strictMono p G.n
  have hsm2 := filter_range_strictMono (fun v => !V1.contains v) G.n
  have hreps_eq : ∀ (V : List Nat) (hnd : V.Nodup) (hlt : ∀ v ∈ V, v < G.n)
      (hcl : ∀ v ∈ V, ∀ w, G.adj v w → w ∈ V)
      (hsm : ∀ i j (hi : i < V.length) (hj : j < V.length), i < j → V[i]'hi < V[j]'hj),
      numComponents (G.inducedSubgraph V hnd hlt) =
      ((List.range G.n).filter (fun u => V.contains u && decide (∀ v < u, ¬ Reachable G u v))).length := by
    intro V hnd hlt hcl hsm
    let GV := G.inducedSubgraph V hnd hlt
    let L1 := (List.range GV.n).filter (fun i => decide (∀ j < i, ¬ Reachable GV i j))
    let L2 := (List.range G.n).filter (fun u => V.contains u && decide (∀ v < u, ¬ Reachable G u v))
    have hmap_nd : (L1.map (fun i => V.getD i 0)).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < V.length) → (L.map (fun i => V.getD i 0)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hL hltL; rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun x hx => hltL x (List.mem_cons_of_mem _ hx))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
          rw [getD_eq_getElem V b 0 hb', getD_eq_getElem V a 0 ha] at hba
          exact hL.1 ((nodup_getElem_inj hnd hb' ha hba) ▸ hb)
      exact haux L1 (nodup_filter _ List.nodup_range) (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    have hiff : ∀ u, u ∈ L1.map (fun i => V.getD i 0) ↔ u ∈ L2 := by
      intro u
      simp only [L1, L2, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
                 List.contains_iff_mem, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨hi, hmin⟩, rfl⟩
        rw [getD_eq_getElem V i 0 hi]
        refine ⟨hlt _ (List.getElem_mem hi), List.getElem_mem hi, fun v hvu hreach => ?_⟩
        have hvV : v ∈ V := by
          rcases hreach with ⟨_, _, q, hwq, _, hqh, hql⟩
          have haux : ∀ wq : List Nat, IsWalk G wq → (∀ a, wq.head? = some a → a ∈ V) → ∀ x ∈ wq, x ∈ V := by
            intro wq; induction wq with
            | nil => intro _ _ _ h; simp at h
            | cons a r ih =>
              intro hw' hha x hx; rw [List.mem_cons] at hx
              rcases hx with rfl | hxr
              · exact hha x rfl
              · cases r with
                | nil => simp at hxr
                | cons b t =>
                  simp only [IsWalk] at hw'
                  exact ih hw'.2 (fun z hz => by simp at hz; subst hz; exact hcl a (hha a rfl) b hw'.1) x hxr
          exact haux q hwq (fun a ha => by rw [hqh] at ha; cases ha; exact List.getElem_mem hi) v (List.mem_of_getLast? hql)
        rcases List.getElem_of_mem hvV with ⟨j, hj, rfl⟩
        have hji : j < i := by
          apply Classical.byContradiction; intro hge
          by_cases heq : j = i
          · subst heq; omega
          · have := hsm i j hi hj (by omega); omega
        exact hmin j hji ((inducedSubgraph_reachable_iff hcl hi hj).mpr hreach)
      · rintro ⟨_, huV, hmin⟩
        rcases List.getElem_of_mem huV with ⟨i, hi, rfl⟩
        refine ⟨i, ⟨hi, fun j hji hreach => ?_⟩, getD_eq_getElem V i 0 hi⟩
        have hj : j < V.length := by omega
        exact hmin (V[j]'hj) (hsm j i hj hi hji) ((inducedSubgraph_reachable_iff hcl hi hj).mp hreach)
    have hlen := nodup_length_eq hmap_nd (nodup_filter _ List.nodup_range) hiff
    simpa [numComponents, L1, L2, List.length_map] using hlen
  have h1 := hreps_eq V1 hV1_nd hV1_lt hV1_closed hsm1
  have h2 := hreps_eq V2 hV2_nd hV2_lt hV2_closed hsm2
  have h2' : numComponents G2 = ((List.range G.n).filter (fun u => !V1.contains u && decide (∀ v < u, ¬ Reachable G u v))).length := by
    rw [h2]; congr 1
    have haux : ∀ L : List Nat, (∀ u ∈ L, u < G.n) →
        L.filter (fun u => V2.contains u && decide (∀ v < u, ¬ Reachable G u v)) =
        L.filter (fun u => !V1.contains u && decide (∀ v < u, ¬ Reachable G u v)) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a r ih =>
        intro hltL; simp only [List.filter_cons]
        have ha := hltL a (List.mem_cons_self ..)
        have heq_b : V2.contains a = !V1.contains a := by
          by_cases ha1 : a ∈ V1
          · have hna2 : a ∉ V2 := fun hm => ((hV2_mem a).mp hm).2 ha1
            have hc1 : V1.contains a = true := List.contains_iff_mem.mpr ha1
            have hc2 : V2.contains a = false := by cases hc : V2.contains a; rfl; exact (hna2 (List.contains_iff_mem.mp hc)).elim
            rw [hc1, hc2]; rfl
          · have ha2 : a ∈ V2 := (hV2_mem a).mpr ⟨ha, ha1⟩
            have hc1 : V1.contains a = false := by cases hc : V1.contains a; rfl; exact (ha1 (List.contains_iff_mem.mp hc)).elim
            have hc2 : V2.contains a = true := List.contains_iff_mem.mpr ha2
            rw [hc1, hc2]; rfl
        rw [heq_b, ih (fun x hx => hltL x (List.mem_cons_of_mem _ hx))]
    exact haux (List.range G.n) (fun u hu => List.mem_range.mp hu)
  have hnc_add : numComponents G = numComponents G1 + numComponents G2 := by
    rw [h1, h2']; unfold numComponents
    have haux : ∀ (L : List Nat) (p1 p2 : Nat → Bool),
        (L.filter p2).length = (L.filter (fun x => p1 x && p2 x)).length + (L.filter (fun x => !p1 x && p2 x)).length := by
      intro L p1 p2; induction L with
      | nil => rfl
      | cons a r ih =>
        simp only [List.filter_cons]
        cases p1 a <;> cases p2 a <;> simp <;> omega
    exact haux (List.range G.n) (fun u => V1.contains u) (fun u => decide (∀ v < u, ¬ Reachable G u v))
  exact hnc_add

/-! ## Section 2: `deleteEdge`, `cycleCount = 0 ↔ IsForest`, and Hereditary `IsPseudoforest` -/

/-- Deleting edge `j = (a, b)`:
    - If `a, b` remain reachable in `G - j`, reachability is UNCHANGED and `numComponents (G - j) = numComponents G`.
    - If `a, b` become disconnected in `G - j`, `numComponents (G - j) = numComponents G + 1`. -/
theorem numComponents_deleteEdge (G : FinGraph) {j : Nat} (hj : j < G.edges.length) :
    let H := G.deleteEdge j
    let a := (G.edges[j]'hj).1
    let b := (G.edges[j]'hj).2
    (Reachable H a b → (∀ x y, Reachable H x y ↔ Reachable G x y) ∧ numComponents H = numComponents G) ∧
    (¬ Reachable H a b → numComponents H = numComponents G + 1) := by
  intro H a b
  have ha_lt : a < G.n := (G.wf_lt _ (List.getElem_mem hj)).1
  have hb_lt : b < G.n := (G.wf_lt _ (List.getElem_mem hj)).2.1
  have hab_adj : G.adj a b := Or.inl (List.getElem_mem hj)
  have hHn : H.n = G.n := rfl
  -- Every walk in `H` is a walk in `G`!
  have hwalk_HG : ∀ p : List Nat, IsWalk H p → IsWalk G p := by
    intro p; induction p with
    | nil => intro _; trivial
    | cons x r ih =>
      intro hw; cases r with
      | nil => trivial
      | cons y t => exact ⟨((deleteEdge_adj_iff hj x y).mp hw.1).1, ih hw.2⟩
  have hreach_HG : ∀ x y, Reachable H x y → Reachable G x y := fun x y ⟨hx, hy, p, hw, hlt, hh, hl⟩ =>
    ⟨hx, hy, p, hwalk_HG p hw, hlt, hh, hl⟩
  -- Every `G`-walk between `x, y` decomposes into `H`-reachability: either `Reachable H x y` OR
  -- `(Reachable H x a ∧ Reachable H b y) ∨ (Reachable H x b ∧ Reachable H a y)`!
  have hwalk_decomp : ∀ p : List Nat, IsWalk G p → (∀ z ∈ p, z < G.n) →
      ∀ x y, p.head? = some x → p.getLast? = some y →
      Reachable H x y ∨ (Reachable H x a ∧ Reachable H b y) ∨ (Reachable H x b ∧ Reachable H a y) := by
    intro p; induction p with
    | nil => intro _ _ _ _ hh; simp at hh
    | cons u r ih =>
      intro hw hlt x y hh hl
      simp at hh; subst hh
      cases r with
      | nil => simp at hl; subst hl; exact Or.inl (reachable_refl (hlt u (List.mem_cons_self ..)))
      | cons v t =>
        simp only [IsWalk] at hw
        have hl_r : (v :: t).getLast? = some y := by simpa using hl
        have hrec := ih hw.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) v y rfl hl_r
        by_cases hH_uv : H.adj u v
        · have huv := reachable_of_adj hH_uv
          rcases hrec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (reachable_trans huv h1)
          · exact Or.inr (Or.inl ⟨reachable_trans huv h1, h2⟩)
          · exact Or.inr (Or.inr ⟨reachable_trans huv h1, h2⟩)
        · -- Edge `(u, v)` MUST be the deleted edge `G.edges[j] = (a, b)`!
          have hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
            have hnot : ¬ (G.adj u v ∧ G.edges[j]'hj ≠ (u, v) ∧ G.edges[j]'hj ≠ (v, u)) :=
              fun h => hH_uv ((deleteEdge_adj_iff hj u v).mpr h)
            have h1 : G.edges[j]'hj = (u, v) ∨ G.edges[j]'hj = (v, u) := by
              apply Classical.byContradiction; intro h'
              exact hnot ⟨hw.1, fun e => h' (Or.inl e), fun e => h' (Or.inr e)⟩
            rcases h1 with h' | h'
            · left; exact ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩
            · right; exact ⟨(congrArg Prod.snd h').symm, (congrArg Prod.fst h').symm⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hrec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨reachable_refl ha_lt, h1⟩)
            · exact Or.inr (Or.inl ⟨reachable_refl ha_lt, h2⟩)
            · exact Or.inl (reachable_trans (reachable_refl ha_lt) h2)
          · rcases hrec with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨reachable_refl hb_lt, h1⟩)
            · exact Or.inl (reachable_trans (reachable_refl hb_lt) h2)
            · exact Or.inr (Or.inr ⟨reachable_refl hb_lt, h2⟩)
  constructor
  · intro hab_H
    have hiff : ∀ x y, Reachable H x y ↔ Reachable G x y := by
      intro x y; constructor
      · exact hreach_HG x y
      · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
        rcases hwalk_decomp p hw hlt x y hh hl with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1
        · exact reachable_trans (reachable_trans h1 hab_H) h2
        · exact reachable_trans (reachable_trans h1 (reachable_symm hab_H)) h2
    refine ⟨hiff, ?_⟩
    unfold numComponents; rw [hHn]; congr 1; congr 1; funext u
    by_cases h1 : ∀ v < u, ¬ Reachable H u v
    · have h2 : ∀ v < u, ¬ Reachable G u v := fun v hv hr => h1 v hv ((hiff u v).mpr hr)
      rw [decide_eq_true h1, decide_eq_true h2]
    · have h2 : ¬ (∀ v < u, ¬ Reachable G u v) := fun hc => h1 (fun v hv hr => hc v hv ((hiff u v).mp hr))
      rw [decide_eq_false h1, decide_eq_false h2]
  · intro hnot_ab
    -- In `H`, `compVerts G a` splits into two disjoint `H`-components `compVerts H a` and `compVerts H b`!
    -- Every other vertex has the EXACT same reachability in `H` as in `G`, while the minimum vertex of
    -- the `H`-component NOT containing the minimum of `compVerts G a` becomes the ONE new representative!
    have hcomp_split : ∀ x, Reachable G a x ↔ Reachable H a x ∨ Reachable H b x := by
      intro x; constructor
      · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
        rcases hwalk_decomp p hw hlt a x hh hl with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hnot_ab h1).elim
      · rintro (h1 | h2)
        · exact hreach_HG a x h1
        · exact reachable_trans (reachable_of_adj hab_adj) (hreach_HG b x h2)
    have houtside : ∀ x y, ¬ Reachable G a x → (Reachable H x y ↔ Reachable G x y) := by
      intro x y hnotax; constructor
      · exact hreach_HG x y
      · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
        rcases hwalk_decomp p hw hlt x y hh hl with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hnotax (reachable_symm (hreach_HG x a h1))).elim
        · exact (hnotax (reachable_trans (reachable_of_adj hab_adj) (reachable_symm (hreach_HG x b h1)))).elim
    -- Find minimum vertices `m_a` of `compVerts H a` and `m_b` of `compVerts H b`!
    have hex_min : ∀ S : List Nat, S ≠ [] → ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
      intro S; induction S with
      | nil => intro h; exact (h rfl).elim
      | cons x r ih =>
        intro _
        cases r with
        | nil => exact ⟨x, List.mem_cons_self .., fun y hy => by simp at hy; omega⟩
        | cons y t =>
          rcases ih (List.cons_ne_nil _ _) with ⟨m, hm, hle⟩
          by_cases hxm : x ≤ m
          · exact ⟨x, List.mem_cons_self .., fun z hz => by
              rw [List.mem_cons] at hz; rcases hz with rfl | hzr; omega; exact Nat.le_trans hxm (hle z hzr)⟩
          · exact ⟨m, List.mem_cons_of_mem _ hm, fun z hz => by
              rw [List.mem_cons] at hz; rcases hz with rfl | hzr; omega; exact hle z hzr⟩
    have hca_ne : compVerts H a ≠ [] := by
      intro e; have := compVerts_self_mem (G := H) (u := a) ha_lt; rw [e] at this; simp at this
    have hcb_ne : compVerts H b ≠ [] := by
      intro e; have := compVerts_self_mem (G := H) (u := b) hb_lt; rw [e] at this; simp at this
    rcases hex_min (compVerts H a) hca_ne with ⟨ma, hma_mem, hma_min⟩
    rcases hex_min (compVerts H b) hcb_ne with ⟨mb, hmb_mem, hmb_min⟩
    have hma_ra : Reachable H a ma := (compVerts_mem_iff H a ma).mp hma_mem
    have hmb_rb : Reachable H b mb := (compVerts_mem_iff H b mb).mp hmb_mem
    have hma_ne_mb : ma ≠ mb := fun e => hnot_ab (reachable_trans hma_ra (e ▸ reachable_symm hmb_rb))
    -- `newRep := max ma mb` is the UNIQUE vertex that is a minimal rep in `H` but NOT in `G`!
    let newRep := if ma < mb then mb else ma
    have hnew_lt : newRep < G.n := by unfold newRep; split; exact hmb_rb.2.1; exact hma_ra.2.1
    let repsH := (List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable H u v))
    let repsG := (List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable G u v))
    have hma_in_H : ma ∈ repsH := by
      simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hma_ra.2.1, fun v hvu hrv => by
        have := hma_min v ((compVerts_mem_iff H a v).mpr (reachable_trans hma_ra hrv)); omega⟩
    have hmb_in_H : mb ∈ repsH := by
      simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hmb_rb.2.1, fun v hvu hrv => by
        have := hmb_min v ((compVerts_mem_iff H b v).mpr (reachable_trans hmb_rb hrv)); omega⟩
    have hnew_in_H : newRep ∈ repsH := by unfold newRep; split; exact hmb_in_H; exact hma_in_H
    have hnew_not_G : newRep ∉ repsG := by
      simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and, Classical.not_forall, not_not]
      intro _
      unfold newRep; split
      · rename_i hlt; exact ⟨ma, hlt, reachable_trans (reachable_symm ((hcomp_split mb).mpr (Or.inr hmb_rb)))
          ((hcomp_split ma).mpr (Or.inl hma_ra))⟩
      · rename_i hge; exact ⟨mb, by omega, reachable_trans (reachable_symm ((hcomp_split ma).mpr (Or.inl hma_ra)))
          ((hcomp_split mb).mpr (Or.inr hmb_rb))⟩
    have hiff_reps : ∀ u, u ∈ repsH ↔ u = newRep ∨ u ∈ repsG := by
      intro u; constructor
      · intro huH
        by_cases hu_eq : u = newRep
        · exact Or.inl hu_eq
        · right
          simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq] at huH
          simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq]
          refine ⟨huH.1, fun v hvu hruv => ?_⟩
          by_cases hax : Reachable G a u
          · rcases (hcomp_split u).mp hax with hau | hbu
            · -- `u` is in `compVerts H a` AND minimal in `H` → `u = ma`!
              have huma : u = ma := by
                have h1 := hma_min u ((compVerts_mem_iff H a u).mpr hau)
                have h2 : ¬ ma < u := fun hlt => huH.2 ma hlt (reachable_trans (reachable_symm hau) hma_ra)
                omega
              have hlt_mb : ma < mb := by
                apply Classical.byContradiction; intro hge
                exact hu_eq (by rw [huma]; unfold newRep; simp [show ¬ (ma < mb) by omega])
              have hav : Reachable G a v := reachable_trans hax hruv
              rcases (hcomp_split v).mp hav with havH | hbvH
              · have := hma_min v ((compVerts_mem_iff H a v).mpr havH); omega
              · have := hmb_min v ((compVerts_mem_iff H b v).mpr hbvH); omega
            · -- `u` is in `compVerts H b` AND minimal in `H` → `u = mb`!
              have humb : u = mb := by
                have h1 := hmb_min u ((compVerts_mem_iff H b u).mpr hbu)
                have h2 : ¬ mb < u := fun hlt => huH.2 mb hlt (reachable_trans (reachable_symm hbu) hmb_rb)
                omega
              have hlt_ma : mb < ma := by
                apply Classical.byContradiction; intro hge
                exact hu_eq (by rw [humb]; unfold newRep; simp [show ma < mb by omega])
              have hav : Reachable G a v := reachable_trans hax hruv
              rcases (hcomp_split v).mp hav with havH | hbvH
              · have := hma_min v ((compVerts_mem_iff H a v).mpr havH); omega
              · have := hmb_min v ((compVerts_mem_iff H b v).mpr hbvH); omega
          · exact huH.2 v hvu ((houtside u v hax).mpr hruv)
      · rintro (rfl | huG)
        · exact hnew_in_H
        · simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq] at huG
          simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨huG.1, fun v hvu hrv => huG.2 v hvu (hreach_HG u v hrv)⟩
    have hlen := nodup_length_eq (nodup_filter _ List.nodup_range)
      (List.nodup_cons.mpr ⟨hnew_not_G, nodup_filter _ List.nodup_range⟩)
      (fun u => by rw [hiff_reps, List.mem_cons])
    simpa [numComponents, hHn, repsH, repsG] using hlen

/-- Universal Euler lower bound: for EVERY `FinGraph G`, `G.n ≤ G.edges.length + numComponents G`! -/
theorem n_le_edges_add_numComponents (G : FinGraph) :
    G.n ≤ G.edges.length + numComponents G := by
  have haux : ∀ m (G : FinGraph), G.edges.length = m → G.n ≤ G.edges.length + numComponents G := by
    intro m; induction m with
    | zero =>
      intro G he0
      have hno_adj : ∀ u v, ¬ G.adj u v := fun u v h => by
        rcases adj_iff_exists_edge.mp h with ⟨j, hj, _⟩; omega
      have hreach_eq : ∀ u v, Reachable G u v → u = v := by
        rintro u v ⟨_, _, p, hw, _, hh, hl⟩
        cases p with
        | nil => simp at hh
        | cons a r =>
          simp at hh; subst hh
          cases r with
          | nil => simp at hl; exact hl
          | cons b t => exact (hno_adj a b hw.1).elim
      have hall : numComponents G = G.n := by
        unfold numComponents
        have hf : (List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable G u v)) = List.range G.n := by
          apply List.filter_eq_self.mpr
          intro u _; simp only [decide_eq_true_eq]; intro v hvu hr; have := hreach_eq u v hr; omega
        rw [hf, List.length_range]
      omega
    | succ m ih =>
      intro G hem
      have h0 : 0 < G.edges.length := by omega
      let H := G.deleteEdge 0
      have hHen : H.edges.length = m := by
        have := removeAt_length G.edges 0 h0; change H.edges.length + 1 = G.edges.length at this; omega
      have hrec := ih H hHen
      have hHn : H.n = G.n := rfl
      have hnc := numComponents_deleteEdge G h0
      dsimp only at hnc
      by_cases hr : Reachable H (G.edges[0]'h0).1 (G.edges[0]'h0).2
      · have h1 : numComponents H = numComponents G := (hnc.1 hr).2
        omega
      · have h2 : numComponents H = numComponents G + 1 := hnc.2 hr
        omega
  exact haux G.edges.length G rfl

/-- Exact characterization: `cycleCount G = 0 ↔ IsForest G`! -/
theorem cycleCount_eq_zero_iff_isForest (G : FinGraph) :
    cycleCount G = 0 ↔ IsForest G := by
  have haux : ∀ m (G : FinGraph), G.edges.length = m → (cycleCount G = 0 ↔ IsForest G) := by
    intro m; induction m with
    | zero =>
      intro G he0
      have hno_adj : ∀ u v, ¬ G.adj u v := fun u v h => by
        rcases adj_iff_exists_edge.mp h with ⟨j, hj, _⟩; omega
      have hreach_eq : ∀ u v, Reachable G u v → u = v := by
        rintro u v ⟨_, _, p, hw, _, hh, hl⟩
        cases p with
        | nil => simp at hh
        | cons a r =>
          simp at hh; subst hh
          cases r with
          | nil => simp at hl; exact hl
          | cons b t => exact (hno_adj a b hw.1).elim
      have hnc : numComponents G = G.n := by
        unfold numComponents
        have hf : (List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable G u v)) = List.range G.n := by
          apply List.filter_eq_self.mpr
          intro u _; simp only [decide_eq_true_eq]; intro v hvu hr; have := hreach_eq u v hr; omega
        rw [hf, List.length_range]
      constructor
      · intro _ ⟨_, _, _, _, _, _, _, hadj⟩; exact hno_adj _ _ hadj
      · intro _; unfold cycleCount; omega
    | succ m ih =>
      intro G hem
      have h0 : 0 < G.edges.length := by omega
      let H := G.deleteEdge 0
      let a := (G.edges[0]'h0).1
      let b := (G.edges[0]'h0).2
      have hHen : H.edges.length = m := by
        have := removeAt_length G.edges 0 h0; change H.edges.length + 1 = G.edges.length at this; omega
      have hrec := ih H hHen
      have hHn : H.n = G.n := rfl
      have hnc := numComponents_deleteEdge G h0
      have hne_H := n_le_edges_add_numComponents H
      constructor
      · intro hcc0
        -- Every edge `j` of `G` MUST be a bridge (if `Reachable (G - j) a b`, `cycleCount G ≥ 1`)!
        rintro ⟨u, v, xs, hlen3, hsp, hhead, hlast, hadj_vu⟩
        rcases adj_iff_exists_edge.mp hadj_vu with ⟨j, hj, he_j⟩
        let Hj := G.deleteEdge j
        have hreach_vu : Reachable Hj u v := by
          refine ⟨hsp.2.1 u (List.mem_of_head? hhead), hsp.2.1 v (List.mem_of_getLast? hlast),
                  xs, ?_, hsp.2.1, hhead, hlast⟩
          -- None of the edges along `xs` is `(u, v)` or `(v, u)` since `xs.length ≥ 3` and `xs.Nodup`!
          have hno_uv : ∀ (p : List Nat), p.Nodup → IsWalk G p →
              ∀ x y, p.head? = some x → p.getLast? = some y → 3 ≤ p.length →
              ∀ e, (e = (x, y) ∨ e = (y, x)) → ∀ k (hk : k + 1 < p.length),
                (p[k]'(by omega), p[k + 1]'hk) ≠ e ∧ (p[k + 1]'hk, p[k]'(by omega)) ≠ e := by
            intro p hnd _ x y hh hl h3 e he k hk
            have hx0 : p[0]'(by omega) = x := by
              have h0' : p[0]? = some x := by simpa [List.head?_eq_getElem?] using hh
              rw [List.getElem?_eq_getElem (by omega)] at h0'; exact Option.some.inj h0'
            have hyl : p[p.length - 1]'(by omega) = y := by
              have := @List.getLast?_eq_getElem? _ p
              rw [hl, List.getElem?_eq_getElem (by omega)] at this; exact (Option.some.inj this).symm
            constructor <;> intro hEq <;> rcases he with rfl | rfl
            · have h1 := nodup_getElem_inj hnd (by omega) (by omega) ((congrArg Prod.fst hEq).trans hx0.symm)
              have h2 := nodup_getElem_inj hnd hk (by omega) ((congrArg Prod.snd hEq).trans hyl.symm); omega
            · have h1 := nodup_getElem_inj hnd (by omega) (by omega) ((congrArg Prod.fst hEq).trans hyl.symm)
              have h2 := nodup_getElem_inj hnd hk (by omega) ((congrArg Prod.snd hEq).trans hx0.symm); omega
            · have h1 := nodup_getElem_inj hnd hk (by omega) ((congrArg Prod.fst hEq).trans hx0.symm)
              have h2 := nodup_getElem_inj hnd (by omega) (by omega) ((congrArg Prod.snd hEq).trans hyl.symm); omega
            · have h1 := nodup_getElem_inj hnd hk (by omega) ((congrArg Prod.fst hEq).trans hyl.symm)
              have h2 := nodup_getElem_inj hnd (by omega) (by omega) ((congrArg Prod.snd hEq).trans hx0.symm); omega
          have hwalk_from_idx : ∀ q : List Nat, IsWalk G q →
              (∀ k (hk : k + 1 < q.length), Hj.adj (q[k]'(by omega)) (q[k + 1]'hk)) → IsWalk Hj q := by
            intro q; induction q with
            | nil => intro _ _; trivial
            | cons a1 r1 ih1 =>
              intro hw1 hadj1; cases r1 with
              | nil => trivial
              | cons b1 t1 =>
                refine ⟨hadj1 0 (by simp), ih1 hw1.2 (fun k hk => ?_)⟩
                exact hadj1 (k + 1) (by simp at hk ⊢; omega)
          apply hwalk_from_idx xs hsp.2.2
          intro k hk
          have hGk : G.adj (xs[k]'(by omega)) (xs[k + 1]'hk) := by
            have hauxW : ∀ q : List Nat, IsWalk G q → ∀ i (hi : i + 1 < q.length), G.adj (q[i]'(by omega)) (q[i + 1]'hi) := by
              intro q; induction q with
              | nil => intro _ _ hi; simp at hi
              | cons a1 r1 ih1 =>
                intro hw1 i hi; cases r1 with
                | nil => simp at hi
                | cons b1 t1 =>
                  cases i with
                  | zero => exact hw1.1
                  | succ i' => exact ih1 hw1.2 i' (by simp at hi ⊢; omega)
            exact hauxW xs hsp.2.2 k hk
          have hne := hno_uv xs hsp.1 hsp.2.2 u v hhead hlast hlen3 (G.edges[j]'hj) (Or.symm he_j) k hk
          exact (deleteEdge_adj_iff hj _ _).mpr ⟨hGk, Ne.symm hne.1, Ne.symm hne.2⟩
        have hreach_ab : Reachable Hj (G.edges[j]'hj).1 (G.edges[j]'hj).2 := by
          rcases he_j with h' | h' <;> rw [h']
          · exact reachable_symm hreach_vu
          · exact hreach_vu
        have hnc_j : numComponents Hj = numComponents G := ((numComponents_deleteEdge G hj).1 hreach_ab).2
        have hlen_j : Hj.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
        have hle_j := n_le_edges_add_numComponents Hj
        have hHjn : Hj.n = G.n := rfl
        unfold cycleCount at hcc0; omega
      · intro hfor
        have hnot_ab : ¬ Reachable H a b := by
          intro hr
          rcases reachable_iff_simplePath.mp hr with ⟨q, hq_sp, hq_h, hq_l⟩
          have hab_ne : a ≠ b := (G.wf_lt _ (List.getElem_mem h0)).2.2
          have hlen3 : 3 ≤ q.length := by
            cases q with
            | nil => simp at hq_h
            | cons x1 r1 =>
              cases r1 with
              | nil => simp at hq_h hq_l; subst hq_h; exact (hab_ne hq_l).elim
              | cons x2 r2 =>
                cases r2 with
                | nil =>
                  simp at hq_h hq_l; subst hq_h; subst hq_l
                  have := (deleteEdge_adj_iff h0 a b).mp hq_sp.2.2.1
                  exact (this.2.1 rfl).elim
                | cons _ _ => simp
          have hwalk_G : IsWalk G q := by
            have hauxW : ∀ p : List Nat, IsWalk H p → IsWalk G p := by
              intro p; induction p with
              | nil => intro _; trivial
              | cons x r ih1 => intro hw; cases r with | nil => trivial | cons y t => exact ⟨((deleteEdge_adj_iff h0 x y).mp hw.1).1, ih1 hw.2⟩
            exact hauxW q hq_sp.2.2
          exact hfor ⟨a, b, q, hlen3, ⟨hq_sp.1, hq_sp.2.1, hwalk_G⟩, hq_h, hq_l, adj_symm (Or.inl (List.getElem_mem h0))⟩
        have hnc_H : numComponents H = numComponents G + 1 := hnc.2 hnot_ab
        have hfor_H : IsForest H := fun ⟨u, v, xs, h3, hsp, hh, hl, hadj⟩ => by
          have hwalk_G : IsWalk G xs := by
            have hauxW : ∀ p : List Nat, IsWalk H p → IsWalk G p := by
              intro p; induction p with
              | nil => intro _; trivial
              | cons x r ih1 => intro hw; cases r with | nil => trivial | cons y t => exact ⟨((deleteEdge_adj_iff h0 x y).mp hw.1).1, ih1 hw.2⟩
            exact hauxW xs hsp.2.2
          exact hfor ⟨u, v, xs, h3, ⟨hsp.1, hsp.2.1, hwalk_G⟩, hh, hl, ((deleteEdge_adj_iff h0 v u).mp hadj).1⟩
        have hccH := hrec.mpr hfor_H
        unfold cycleCount at hccH ⊢; omega
  exact haux G.edges.length G rfl

/-- Now complete `cycleCount_disjoint_split_sorted` cleanly using `n_le_edges_add_numComponents`! -/
theorem cycleCount_disjoint_split_sorted {G : FinGraph} {p : Nat → Bool}
    (hV1_pos : 1 ≤ ((List.range G.n).filter p).length)
    (hV1_lt_n : ((List.range G.n).filter p).length < G.n)
    (hV1_closed : ∀ v ∈ (List.range G.n).filter p, ∀ w, G.adj v w → w ∈ (List.range G.n).filter p) :
    let V1 := (List.range G.n).filter p
    let hV1_nd : V1.Nodup := nodup_filter _ List.nodup_range
    let hV1_lt : ∀ v ∈ V1, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let V2 := (List.range G.n).filter (fun v => !V1.contains v)
    let hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
    let hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let G1 := G.inducedSubgraph V1 hV1_nd hV1_lt
    let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
    cycleCount G = cycleCount G1 + cycleCount G2 := by
  intro V1 hV1_nd hV1_lt V2 hV2_nd hV2_lt G1 G2
  have hnc : numComponents G = numComponents G1 + numComponents G2 :=
    numComponents_disjoint_split_sorted hV1_pos hV1_lt_n hV1_closed
  have ⟨_, _, hGn, hGe, _, _, _⟩ := disjoint_split_phi_and_equiv hV1_nd hV1_lt hV1_pos hV1_lt_n hV1_closed
  change G1.n + G2.n = G.n at hGn
  change G1.edges.length + G2.edges.length = G.edges.length at hGe
  have h1 := n_le_edges_add_numComponents G1
  have h2 := n_le_edges_add_numComponents G2
  unfold cycleCount; omega

/-- Helper: every connected component `compGraph G u` (`u < G.n`) has `numComponents = 1`! -/
theorem compGraph_numComponents {G : FinGraph} {u : Nat} (hu : u < G.n) :
    numComponents (compGraph G u) = 1 := by
  let C := compGraph G u
  have hC_pos : 1 ≤ C.n := by
    have hm := compVerts_self_mem hu
    change 1 ≤ (compVerts G u).length
    cases h : compVerts G u with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
  have hall_reach : ∀ i j, i < C.n → j < C.n → Reachable C i j := fun i j hi hj =>
    (inducedSubgraph_reachable_iff (compVerts_closed G u) hi hj).mpr
      (reachable_trans (reachable_symm ((compVerts_mem_iff G u _).mp (List.getElem_mem hi)))
                       ((compVerts_mem_iff G u _).mp (List.getElem_mem hj)))
  unfold numComponents
  have hiff : ∀ i, i ∈ (List.range C.n).filter (fun x => decide (∀ v < x, ¬ Reachable C x v)) ↔ i ∈ [0] := by
    intro i; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨hi, hmin⟩
      by_cases hi0 : i = 0; exact hi0
      exact (hmin 0 (by omega) (hall_reach i 0 hi (by omega))).elim
    · rintro rfl; exact ⟨by omega, fun v hv => by omega⟩
  have hlen := nodup_length_eq (nodup_filter _ List.nodup_range) (by simp) hiff
  simpa using hlen

/-- `IsPseudoforest` is hereditary under `deleteEdge`! -/
theorem isPseudoforest_deleteEdge {G : FinGraph} (hp : IsPseudoforest G) {j : Nat} (hj : j < G.edges.length) :
    IsPseudoforest (G.deleteEdge j) := by
  let H := G.deleteEdge j
  intro u hu
  have huG : u < G.n := hu
  have hCG_le : (compGraph G u).edges.length ≤ (compGraph G u).n := hp u huG
  -- Every vertex in `compVerts H u` lies in `compVerts G u`!
  have hwalk_HG : ∀ p : List Nat, IsWalk H p → IsWalk G p := by
    intro p; induction p with
    | nil => intro _; trivial
    | cons x r ih => intro hw; cases r with | nil => trivial | cons y t => exact ⟨((deleteEdge_adj_iff hj x y).mp hw.1).1, ih hw.2⟩
  have hsub_V : ∀ v ∈ compVerts H u, v ∈ compVerts G u := fun v hv => by
    rcases (compVerts_mem_iff H u v).mp hv with ⟨hx, hy, p, hw, hlt, hh, hl⟩
    exact (compVerts_mem_iff G u v).mpr ⟨hx, hy, p, hwalk_HG p hw, hlt, hh, hl⟩
  -- Let `V1 := compVerts H u`, `V2 := (compVerts G u).filter (fun v => !V1.contains v)`!
  -- Every `G`-edge inside `compVerts G u` except possibly `G.edges[j]` lies in EITHER `V1` OR `V2`!
  let V1 := compVerts H u
  let VG := compVerts G u
  let V2 := VG.filter (fun v => !V1.contains v)
  have hV2_nd : V2.Nodup := nodup_filter _ (compVerts_nodup G u)
  have hV2_lt : ∀ v ∈ V2, v < G.n := fun v hv => compVerts_lt G u v (List.mem_filter.mp hv).1
  have hlen_V : V1.length + V2.length = VG.length := by
    have hV1_eq : (VG.filter (fun v => V1.contains v)).length = V1.length :=
      nodup_length_eq (nodup_filter _ (compVerts_nodup G u)) (compVerts_nodup H u) (fun v => by
        simp only [List.mem_filter, List.contains_iff_mem]
        exact ⟨fun h => h.2, fun h => ⟨hsub_V v h, h⟩⟩)
    have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    have hsplit := haux VG (fun v => V1.contains v)
    change (VG.filter (fun v => V1.contains v)).length + V2.length = VG.length at hsplit
    omega
  -- If `V2 = []`: `V1 = VG` and `E(compGraph H u) ⊆ E(compGraph G u)`, done!
  by_cases hV2_emp : V2 = []
  · have hV1_len : V1.length = VG.length := by rw [hV2_emp] at hlen_V; simp at hlen_V; omega
    have hE_le : (compGraph H u).edges.length ≤ (compGraph G u).edges.length := by
      simp only [compGraph, FinGraph.inducedSubgraph, List.length_map]
      change ((removeAt G.edges j).filter (fun e => V1.contains e.1 && V1.contains e.2)).length ≤
             (G.edges.filter (fun e => VG.contains e.1 && VG.contains e.2)).length
      apply nodup_length_le_of_subset (nodup_filter _ (removeAt_nodup G.edges j G.wf_nodup))
      intro e he
      rcases List.mem_filter.mp he with ⟨heR, heV1⟩
      simp only [Bool.and_eq_true, List.contains_iff_mem] at heV1
      have he1_VG : e.1 ∈ VG := hsub_V _ heV1.1
      have he2_VG : e.2 ∈ VG := hsub_V _ heV1.2
      exact List.mem_filter.mpr ⟨mem_removeAt_imp G.edges j e heR, by simp [he1_VG, he2_VG]⟩
    change (compGraph H u).edges.length ≤ V1.length
    change (compGraph G u).edges.length ≤ VG.length at hCG_le
    omega
  · -- `V2 ≠ []`: `G.edges[j]` MUST cross between `V1` and `V2`!
    -- Therefore EVERY `H`-edge inside `V1` is a `G`-edge inside `VG`, AND every `H`-edge inside `V2` is a `G`-edge inside `VG`,
    -- AND `G.edges[j]` is a `G`-edge inside `VG` NOT in `V1` and NOT in `V2`!
    -- Moreover `H2 := H.inducedSubgraph V2` is CONNECTED (every `v ∈ V2` is reachable in `H` from the endpoint of `G.edges[j]` in `V2`!),
    -- so `V2.length - 1 ≤ H2.edges.length`, hence `E(compGraph H u) + (V2.length - 1) + 1 ≤ E(compGraph G u) ≤ V1.length + V2.length`,
    -- giving **`E(compGraph H u) ≤ V1.length`**!!
    have hV2_pos : 1 ≤ V2.length := by cases h : V2 with | nil => exact (hV2_emp h).elim | cons _ _ => simp
    -- Pick any `w0 ∈ V2`: since `w0 ∈ VG`, `Reachable G u w0`, so `G.edges[j]` has one endpoint in `V1` and the other in `V2`!
    have hex_w0 : ∃ w0, w0 ∈ V2 := by cases h : V2 with | nil => exact (hV2_emp h).elim | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
    rcases hex_w0 with ⟨w0, hw0_V2⟩
    have hw0_G : Reachable G u w0 := (compVerts_mem_iff G u w0).mp (List.mem_filter.mp hw0_V2).1
    have hw0_not1 : w0 ∉ V1 := fun hm => by
      have := (List.mem_filter.mp hw0_V2).2; rw [List.contains_iff_mem.mpr hm] at this; cases this
    -- Walk in `G` from `u ∈ V1` to `w0 ∉ V1` must cross an edge `(x, y)` with `x ∈ V1, y ∉ V1`, which MUST be `G.edges[j]`!
    have hcross : ∃ x y, x ∈ V1 ∧ y ∈ V2 ∧ (G.edges[j]'hj = (x, y) ∨ G.edges[j]'hj = (y, x)) := by
      rcases hw0_G with ⟨_, _, p, hw, _, hh, hl⟩
      have haux : ∀ q : List Nat, IsWalk G q → ∀ s t, q.head? = some s → q.getLast? = some t →
          s ∈ V1 → t ∉ V1 → ∃ x y, x ∈ V1 ∧ y ∉ V1 ∧ G.adj x y := by
        intro q; induction q with
        | nil => intro _ _ _ h; simp at h
        | cons a1 r1 ih1 =>
          intro hw1 s t hs ht hs1 hnt1; simp at hs; subst hs
          cases r1 with
          | nil => simp at ht; subst ht; exact (hnt1 hs1).elim
          | cons b1 t1 =>
            by_cases hb1 : b1 ∈ V1
            · exact ih1 hw1.2 b1 t rfl (by simpa using ht) hb1 hnt1
            · exact ⟨a1, b1, hs1, hb1, hw1.1⟩
      rcases haux p hw u w0 hh hl (compVerts_self_mem hu) hw0_not1 with ⟨x, y, hx1, hny1, hxy⟩
      have hy_VG : y ∈ VG := compVerts_closed G u x (hsub_V x hx1) y hxy
      have hy2 : y ∈ V2 := List.mem_filter.mpr ⟨hy_VG, by
        cases hc : V1.contains y; rfl; exact (hny1 (List.contains_iff_mem.mp hc)).elim⟩
      have hnot_H : ¬ H.adj x y := fun hH => hny1 (compVerts_closed H u x hx1 y hH)
      have he_eq : G.edges[j]'hj = (x, y) ∨ G.edges[j]'hj = (y, x) := by
        apply Classical.byContradiction; intro h'
        exact hnot_H ((deleteEdge_adj_iff hj x y).mpr ⟨hxy, fun e => h' (Or.inl e), fun e => h' (Or.inr e)⟩)
      exact ⟨x, y, hx1, hy2, he_eq⟩
    rcases hcross with ⟨x0, y0, hx0_V1, hy0_V2, hej_xy⟩
    -- EVERY `z ∈ V2` is `H`-reachable from `y0`!
    have hV2_conn : ∀ z ∈ V2, Reachable H y0 z := by
      intro z hz2
      have hz_VG : z ∈ VG := (List.mem_filter.mp hz2).1
      have hnot_z1 : z ∉ V1 := fun hm => by
        have := (List.mem_filter.mp hz2).2; rw [List.contains_iff_mem.mpr hm] at this; cases this
      have hxz : Reachable G x0 z :=
        reachable_trans (reachable_symm ((compVerts_mem_iff G u x0).mp (hsub_V x0 hx0_V1)))
                        ((compVerts_mem_iff G u z).mp hz_VG)
      -- By `walk_to_simplePath`, take a simple `G`-path from `x0` to `z`, look at the last vertex in `V1`, etc.
      -- Actually even easier: decompose `Reachable G u z` using `G.edges[j] = {x0, y0}`!
      have huz : Reachable G u z := (compVerts_mem_iff G u z).mp hz_VG
      rcases huz with ⟨_, _, p, hwp, hltp, hhp, hlp⟩
      -- Walk `p` from `u ∈ V1` to `z ∉ V1` has a LAST vertex in `V1`! After that step, all remaining edges are in `H`,
      -- and the crossing step MUST be `(x0, y0)` (since `G.edges[j]` is the ONLY `G`-edge with one endpoint in `V1` and one outside `V1`!)
      have hlast_cross : ∀ n (q : List Nat), q.length ≤ n → IsWalk G q → (∀ v ∈ q, v < G.n) →
          ∀ s t, q.head? = some s → q.getLast? = some t → s ∈ V1 → t ∉ V1 →
          Reachable H y0 t := by
        intro n; induction n with
        | zero => intro q hlen _ _ _ _ hs; cases q with | nil => simp at hs | cons _ _ => simp at hlen
        | succ n ih1 =>
          intro q hlen hw1 hlt1 s t hs ht hs1 hnt1
          cases q with
          | nil => simp at hs
          | cons a1 r1 =>
            simp at hs; subst hs
            cases r1 with
            | nil => simp at ht; subst ht; exact (hnt1 hs1).elim
            | cons b1 t1 =>
              by_cases hb1 : b1 ∈ V1
              · exact ih1 (b1 :: t1) (by simp at hlen ⊢; omega) hw1.2
                  (fun v hv => hlt1 v (List.mem_cons_of_mem _ hv)) b1 t rfl (by simpa using ht) hb1 hnt1
              · have hnot_H : ¬ H.adj a1 b1 := fun hH => hb1 (compVerts_closed H u a1 hs1 b1 hH)
                have he_sb : G.edges[j]'hj = (a1, b1) ∨ G.edges[j]'hj = (b1, a1) := by
                  apply Classical.byContradiction; intro h'
                  exact hnot_H ((deleteEdge_adj_iff hj a1 b1).mpr ⟨hw1.1, fun e => h' (Or.inl e), fun e => h' (Or.inr e)⟩)
                have hb1_eq : b1 = y0 := by
                  have hy0_not1 : y0 ∉ V1 := fun hm => by
                    have := (List.mem_filter.mp hy0_V2).2; rw [List.contains_iff_mem.mpr hm] at this; cases this
                  rcases hej_xy with h1 | h1 <;> rcases he_sb with h2 | h2 <;> rw [h1] at h2
                  · exact (congrArg Prod.snd h2).symm
                  · exfalso; have hEq : a1 = y0 := (congrArg Prod.snd h2).symm; exact hy0_not1 (hEq ▸ hs1)
                  · exfalso; have hEq : a1 = y0 := (congrArg Prod.fst h2).symm; exact hy0_not1 (hEq ▸ hs1)
                  · exact (congrArg Prod.fst h2).symm
                subst b1
                by_cases hany : ∃ w ∈ y0 :: t1, w ∈ V1
                · rcases hany with ⟨w, hw_mem, hw_V1⟩
                  rcases List.append_of_mem hw_mem with ⟨l1, l2, hsplit_eq⟩
                  have hlen_l2 : (w :: l2).length ≤ n := by
                    have := congrArg List.length hsplit_eq; simp at this hlen ⊢; omega
                  have hwl2 : IsWalk G (w :: l2) := by
                    have := hw1.2; rw [hsplit_eq] at this; exact isWalk_append_right this
                  have hltl2 : ∀ v ∈ w :: l2, v < G.n := fun v hv =>
                    hlt1 v (List.mem_cons_of_mem _ (by rw [hsplit_eq]; exact List.mem_append_right _ hv))
                  have hl_l2 : (w :: l2).getLast? = some t := by
                    have ht' : (y0 :: t1).getLast? = some t := by simpa using ht
                    rw [hsplit_eq, list_getLast?_append_of_ne_nil _ _ (List.cons_ne_nil _ _)] at ht'; exact ht'
                  exact ih1 (w :: l2) hlen_l2 hwl2 hltl2 w t rfl hl_l2 hw_V1 hnt1
                · have hwalk_H : IsWalk H (y0 :: t1) := by
                    have hauxH : ∀ wq : List Nat, IsWalk G wq → (∀ v ∈ wq, v ∉ V1) → IsWalk H wq := by
                      intro wq; induction wq with
                      | nil => intro _ _; trivial
                      | cons c1 r2 ih2 =>
                        intro hwc hnot1; cases r2 with
                        | nil => trivial
                        | cons d1 u2 =>
                          refine ⟨(deleteEdge_adj_iff hj c1 d1).mpr ⟨hwc.1, ?_, ?_⟩,
                                  ih2 hwc.2 (fun v hv => hnot1 v (List.mem_cons_of_mem _ hv))⟩
                          · intro e; rcases hej_xy with h1 | h1 <;> rw [h1] at e
                            · have hEq : x0 = c1 := congrArg Prod.fst e
                              exact hnot1 c1 (List.mem_cons_self ..) (hEq ▸ hx0_V1)
                            · have hEq : x0 = d1 := congrArg Prod.snd e
                              exact hnot1 d1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (hEq ▸ hx0_V1)
                          · intro e; rcases hej_xy with h1 | h1 <;> rw [h1] at e
                            · have hEq : x0 = d1 := congrArg Prod.fst e
                              exact hnot1 d1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (hEq ▸ hx0_V1)
                            · have hEq : x0 = c1 := congrArg Prod.snd e
                              exact hnot1 c1 (List.mem_cons_self ..) (hEq ▸ hx0_V1)
                    exact hauxH (y0 :: t1) hw1.2 (fun v hv hv1 => hany ⟨v, hv, hv1⟩)
                  exact ⟨hlt1 y0 (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
                         hlt1 t (List.mem_of_getLast? (by simpa using ht)),
                         y0 :: t1, hwalk_H, fun v hv => hlt1 v (List.mem_cons_of_mem _ hv), rfl, by simpa using ht⟩
      exact hlast_cross p.length p (Nat.le_refl _) hwp hltp u z hhp hlp (compVerts_self_mem hu) hnot_z1
    -- Therefore `H2 := H.inducedSubgraph V2` is CONNECTED (`numComponents H2 = 1`), so `V2.length - 1 ≤ H2.edges.length`!
    let H2 := H.inducedSubgraph V2 hV2_nd hV2_lt
    have hV2_closed_H : ∀ v ∈ V2, ∀ w, H.adj v w → w ∈ V2 := fun v hv w hvw => by
      have hw_VG := compVerts_closed G u v (List.mem_filter.mp hv).1 w ((deleteEdge_adj_iff hj v w).mp hvw).1
      have hw_not1 : w ∉ V1 := fun hw1 => by
        have hv1 := compVerts_closed H u w hw1 v (adj_symm hvw)
        have := (List.mem_filter.mp hv).2; rw [List.contains_iff_mem.mpr hv1] at this; cases this
      exact List.mem_filter.mpr ⟨hw_VG, by cases hc : V1.contains w; rfl; exact (hw_not1 (List.contains_iff_mem.mp hc)).elim⟩
    have hH2_nc : numComponents H2 = 1 := by
      have hall2 : ∀ i j, i < H2.n → j < H2.n → Reachable H2 i j := fun i j hi hj =>
        (inducedSubgraph_reachable_iff hV2_closed_H hi hj).mpr
          (reachable_trans (reachable_symm (hV2_conn _ (List.getElem_mem hi))) (hV2_conn _ (List.getElem_mem hj)))
      unfold numComponents
      have hiff : ∀ i, i ∈ (List.range H2.n).filter (fun x => decide (∀ v < x, ¬ Reachable H2 x v)) ↔ i ∈ [0] := by
        intro i; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨hi, hmin⟩
          by_cases hi0 : i = 0; exact hi0
          exact (hmin 0 (by omega) (hall2 i 0 hi (by omega))).elim
        · rintro rfl; exact ⟨hV2_pos, fun v hv => by omega⟩
      have hlen := nodup_length_eq (nodup_filter _ List.nodup_range) (by simp) hiff
      simpa using hlen
    have hH2_e : V2.length - 1 ≤ H2.edges.length := by
      have := n_le_edges_add_numComponents H2; rw [hH2_nc] at this; change V2.length ≤ H2.edges.length + 1 at this; omega
    -- Count disjoint edges inside `compGraph G u`: `E(compGraph H u) ⊔ E(H2) ⊔ {G.edges[j]} ⊆ E(compGraph G u)`!
    let E1 := H.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)
    let E2 := H.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)
    let EG := G.edges.filter (fun e => VG.contains e.1 && VG.contains e.2)
    have hej_in_EG : G.edges[j]'hj ∈ EG := List.mem_filter.mpr ⟨List.getElem_mem hj, by
      have hx0_VG : x0 ∈ VG := hsub_V x0 hx0_V1
      have hy0_VG : y0 ∈ VG := (List.mem_filter.mp hy0_V2).1
      rcases hej_xy with h' | h' <;> rw [h'] <;> simp [hx0_VG, hy0_VG]⟩
    have hej_not_H : G.edges[j]'hj ∉ H.edges := by
      intro hm; rcases List.getElem_of_mem hm with ⟨i, hi, hget⟩
      have hiR : i < (removeAt G.edges j).length := hi
      have hgetR : (removeAt G.edges j)[i]'hiR = G.edges[j]'hj := hget
      have hlen := removeAt_length G.edges j hj
      by_cases hlt : i < j
      · have h1 := removeAt_getElem_lt G.edges j i hiR (by omega) hlt; rw [hgetR] at h1
        have := nodup_getElem_inj G.wf_nodup (by omega) hj h1.symm; omega
      · have h1 := removeAt_getElem_ge G.edges j i hiR (by omega) (by omega); rw [hgetR] at h1
        have := nodup_getElem_inj G.wf_nodup (by omega) hj h1.symm; omega
    have hE12_nd : (G.edges[j]'hj :: (E1 ++ E2)).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun hm => ?_, nodup_filter _ H.wf_nodup, nodup_filter _ H.wf_nodup, fun a ha b hb heq => ?_⟩
      · rw [List.mem_append] at hm
        rcases hm with h | h <;> exact hej_not_H (List.mem_filter.mp h).1
      · subst heq
        have ha1 := (List.mem_filter.mp ha).2; have hb2 := (List.mem_filter.mp hb).2
        simp only [Bool.and_eq_true, List.contains_iff_mem] at ha1 hb2
        have := (List.mem_filter.mp hb2.1).2; rw [List.contains_iff_mem.mpr ha1.1] at this; cases this
    have hsub_EG : ∀ e ∈ G.edges[j]'hj :: (E1 ++ E2), e ∈ EG := by
      intro e he; rw [List.mem_cons, List.mem_append] at he
      rcases he with rfl | h1 | h2
      · exact hej_in_EG
      · rcases List.mem_filter.mp h1 with ⟨heH, heV1⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem] at heV1
        have he1_VG : e.1 ∈ VG := hsub_V _ heV1.1
        have he2_VG : e.2 ∈ VG := hsub_V _ heV1.2
        exact List.mem_filter.mpr ⟨mem_removeAt_imp G.edges j e heH, by simp [he1_VG, he2_VG]⟩
      · rcases List.mem_filter.mp h2 with ⟨heH, heV2⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem] at heV2
        exact List.mem_filter.mpr ⟨mem_removeAt_imp G.edges j e heH,
          by simp [(List.mem_filter.mp heV2.1).1, (List.mem_filter.mp heV2.2).1]⟩
    have hle_EG := nodup_length_le_of_subset hE12_nd hsub_EG
    simp only [List.length_cons, List.length_append] at hle_EG
    have hE1_eq : (compGraph H u).edges.length = E1.length := by simp [compGraph, FinGraph.inducedSubgraph, E1, V1]
    have hE2_eq : H2.edges.length = E2.length := by simp [H2, FinGraph.inducedSubgraph, E2]
    have hEG_eq : (compGraph G u).edges.length = EG.length := by simp [compGraph, FinGraph.inducedSubgraph, EG, VG]
    change (compGraph H u).edges.length ≤ V1.length
    change (compGraph G u).edges.length ≤ VG.length at hCG_le
    omega

/-- Deleting an isolated vertex (`G.deg u = 0`) preserves `IsPseudoforest` and `cycleCount`! -/
theorem deleteVertex_of_deg_zero_pseudo_and_cycleCount {G : FinGraph} {u : Nat} (hu : u < G.n)
    (hdeg0 : G.deg u = 0) :
    (IsPseudoforest G → IsPseudoforest (G.deleteVertex u hu)) ∧
    cycleCount (G.deleteVertex u hu) = cycleCount G := by
  let H := G.deleteVertex u hu
  have hno_u : ∀ w, ¬ G.adj u w := fun w h => by
    have hpos : 1 ≤ G.deg u := by
      rw [deg_eq_neighbors_length]
      have hm := (mem_neighbors_iff G u w).mpr h
      cases hn : G.neighbors u with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
    omega
  have hHe : H.edges.length = G.edges.length := by
    simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    have hf : G.edges.filter (fun e => !edgeIncident e u) = G.edges := by
      apply List.filter_eq_self.mpr; intro e he
      have hne : e.1 ≠ u ∧ e.2 ≠ u := ⟨fun h1 => hno_u e.2 (h1 ▸ Or.inl he), fun h2 => hno_u e.1 (h2 ▸ Or.inr he)⟩
      simp [edgeIncident, hne.1, hne.2]
    rw [hf]
  have hreach_iff : ∀ a b, a < H.n → b < H.n → (Reachable H a b ↔ Reachable G (shiftUpVert u a) (shiftUpVert u b)) := by
    intro a b ha hb
    constructor
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      refine ⟨shiftUpVert_lt ha, shiftUpVert_lt hb, p.map (shiftUpVert u), ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q : List Nat, IsWalk H q → (∀ x ∈ q, x < H.n) → IsWalk G (q.map (shiftUpVert u)) := by
          intro q; induction q with
          | nil => intro _ _; trivial
          | cons x r ih =>
            intro hwq hltq; cases r with
            | nil => trivial
            | cons y t =>
              exact ⟨((deleteVertex_adj_iff hu x y).mp hwq.1).2.2, ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
        exact haux p hw hlt
      · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact shiftUpVert_lt (hlt k hk)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; exact congrArg (shiftUpVert u) hh
      · rw [List.getLast?_map, hl]; rfl
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      have hp_ne_u : ∀ x ∈ p, x ≠ u := by
        have haux : ∀ q : List Nat, IsWalk G q → (∀ a', q.head? = some a' → a' ≠ u) → ∀ x ∈ q, x ≠ u := by
          intro q; induction q with
          | nil => intro _ _ _ h; simp at h
          | cons x r ih =>
            intro hwq hhx z hz; rw [List.mem_cons] at hz
            rcases hz with rfl | hzr
            · exact hhx z rfl
            · cases r with
              | nil => simp at hzr
              | cons y t =>
                exact ih hwq.2 (fun w hw' => by simp at hw'; subst hw'; intro e; subst e; exact hno_u x (adj_symm hwq.1)) z hzr
        exact haux p hw (fun x hx => by rw [hh] at hx; cases hx; exact shiftUpVert_ne u a)
      refine ⟨ha, hb, p.map (shiftDownVert u), ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q : List Nat, IsWalk G q → (∀ x ∈ q, x < G.n ∧ x ≠ u) → IsWalk H (q.map (shiftDownVert u)) := by
          intro q; induction q with
          | nil => intro _ _; trivial
          | cons x r ih =>
            intro hwq hsub; cases r with
            | nil => trivial
            | cons y t =>
              have hx := hsub x (List.mem_cons_self ..); have hy := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              refine ⟨(deleteVertex_adj_iff hu _ _).mpr ⟨shiftDownVert_lt hu hx.1 hx.2, shiftDownVert_lt hu hy.1 hy.2, ?_⟩,
                      ih hwq.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
              rw [shiftUpVert_shiftDownVert hx.2, shiftUpVert_shiftDownVert hy.2]; exact hwq.1
        exact haux p hw (fun x hx => ⟨hlt x hx, hp_ne_u x hx⟩)
      · intro k hk; rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩; exact shiftDownVert_lt hu (hlt x hx) (hp_ne_u x hx)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; subst hh; exact shiftDownVert_shiftUpVert u a
      · rw [List.getLast?_map, hl]; simp [shiftDownVert_shiftUpVert]
  have hnc : numComponents H + 1 = numComponents G := by
    let repsH := (List.range H.n).filter (fun i => decide (∀ j < i, ¬ Reachable H i j))
    let repsG := (List.range G.n).filter (fun v => decide (∀ w < v, ¬ Reachable G v w))
    have hu_in_G : u ∈ repsG := by
      simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨hu, fun w hwu hr => ?_⟩
      rcases hr with ⟨_, _, p, hw, _, hh, hl⟩
      cases p with
      | nil => simp at hh
      | cons x r =>
        simp at hh; subst hh
        cases r with
        | nil => simp at hl; omega
        | cons y t => exact hno_u y hw.1
    have hmap_nd : (repsH.map (shiftUpVert u)).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (shiftUpVert u)).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have : b = a := by have := congrArg (shiftDownVert u) hba; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert] at this; exact this
          exact hnd.1 (this ▸ hb)
      exact haux repsH (nodup_filter _ List.nodup_range)
    have hu_not_map : u ∉ repsH.map (shiftUpVert u) := fun hm => by
      rcases List.mem_map.mp hm with ⟨a, _, ha⟩; exact shiftUpVert_ne u a ha
    have hiff : ∀ v, v ∈ u :: repsH.map (shiftUpVert u) ↔ v ∈ repsG := by
      intro v; rw [List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨a, haH, rfl⟩)
        · exact hu_in_G
        · simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq] at haH
          simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq]
          refine ⟨shiftUpVert_lt haH.1, fun w hwa hr => ?_⟩
          have hwu : w ≠ u := fun e => by
            subst w
            rcases reachable_symm hr with ⟨_, _, p, hw, _, hh, hl⟩
            cases p with | nil => simp at hh | cons x r =>
              simp at hh; subst x; cases r with | nil => simp at hl; exact shiftUpVert_ne u a hl.symm | cons y _ => exact hno_u y hw.1
          have hw_lt : w < G.n := hr.2.1
          have hsd_lt : shiftDownVert u w < a := by
            unfold shiftDownVert; unfold shiftUpVert at hwa; split <;> split at hwa <;> omega
          have hrH := (hreach_iff a (shiftDownVert u w) haH.1 (shiftDownVert_lt hu hw_lt hwu)).mpr
            (by rw [shiftUpVert_shiftDownVert hwu]; exact hr)
          exact haH.2 _ hsd_lt hrH
      · intro hvG
        by_cases hvu : v = u
        · exact Or.inl hvu
        · right
          simp only [repsG, List.mem_filter, List.mem_range, decide_eq_true_eq] at hvG
          refine ⟨shiftDownVert u v, ?_, shiftUpVert_shiftDownVert hvu⟩
          simp only [repsH, List.mem_filter, List.mem_range, decide_eq_true_eq]
          refine ⟨shiftDownVert_lt hu hvG.1 hvu, fun j hja hrH => ?_⟩
          have hj_lt : j < H.n := hrH.2.1
          have hsu_lt : shiftUpVert u j < v := by
            unfold shiftUpVert; unfold shiftDownVert at hja; split <;> split at hja <;> omega
          have hrG := (hreach_iff (shiftDownVert u v) j (shiftDownVert_lt hu hvG.1 hvu) hj_lt).mp hrH
          rw [shiftUpVert_shiftDownVert hvu] at hrG
          exact hvG.2 _ hsu_lt hrG
    have hlen := nodup_length_eq (List.nodup_cons.mpr ⟨hu_not_map, hmap_nd⟩) (nodup_filter _ List.nodup_range) hiff
    simp only [List.length_cons, List.length_map] at hlen
    exact hlen
  constructor
  · intro hp a ha
    have hGa := hp (shiftUpVert u a) (shiftUpVert_lt ha)
    -- `compGraph H a` has exact same vertex count and edge count as `compGraph G (shiftUpVert u a)`!
    have hVn : (compGraph H a).n = (compGraph G (shiftUpVert u a)).n := by
      change (compVerts H a).length = (compVerts G (shiftUpVert u a)).length
      have hmap_nd : ((compVerts H a).map (shiftUpVert u)).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (shiftUpVert u)).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons x r ih =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2⟩
            rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
            have : y = x := by have := congrArg (shiftDownVert u) hyx; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert] at this; exact this
            exact hnd.1 (this ▸ hy)
        exact haux _ (compVerts_nodup H a)
      have hiff : ∀ v, v ∈ (compVerts H a).map (shiftUpVert u) ↔ v ∈ compVerts G (shiftUpVert u a) := by
        intro v; rw [List.mem_map, compVerts_mem_iff]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hbH := (compVerts_mem_iff H a b).mp hb
          exact (hreach_iff a b ha hbH.2.1).mp hbH
        · intro hr
          have hvu : v ≠ u := fun e => by
            subst v; rcases reachable_symm hr with ⟨_, _, p, hw, _, hh, hl⟩
            cases p with | nil => simp at hh | cons x r =>
              simp at hh; subst x; cases r with | nil => simp at hl; exact shiftUpVert_ne u a hl.symm | cons y _ => exact hno_u y hw.1
          refine ⟨shiftDownVert u v, (compVerts_mem_iff H a _).mpr ((hreach_iff a _ ha (shiftDownVert_lt hu hr.2.1 hvu)).mpr
            (by rw [shiftUpVert_shiftDownVert hvu]; exact hr)), shiftUpVert_shiftDownVert hvu⟩
      have hlen := nodup_length_eq hmap_nd (compVerts_nodup G (shiftUpVert u a)) hiff
      simpa [List.length_map] using hlen
    have hEn : (compGraph H a).edges.length ≤ (compGraph G (shiftUpVert u a)).edges.length := by
      let VH := compVerts H a
      let VG := compVerts G (shiftUpVert u a)
      have hVH_sub : ∀ b ∈ VH, shiftUpVert u b ∈ VG := fun b hb =>
        (compVerts_mem_iff G (shiftUpVert u a) _).mpr ((hreach_iff a b ha (compVerts_lt H a b hb)).mp ((compVerts_mem_iff H a b).mp hb))
      let fE : Nat × Nat → Nat × Nat := fun e => (shiftUpVert u e.1, shiftUpVert u e.2)
      let EH := H.edges.filter (fun e => VH.contains e.1 && VH.contains e.2)
      let EG := G.edges.filter (fun e => VG.contains e.1 && VG.contains e.2)
      have hmap_nd : (EH.map fE).Nodup := by
        have haux : ∀ L : List (Nat × Nat), L.Nodup → (L.map fE).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons e1 r ih =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2⟩
            rcases List.mem_map.mp hm with ⟨e2, he2, hpair⟩
            have h1 : e2.1 = e1.1 := by have := congrArg (shiftDownVert u) (congrArg Prod.fst hpair); simpa [fE, shiftDownVert_shiftUpVert] using this
            have h2 : e2.2 = e1.2 := by have := congrArg (shiftDownVert u) (congrArg Prod.snd hpair); simpa [fE, shiftDownVert_shiftUpVert] using this
            exact hnd.1 ((Prod.ext h1 h2) ▸ he2)
        exact haux EH (nodup_filter _ H.wf_nodup)
      have hsub : ∀ e ∈ EH.map fE, e ∈ EG := by
        intro e he; rcases List.mem_map.mp he with ⟨e0, he0F, rfl⟩
        rcases List.mem_filter.mp he0F with ⟨he0H, he0V⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem] at he0V
        rcases List.mem_map.mp he0H with ⟨eG, heGF, hpair⟩
        rcases List.mem_filter.mp heGF with ⟨heG_mem, hnot_u⟩
        have h1_ne : eG.1 ≠ u := fun h => by simp [edgeIncident, h] at hnot_u
        have h2_ne : eG.2 ≠ u := fun h => by simp [edgeIncident, h] at hnot_u
        have heq : fE e0 = eG := by
          rw [← hpair]; exact Prod.ext (shiftUpVert_shiftDownVert h1_ne) (shiftUpVert_shiftDownVert h2_ne)
        exact List.mem_filter.mpr ⟨heq ▸ heG_mem, by simp [fE, hVH_sub _ he0V.1, hVH_sub _ he0V.2]⟩
      have hle := nodup_length_le_of_subset hmap_nd hsub
      simpa [compGraph, FinGraph.inducedSubgraph, EH, EG, List.length_map] using hle
    change (compGraph H a).edges.length ≤ (compGraph H a).n
    omega
  · have hHn : H.n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
    change cycleCount H = cycleCount G
    unfold cycleCount; omega

/-- Helper: deleting all edges incident to `u` preserves `IsPseudoforest` and never increases `cycleCount`!
    Combined with `deleteVertex_of_deg_zero_pseudo_and_cycleCount`, this proves BOTH
    `isPseudoforest_deleteVertex` AND `cycleCount_deleteVertex_le` AND `cycleCount_deleteVertex_of_on_cycle`! -/
theorem deleteVertex_pseudo_and_cycleCount {G : FinGraph} {u : Nat} (hu : u < G.n) :
    (IsPseudoforest G → IsPseudoforest (G.deleteVertex u hu)) ∧
    cycleCount (G.deleteVertex u hu) ≤ cycleCount G := by
  -- Strong induction on `G.deg u`!
  have haux : ∀ d (G : FinGraph) (hu : u < G.n), G.deg u = d →
      (IsPseudoforest G → IsPseudoforest (G.deleteVertex u hu)) ∧
      cycleCount (G.deleteVertex u hu) ≤ cycleCount G := by
    intro d; induction d with
    | zero =>
      intro G hu hd0
      have h := deleteVertex_of_deg_zero_pseudo_and_cycleCount hu hd0
      exact ⟨h.1, by omega⟩
    | succ d' ih =>
      intro G hu hd
      rcases exists_edge_incident_of_deg_pos G u (by omega) with ⟨j, hj, hinc⟩
      let G1 := G.deleteEdge j
      have hu1 : u < G1.n := hu
      have hd1 : G1.deg u = d' := by
        have h := deleteEdge_deg_eq hj u; simp only [hinc, ite_true] at h
        change G1.deg u + 1 = G.deg u at h; omega
      have hdel_eq : G1.deleteVertex u hu1 = G.deleteVertex u hu := by
        cases G with | mk n es wf1 wf2 wf3 =>
        simp only [G1, FinGraph.deleteVertex, FinGraph.deleteEdge, deleteVertexEdges]
        congr 1; congr 1
        have hfilt_rem : ∀ (l : List (Nat × Nat)) (k : Nat) (hk : k < l.length),
            edgeIncident (l[k]'hk) u = true →
            (removeAt l k).filter (fun e => !edgeIncident e u) = l.filter (fun e => !edgeIncident e u) := by
          intro l; induction l with
          | nil => intro _ hk; simp at hk
          | cons a r ih1 =>
            intro k hk hinc'
            cases k with
            | zero => simp only [removeAt, List.filter_cons, List.getElem_cons_zero] at hinc' ⊢; simp [hinc']
            | succ k' =>
              simp only [removeAt, List.filter_cons, List.getElem_cons_succ] at hinc' ⊢
              rw [ih1 k' (by simp at hk; omega) hinc']
        exact hfilt_rem es j hj hinc
      have hrec := ih G1 hu1 hd1
      rw [hdel_eq] at hrec
      have hcc_le : cycleCount G1 ≤ cycleCount G := by
        have hnc := numComponents_deleteEdge G hj
        dsimp only at hnc
        have he1 : G1.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
        have h1n : G1.n = G.n := rfl
        have hne1 := n_le_edges_add_numComponents G1
        unfold cycleCount
        by_cases hr : Reachable G1 (G.edges[j]'hj).1 (G.edges[j]'hj).2
        · have hnc_eq : numComponents G1 = numComponents G := (hnc.1 hr).2; omega
        · have hnc_eq : numComponents G1 = numComponents G + 1 := hnc.2 hr; omega
      exact ⟨fun hp => hrec.1 (isPseudoforest_deleteEdge hp hj), Nat.le_trans hrec.2 hcc_le⟩
  exact haux (G.deg u) G hu rfl

theorem isPseudoforest_deleteVertex {G : FinGraph} (hp : IsPseudoforest G) {u : Nat} (hu : u < G.n) :
    IsPseudoforest (G.deleteVertex u hu) :=
  (deleteVertex_pseudo_and_cycleCount hu).1 hp

theorem cycleCount_deleteVertex_le {G : FinGraph} {u : Nat} (hu : u < G.n) :
    cycleCount (G.deleteVertex u hu) ≤ cycleCount G :=
  (deleteVertex_pseudo_and_cycleCount hu).2

/-- If `u` lies on a cycle (`∃ v, G.adj u v ∧ Reachable (G.deleteEdge j_uv) u v`), then
    deleting `u` strictly decreases `cycleCount` by at least 1! -/
theorem cycleCount_deleteVertex_of_on_cycle {G : FinGraph} {u j : Nat} (hu : u < G.n)
    (hj : j < G.edges.length) (hinc : edgeIncident (G.edges[j]'hj) u = true)
    (hreach : Reachable (G.deleteEdge j) (G.edges[j]'hj).1 (G.edges[j]'hj).2) :
    cycleCount (G.deleteVertex u hu) + 1 ≤ cycleCount G := by
  let G1 := G.deleteEdge j
  have hnc1 : numComponents G1 = numComponents G := ((numComponents_deleteEdge G hj).1 hreach).2
  have he1 : G1.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  have h1n : G1.n = G.n := rfl
  have hne1 := n_le_edges_add_numComponents G1
  have hcc1 : cycleCount G1 + 1 = cycleCount G := by unfold cycleCount; omega
  have hdel_eq : G1.deleteVertex u hu = G.deleteVertex u hu := by
    cases G with | mk n es wf1 wf2 wf3 =>
    simp only [G1, FinGraph.deleteVertex, FinGraph.deleteEdge, deleteVertexEdges]
    congr 1; congr 1
    have hfilt_rem : ∀ (l : List (Nat × Nat)) (k : Nat) (hk : k < l.length),
        edgeIncident (l[k]'hk) u = true →
        (removeAt l k).filter (fun e => !edgeIncident e u) = l.filter (fun e => !edgeIncident e u) := by
      intro l; induction l with
      | nil => intro _ hk; simp at hk
      | cons a r ih1 =>
        intro k hk hinc'
        cases k with
        | zero => simp only [removeAt, List.filter_cons, List.getElem_cons_zero] at hinc' ⊢; simp [hinc']
        | succ k' =>
          simp only [removeAt, List.filter_cons, List.getElem_cons_succ] at hinc' ⊢
          rw [ih1 k' (by simp at hk; omega) hinc']
    exact hfilt_rem es j hj hinc
  have hle := cycleCount_deleteVertex_le (G := G1) (u := u) hu
  rw [hdel_eq] at hle; omega

/-- Helper: `GraphIso` maps endpoints of edge `j` to endpoints of `iso.efwd j`! -/
theorem graphIso_edge_map {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (j : Nat) (hj : j < G1.edges.length) :
    let e1 := G1.edges[j]'hj
    let e2 := G2.edges[iso.efwd j]'(iso.efwd_lt j hj)
    e2 = (iso.vfwd e1.1, iso.vfwd e1.2) ∨ e2 = (iso.vfwd e1.2, iso.vfwd e1.1) := by
  intro e1 e2
  have hwf1 := G1.wf_lt _ (List.getElem_mem hj)
  have hinc1 : edgeIncident e2 (iso.vfwd e1.1) = true := by
    have := iso.inc_iff j hj e1.1 hwf1.1
    rw [show edgeIncident (G1.edges[j]'hj) e1.1 = true by simp [edgeIncident, e1]] at this
    exact this.symm
  have hinc2 : edgeIncident e2 (iso.vfwd e1.2) = true := by
    have := iso.inc_iff j hj e1.2 hwf1.2.1
    rw [show edgeIncident (G1.edges[j]'hj) e1.2 = true by simp [edgeIncident, e1]] at this
    exact this.symm
  have hne : iso.vfwd e1.1 ≠ iso.vfwd e1.2 := fun h => by
    have := congrArg iso.vbwd h
    rw [iso.v_left e1.1 hwf1.1, iso.v_left e1.2 hwf1.2.1] at this
    exact hwf1.2.2 this
  rw [edgeIncident_iff] at hinc1 hinc2
  rcases hinc1 with h1 | h1 <;> rcases hinc2 with h2 | h2
  · exact (hne (h1.symm.trans h2)).elim
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h2 h1)
  · exact (hne (h1.symm.trans h2)).elim

/-- `IsPseudoforest` is invariant under graph isomorphism (`GraphIso`). -/
theorem isPseudoforest_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (hp : IsPseudoforest G1) :
    IsPseudoforest G2 := by
  -- Use `iso` to carry reachability and component vertex/edge counts!
  have hadj_iff : ∀ a b, a < G1.n → b < G1.n → (G1.adj a b ↔ G2.adj (iso.vfwd a) (iso.vfwd b)) := by
    intro a b ha hb; constructor
    · intro h; rcases adj_iff_exists_edge.mp h with ⟨j, hj, he⟩
      have hj2 : iso.efwd j < G2.edges.length := iso.efwd_lt j hj
      have hm := graphIso_edge_map iso j hj; dsimp only at hm
      refine adj_iff_exists_edge.mpr ⟨iso.efwd j, hj2, ?_⟩
      rcases he with h' | h' <;> rw [h'] at hm
      · exact hm
      · exact Or.symm hm
    · intro h; rcases adj_iff_exists_edge.mp h with ⟨j2, hj2, he⟩
      let j1 := iso.ebwd j2
      have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
      have hm := graphIso_edge_map iso j1 hj1
      dsimp only at hm
      have heq_j2 : G2.edges[iso.efwd j1]'(iso.efwd_lt j1 hj1) = G2.edges[j2]'hj2 := by
        congr 1; exact iso.e_right j2 hj2
      rw [heq_j2] at hm
      have hvinj : ∀ x y, x < G1.n → y < G1.n → iso.vfwd x = iso.vfwd y → x = y := fun x y hx hy heq => by
        have := congrArg iso.vbwd heq; rw [iso.v_left x hx, iso.v_left y hy] at this; exact this
      have hwf1 := G1.wf_lt _ (List.getElem_mem hj1)
      refine adj_iff_exists_edge.mpr ⟨j1, hj1, ?_⟩
      rcases he with h1 | h1 <;> rcases hm with h2 | h2 <;> rw [h1] at h2
      · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.snd h2).symm)
      · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.fst h2).symm)
      · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.snd h2).symm)
      · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.fst h2).symm)
  have hreach_iff : ∀ a b, a < G1.n → b < G1.n → (Reachable G1 a b ↔ Reachable G2 (iso.vfwd a) (iso.vfwd b)) := by
    intro a b ha hb; constructor
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      refine ⟨iso.vfwd_lt a ha, iso.vfwd_lt b hb, p.map iso.vfwd, ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q : List Nat, IsWalk G1 q → (∀ x ∈ q, x < G1.n) → IsWalk G2 (q.map iso.vfwd) := by
          intro q; induction q with
          | nil => intro _ _; trivial
          | cons x r ih => intro hwq hltq; cases r with | nil => trivial | cons y t =>
            exact ⟨(hadj_iff x y (hltq x (List.mem_cons_self ..)) (hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).mp hwq.1,
                   ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
        exact haux p hw hlt
      · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact iso.vfwd_lt k (hlt k hk)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; exact congrArg iso.vfwd hh
      · rw [List.getLast?_map, hl]; rfl
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      refine ⟨ha, hb, p.map iso.vbwd, ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q : List Nat, IsWalk G2 q → (∀ x ∈ q, x < G2.n) → IsWalk G1 (q.map iso.vbwd) := by
          intro q; induction q with
          | nil => intro _ _; trivial
          | cons x r ih => intro hwq hltq; cases r with | nil => trivial | cons y t =>
            have hx := hltq x (List.mem_cons_self ..); have hy := hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            refine ⟨(hadj_iff _ _ (iso.vbwd_lt x hx) (iso.vbwd_lt y hy)).mpr ?_,
                    ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
            rw [iso.v_right x hx, iso.v_right y hy]; exact hwq.1
        exact haux p hw hlt
      · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact iso.vbwd_lt k (hlt k hk)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; subst hh; exact iso.v_left a ha
      · rw [List.getLast?_map, hl]; simp [iso.v_left b hb]
  intro u2 hu2
  let u1 := iso.vbwd u2
  have hu1 : u1 < G1.n := iso.vbwd_lt u2 hu2
  have hC1 := hp u1 hu1
  have hVn : (compGraph G2 u2).n = (compGraph G1 u1).n := by
    change (compVerts G2 u2).length = (compVerts G1 u1).length
    have hmap_nd : ((compVerts G1 u1).map iso.vfwd).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < G1.n) → (L.map iso.vfwd).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons x r ih =>
          intro hnd hltL; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
          have : y = x := by
            have := congrArg iso.vbwd hyx
            rw [iso.v_left y (hltL y (List.mem_cons_of_mem _ hy)), iso.v_left x (hltL x (List.mem_cons_self ..))] at this; exact this
          exact hnd.1 (this ▸ hy)
      exact haux _ (compVerts_nodup G1 u1) (compVerts_lt G1 u1)
    have hiff : ∀ v2, v2 ∈ (compVerts G1 u1).map iso.vfwd ↔ v2 ∈ compVerts G2 u2 := by
      intro v2; rw [List.mem_map, compVerts_mem_iff]
      constructor
      · rintro ⟨v1, hv1, rfl⟩
        have hr1 := (compVerts_mem_iff G1 u1 v1).mp hv1
        have hr2 := (hreach_iff u1 v1 hu1 hr1.2.1).mp hr1
        rw [iso.v_right u2 hu2] at hr2; exact hr2
      · intro hr2
        refine ⟨iso.vbwd v2, (compVerts_mem_iff G1 u1 _).mpr ((hreach_iff u1 _ hu1 (iso.vbwd_lt v2 hr2.2.1)).mpr ?_), iso.v_right v2 hr2.2.1⟩
        rw [iso.v_right u2 hu2, iso.v_right v2 hr2.2.1]; exact hr2
    have hlen := nodup_length_eq hmap_nd (compVerts_nodup G2 u2) hiff
    simpa [List.length_map] using hlen.symm
  have hEn : (compGraph G2 u2).edges.length = (compGraph G1 u1).edges.length := by
    let V1 := compVerts G1 u1; let V2 := compVerts G2 u2
    let idx1 := (List.range G1.edges.length).filter (fun j =>
      if hj : j < G1.edges.length then V1.contains (G1.edges[j]'hj).1 && V1.contains (G1.edges[j]'hj).2 else false)
    let idx2 := (List.range G2.edges.length).filter (fun j =>
      if hj : j < G2.edges.length then V2.contains (G2.edges[j]'hj).1 && V2.contains (G2.edges[j]'hj).2 else false)
    have hlen_idx : ∀ (G : FinGraph) (V : List Nat),
        ((List.range G.edges.length).filter (fun j =>
          if hj : j < G.edges.length then V.contains (G.edges[j]'hj).1 && V.contains (G.edges[j]'hj).2 else false)).length =
        (G.edges.filter (fun e => V.contains e.1 && V.contains e.2)).length := by
      intro G V
      let L := (List.range G.edges.length).filter (fun j =>
        if hj : j < G.edges.length then V.contains (G.edges[j]'hj).1 && V.contains (G.edges[j]'hj).2 else false)
      have hmap_nd : (L.map (fun j => G.edges.getD j (0, 0))).Nodup := by
        have haux : ∀ A : List Nat, A.Nodup → (∀ j ∈ A, j < G.edges.length) → (A.map (fun j => G.edges.getD j (0, 0))).Nodup := by
          intro A; induction A with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hltA; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hltA z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have ha := hltA a (List.mem_cons_self ..); have hb' := hltA b (List.mem_cons_of_mem _ hb)
            rw [getD_eq_getElem G.edges b _ hb', getD_eq_getElem G.edges a _ ha] at hba
            exact hnd.1 ((nodup_getElem_inj G.wf_nodup hb' ha hba) ▸ hb)
        exact haux L (nodup_filter _ List.nodup_range) (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)
      have hiff : ∀ e, e ∈ L.map (fun j => G.edges.getD j (0, 0)) ↔ e ∈ G.edges.filter (fun e => V.contains e.1 && V.contains e.2) := by
        intro e; rw [List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨j, hjL, rfl⟩
          rcases List.mem_filter.mp hjL with ⟨hjR, hcond⟩
          have hj := List.mem_range.mp hjR
          rw [getD_eq_getElem G.edges j _ hj]; simp only [hj, dite_true] at hcond
          exact ⟨List.getElem_mem hj, hcond⟩
        · rintro ⟨heG, hcond⟩
          rcases List.getElem_of_mem heG with ⟨j, hj, rfl⟩
          refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp only [hj, dite_true]; exact hcond⟩, getD_eq_getElem G.edges j _ hj⟩
      have := nodup_length_eq hmap_nd (nodup_filter _ G.wf_nodup) hiff
      simpa [L, List.length_map] using this
    have hmap_nd : (idx1.map iso.efwd).Nodup := by
      have haux : ∀ A : List Nat, A.Nodup → (∀ j ∈ A, j < G1.edges.length) → (A.map iso.efwd).Nodup := by
        intro A; induction A with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hnd hltA; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hltA z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have : b = a := by
            have := congrArg iso.ebwd hba
            rw [iso.e_left b (hltA b (List.mem_cons_of_mem _ hb)), iso.e_left a (hltA a (List.mem_cons_self ..))] at this; exact this
          exact hnd.1 (this ▸ hb)
      exact haux idx1 (nodup_filter _ List.nodup_range) (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)
    have hiff_idx : ∀ j2, j2 ∈ idx1.map iso.efwd ↔ j2 ∈ idx2 := by
      intro j2; rw [List.mem_map]
      simp only [idx1, idx2, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨j1, ⟨hj1, hcond1⟩, rfl⟩
        have hj2 := iso.efwd_lt j1 hj1
        refine ⟨hj2, ?_⟩
        simp only [hj1, hj2, dite_true, Bool.and_eq_true, List.contains_iff_mem] at hcond1 ⊢
        have hr1 := (compVerts_mem_iff G1 u1 _).mp hcond1.1
        have hr2 := (compVerts_mem_iff G1 u1 _).mp hcond1.2
        have h1 := (hreach_iff u1 _ hu1 hr1.2.1).mp hr1
        have h2 := (hreach_iff u1 _ hu1 hr2.2.1).mp hr2
        rw [iso.v_right u2 hu2] at h1 h2
        have hm := graphIso_edge_map iso j1 hj1; dsimp only at hm
        rcases hm with hm | hm <;> rw [hm]
        · exact ⟨(compVerts_mem_iff G2 u2 _).mpr h1, (compVerts_mem_iff G2 u2 _).mpr h2⟩
        · exact ⟨(compVerts_mem_iff G2 u2 _).mpr h2, (compVerts_mem_iff G2 u2 _).mpr h1⟩
      · rintro ⟨hj2, hcond2⟩
        let j1 := iso.ebwd j2
        have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
        refine ⟨j1, ⟨hj1, ?_⟩, iso.e_right j2 hj2⟩
        simp only [hj1, hj2, dite_true, Bool.and_eq_true, List.contains_iff_mem] at hcond2 ⊢
        have hm := graphIso_edge_map iso j1 hj1; dsimp only at hm
        have heq_j2 : G2.edges[iso.efwd j1]'(iso.efwd_lt j1 hj1) = G2.edges[j2]'hj2 := by
          congr 1; exact iso.e_right j2 hj2
        rw [heq_j2] at hm
        have hwf1 := G1.wf_lt _ (List.getElem_mem hj1)
        rcases hm with hm | hm <;> rw [hm] at hcond2
        · have h1 := (compVerts_mem_iff G2 u2 _).mp hcond2.1
          have h2 := (compVerts_mem_iff G2 u2 _).mp hcond2.2
          rw [← iso.v_right u2 hu2] at h1 h2
          exact ⟨(compVerts_mem_iff G1 u1 _).mpr ((hreach_iff u1 _ hu1 hwf1.1).mpr h1),
                 (compVerts_mem_iff G1 u1 _).mpr ((hreach_iff u1 _ hu1 hwf1.2.1).mpr h2)⟩
        · have h1 := (compVerts_mem_iff G2 u2 _).mp hcond2.1
          have h2 := (compVerts_mem_iff G2 u2 _).mp hcond2.2
          rw [← iso.v_right u2 hu2] at h1 h2
          exact ⟨(compVerts_mem_iff G1 u1 _).mpr ((hreach_iff u1 _ hu1 hwf1.1).mpr h2),
                 (compVerts_mem_iff G1 u1 _).mpr ((hreach_iff u1 _ hu1 hwf1.2.1).mpr h1)⟩
    have hlen_e := nodup_length_eq hmap_nd (nodup_filter _ List.nodup_range) hiff_idx
    simp only [List.length_map] at hlen_e
    have h1 : idx1.length = (G1.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)).length := hlen_idx G1 V1
    have h2 : idx2.length = (G2.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)).length := hlen_idx G2 V2
    simp only [compGraph, FinGraph.inducedSubgraph, List.length_map]
    change (G2.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)).length =
           (G1.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)).length
    rw [← h1, ← h2]; exact hlen_e.symm
  omega

/-- Deleting a degree-1 leaf `w` preserves `IsPseudoforest` and `cycleCount`! -/
theorem deleteVertex_of_deg_one_cycleCount {G : FinGraph} {w : Nat} (hw : w < G.n) (hdeg1 : G.deg w = 1) :
    cycleCount (G.deleteVertex w hw) = cycleCount G := by
  rcases deg_eq_one_elim hdeg1 with ⟨j, hj, hinc, hall⟩
  let G1 := G.deleteEdge j
  have hdeg1_0 : G1.deg w = 0 := by
    have h := deleteEdge_deg_eq hj w; simp only [hinc, ite_true] at h
    change G1.deg w + 1 = G.deg w at h; omega
  have hdel_eq : G1.deleteVertex w hw = G.deleteVertex w hw := by
    cases G with | mk n es wf1 wf2 wf3 =>
    simp only [G1, FinGraph.deleteVertex, FinGraph.deleteEdge, deleteVertexEdges]
    congr 1; congr 1
    have hfilt_rem : ∀ (l : List (Nat × Nat)) (k : Nat) (hk : k < l.length),
        edgeIncident (l[k]'hk) w = true →
        (removeAt l k).filter (fun e => !edgeIncident e w) = l.filter (fun e => !edgeIncident e w) := by
      intro l; induction l with
      | nil => intro _ hk; simp at hk
      | cons a r ih1 =>
        intro k hk hinc'
        cases k with
        | zero => simp only [removeAt, List.filter_cons, List.getElem_cons_zero] at hinc' ⊢; simp [hinc']
        | succ k' =>
          simp only [removeAt, List.filter_cons, List.getElem_cons_succ] at hinc' ⊢
          rw [ih1 k' (by simp at hk; omega) hinc']
    exact hfilt_rem es j hj hinc
  have hcc_iso := (deleteVertex_of_deg_zero_pseudo_and_cycleCount (G := G1) hw hdeg1_0).2
  rw [hdel_eq] at hcc_iso
  -- Edge `j` is a bridge of `G` (since `w` is isolated in `G1`)!
  have hnot_ab : ¬ Reachable G1 (G.edges[j]'hj).1 (G.edges[j]'hj).2 := by
    intro hr
    have hno_w : ∀ z, ¬ G1.adj w z := fun z hz => by
      have hpos : 1 ≤ G1.deg w := by
        rw [deg_eq_neighbors_length]; have hm := (mem_neighbors_iff G1 w z).mpr hz
        cases hn : G1.neighbors w with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
      omega
    have hne := (G.wf_lt _ (List.getElem_mem hj)).2.2
    rw [edgeIncident_iff] at hinc
    rcases hinc with h1 | h2
    · rw [h1] at hr hne
      rcases hr with ⟨_, _, p, hwp, _, hhp, hlp⟩
      cases p with | nil => simp at hhp | cons x r =>
        simp at hhp; subst hhp; cases r with | nil => simp at hlp; exact hne hlp | cons y _ => exact hno_w y hwp.1
    · rw [h2] at hr hne
      rcases reachable_symm hr with ⟨_, _, p, hwp, _, hhp, hlp⟩
      cases p with | nil => simp at hhp | cons x r =>
        simp at hhp; subst hhp; cases r with | nil => simp at hlp; exact hne hlp.symm | cons y _ => exact hno_w y hwp.1
  have hnc1 : numComponents G1 = numComponents G + 1 := (numComponents_deleteEdge G hj).2 hnot_ab
  have he1 : G1.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  have h1n : G1.n = G.n := rfl
  have hcc1 : cycleCount G1 = cycleCount G := by unfold cycleCount; omega
  omega

/-- Peeling a star (`starAttach G0 p0 hp0 r ≅ G`) preserves `IsPseudoforest` and `cycleCount`! -/
theorem cycleCount_and_pseudo_starAttach (G0 : FinGraph) (p0 : Nat) (hp0 : p0 < G0.n) (r : Nat) :
    (IsPseudoforest (starAttach G0 p0 hp0 r) → IsPseudoforest G0) ∧
    cycleCount (starAttach G0 p0 hp0 r) = cycleCount G0 := by
  -- Peel the `r` leaves one by one, then peel vertex `G0.n` (which now has degree 1)!
  have hleaf_step : ∀ (H : FinGraph) (u : Nat) (hu : u < H.n) (m : Nat),
      (IsPseudoforest (attachLeaves H u hu m) → IsPseudoforest H) ∧
      cycleCount (attachLeaves H u hu m) = cycleCount H := by
    intro H u hu m; induction m with
    | zero =>
      have heq : attachLeaves H u hu 0 = H := by cases H; simp [attachLeaves]
      rw [heq]; exact ⟨id, rfl⟩
    | succ m' ih =>
      -- `attachLeaves H u hu (m' + 1)` with last vertex `H.n + m'` deleted equals `attachLeaves H u hu m'`!
      let G1 := attachLeaves H u hu (m' + 1)
      let G0' := attachLeaves H u hu m'
      have hlast : H.n + m' < G1.n := by simp [G1, attachLeaves]
      have hdeg1 : G1.deg (H.n + m') = 1 := by
        unfold FinGraph.deg
        have hiff : ∀ j, j ∈ incidentEdgeIdxs G1.edges (H.n + m') ↔ j ∈ [H.edges.length + m'] := by
          intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
          constructor
          · rintro ⟨hj, hinc⟩
            have hlen : G1.edges.length = H.edges.length + (m' + 1) := by simp [G1, attachLeaves]
            by_cases hlt : j < H.edges.length
            · have heq : G1.edges[j]'hj = H.edges[j]'hlt := by simp [G1, attachLeaves, List.getElem_append_left hlt]
              rw [heq] at hinc; have := H.wf_lt _ (List.getElem_mem hlt)
              simp [edgeIncident, show (H.edges[j]'hlt).1 ≠ H.n + m' by omega, show (H.edges[j]'hlt).2 ≠ H.n + m' by omega] at hinc
            · have heq : G1.edges[j]'hj = (u, H.n + (j - H.edges.length)) := by
                simp only [G1, attachLeaves, List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_map, List.getElem_range]
              rw [heq] at hinc; simp only [edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
              rcases hinc with h1 | h2 <;> omega
          · rintro rfl
            refine ⟨by simp [G1, attachLeaves], ?_⟩
            have heq : G1.edges[H.edges.length + m']'(by simp [G1, attachLeaves]) = (u, H.n + m') := by
              simp [G1, attachLeaves]
            rw [heq]; simp [edgeIncident]
        have := nodup_length_eq (incidentEdgeIdxs_nodup G1.edges (H.n + m')) (by simp) hiff
        simpa using this
      have hdel_eq : G1.deleteVertex (H.n + m') hlast = G0' := by
        cases H with | mk n es wf1 wf2 wf3 =>
        have hsd_lt : ∀ x, x < n + m' → shiftDownVert (n + m') x = x := fun x hx => by simp [shiftDownVert, hx]
        simp only [G1, G0', FinGraph.deleteVertex, attachLeaves, deleteVertexEdges]
        congr 1
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, List.filter_append, List.filter_cons, List.filter_nil]
        have hu_lt : u < n := hu
        have hnot_last : edgeIncident (u, n + m') (n + m') = true := by simp [edgeIncident]
        simp only [hnot_last, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil]
        have hkeep_all : (es ++ (List.range m').map (fun k => (u, n + k))).filter (fun e => !edgeIncident e (n + m')) =
            es ++ (List.range m').map (fun k => (u, n + k)) := by
          apply List.filter_eq_self.mpr; intro e he
          rw [List.mem_append] at he
          rcases he with he | he
          · have := wf1 e he; simp [edgeIncident, show e.1 ≠ n + m' by omega, show e.2 ≠ n + m' by omega]
          · rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
            have := List.mem_range.mp hk
            simp [edgeIncident, show u ≠ n + m' by omega, show k ≠ m' by omega]
        rw [hkeep_all]
        have hmap_id : ∀ L : List (Nat × Nat), (∀ e ∈ L, e.1 < n + m' ∧ e.2 < n + m') →
            L.map (fun e => (shiftDownVert (n + m') e.1, shiftDownVert (n + m') e.2)) = L := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons e rest ihr =>
            intro hltL; simp only [List.map_cons]
            have he := hltL e (List.mem_cons_self ..)
            rw [hsd_lt e.1 he.1, hsd_lt e.2 he.2, ihr (fun x hx => hltL x (List.mem_cons_of_mem _ hx))]
        exact hmap_id _ (fun e he => by
          rw [List.mem_append] at he; rcases he with he | he
          · have := wf1 e he; exact ⟨by omega, by omega⟩
          · rcases List.mem_map.mp he with ⟨k, hk, rfl⟩; have := List.mem_range.mp hk; exact ⟨by omega, by omega⟩)
      have hcc := deleteVertex_of_deg_one_cycleCount hlast hdeg1
      rw [hdel_eq] at hcc
      refine ⟨fun hp => ?_, hcc.symm.trans ih.2⟩
      have hp' := isPseudoforest_deleteVertex hp hlast
      rw [hdel_eq] at hp'
      exact ih.1 hp'
  -- Now peel `attachEdgeVertex G0 p0 hp0` (vertex `G0.n` has degree 1)!
  let Ge := attachEdgeVertex G0 p0 hp0
  have h1 := hleaf_step Ge G0.n (by simp [Ge, attachEdgeVertex]) r
  have hlast_e : G0.n < Ge.n := by simp [Ge, attachEdgeVertex]
  have hdeg1_e : Ge.deg G0.n = 1 := by
    unfold FinGraph.deg
    have hiff : ∀ j, j ∈ incidentEdgeIdxs Ge.edges G0.n ↔ j ∈ [G0.edges.length] := by
      intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
      constructor
      · rintro ⟨hj, hinc⟩
        have hlen : Ge.edges.length = G0.edges.length + 1 := by simp [Ge, attachEdgeVertex]
        by_cases hlt : j < G0.edges.length
        · have heq : Ge.edges[j]'hj = G0.edges[j]'hlt := by simp [Ge, attachEdgeVertex, List.getElem_append_left hlt]
          rw [heq] at hinc; have := G0.wf_lt _ (List.getElem_mem hlt)
          simp [edgeIncident, show (G0.edges[j]'hlt).1 ≠ G0.n by omega, show (G0.edges[j]'hlt).2 ≠ G0.n by omega] at hinc
        · omega
      · rintro rfl
        refine ⟨by simp [Ge, attachEdgeVertex], ?_⟩
        have heq : Ge.edges[G0.edges.length]'(by simp [Ge, attachEdgeVertex]) = (p0, G0.n) := by
          simp [Ge, attachEdgeVertex]
        rw [heq]; simp [edgeIncident]
    have := nodup_length_eq (incidentEdgeIdxs_nodup Ge.edges G0.n) (by simp) hiff
    simpa using this
  have hdel_e : Ge.deleteVertex G0.n hlast_e = G0 := by
    cases G0 with | mk n es wf1 wf2 wf3 =>
    simp only [Ge, FinGraph.deleteVertex, attachEdgeVertex, deleteVertexEdges]
    congr 1
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    have hnot_last : edgeIncident (p0, n) n = true := by simp [edgeIncident]
    simp only [hnot_last, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil]
    have hkeep : es.filter (fun e => !edgeIncident e n) = es := by
      apply List.filter_eq_self.mpr; intro e he; have := wf1 e he
      simp [edgeIncident, show e.1 ≠ n by omega, show e.2 ≠ n by omega]
    rw [hkeep]
    have hsd_lt : ∀ x, x < n → shiftDownVert n x = x := fun x hx => by simp [shiftDownVert, hx]
    have hmap_id : ∀ L : List (Nat × Nat), (∀ e ∈ L, e.1 < n ∧ e.2 < n) →
        L.map (fun e => (shiftDownVert n e.1, shiftDownVert n e.2)) = L := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons e r ih =>
        intro hltL; simp only [List.map_cons]
        have he := hltL e (List.mem_cons_self ..)
        rw [hsd_lt e.1 he.1, hsd_lt e.2 he.2, ih (fun x hx => hltL x (List.mem_cons_of_mem _ hx))]
    exact hmap_id es (fun e he => ⟨(wf1 e he).1, (wf1 e he).2.1⟩)
  have hcc_e := deleteVertex_of_deg_one_cycleCount hlast_e hdeg1_e
  rw [hdel_e] at hcc_e
  exact ⟨fun hp => hdel_e ▸ isPseudoforest_deleteVertex (h1.1 hp) hlast_e, h1.2.trans hcc_e.symm⟩

/-! ## Section 3: Universal Hub-Leaf Matching Theorem (`nu_eq_hubs_add_rem`) -/

/-- **Universal Hub-Leaf Matching Theorem:**
    For ANY graph `G` and ANY `ValidPinnedSet G S`:
    let `V_rem` be the set of all vertices of `G` NOT in `S` and NOT a degree-1 leaf neighbor of any `u ∈ S`.
    Then **`G.nu = S.length + (G.inducedSubgraph V_rem ...).nu`**! -/
theorem nu_eq_hubs_add_rem {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S) :
    let V_rem := (List.range G.n).filter (fun v => !S.contains v && !(decide (G.deg v = 1) && (G.neighbors v).any (fun u => S.contains u)))
    let hV_nd : V_rem.Nodup := nodup_filter _ List.nodup_range
    let hV_lt : ∀ v ∈ V_rem, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    G.nu = S.length + (G.inducedSubgraph V_rem hV_nd hV_lt).nu := by
  intro V_rem hV_nd hV_lt
  let G_rem := G.inducedSubgraph V_rem hV_nd hV_lt
  have hV_mem : ∀ v, v ∈ V_rem ↔ v < G.n ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ u ∈ S, G.adj u v) := by
    intro v; simp only [V_rem, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, hnotS, hnotLeaf⟩
      refine ⟨hv, (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnotS; cases hnotS), ?_⟩
      rintro ⟨hd1, u, huS, huv⟩
      have h1 : decide (G.deg v = 1) = true := decide_eq_true hd1
      have h2 : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨u, (mem_neighbors_iff G v u).mpr (adj_symm huv), List.contains_iff_mem.mpr huS⟩
      rw [h1, h2] at hnotLeaf; cases hnotLeaf
    · rintro ⟨hv, hnotS, hnotLeaf⟩
      have h1 : S.contains v = false := by cases hc : S.contains v; rfl; exact (hnotS (List.contains_iff_mem.mp hc)).elim
      have h2 : (decide (G.deg v = 1) && (G.neighbors v).any (fun u => S.contains u)) = false := by
        cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun u => S.contains u))
        · rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
          rcases hc with ⟨hd1, u, hu_nb, huS⟩
          exact hnotLeaf ⟨hd1, u, huS, adj_symm ((mem_neighbors_iff G v u).mp hu_nb)⟩
      exact ⟨hv, h1, h2⟩
  -- Lower bound `S.length + G_rem.nu ≤ G.nu`: combine a max matching of `G_rem` with private leaf edges of `S`!
  have hge : S.length + G_rem.nu ≤ G.nu := by
    rcases exists_max_matching G_rem with ⟨Mrem, hMrem, hMrem_len⟩
    -- Choose one leaf edge index `j_u` for each `u ∈ S`!
    have hleaf_e : ∀ u ∈ S, ∃ (j : Nat) (hj : j < G.edges.length) (w : Nat),
        w < G.n ∧ G.deg w = 1 ∧ (G.edges[j]'hj = (u, w) ∨ G.edges[j]'hj = (w, u)) := by
      intro u huS
      rcases (hS.2 u huS).2.2 with ⟨w, hw_lt, huw, hw_deg⟩
      rcases adj_iff_exists_edge.mp huw with ⟨j, hj, he⟩
      exact ⟨j, hj, w, hw_lt, hw_deg, he⟩
    let edgeOf (u : Nat) : Nat :=
      if h : u ∈ S then (Classical.choose (hleaf_e u h)) else 0
    have hedge_spec : ∀ u (hu : u ∈ S), ∃ (hj : edgeOf u < G.edges.length) (w : Nat),
        w < G.n ∧ G.deg w = 1 ∧ (G.edges[edgeOf u]'hj = (u, w) ∨ G.edges[edgeOf u]'hj = (w, u)) := fun u hu => by
      simp only [edgeOf, hu, dite_true]; exact Classical.choose_spec (hleaf_e u hu)
    let origRem (i : Nat) : Nat :=
      if hi : i < G_rem.edges.length then
        let e := G_rem.edges[i]'hi
        findPosPoly G.edges 0 (V_rem.getD e.1 0, V_rem.getD e.2 0)
      else 0
    have horig_spec : ∀ i (hi : i < G_rem.edges.length), ∃ (h : origRem i < G.edges.length),
        (G.edges[origRem i]'h).1 ∈ V_rem ∧ (G.edges[origRem i]'h).2 ∈ V_rem ∧
        G.edges[origRem i]'h = (V_rem.getD (G_rem.edges[i]'hi).1 0, V_rem.getD (G_rem.edges[i]'hi).2 0) := by
      intro i hi
      have hif : i < (G.edges.filter (fun e => V_rem.contains e.1 && V_rem.contains e.2)).length := by
        simpa [G_rem, FinGraph.inducedSubgraph, List.length_map] using hi
      let ef := (G.edges.filter (fun e => V_rem.contains e.1 && V_rem.contains e.2))[i]'hif
      have hef_mem : ef ∈ G.edges := (List.mem_filter.mp (List.getElem_mem hif)).1
      have hef_V : ef.1 ∈ V_rem ∧ ef.2 ∈ V_rem := by
        have := (List.mem_filter.mp (List.getElem_mem hif)).2; simp at this; exact this
      have hGi : G_rem.edges[i]'hi = (findPosAux V_rem 0 ef.1, findPosAux V_rem 0 ef.2) := by
        simp [G_rem, FinGraph.inducedSubgraph, ef]
      rcases List.getElem_of_mem hef_V.1 with ⟨i1, hi1, hg1⟩
      rcases List.getElem_of_mem hef_V.2 with ⟨i2, hi2, hg2⟩
      have hp1 : findPosAux V_rem 0 ef.1 = i1 := by rw [← hg1]; simpa using findPosAux_get hV_nd 0 i1 hi1
      have hp2 : findPosAux V_rem 0 ef.2 = i2 := by rw [← hg2]; simpa using findPosAux_get hV_nd 0 i2 hi2
      have heq_ef : (V_rem.getD (G_rem.edges[i]'hi).1 0, V_rem.getD (G_rem.edges[i]'hi).2 0) = ef := by
        rw [hGi]; dsimp only; rw [hp1, hp2, getD_eq_getElem V_rem i1 0 hi1, getD_eq_getElem V_rem i2 0 hi2, hg1, hg2]
      rcases findPosPoly_get_mem G.wf_nodup hef_mem with ⟨hfp, hgf⟩
      have ho : origRem i = findPosPoly G.edges 0 ef := by simp only [origRem, hi, dite_true, heq_ef]
      refine ⟨by rw [ho]; exact hfp, ?_, ?_, ?_⟩
      · have : G.edges[origRem i]'(by rw [ho]; exact hfp) = ef := by simp only [ho]; exact hgf
        rw [this]; exact hef_V.1
      · have : G.edges[origRem i]'(by rw [ho]; exact hfp) = ef := by simp only [ho]; exact hgf
        rw [this]; exact hef_V.2
      · rw [heq_ef]; simp only [ho]; exact hgf
    -- Helper: leaf edge of `u ∈ S` has BOTH endpoints OUTSIDE `V_rem`, and leaf edges of distinct `u1 ≠ u2 ∈ S` are vertex-disjoint!
    have hdisj_S : ∀ u1 (h1 : u1 ∈ S), ∀ u2 (h2 : u2 ∈ S), u1 ≠ u2 →
        ∀ (hj1 : edgeOf u1 < G.edges.length) (hj2 : edgeOf u2 < G.edges.length),
          (G.edges[edgeOf u1]'hj1).1 ≠ (G.edges[edgeOf u2]'hj2).1 ∧
          (G.edges[edgeOf u1]'hj1).1 ≠ (G.edges[edgeOf u2]'hj2).2 ∧
          (G.edges[edgeOf u1]'hj1).2 ≠ (G.edges[edgeOf u2]'hj2).1 ∧
          (G.edges[edgeOf u1]'hj1).2 ≠ (G.edges[edgeOf u2]'hj2).2 := by
      intro u1 h1 u2 h2 hne hj1 hj2
      rcases hedge_spec u1 h1 with ⟨_, w1, _, hw1_deg, he1⟩
      rcases hedge_spec u2 h2 with ⟨_, w2, _, hw2_deg, he2⟩
      have hu1_deg := (hS.2 u1 h1).2.1; have hu2_deg := (hS.2 u2 h2).2.1
      have hw1_ne_u2 : w1 ≠ u2 := fun e => by subst e; omega
      have hw2_ne_u1 : w2 ≠ u1 := fun e => by subst e; omega
      have hw1_ne_w2 : w1 ≠ w2 := fun e => by
        subst e
        have hadj1 : G.adj u1 w1 := adj_iff_exists_edge.mpr ⟨edgeOf u1, hj1, he1⟩
        have hadj2 : G.adj u2 w1 := adj_iff_exists_edge.mpr ⟨edgeOf u2, hj2, he2⟩
        exact hne (eq_of_adj_leaf hw1_deg hadj1 hadj2).symm
      rcases he1 with a | a <;> rcases he2 with b | b <;> rw [a, b] <;>
        exact ⟨by first | exact hne | exact hw1_ne_u2 | exact hw2_ne_u1.symm | exact hw1_ne_w2,
               by first | exact hw2_ne_u1.symm | exact hne | exact hw1_ne_w2 | exact hw1_ne_u2,
               by first | exact hw1_ne_u2 | exact hw1_ne_w2 | exact hne | exact hw2_ne_u1.symm,
               by first | exact hw1_ne_w2 | exact hw2_ne_u1.symm | exact hw1_ne_u2 | exact hne⟩
    have hdisj_SR : ∀ u (hu : u ∈ S), ∀ i (hi : i < G_rem.edges.length),
        ∀ (hj1 : edgeOf u < G.edges.length) (hj2 : origRem i < G.edges.length),
          (G.edges[edgeOf u]'hj1).1 ≠ (G.edges[origRem i]'hj2).1 ∧
          (G.edges[edgeOf u]'hj1).1 ≠ (G.edges[origRem i]'hj2).2 ∧
          (G.edges[edgeOf u]'hj1).2 ≠ (G.edges[origRem i]'hj2).1 ∧
          (G.edges[edgeOf u]'hj1).2 ≠ (G.edges[origRem i]'hj2).2 := by
      intro u hu i hi hj1 hj2
      rcases hedge_spec u hu with ⟨_, w, _, hw_deg, he1⟩
      rcases horig_spec i hi with ⟨_, hv1, hv2, _⟩
      have hu_not : u ∉ V_rem := fun hm => ((hV_mem u).mp hm).2.1 hu
      have hw_not : w ∉ V_rem := fun hm => ((hV_mem w).mp hm).2.2 ⟨hw_deg, u, hu, adj_iff_exists_edge.mpr ⟨edgeOf u, hj1, he1⟩⟩
      rcases he1 with a | a <;> rw [a] <;> dsimp only
      · exact ⟨fun e => hu_not (e ▸ hv1), fun e => hu_not (e ▸ hv2), fun e => hw_not (e ▸ hv1), fun e => hw_not (e ▸ hv2)⟩
      · exact ⟨fun e => hw_not (e ▸ hv1), fun e => hw_not (e ▸ hv2), fun e => hu_not (e ▸ hv1), fun e => hu_not (e ▸ hv2)⟩
    let M := S.map edgeOf ++ Mrem.map origRem
    have hM_valid : G.IsMatching M := by
      have hgetD_inj : ∀ a < V_rem.length, ∀ b < V_rem.length, V_rem.getD a 0 = V_rem.getD b 0 → a = b := by
        intro a ha b hb hEq; rw [getD_eq_getElem V_rem a 0 ha, getD_eq_getElem V_rem b 0 hb] at hEq
        exact nodup_getElem_inj hV_nd ha hb hEq
      have hndS : (S.map edgeOf).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, u ∈ S) → (L.map edgeOf).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hsub; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have hba_ne : b ≠ a := fun e => hnd.1 (e ▸ hb)
            have haS := hsub a (List.mem_cons_self ..); have hbS := hsub b (List.mem_cons_of_mem _ hb)
            have hda := hdisj_S b hbS a haS hba_ne (hedge_spec b hbS).1 (hedge_spec a haS).1
            have hEq : G.edges[edgeOf b]'(hedge_spec b hbS).1 = G.edges[edgeOf a]'(hedge_spec a haS).1 := by simp only [hba]
            exact hda.1 (congrArg Prod.fst hEq)
        exact haux S hS.1 (fun _ h => h)
      have hndR : (Mrem.map origRem).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < G_rem.edges.length) → (L.map origRem).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hltL; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
            rcases horig_spec a ha with ⟨hoa, _, _, hga⟩; rcases horig_spec b hb' with ⟨hob, _, _, hgb⟩
            have hp : (V_rem.getD (G_rem.edges[b]'hb').1 0, V_rem.getD (G_rem.edges[b]'hb').2 0) =
                      (V_rem.getD (G_rem.edges[a]'ha).1 0, V_rem.getD (G_rem.edges[a]'ha).2 0) := by
              rw [← hgb, ← hga]; simp only [hba]
            have hwa := G_rem.wf_lt _ (List.getElem_mem ha); have hwb := G_rem.wf_lt _ (List.getElem_mem hb')
            have heq_ab : b = a := nodup_getElem_inj G_rem.wf_nodup hb' ha
              (Prod.ext (hgetD_inj _ hwb.1 _ hwa.1 (congrArg Prod.fst hp)) (hgetD_inj _ hwb.2.1 _ hwa.2.1 (congrArg Prod.snd hp)))
            exact hnd.1 (heq_ab ▸ hb)
        exact haux Mrem hMrem.1 hMrem.2.1
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]; refine ⟨hndS, hndR, fun a ha b hb heq => ?_⟩
        rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
        have hd := hdisj_SR u hu i (hMrem.2.1 i hi) (hedge_spec u hu).1 (horig_spec i (hMrem.2.1 i hi)).1
        have hEq : G.edges[edgeOf u]'(hedge_spec u hu).1 = G.edges[origRem i]'(horig_spec i (hMrem.2.1 i hi)).1 := by simp only [heq]
        exact hd.1 (congrArg Prod.fst hEq)
      · intro j hj; rw [List.mem_append] at hj; rcases hj with hj | hj
        · rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩; exact (hedge_spec u hu).1
        · rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩; exact (horig_spec i (hMrem.2.1 i hi)).1
      · intro j1 hj1 j2 hj2 hne h1 h2; rw [List.mem_append] at hj1 hj2
        rcases hj1 with hj1 | hj1 <;> rcases hj2 with hj2 | hj2
        · rcases List.mem_map.mp hj1 with ⟨u1, hu1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨u2, hu2, rfl⟩
          exact hdisj_S u1 hu1 u2 hu2 (fun e => hne (congrArg edgeOf e)) h1 h2
        · rcases List.mem_map.mp hj1 with ⟨u1, hu1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
          exact hdisj_SR u1 hu1 i2 (hMrem.2.1 i2 hi2) h1 h2
        · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨u2, hu2, rfl⟩
          have hd := hdisj_SR u2 hu2 i1 (hMrem.2.1 i1 hi1) h2 h1
          exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
        · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
          have hi1_lt := hMrem.2.1 i1 hi1; have hi2_lt := hMrem.2.1 i2 hi2
          have hd := hMrem.2.2 i1 hi1 i2 hi2 (fun e => hne (congrArg origRem e)) hi1_lt hi2_lt
          rcases horig_spec i1 hi1_lt with ⟨_, _, _, hg1⟩; rcases horig_spec i2 hi2_lt with ⟨_, _, _, hg2⟩
          have hw1 := G_rem.wf_lt _ (List.getElem_mem hi1_lt); have hw2 := G_rem.wf_lt _ (List.getElem_mem hi2_lt)
          rw [hg1, hg2]; dsimp only
          exact ⟨fun e => hd.1 (hgetD_inj _ hw1.1 _ hw2.1 e), fun e => hd.2.1 (hgetD_inj _ hw1.1 _ hw2.2.1 e),
                 fun e => hd.2.2.1 (hgetD_inj _ hw1.2.1 _ hw2.1 e), fun e => hd.2.2.2 (hgetD_inj _ hw1.2.1 _ hw2.2.1 e)⟩
    have hle := matching_le_nu hM_valid
    simp only [M, List.length_append, List.length_map, hMrem_len] at hle; exact hle
  -- Upper bound `G.nu ≤ S.length + G_rem.nu`: use `exists_leaf_max_matching hS`!
  have hle : G.nu ≤ S.length + G_rem.nu := by
    rcases exists_leaf_max_matching hS with ⟨M, hM, hM_len, hM_S⟩
    -- Partition `M` into edges touching `S` (`|MS| = S.length`) and edges inside `V_rem`!
    let touchesS (j : Nat) : Bool :=
      if hj : j < G.edges.length then S.contains (G.edges[j]'hj).1 || S.contains (G.edges[j]'hj).2 else false
    let MS := M.filter touchesS
    let MR := M.filter (fun j => !touchesS j)
    have hM_split : MS.length + MR.length = M.length := by
      have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
      exact haux M touchesS
    -- Every `j ∈ MS` touches a UNIQUE `u ∈ S` (since `M` matches each `u ∈ S` to a degree-1 leaf `∉ S`!), so `MS.length = S.length`!
    have hMS_len : MS.length = S.length := by
      let getU (j : Nat) : Nat :=
        if hj : j < G.edges.length then
          if S.contains (G.edges[j]'hj).1 then (G.edges[j]'hj).1 else (G.edges[j]'hj).2
        else 0
      -- For every `j ∈ MS`, one endpoint is in `S`, and if `j = j_u` from `hM_S`, the other endpoint has deg 1 so `∉ S`!
      have hMS_iff : ∀ j ∈ MS, ∃ u ∈ S, ∃ (hj : j < G.edges.length), getU j = u ∧ edgeIncident (G.edges[j]'hj) u = true := by
        intro j hjMS
        rcases List.mem_filter.mp hjMS with ⟨hjM, htS⟩
        have hj := hM.2.1 j hjM
        simp only [touchesS, hj, dite_true, Bool.or_eq_true, List.contains_iff_mem] at htS
        by_cases h1 : (G.edges[j]'hj).1 ∈ S
        · exact ⟨(G.edges[j]'hj).1, h1, hj, by simp [getU, hj, h1], by simp [edgeIncident]⟩
        · have h2 : (G.edges[j]'hj).2 ∈ S := htS.resolve_left h1
          exact ⟨(G.edges[j]'hj).2, h2, hj, by simp [getU, hj, h1], by simp [edgeIncident]⟩
      have hmap_nd : (MS.map getU).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j ∈ MS) → (L.map getU).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons j1 r ih =>
            intro hnd hsub; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨j2, hj2, hgueq⟩
            have hj12 : j2 ≠ j1 := fun e => hnd.1 (e ▸ hj2)
            rcases hMS_iff j1 (hsub j1 (List.mem_cons_self ..)) with ⟨u1, _, hj1_lt, hgu1, hinc1⟩
            rcases hMS_iff j2 (hsub j2 (List.mem_cons_of_mem _ hj2)) with ⟨u2, _, hj2_lt, hgu2, hinc2⟩
            have hu_eq : u2 = u1 := by rw [← hgu2, ← hgu1]; exact hgueq
            subst hu_eq
            have hd := hM.2.2 j2 (List.mem_filter.mp (hsub j2 (List.mem_cons_of_mem _ hj2))).1
                             j1 (List.mem_filter.mp (hsub j1 (List.mem_cons_self ..))).1 hj12 hj2_lt hj1_lt
            rw [edgeIncident_iff] at hinc1 hinc2
            rcases hinc2 with a | a <;> rcases hinc1 with b | b
            · exact hd.1 (a.trans b.symm)
            · exact hd.2.1 (a.trans b.symm)
            · exact hd.2.2.1 (a.trans b.symm)
            · exact hd.2.2.2 (a.trans b.symm)
        exact haux MS (nodup_filter _ hM.1) (fun _ h => h)
      have hiff : ∀ u, u ∈ MS.map getU ↔ u ∈ S := by
        intro u; rw [List.mem_map]
        constructor
        · rintro ⟨j, hjMS, rfl⟩; rcases hMS_iff j hjMS with ⟨u', hu'S, _, hgu, _⟩; exact hgu ▸ hu'S
        · intro huS
          rcases hM_S u huS with ⟨j, hjM, hj, w, _, hw_deg, he⟩
          have hw_not_S : w ∉ S := fun hm => by have := (hS.2 w hm).2.1; omega
          have hjMS : j ∈ MS := List.mem_filter.mpr ⟨hjM, by
            simp only [touchesS, hj, dite_true, Bool.or_eq_true, List.contains_iff_mem]
            rcases he with h' | h' <;> rw [h'] <;> simp [huS]⟩
          refine ⟨j, hjMS, ?_⟩
          simp only [getU, hj, dite_true]
          rcases he with h' | h' <;> rw [h'] <;> simp [huS, hw_not_S]
      have hlen := nodup_length_eq hmap_nd hS.1 hiff
      simpa [List.length_map] using hlen
    -- Every `j ∈ MR` has BOTH endpoints in `V_rem`!
    have hMR_Vrem : ∀ j ∈ MR, ∃ (hj : j < G.edges.length), (G.edges[j]'hj).1 ∈ V_rem ∧ (G.edges[j]'hj).2 ∈ V_rem := by
      intro j hjMR
      rcases List.mem_filter.mp hjMR with ⟨hjM, hntS⟩
      have hj := hM.2.1 j hjM
      have hwf := G.wf_lt _ (List.getElem_mem hj)
      have hnotS1 : (G.edges[j]'hj).1 ∉ S := fun hm => by
        simp only [touchesS, hj, dite_true, Bool.not_eq_true'] at hntS
        rw [List.contains_iff_mem.mpr hm] at hntS; cases hntS
      have hnotS2 : (G.edges[j]'hj).2 ∉ S := fun hm => by
        simp only [touchesS, hj, dite_true, Bool.not_eq_true'] at hntS
        rw [List.contains_iff_mem.mpr hm] at hntS; simp at hntS
      refine ⟨hj, (hV_mem _).mpr ⟨hwf.1, hnotS1, ?_⟩, (hV_mem _).mpr ⟨hwf.2.1, hnotS2, ?_⟩⟩
      · rintro ⟨hd1, u, huS, hu1⟩
        have heq := eq_of_adj_leaf hd1 hu1 (adj_symm (Or.inl (List.getElem_mem hj)))
        exact hnotS2 (heq ▸ huS)
      · rintro ⟨hd1, u, huS, hu2⟩
        have heq := eq_of_adj_leaf hd1 hu2 (Or.inl (List.getElem_mem hj))
        exact hnotS1 (heq ▸ huS)
    -- Map `MR` into a matching of `G_rem`!
    let mapR (j : Nat) : Nat :=
      if hj : j < G.edges.length then
        findPosPoly G_rem.edges 0 (findPosAux V_rem 0 (G.edges[j]'hj).1, findPosAux V_rem 0 (G.edges[j]'hj).2)
      else 0
    have hfind_inj : ∀ a ∈ V_rem, ∀ b ∈ V_rem, findPosAux V_rem 0 a = findPosAux V_rem 0 b → a = b := by
      intro a ha b hb hfp
      rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩; rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
      have h1 := findPosAux_get hV_nd 0 ia hia; have h2 := findPosAux_get hV_nd 0 ib hib
      have : ia = ib := by omega
      congr 1
    have hprojR : ∀ j ∈ MR, ∃ (hj : j < G.edges.length) (hm : mapR j < G_rem.edges.length),
        (G.edges[j]'hj).1 ∈ V_rem ∧ (G.edges[j]'hj).2 ∈ V_rem ∧
        G_rem.edges[mapR j]'hm = (findPosAux V_rem 0 (G.edges[j]'hj).1, findPosAux V_rem 0 (G.edges[j]'hj).2) := by
      intro j hjMR
      rcases hMR_Vrem j hjMR with ⟨hj, hv1, hv2⟩
      have hmem : (findPosAux V_rem 0 (G.edges[j]'hj).1, findPosAux V_rem 0 (G.edges[j]'hj).2) ∈ G_rem.edges := by
        simp only [G_rem, FinGraph.inducedSubgraph, List.mem_map, List.mem_filter]
        exact ⟨G.edges[j]'hj, ⟨List.getElem_mem hj, by simp [hv1, hv2]⟩, rfl⟩
      rcases findPosPoly_get_mem G_rem.wf_nodup hmem with ⟨hfp, hgf⟩
      have hmR : mapR j = findPosPoly G_rem.edges 0 (findPosAux V_rem 0 (G.edges[j]'hj).1, findPosAux V_rem 0 (G.edges[j]'hj).2) := by
        simp [mapR, hj]
      exact ⟨hj, by rw [hmR]; exact hfp, hv1, hv2, by simp only [hmR]; exact hgf⟩
    have hMR_match : G_rem.IsMatching (MR.map mapR) := by
      have hinj : ∀ j1 ∈ MR, ∀ j2 ∈ MR, mapR j1 = mapR j2 → j1 = j2 := by
        intro j1 h1 j2 h2 heq
        rcases hprojR j1 h1 with ⟨hj1, _, ha1, ha2, hg1⟩; rcases hprojR j2 h2 with ⟨hj2, _, hb1, hb2, hg2⟩
        have hp : (findPosAux V_rem 0 (G.edges[j1]'hj1).1, findPosAux V_rem 0 (G.edges[j1]'hj1).2) =
                  (findPosAux V_rem 0 (G.edges[j2]'hj2).1, findPosAux V_rem 0 (G.edges[j2]'hj2).2) := by
          rw [← hg1, ← hg2]; congr 1
        exact nodup_getElem_inj G.wf_nodup hj1 hj2
          (Prod.ext (hfind_inj _ ha1 _ hb1 (congrArg Prod.fst hp)) (hfind_inj _ ha2 _ hb2 (congrArg Prod.snd hp)))
      refine ⟨?_, fun k hk => by rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩; exact (hprojR j hj).2.1, ?_⟩
      · have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j ∈ MR) → (L.map mapR).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hsub; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            exact hnd.1 ((hinj b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba) ▸ hb)
        exact haux MR (nodup_filter _ hM.1) (fun _ h => h)
      · intro k1 hk1 k2 hk2 hne h1 h2
        rcases List.mem_map.mp hk1 with ⟨j1, hj1F, rfl⟩; rcases List.mem_map.mp hk2 with ⟨j2, hj2F, rfl⟩
        rcases hprojR j1 hj1F with ⟨hj1, _, ha1, ha2, hg1⟩; rcases hprojR j2 hj2F with ⟨hj2, _, hb1, hb2, hg2⟩
        have hd := hM.2.2 j1 (List.mem_filter.mp hj1F).1 j2 (List.mem_filter.mp hj2F).1 (fun e => hne (congrArg mapR e)) hj1 hj2
        rw [hg1, hg2]; dsimp only
        exact ⟨fun e => hd.1 (hfind_inj _ ha1 _ hb1 e), fun e => hd.2.1 (hfind_inj _ ha1 _ hb2 e),
               fun e => hd.2.2.1 (hfind_inj _ ha2 _ hb1 e), fun e => hd.2.2.2 (hfind_inj _ ha2 _ hb2 e)⟩
    have hMR_le := matching_le_nu hMR_match
    simp only [List.length_map] at hMR_le; omega
  change G.nu = S.length + G_rem.nu; omega

/-! ## Section 4: Unique Simple Path in a Forest & Unicyclic Hairy-Cycle Dichotomy -/

/-- In any forest `T`, between any two vertices `a, b` there is AT MOST ONE simple path! -/
theorem forest_unique_simplePath {T : FinGraph} (hf : IsForest T) :
    ∀ {p1 p2 : List Nat} {a b : Nat},
      IsSimplePath T p1 → IsSimplePath T p2 →
      p1.head? = some a → p1.getLast? = some b →
      p2.head? = some a → p2.getLast? = some b →
      p1 = p2 := by
  -- Strong induction on `p1.length`!
  have haux : ∀ n (p1 p2 : List Nat) (a b : Nat), p1.length ≤ n →
      IsSimplePath T p1 → IsSimplePath T p2 →
      p1.head? = some a → p1.getLast? = some b →
      p2.head? = some a → p2.getLast? = some b → p1 = p2 := by
    intro n; induction n with
    | zero => intro p1 _ a _ hlen _ _ hh; cases p1 with | nil => simp at hh | cons _ _ => simp at hlen
    | succ n ih =>
      intro p1 p2 a b hlen hsp1 hsp2 hh1 hl1 hh2 hl2
      cases p1 with
      | nil => simp at hh1
      | cons x1 r1 =>
        cases p2 with
        | nil => simp at hh2
        | cons x2 r2 =>
          simp at hh1 hh2; subst x1; subst x2
          cases r1 with
          | nil =>
            simp at hl1; subst hl1
            cases r2 with
            | nil => rfl
            | cons y2 t2 =>
              have ha_mem : a ∈ y2 :: t2 := List.mem_of_getLast? (by simpa using hl2)
              exact ((List.nodup_cons.mp hsp2.1).1 ha_mem).elim
          | cons y1 t1 =>
            cases r2 with
            | nil =>
              simp at hl2; subst hl2
              have ha_mem : a ∈ y1 :: t1 := List.mem_of_getLast? (by simpa using hl1)
              exact ((List.nodup_cons.mp hsp1.1).1 ha_mem).elim
            | cons y2 t2 =>
              by_cases hy : y1 = y2
              · subst hy
                have hr_eq := ih (y1 :: t1) (y1 :: t2) y1 b (by simp at hlen ⊢; omega)
                  ⟨(List.nodup_cons.mp hsp1.1).2, fun v hv => hsp1.2.1 v (List.mem_cons_of_mem _ hv), hsp1.2.2.2⟩
                  ⟨(List.nodup_cons.mp hsp2.1).2, fun v hv => hsp2.2.1 v (List.mem_cons_of_mem _ hv), hsp2.2.2.2⟩
                  rfl (by simpa using hl1) rfl (by simpa using hl2)
                exact congrArg (a :: ·) hr_eq
              · -- `y1 ≠ y2`! Find the FIRST vertex `z` in `y1 :: t1` that also appears in `y2 :: t2`!
                exfalso
                have hb_in1 : b ∈ y1 :: t1 := List.mem_of_getLast? (by simpa using hl1)
                have hb_in2 : b ∈ y2 :: t2 := List.mem_of_getLast? (by simpa using hl2)
                have hex_first : ∀ L : List Nat, (∃ z ∈ L, z ∈ y2 :: t2) →
                    ∃ pre z suf, L = pre ++ z :: suf ∧ z ∈ y2 :: t2 ∧ ∀ w ∈ pre, w ∉ y2 :: t2 := by
                  intro L; induction L with
                  | nil => intro ⟨_, hm, _⟩; simp at hm
                  | cons c rest ihL =>
                    intro hex
                    by_cases hc : c ∈ y2 :: t2
                    · exact ⟨[], c, rest, rfl, hc, fun _ h => by simp at h⟩
                    · rcases hex with ⟨z, hzm, hz2⟩
                      rw [List.mem_cons] at hzm
                      rcases hzm with rfl | hzr
                      · exact (hc hz2).elim
                      · rcases ihL ⟨z, hzr, hz2⟩ with ⟨pre, z', suf, hEq, hz'2, hdisj⟩
                        exact ⟨c :: pre, z', suf, by rw [hEq]; rfl, hz'2, fun w hw => by
                          rw [List.mem_cons] at hw; rcases hw with rfl | hwp; exact hc; exact hdisj w hwp⟩
                rcases hex_first (y1 :: t1) ⟨b, hb_in1, hb_in2⟩ with ⟨pre1, z, suf1, hEq1, hz2, hdisj1⟩
                rcases List.append_of_mem hz2 with ⟨pre2, suf2, hEq2⟩
                let seg1 := a :: (pre1 ++ [z])
                let cyc := seg1 ++ pre2.reverse
                have hseg1_sub : a :: (y1 :: t1) = seg1 ++ suf1 := by
                  rw [hEq1]; simp [seg1, List.append_assoc]
                have hseg1_nd : seg1.Nodup := by
                  rw [hseg1_sub] at hsp1; exact (List.nodup_append.mp hsp1.1).1
                have hseg1_walk : IsWalk T seg1 := by
                  rw [hseg1_sub] at hsp1; exact isWalk_append_left hsp1.2.2
                have hseg1_lt : ∀ v ∈ seg1, v < T.n := fun v hv => hsp1.2.1 v (by rw [hseg1_sub]; exact List.mem_append_left _ hv)
                have hseg2_sub : a :: (y2 :: t2) = (a :: pre2 ++ [z]) ++ suf2 := by
                  rw [hEq2]; simp [List.append_assoc]
                have hpre2z_nd : (pre2 ++ [z]).Nodup := by
                  have h1 : (a :: (pre2 ++ [z])).Nodup := by
                    rw [hseg2_sub] at hsp2; exact (List.nodup_append.mp hsp2.1).1
                  exact (List.nodup_cons.mp h1).2
                have hpre2_nd : pre2.Nodup := (List.nodup_append.mp hpre2z_nd).1
                have ha_not_pre2 : a ∉ pre2 := fun hm =>
                  (List.nodup_cons.mp hsp2.1).1 (by rw [hEq2]; exact List.mem_append_left _ hm)
                have hz_not_pre2 : z ∉ pre2 := fun hm =>
                  (List.nodup_append.mp hpre2z_nd).2.2 z hm z (List.mem_cons_self ..) rfl
                have hcyc_nd : cyc.Nodup := by
                  rw [List.nodup_append]
                  refine ⟨hseg1_nd, nodup_reverse hpre2_nd, fun v hv1 w hw2 hvw => ?_⟩
                  subst hvw; rw [List.mem_reverse] at hw2
                  simp only [seg1, List.mem_cons, List.mem_append] at hv1
                  rcases hv1 with rfl | hvp | hzs
                  · exact ha_not_pre2 hw2
                  · exact hdisj1 v hvp (by rw [hEq2]; exact List.mem_append_left _ hw2)
                  · simp at hzs; subst hzs; exact hz_not_pre2 hw2
                have hcyc_lt : ∀ v ∈ cyc, v < T.n := fun v hv => by
                  rw [List.mem_append, List.mem_reverse] at hv
                  rcases hv with h | h; exact hseg1_lt v h
                  exact hsp2.2.1 v (List.mem_cons_of_mem _ (by rw [hEq2]; exact List.mem_append_left _ h))
                have hcyc_len3 : 3 ≤ cyc.length := by
                  simp only [cyc, seg1, List.length_append, List.length_cons, List.length_nil, List.length_reverse]
                  by_cases hp1 : pre1 = []
                  · subst hp1; simp at hEq1; have hzy1 : z = y1 := hEq1.1.symm
                    cases hp2 : pre2 with
                    | nil => rw [hp2] at hEq2; simp at hEq2; exact (hy (hzy1.symm.trans hEq2.1.symm)).elim
                    | cons _ _ => simp; omega
                  · cases pre1 with | nil => exact (hp1 rfl).elim | cons _ _ => simp; omega
                -- Walk and closing edge of `cyc`!
                have hpre2z_walk : IsWalk T (pre2 ++ [z]) := by
                  have h1 : IsWalk T (a :: (pre2 ++ [z])) := by
                    rw [hseg2_sub] at hsp2; exact isWalk_append_left hsp2.2.2
                  cases h2 : pre2 ++ [z] with
                  | nil => trivial
                  | cons _ _ => rw [h2] at h1; exact h1.2
                have hrev_walk : IsWalk T (z :: pre2.reverse) := by
                  have := isWalk_reverse hpre2z_walk
                  simpa [List.reverse_append] using this
                have hseg1_last : seg1.getLast? = some z := by
                  change (a :: (pre1 ++ [z])).getLast? = some z
                  rw [← List.cons_append, list_getLast?_append_singleton]
                have hcyc_walk : IsWalk T cyc := by
                  have := isWalk_concat_overlap hseg1_walk hrev_walk hseg1_last rfl
                  simpa [cyc] using this
                have hlast_y2 : cyc.getLast? = some y2 := by
                  cases hp2 : pre2 with
                  | nil =>
                    rw [hp2] at hEq2; simp at hEq2
                    change (seg1 ++ pre2.reverse).getLast? = some y2
                    rw [hp2]; simp only [List.reverse_nil, List.append_nil]; rw [hseg1_last, hEq2.1]
                  | cons c rest =>
                    rw [hp2] at hEq2; simp at hEq2
                    have hne : (c :: rest).reverse ≠ [] := by simp
                    change (seg1 ++ pre2.reverse).getLast? = some y2
                    rw [hp2, list_getLast?_append_of_ne_nil _ _ hne, List.reverse_cons, list_getLast?_append_singleton, hEq2.1]
                exact hf ⟨a, y2, cyc, hcyc_len3, ⟨hcyc_nd, hcyc_lt, hcyc_walk⟩, rfl, hlast_y2, adj_symm hsp2.2.2.1⟩
  intro p1 p2 a b
  exact haux p1.length p1 p2 a b (Nat.le_refl _)

/-- **Hairy Cycle Specification** on a connected component `V_comp` of `G` with cycle `cyc`. -/
def IsHairyCycle (G : FinGraph) (V_comp cyc : List Nat) : Prop :=
  3 ≤ cyc.length ∧
  cyc.Nodup ∧
  (∀ v ∈ cyc, v ∈ V_comp) ∧
  (∀ (i : Nat) (hi : i < cyc.length),
    G.adj (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))) ∧
  (∀ (i : Nat) (hi : i < cyc.length) (j : Nat) (hj : j < cyc.length),
    G.adj (cyc[i]'hi) (cyc[j]'hj) →
      j = (i + 1) % cyc.length ∨ i = (j + 1) % cyc.length) ∧
  (∀ w ∈ V_comp, w ∉ cyc → G.deg w = 1 ∧ ∃ v ∈ cyc, G.adj v w)

/-- **Unicyclic Structure Dichotomy (`pseudoforest_structure_dichotomy`):**
    For EVERY `IsPseudoforest G` (`1 ≤ G.n`, `1 ≤ cycleCount G`):
    1. EITHER `∃ u < G.n`, `compVerts G u` has `IsForest (compGraph G u)` (a tree component);
    2. OR there exists a non-cycle star-peeling witness `(p, u)` with `G0` having `cycleCount G0 = cycleCount G` and `G0.n < G.n`;
    3. OR for EVERY `u < G.n`, `∃ cyc`, `IsHairyCycle G (compVerts G u) cyc`! -/
theorem pseudoforest_structure_dichotomy {G : FinGraph} (hp : IsPseudoforest G) (_hn : 1 ≤ G.n) :
    (∃ u < G.n, IsForest (compGraph G u)) ∨
    (∃ p u : Nat, p < G.n ∧ u < G.n ∧ p ≠ u ∧ G.adj p u ∧
      1 ≤ ((G.neighbors u).erase p).length ∧
      (∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w)) ∨
    (∀ u < G.n, ∃ cyc : List Nat, IsHairyCycle G (compVerts G u) cyc) := by
  by_cases htree : ∃ u < G.n, IsForest (compGraph G u)
  · exact Or.inl htree
  · by_cases hstar : ∃ p u : Nat, p < G.n ∧ u < G.n ∧ p ≠ u ∧ G.adj p u ∧
        1 ≤ ((G.neighbors u).erase p).length ∧
        (∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w)
    · exact Or.inr (Or.inl hstar)
    · right; right
      intro u0 hu0
      let Vc := compVerts G u0
      let C := compGraph G u0
      have hnot_for : ¬ IsForest C := fun hf => htree ⟨u0, hu0, hf⟩
      have hC_e_le : C.edges.length ≤ C.n := hp u0 hu0
      have hC_nc : numComponents C = 1 := compGraph_numComponents hu0
      have hC_e_ge : C.n ≤ C.edges.length + 1 := by
        have := n_le_edges_add_numComponents C; rw [hC_nc] at this; exact this
      have hC_cc_pos : 1 ≤ cycleCount C := by
        have h0 : cycleCount C ≠ 0 := fun h => hnot_for ((cycleCount_eq_zero_iff_isForest C).mp h)
        omega
      have hC_e_eq : C.edges.length = C.n := by unfold cycleCount at hC_cc_pos; omega
      -- Extract a simple cycle `cycC` in `C`, then lift to `cyc` in `G`!
      have hhas_cyc : HasCycle C := Classical.byContradiction (fun hn' => hnot_for hn')
      rcases hhas_cyc with ⟨aC, bC, cycC, hlen3C, hspC, hhC, hlC, hadjC⟩
      let cyc := cycC.map (fun i => Vc.getD i 0)
      have hcyc_len : cyc.length = cycC.length := List.length_map _
      have hcyc_len3 : 3 ≤ cyc.length := by omega
      have hcyc_get : ∀ i (hi : i < cyc.length),
          ∃ (hCi : cycC[i]'(by omega) < Vc.length), cyc[i]'hi = Vc[cycC[i]'(by omega)]'hCi := fun i hi => by
        have hiC : i < cycC.length := by omega
        have hlt := hspC.2.1 _ (List.getElem_mem hiC)
        refine ⟨hlt, ?_⟩
        simp only [cyc, List.getElem_map]
        exact getD_eq_getElem Vc _ 0 hlt
      have hcyc_nd : cyc.Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < Vc.length) → (L.map (fun i => Vc.getD i 0)).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hltL; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
            rw [getD_eq_getElem Vc b 0 hb', getD_eq_getElem Vc a 0 ha] at hba
            exact hnd.1 ((nodup_getElem_inj (compVerts_nodup G u0) hb' ha hba) ▸ hb)
        exact haux cycC hspC.1 hspC.2.1
      have hcyc_in_Vc : ∀ v ∈ cyc, v ∈ Vc := fun v hv => by
        rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
        rcases hcyc_get i hi with ⟨hCi, hge⟩; rw [hge]; exact List.getElem_mem hCi
      have hwalk_idx : ∀ {H : FinGraph} {q : List Nat}, IsWalk H q →
          ∀ i (hi : i + 1 < q.length), H.adj (q[i]'(by omega)) (q[i + 1]'hi) := by
        intro H q; induction q with
        | nil => intro _ _ hi; simp at hi
        | cons a r ih =>
          intro hw i hi; cases r with
          | nil => simp at hi
          | cons b t => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simp at hi ⊢; omega)
      have hcycC_adj : ∀ i (hi : i < cycC.length),
          C.adj (cycC[i]'hi) (cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega))) := by
        intro i hi
        by_cases hlast : i + 1 < cycC.length
        · have hmod : (i + 1) % cycC.length = i + 1 := Nat.mod_eq_of_lt hlast
          have heq : cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega)) = cycC[i + 1]'hlast := by congr 1
          rw [heq]; exact hwalk_idx hspC.2.2 i hlast
        · have hi_eq : i = cycC.length - 1 := by omega
          have hmod : (i + 1) % cycC.length = 0 := by rw [show i + 1 = cycC.length by omega, Nat.mod_self]
          have h0_eq : cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega)) = aC := by
            have h0' : cycC[0]? = some aC := by simpa [List.head?_eq_getElem?] using hhC
            rw [List.getElem?_eq_getElem (by omega)] at h0'
            have : cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega)) = cycC[0]'(by omega) := by congr 1
            rw [this]; exact Option.some.inj h0'
          have hl_eq : cycC[i]'hi = bC := by
            have := @List.getLast?_eq_getElem? _ cycC
            rw [hlC, List.getElem?_eq_getElem (by omega)] at this
            have h1 : cycC[i]'hi = cycC[cycC.length - 1]'(by omega) := by congr 1
            rw [h1]; exact (Option.some.inj this).symm
          rw [h0_eq, hl_eq]; exact hadjC
      have hcyc_adj : ∀ i (hi : i < cyc.length),
          G.adj (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
        intro i hi
        have hiC : i < cycC.length := by omega
        have hnC : (i + 1) % cyc.length < cycC.length := by rw [hcyc_len]; exact Nat.mod_lt _ (by omega)
        rcases hcyc_get i hi with ⟨h1, hg1⟩
        rcases hcyc_get ((i + 1) % cyc.length) (Nat.mod_lt _ (by omega)) with ⟨h2, hg2⟩
        rw [hg1, hg2]
        have hadj := hcycC_adj i hiC
        have hmod_eq : (i + 1) % cyc.length = (i + 1) % cycC.length := by rw [hcyc_len]
        have h2' : cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega)) < Vc.length := by
          simp only [← hmod_eq]; exact h2
        have heqV : Vc[cycC[(i + 1) % cyc.length]'hnC]'h2 =
                    Vc[cycC[(i + 1) % cycC.length]'(Nat.mod_lt _ (by omega))]'h2' := by
          simp only [hmod_eq]
        rw [heqV]
        exact (inducedSubgraph_adj h1 h2').mp hadj
      -- Delete edge `e0` between `cycC[0]` and `cycC[cycC.length - 1]` from `C`: the result `T` is a TREE!
      rcases adj_iff_exists_edge.mp hadjC with ⟨j0, hj0, he0⟩
      let T := C.deleteEdge j0
      have hT_reach_ab : Reachable T (C.edges[j0]'hj0).1 (C.edges[j0]'hj0).2 := by
        -- `cycC` is a walk in `T` from `aC` to `bC`!
        have hwalkT : IsWalk T cycC := by
          have hno_ab : ∀ k (hk : k + 1 < cycC.length),
              (cycC[k]'(by omega), cycC[k + 1]'hk) ≠ C.edges[j0]'hj0 ∧
              (cycC[k + 1]'hk, cycC[k]'(by omega)) ≠ C.edges[j0]'hj0 := by
            intro k hk
            have ha0 : cycC[0]'(by omega) = aC := by
              have h0' : cycC[0]? = some aC := by simpa [List.head?_eq_getElem?] using hhC
              rw [List.getElem?_eq_getElem (by omega)] at h0'; exact Option.some.inj h0'
            have hbl : cycC[cycC.length - 1]'(by omega) = bC := by
              have := @List.getLast?_eq_getElem? _ cycC
              rw [hlC, List.getElem?_eq_getElem (by omega)] at this; exact (Option.some.inj this).symm
            constructor <;> intro hEq <;> rcases he0 with h' | h' <;> rw [h'] at hEq
            · have h1 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.fst hEq).trans hbl.symm)
              have h2 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.snd hEq).trans ha0.symm); omega
            · have h1 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.fst hEq).trans ha0.symm)
              have h2 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.snd hEq).trans hbl.symm); omega
            · have h1 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.fst hEq).trans hbl.symm)
              have h2 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.snd hEq).trans ha0.symm); omega
            · have h1 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.fst hEq).trans ha0.symm)
              have h2 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.snd hEq).trans hbl.symm); omega
          have hfrom : ∀ q : List Nat, (∀ k (hk : k + 1 < q.length), T.adj (q[k]'(by omega)) (q[k + 1]'hk)) → IsWalk T q := by
            intro q; induction q with
            | nil => intro _; trivial
            | cons a r ih => intro h; cases r with | nil => trivial | cons b t =>
              exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩
          apply hfrom cycC; intro k hk
          exact (deleteEdge_adj_iff hj0 _ _).mpr ⟨hwalk_idx hspC.2.2 k hk, Ne.symm (hno_ab k hk).1, Ne.symm (hno_ab k hk).2⟩
        have hr_ab : Reachable T aC bC :=
          ⟨hspC.2.1 aC (List.mem_of_head? hhC), hspC.2.1 bC (List.mem_of_getLast? hlC), cycC, hwalkT, hspC.2.1, hhC, hlC⟩
        rcases he0 with h' | h' <;> rw [h']
        · exact reachable_symm hr_ab
        · exact hr_ab
      have hT_nc_iff := (numComponents_deleteEdge C hj0).1 hT_reach_ab
      have hT_for : IsForest T := by
        apply (cycleCount_eq_zero_iff_isForest T).mp
        have heT : T.edges.length + 1 = C.edges.length := removeAt_length C.edges j0 hj0
        have hTn : T.n = C.n := rfl
        unfold cycleCount; rw [hT_nc_iff.2, hC_nc]; omega
      -- Helper: any two vertices `i < j < cycC.length` are connected inside `cycC` by the slice `(cycC.drop i).take (j - i + 1)` in `T`!
      have hcycC_subpath : ∀ i j (hi : i < cycC.length) (hj : j < cycC.length), i ≤ j →
          ∃ q : List Nat, IsSimplePath T q ∧ q.head? = some (cycC[i]'hi) ∧ q.getLast? = some (cycC[j]'hj) ∧
            q.length = j - i + 1 ∧ (∀ x ∈ q, x ∈ cycC) := by
        -- Prove by induction on `j - i`!
        intro i j hi hj hij
        have hwalkT_idx : ∀ k (hk : k + 1 < cycC.length), T.adj (cycC[k]'(by omega)) (cycC[k + 1]'hk) := by
          have ha0 : cycC[0]'(by omega) = aC := by
            have h0' : cycC[0]? = some aC := by simpa [List.head?_eq_getElem?] using hhC
            rw [List.getElem?_eq_getElem (by omega)] at h0'; exact Option.some.inj h0'
          have hbl : cycC[cycC.length - 1]'(by omega) = bC := by
            have := @List.getLast?_eq_getElem? _ cycC
            rw [hlC, List.getElem?_eq_getElem (by omega)] at this; exact (Option.some.inj this).symm
          intro k hk
          apply (deleteEdge_adj_iff hj0 _ _).mpr
          refine ⟨hwalk_idx hspC.2.2 k hk, ?_, ?_⟩
          · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
            · have h1 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hbl.symm)
              have h2 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans ha0.symm); omega
            · have h1 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans ha0.symm)
              have h2 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans hbl.symm); omega
          · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
            · have h1 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans hbl.symm)
              have h2 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans ha0.symm); omega
            · have h1 := nodup_getElem_inj hspC.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans ha0.symm)
              have h2 := nodup_getElem_inj hspC.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hbl.symm); omega
        have hbuild : ∀ d (hi : i < cycC.length) (hd : i + d < cycC.length),
            ∃ q : List Nat, IsSimplePath T q ∧ q.head? = some (cycC[i]'hi) ∧ q.getLast? = some (cycC[i + d]'hd) ∧
              q.length = d + 1 ∧ (∀ x ∈ q, ∃ k, i ≤ k ∧ k ≤ i + d ∧ ∃ hk, x = cycC[k]'hk) := by
          intro d; induction d with
          | zero =>
            intro hi hd
            exact ⟨[cycC[i]'hi], ⟨by simp, fun x hx => by simp at hx; subst hx; exact hspC.2.1 _ (List.getElem_mem hi), trivial⟩,
                   rfl, rfl, rfl, fun x hx => by simp at hx; exact ⟨i, Nat.le_refl _, by omega, hi, hx⟩⟩
          | succ d' ih =>
            intro hi hd
            rcases ih hi (by omega) with ⟨q, hspq, hqh, hql, hqlen, hqsub⟩
            have hnot_in : cycC[i + d' + 1]'hd ∉ q := by
              intro hm; rcases hqsub _ hm with ⟨k, hk1, hk2, hk, heq⟩
              have := nodup_getElem_inj hspC.1 hd hk heq; omega
            refine ⟨q ++ [cycC[i + d' + 1]'hd], ⟨?_, ?_, isWalk_snoc hspq.2.2 hql (hwalkT_idx (i + d') hd)⟩,
                    ?_, list_getLast?_append_singleton _ _, by simp [hqlen], fun x hx => ?_⟩
            · rw [List.nodup_append]; refine ⟨hspq.1, by simp, fun a ha b hb heq => ?_⟩
              simp at hb; subst hb; subst heq; exact hnot_in ha
            · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | rfl; exact hspq.2.1 x h; exact hspC.2.1 _ (List.getElem_mem hd)
            · cases q with | nil => simp at hqh | cons _ _ => simpa using hqh
            · rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | rfl
              · rcases hqsub x h with ⟨k, hk1, hk2, hk, heq⟩; exact ⟨k, hk1, by omega, hk, heq⟩
              · exact ⟨i + d' + 1, by omega, Nat.le_refl _, hd, rfl⟩
        rcases hbuild (j - i) hi (by omega) with ⟨q, hspq, hqh, hql, hqlen, hqsub⟩
        have heq_j : cycC[i + (j - i)]'(by omega) = cycC[j]'hj := by congr 1; omega
        rw [heq_j] at hql
        exact ⟨q, hspq, hqh, hql, hqlen, fun x hx => by rcases hqsub x hx with ⟨k, _, _, hk, rfl⟩; exact List.getElem_mem hk⟩
      -- 1) No chords in `cyc`!
      have hno_chords : ∀ (i : Nat) (hi : i < cyc.length) (j : Nat) (hj : j < cyc.length),
          G.adj (cyc[i]'hi) (cyc[j]'hj) → j = (i + 1) % cyc.length ∨ i = (j + 1) % cyc.length := by
        intro i hi j hj hadj_ij
        have hiC : i < cycC.length := by omega
        have hjC : j < cycC.length := by omega
        rcases hcyc_get i hi with ⟨h1, hg1⟩; rcases hcyc_get j hj with ⟨h2, hg2⟩
        rw [hg1, hg2] at hadj_ij
        have hadjC_ij : C.adj (cycC[i]'hiC) (cycC[j]'hjC) := (inducedSubgraph_adj h1 h2).mpr hadj_ij
        have hij_ne : i ≠ j := fun e => by subst e; exact adj_ne hadjC_ij rfl
        apply Classical.byContradiction; intro hnot
        have hnot1 : j ≠ (i + 1) % cyc.length := fun e => hnot (Or.inl e)
        have hnot2 : i ≠ (j + 1) % cyc.length := fun e => hnot (Or.inr e)
        -- WLOG `i < j` (by symmetry of `C.adj`)!
        have hwlog : ∀ a b (ha : a < cycC.length) (hb : b < cycC.length),
            a < b → C.adj (cycC[a]'ha) (cycC[b]'hb) →
            b ≠ (a + 1) % cyc.length → a ≠ (b + 1) % cyc.length → False := by
          intro a b ha hb hab hadj_ab hb1 ha1
          have hnot_ab0 : ¬ (a = 0 ∧ b = cycC.length - 1) := by
            rintro ⟨rfl, rfl⟩; apply ha1
            rw [show cycC.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
          have hnot_succ : b ≠ a + 1 := by
            intro e; subst e; apply hb1; rw [Nat.mod_eq_of_lt (by omega)]
          have hadjT_ab : T.adj (cycC[a]'ha) (cycC[b]'hb) := by
            have ha0 : cycC[0]'(by omega) = aC := by
              have h0' : cycC[0]? = some aC := by simpa [List.head?_eq_getElem?] using hhC
              rw [List.getElem?_eq_getElem (by omega)] at h0'; exact Option.some.inj h0'
            have hbl : cycC[cycC.length - 1]'(by omega) = bC := by
              have := @List.getLast?_eq_getElem? _ cycC
              rw [hlC, List.getElem?_eq_getElem (by omega)] at this; exact (Option.some.inj this).symm
            apply (deleteEdge_adj_iff hj0 _ _).mpr
            refine ⟨hadj_ab, ?_, ?_⟩
            · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
              · have h1' := nodup_getElem_inj hspC.1 ha (by omega) ((congrArg Prod.fst hEq).symm.trans hbl.symm)
                have h2' := nodup_getElem_inj hspC.1 hb (by omega) ((congrArg Prod.snd hEq).symm.trans ha0.symm); omega
              · have h1' := nodup_getElem_inj hspC.1 ha (by omega) ((congrArg Prod.fst hEq).symm.trans ha0.symm)
                have h2' := nodup_getElem_inj hspC.1 hb (by omega) ((congrArg Prod.snd hEq).symm.trans hbl.symm)
                exact hnot_ab0 ⟨h1', h2'⟩
            · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
              · have h1' := nodup_getElem_inj hspC.1 hb (by omega) ((congrArg Prod.fst hEq).symm.trans hbl.symm)
                have h2' := nodup_getElem_inj hspC.1 ha (by omega) ((congrArg Prod.snd hEq).symm.trans ha0.symm)
                exact hnot_ab0 ⟨h2', h1'⟩
              · have h1' := nodup_getElem_inj hspC.1 hb (by omega) ((congrArg Prod.fst hEq).symm.trans ha0.symm)
                have h2' := nodup_getElem_inj hspC.1 ha (by omega) ((congrArg Prod.snd hEq).symm.trans hbl.symm); omega
          rcases hcycC_subpath a b ha hb (by omega) with ⟨q, hspq, hqh, hql, hqlen, _⟩
          -- `q` has length `b - a + 1 ≥ 3`, while `[cycC[a], cycC[b]]` is a 2-vertex simple path in `T`!
          have h2sp : IsSimplePath T [cycC[a]'ha, cycC[b]'hb] :=
            ⟨by simp [adj_ne hadjT_ab],
             fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hspC.2.1 _ (List.getElem_mem ha); exact hspC.2.1 _ (List.getElem_mem hb),
             ⟨hadjT_ab, trivial⟩⟩
          have hEq := forest_unique_simplePath hT_for hspq h2sp hqh hql rfl rfl
          have hlen_eq := congrArg List.length hEq; simp [hqlen] at hlen_eq; omega
        by_cases hlt : i < j
        · exact hwlog i j hiC hjC hlt hadjC_ij hnot1 hnot2
        · exact hwlog j i hjC hiC (by omega) (adj_symm hadjC_ij) hnot2 hnot1
      -- 2) Every `w ∈ Vc \ cyc` has `G.deg w = 1` and a neighbor in `cyc`!
      -- First prove: NO `x < C.n` with `x ∉ cycC` has `C.deg x ≥ 2` (otherwise pick one at MAX distance from `cycC` in `T` → contradicts `hstar`!)
      have hno_noncyc_deg2 : ∀ x, x < C.n → x ∉ cycC → C.deg x < 2 := by
        -- For every `x < C.n`, there exists a simple path in `T` from `x` to some vertex of `cycC`!
        have hex_path : ∀ x < C.n, ∃ q : List Nat, IsSimplePath T q ∧ q.head? = some x ∧
            (∃ c ∈ cycC, q.getLast? = some c) := by
          intro x hx
          have hrc : Reachable C x aC :=
            (inducedSubgraph_reachable_iff (compVerts_closed G u0) hx (hspC.2.1 aC (List.mem_of_head? hhC))).mpr
              (reachable_trans (reachable_symm ((compVerts_mem_iff G u0 _).mp (List.getElem_mem hx)))
                               ((compVerts_mem_iff G u0 _).mp (List.getElem_mem (hspC.2.1 aC (List.mem_of_head? hhC)))))
          have hrt : Reachable T x aC := (hT_nc_iff.1 x aC).mpr hrc
          rcases reachable_iff_simplePath.mp hrt with ⟨q, hspq, hqh, hql⟩
          exact ⟨q, hspq, hqh, aC, List.mem_of_head? hhC, hql⟩
        -- Define `distC x` as the minimum path length from `x` to `cycC` via `nat_exists_min`!
        have hex_dist : ∀ x < C.n, ∃ m,
            (∃ q : List Nat, IsSimplePath T q ∧ q.head? = some x ∧
              (∃ c ∈ cycC, q.getLast? = some c) ∧ q.length = m) ∧
            (∀ k, (∃ q : List Nat, IsSimplePath T q ∧ q.head? = some x ∧
              (∃ c ∈ cycC, q.getLast? = some c) ∧ q.length = k) → m ≤ k) := fun x hx =>
          nat_exists_min (let ⟨q, h1, h2, h3⟩ := hex_path x hx; ⟨q.length, q, h1, h2, h3, rfl⟩)
        let distC (x : Nat) : Nat := if hx : x < C.n then Classical.choose (hex_dist x hx) else 0
        have hdist_spec : ∀ x (hx : x < C.n),
            (∃ q : List Nat, IsSimplePath T q ∧ q.head? = some x ∧
              (∃ c ∈ cycC, q.getLast? = some c) ∧ q.length = distC x) ∧
            (∀ q : List Nat, IsSimplePath T q → q.head? = some x →
              (∃ c ∈ cycC, q.getLast? = some c) → distC x ≤ q.length) := by
          intro x hx; simp only [distC, hx, dite_true]
          have hsp := Classical.choose_spec (hex_dist x hx)
          exact ⟨hsp.1, fun q h1 h2 h3 => hsp.2 q.length ⟨q, h1, h2, h3, rfl⟩⟩
        -- Key property of `distC`: for any `x < C.n` with `x ∉ cycC`:
        -- 1. `2 ≤ distC x`;
        -- 2. In a shortest path `q = x :: p :: rest`, `T.adj x p`, `distC p + 1 = distC x`, and for EVERY OTHER neighbor `w ≠ p` of `x` in `C`, `distC w = distC x + 1`!
        have hdist_nb : ∀ x (hx : x < C.n), x ∉ cycC →
            ∃ p < C.n, p ≠ x ∧ C.adj p x ∧ ∀ w, C.adj x w → w ≠ p → w ∉ cycC ∧ distC x < distC w := by
          intro x hx hx_not
          rcases (hdist_spec x hx).1 with ⟨q, hspq, hqh, ⟨cx, hcx_cyc, hql⟩, hqlen⟩
          -- `q` has length ≥ 2 (since `x ∉ cycC` and `cx ∈ cycC`)!
          cases q with
          | nil => simp at hqh
          | cons x0 r =>
            simp at hqh; subst x0
            cases r with
            | nil => simp at hql; subst hql; exact (hx_not hcx_cyc).elim
            | cons p rest =>
              have hp_lt : p < C.n := hspq.2.1 p (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hpx_T : T.adj x p := hspq.2.2.1
              have hpx_C : C.adj p x := adj_symm ((deleteEdge_adj_iff hj0 x p).mp hpx_T).1
              have hpx_ne : p ≠ x := adj_ne hpx_C
              -- Every vertex of `x :: p :: rest` EXCEPT `cx` is NOT in `cycC` (by minimality of `q.length = distC x`!)
              have hno_cyc_pre : ∀ y ∈ x :: p :: rest, y ∈ cycC → y = cx := by
                intro y hy hyc
                rcases List.append_of_mem hy with ⟨l1, l2, hsplit⟩
                by_cases hl2 : l2 = []
                · subst hl2; rw [hsplit, list_getLast?_append_singleton] at hql; exact Option.some.inj hql
                · exfalso
                  have hsp_pre : IsSimplePath T (l1 ++ [y]) := by
                    have hsub : x :: p :: rest = (l1 ++ [y]) ++ l2 := by rw [hsplit]; simp [List.append_assoc]
                    rw [hsub] at hspq
                    exact ⟨(List.nodup_append.mp hspq.1).1, fun v hv => hspq.2.1 v (List.mem_append_left _ hv), isWalk_append_left hspq.2.2⟩
                  have hhh : (l1 ++ [y]).head? = some x := by
                    have hsub : x :: p :: rest = (l1 ++ [y]) ++ l2 := by rw [hsplit]; simp [List.append_assoc]
                    cases l1 with | nil => simp at hsub; simp [hsub.1] | cons a _ => simp at hsub; simp [hsub.1]
                  have hle := (hdist_spec x hx).2 (l1 ++ [y]) hsp_pre hhh ⟨y, hyc, list_getLast?_append_singleton l1 y⟩
                  have hlen_lt : (l1 ++ [y]).length < (x :: p :: rest).length := by
                    rw [hsplit]; cases l2 with | nil => exact (hl2 rfl).elim | cons _ _ => simp
                  omega
              refine ⟨p, hp_lt, hpx_ne, hpx_C, fun w hxw hwp => ?_⟩
              have hw_lt : w < C.n := (adj_lt hxw).2
              -- Since `x ∉ cycC`, edge `(x, w)` CANNOT be `e0` (whose endpoints are in `cycC`)!
              have hxw_T : T.adj x w := by
                apply (deleteEdge_adj_iff hj0 x w).mpr
                refine ⟨hxw, ?_, ?_⟩
                · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
                  · have h1 : bC = x := congrArg Prod.fst hEq; exact hx_not (h1 ▸ List.mem_of_getLast? hlC)
                  · have h1 : aC = x := congrArg Prod.fst hEq; exact hx_not (h1 ▸ List.mem_of_head? hhC)
                · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
                  · have h1 : aC = x := congrArg Prod.snd hEq; exact hx_not (h1 ▸ List.mem_of_head? hhC)
                  · have h1 : bC = x := congrArg Prod.snd hEq; exact hx_not (h1 ▸ List.mem_of_getLast? hlC)
              -- Take a shortest path `qw` from `w` to `cycC` (`qw.length = distC w`, ends at `cw ∈ cycC`)!
              rcases (hdist_spec w hw_lt).1 with ⟨qw, hsp_qw, hqw_h, ⟨cw, hcw_cyc, hqw_l⟩, hqw_len⟩
              -- Claim: `x ∈ qw`! (Otherwise `x :: qw` and `(x :: p :: rest) ++ cyc_path(cx, cw).tail` are 2 distinct simple paths in `T`!)
              have hx_in_qw : x ∈ qw := by
                apply Classical.byContradiction; intro hx_not_qw
                rcases List.getElem_of_mem hcx_cyc with ⟨ix, hix, rfl⟩
                rcases List.getElem_of_mem hcw_cyc with ⟨iw, hiw, rfl⟩
                have hex_Qcyc : ∃ Q : List Nat, IsSimplePath T Q ∧ Q.head? = some (cycC[ix]'hix) ∧
                    Q.getLast? = some (cycC[iw]'hiw) ∧ ∀ z ∈ Q, z ∈ cycC := by
                  by_cases hle : ix ≤ iw
                  · rcases hcycC_subpath ix iw hix hiw hle with ⟨Q, h1, h2, h3, _, h4⟩; exact ⟨Q, h1, h2, h3, h4⟩
                  · rcases hcycC_subpath iw ix hiw hix (by omega) with ⟨Q, h1, h2, h3, _, h4⟩
                    refine ⟨Q.reverse, ⟨nodup_reverse h1.1, fun z hz => h1.2.1 z (List.mem_reverse.mp hz), isWalk_reverse h1.2.2⟩,
                            by rw [List.head?_reverse]; exact h3, by rw [List.getLast?_reverse]; exact h2,
                            fun z hz => h4 z (List.mem_reverse.mp hz)⟩
                rcases hex_Qcyc with ⟨Q, hspQ, hQh, hQl, hQsub⟩
                let P1 := x :: qw
                let P2 := (x :: p :: rest) ++ Q.tail
                have hP1_sp : IsSimplePath T P1 := by
                  refine ⟨List.nodup_cons.mpr ⟨hx_not_qw, hsp_qw.1⟩, fun z hz => ?_, ?_⟩
                  · rw [List.mem_cons] at hz; rcases hz with rfl | hzq; exact hx; exact hsp_qw.2.1 z hzq
                  · cases qw with | nil => simp at hqw_h | cons a _ => simp at hqw_h; subst hqw_h; exact ⟨hxw_T, hsp_qw.2.2⟩
                have hP2_sp : IsSimplePath T P2 := by
                  refine ⟨?_, ?_, isWalk_concat_overlap hspq.2.2 hspQ.2.2 hql hQh⟩
                  · rw [List.nodup_append]
                    have hQt_nd : Q.tail.Nodup := by cases Q with | nil => exact List.nodup_nil | cons _ _ => exact (List.nodup_cons.mp hspQ.1).2
                    refine ⟨hspq.1, hQt_nd, fun a ha b hb hab => ?_⟩
                    subst hab
                    have ha_cyc : a ∈ cycC := hQsub a (List.mem_of_mem_tail hb)
                    have ha_eq := hno_cyc_pre a ha ha_cyc
                    subst ha_eq
                    cases hQ : Q with
                    | nil => rw [hQ] at hb; simp at hb
                    | cons c rQ =>
                      rw [hQ] at hQh hspQ hb; simp at hQh; subst hQh
                      exact (List.nodup_cons.mp hspQ.1).1 hb
                  · intro z hz; rw [List.mem_append] at hz
                    rcases hz with h | h; exact hspq.2.1 z h; exact hspQ.2.1 z (List.mem_of_mem_tail h)
                have hP1_l : P1.getLast? = some (cycC[iw]'hiw) := by
                  have hne : qw ≠ [] := fun e => by rw [e] at hqw_h; simp at hqw_h
                  rw [List.getLast?_cons_of_ne_nil hne]; exact hqw_l
                have hP2_l : P2.getLast? = some (cycC[iw]'hiw) := by
                  cases hQ : Q with
                  | nil => rw [hQ] at hQh; simp at hQh
                  | cons c rQ =>
                    cases rQ with
                    | nil =>
                      rw [hQ] at hQh hQl; simp at hQh hQl
                      change ((x :: p :: rest) ++ Q.tail).getLast? = some (cycC[iw]'hiw)
                      rw [hQ]; simp only [List.tail_cons, List.append_nil]; rw [hql, ← hQh, hQl]
                    | cons d tQ =>
                      rw [hQ] at hQl; simp only [P2, hQ, List.tail_cons]
                      rw [list_getLast?_append_of_ne_nil _ _ (List.cons_ne_nil _ _)]; simpa using hQl
                have hEq := forest_unique_simplePath hT_for hP1_sp hP2_sp rfl hP1_l rfl hP2_l
                -- Compare 2nd elements: `P1` has `w`, `P2` has `p`, contradicting `w ≠ p`!
                cases hqw : qw with
                | nil => rw [hqw] at hqw_h; simp at hqw_h
                | cons w0 rqw =>
                  rw [hqw] at hqw_h; simp at hqw_h; subst w0
                  simp only [P1, P2, hqw, List.cons_append, List.cons.injEq] at hEq
                  exact hwp hEq.2.1
              -- Since `x ∈ qw` and `x ≠ w` (`adj_ne hxw`), the suffix of `qw` starting at `x` has length `< qw.length`!
              rcases List.append_of_mem hx_in_qw with ⟨l1, l2, hqw_split⟩
              have hl1_ne : l1 ≠ [] := by
                intro e; subst e; rw [hqw_split] at hqw_h; simp at hqw_h
                exact adj_ne hxw hqw_h
              have hsuf_sp : IsSimplePath T (x :: l2) := by
                rw [hqw_split] at hsp_qw
                exact ⟨(List.nodup_append.mp hsp_qw.1).2.1, fun z hz => hsp_qw.2.1 z (List.mem_append_right _ hz), isWalk_append_right hsp_qw.2.2⟩
              have hsuf_l : (x :: l2).getLast? = some cw := by
                rw [hqw_split, list_getLast?_append_of_ne_nil _ _ (List.cons_ne_nil _ _)] at hqw_l; exact hqw_l
              have hle_x := (hdist_spec x hx).2 (x :: l2) hsuf_sp rfl ⟨cw, hcw_cyc, hsuf_l⟩
              have hlen_lt : (x :: l2).length < qw.length := by
                rw [hqw_split]; cases l1 with | nil => exact (hl1_ne rfl).elim | cons _ _ => simp; omega
              have hdist_lt : distC x < distC w := by omega
              have hw_not_cyc : w ∉ cycC := by
                intro hwc
                have h1sp : IsSimplePath T [w] := ⟨by simp, fun z hz => by simp at hz; subst hz; exact hw_lt, trivial⟩
                have hle1 := (hdist_spec w hw_lt).2 [w] h1sp rfl ⟨w, hwc, rfl⟩
                have hge2 : 2 ≤ distC x := by simp at hqlen; omega
                simp at hle1; omega
              exact ⟨hw_not_cyc, hdist_lt⟩
        -- Now suppose SOME `x < C.n` with `x ∉ cycC` has `2 ≤ C.deg x`! Pick one maximizing `distC x`!
        intro x0 hx0 hx0_not
        apply Classical.byContradiction; intro hge2
        let cand := (List.range C.n).filter (fun x => !cycC.contains x && decide (2 ≤ C.deg x))
        have hx0_cand : x0 ∈ cand := List.mem_filter.mpr ⟨List.mem_range.mpr hx0, by
          simp [hx0_not, show 2 ≤ C.deg x0 by omega]⟩
        have hex_max : ∀ L : List Nat, L ≠ [] → ∃ u ∈ L, ∀ y ∈ L, distC y ≤ distC u := by
          intro L; induction L with
          | nil => intro h; exact (h rfl).elim
          | cons a r ih =>
            intro _; cases r with
            | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
            | cons b t =>
              rcases ih (List.cons_ne_nil _ _) with ⟨u, hu, hmax⟩
              by_cases h : distC u ≤ distC a
              · exact ⟨a, List.mem_cons_self .., fun y hy => by
                  rw [List.mem_cons] at hy; rcases hy with rfl | hyr; exact Nat.le_refl _; exact Nat.le_trans (hmax y hyr) h⟩
              · exact ⟨u, List.mem_cons_of_mem _ hu, fun y hy => by
                  rw [List.mem_cons] at hy; rcases hy with rfl | hyr; omega; exact hmax y hyr⟩
        have hcand_ne : cand ≠ [] := by intro e; rw [e] at hx0_cand; simp at hx0_cand
        rcases hex_max cand hcand_ne with ⟨uC, huC_cand, hmax⟩
        rcases List.mem_filter.mp huC_cand with ⟨huC_R, huC_cond⟩
        have huC_lt : uC < C.n := List.mem_range.mp huC_R
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at huC_cond
        have huC_not : uC ∉ cycC := fun hm => by rw [List.contains_iff_mem.mpr hm] at huC_cond; cases huC_cond.1
        have huC_deg : 2 ≤ C.deg uC := huC_cond.2
        rcases hdist_nb uC huC_lt huC_not with ⟨pC, hpC_lt, hpC_ne, hpCuC, hother⟩
        -- Lift `(pC, uC)` to `(Vc[pC], Vc[uC])` in `G` — THIS CONTRADICTS `hstar`!
        let pG := Vc[pC]'hpC_lt; let uG := Vc[uC]'huC_lt
        have hpG_lt : pG < G.n := compVerts_lt G u0 pG (List.getElem_mem hpC_lt)
        have huG_lt : uG < G.n := compVerts_lt G u0 uG (List.getElem_mem huC_lt)
        have hpG_ne : pG ≠ uG := fun e => hpC_ne (nodup_getElem_inj (compVerts_nodup G u0) hpC_lt huC_lt e)
        have hpGuG : G.adj pG uG := (inducedSubgraph_adj hpC_lt huC_lt).mp hpCuC
        have hdeg_eq_G : ∀ k (hk : k < C.n), C.deg k = G.deg (Vc[k]'hk) := fun k hk =>
          inducedSubgraph_deg_eq_of_closed hk (fun z hz => compVerts_closed G u0 _ (List.getElem_mem hk) z hz)
        have huG_deg : 2 ≤ G.deg uG := by rw [← hdeg_eq_G uC huC_lt]; exact huC_deg
        have hW_pos : 1 ≤ ((G.neighbors uG).erase pG).length := by
          have hp_in : pG ∈ G.neighbors uG := (mem_neighbors_iff G uG pG).mpr (adj_symm hpGuG)
          have her := erase_length_of_mem (G.neighbors uG) pG hp_in
          rw [← deg_eq_neighbors_length] at her; omega
        apply hstar
        refine ⟨pG, uG, hpG_lt, huG_lt, hpG_ne, hpGuG, hW_pos, fun wG hwG => ?_⟩
        rcases (mem_erase_iff_of_nodup _ pG wG (neighbors_nodup G uG)).mp hwG with ⟨hw_nb, hw_ne_pG⟩
        have huGwG : G.adj uG wG := (mem_neighbors_iff G uG wG).mp hw_nb
        have hwG_Vc : wG ∈ Vc := compVerts_closed G u0 uG (List.getElem_mem huC_lt) wG huGwG
        rcases List.getElem_of_mem hwG_Vc with ⟨wC, hwC_lt, rfl⟩
        have huCwC : C.adj uC wC := (inducedSubgraph_adj huC_lt hwC_lt).mpr huGwG
        have hwC_ne_pC : wC ≠ pC := fun e => hw_ne_pG (by congr 1)
        rcases hother wC huCwC hwC_ne_pC with ⟨hwC_not, hdist_gt⟩
        have hwC_deg_lt2 : C.deg wC < 2 := by
          apply Classical.byContradiction; intro hge
          have hwC_cand : wC ∈ cand := List.mem_filter.mpr ⟨List.mem_range.mpr hwC_lt, by
            simp [hwC_not, show 2 ≤ C.deg wC by omega]⟩
          have := hmax wC hwC_cand; omega
        have hwC_deg_pos : 1 ≤ C.deg wC := by
          rw [deg_eq_neighbors_length]; have hm := (mem_neighbors_iff C wC uC).mpr (adj_symm huCwC)
          cases hn : C.neighbors wC with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
        exact ⟨by rw [← hdeg_eq_G wC hwC_lt]; omega, huGwG⟩
      -- Now conclude `IsHairyCycle G Vc cyc`!
      refine ⟨cyc, hcyc_len3, hcyc_nd, hcyc_in_Vc, hcyc_adj, hno_chords, fun w hw_Vc hw_not => ?_⟩
      rcases List.getElem_of_mem hw_Vc with ⟨wC, hwC_lt, rfl⟩
      have hwC_not : wC ∉ cycC := fun hm => hw_not (by
        simp only [cyc, List.mem_map]; exact ⟨wC, hm, getD_eq_getElem Vc wC 0 hwC_lt⟩)
      have hdeg_eq_G : ∀ k (hk : k < C.n), C.deg k = G.deg (Vc[k]'hk) := fun k hk =>
        inducedSubgraph_deg_eq_of_closed hk (fun z hz => compVerts_closed G u0 _ (List.getElem_mem hk) z hz)
      have hwC_lt2 : C.deg wC < 2 := hno_noncyc_deg2 wC hwC_lt hwC_not
      -- `C` is connected and `C.n ≥ 3`, so `C.deg wC ≥ 1` → `C.deg wC = 1`, and its neighbor MUST lie in `cycC`!
      have hrc : Reachable C wC aC :=
        (inducedSubgraph_reachable_iff (compVerts_closed G u0) hwC_lt (hspC.2.1 aC (List.mem_of_head? hhC))).mpr
          (reachable_trans (reachable_symm ((compVerts_mem_iff G u0 _).mp (List.getElem_mem hwC_lt)))
                           ((compVerts_mem_iff G u0 _).mp (List.getElem_mem (hspC.2.1 aC (List.mem_of_head? hhC)))))
      rcases hrc with ⟨_, _, p, hwp, hltp, hhp, hlp⟩
      have hex_nb : ∃ nbC < C.n, C.adj wC nbC := by
        cases p with
        | nil => simp at hhp
        | cons x r =>
          simp at hhp; subst hhp
          cases r with
          | nil => simp at hlp; subst hlp; exact (hwC_not (List.mem_of_head? hhC)).elim
          | cons y t => exact ⟨y, hltp y (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hwp.1⟩
      rcases hex_nb with ⟨nbC, hnbC_lt, hwnb⟩
      have hwC_deg1 : C.deg wC = 1 := by
        have hpos : 1 ≤ C.deg wC := by
          rw [deg_eq_neighbors_length]; have hm := (mem_neighbors_iff C wC nbC).mpr hwnb
          cases hn : C.neighbors wC with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
        omega
      have hnbC_cyc : nbC ∈ cycC := by
        apply Classical.byContradiction; intro hnb_not
        have hnb_lt2 := hno_noncyc_deg2 nbC hnbC_lt hnb_not
        have hnb_deg1 : C.deg nbC = 1 := by
          have hpos : 1 ≤ C.deg nbC := by
            rw [deg_eq_neighbors_length]; have hm := (mem_neighbors_iff C nbC wC).mpr (adj_symm hwnb)
            cases hn : C.neighbors nbC with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
          omega
        -- If both `wC` and `nbC` have degree 1, then every vertex reachable from `wC` in `C` is in `{wC, nbC}`, contradicting `aC ∈ cycC`!
        have honly2 : ∀ q : List Nat, IsWalk C q → (∀ a, q.head? = some a → a = wC ∨ a = nbC) → ∀ z ∈ q, z = wC ∨ z = nbC := by
          intro q; induction q with
          | nil => intro _ _ _ h; simp at h
          | cons a r ih =>
            intro hwq hh' z hz; rw [List.mem_cons] at hz
            have ha := hh' a rfl
            rcases hz with rfl | hzr
            · exact ha
            · cases r with
              | nil => simp at hzr
              | cons b t =>
                apply ih hwq.2 _ z hzr
                intro b' hb'; simp at hb'; subst hb'
                rcases ha with rfl | rfl
                · right; exact eq_of_adj_leaf hwC_deg1 (adj_symm hwnb) (adj_symm hwq.1)
                · left; exact eq_of_adj_leaf hnb_deg1 hwnb (adj_symm hwq.1)
        have haC_in := honly2 p hwp (fun a ha => by rw [hhp] at ha; cases ha; exact Or.inl rfl) aC (List.mem_of_getLast? hlp)
        rcases haC_in with h1 | h2
        · exact hwC_not (h1 ▸ List.mem_of_head? hhC)
        · exact hnb_not (h2 ▸ List.mem_of_head? hhC)
      refine ⟨by rw [← hdeg_eq_G wC hwC_lt]; exact hwC_deg1, Vc[nbC]'hnbC_lt, ?_, (inducedSubgraph_adj hnbC_lt hwC_lt).mp (adj_symm hwnb)⟩
      simp only [cyc, List.mem_map]
      exact ⟨nbC, hnbC_cyc, getD_eq_getElem Vc nbC 0 hnbC_lt⟩

end FcKernel
