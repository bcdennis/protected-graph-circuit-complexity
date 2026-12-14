/-
  FcLadder/Forests.lean

  **Theorem 2 (Exact `FC` Complexity of ALL Protected Trees & Forests):**
  For EVERY finite simple forest `T : FinGraph` with `1 ≤ T.n` (every tree and
  every disjoint union of trees, of arbitrary degree, depth, and component count):
    `ExactComplexity (protectedFn T) T.phi`
  i.e., simultaneously in free-complement De Morgan (`B`), counted De Morgan (`C_size`),
  and monotone (`B_mon`) circuits:
    `B(f_{T^+}) = C(f_{T^+}) = B_mon(f_{T^+}) = 2|E(T)| + |V(T)| - 1 - ν(T)`.

  Proved by strong induction on `|V(T)|` via:
    - Isolated vertex peeling (`PIN_1`)
    - Isolated `K_2` component peeling (`ESS` for `n = 2`, `lemma_P1_K2` for `n ≥ 3`)
    - Unified longest-simple-path star peeling (`Theorem 1: theorem1_star_attach_lb`)
    - Universal matching-factorization monotone upper bound (`protectedFn_monUB`).

  Zero sorry, zero extra axioms, zero native_decide.
-/
import FcLadder.StarAttach

namespace FcLadder

open FcKernel
open Classical

/-! ### Adjacency, Simple-Graph Uniqueness, and `GraphIso` Invariance -/

def _root_.FcKernel.FinGraph.adj (G : FinGraph) (u v : Nat) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

theorem adj_symm {G : FinGraph} {u v : Nat} (h : G.adj u v) : G.adj v u :=
  h.symm

theorem adj_lt {G : FinGraph} {u v : Nat} (h : G.adj u v) : u < G.n ∧ v < G.n := by
  rcases h with h | h
  · have := G.wf_lt (u, v) h; exact ⟨this.1, this.2.1⟩
  · have := G.wf_lt (v, u) h; exact ⟨this.2.1, this.1⟩

theorem adj_ne {G : FinGraph} {u v : Nat} (h : G.adj u v) : u ≠ v := by
  rcases h with h | h
  · exact (G.wf_lt (u, v) h).2.2
  · exact Ne.symm (G.wf_lt (v, u) h).2.2

theorem adj_iff_exists_edge {G : FinGraph} {u v : Nat} :
    G.adj u v ↔ ∃ (j : Nat) (hj : j < G.edges.length),
      (G.edges[j]'hj = (u, v) ∨ G.edges[j]'hj = (v, u)) := by
  constructor
  · rintro (h | h)
    · rcases List.getElem_of_mem h with ⟨j, hj, heq⟩; exact ⟨j, hj, Or.inl heq⟩
    · rcases List.getElem_of_mem h with ⟨j, hj, heq⟩; exact ⟨j, hj, Or.inr heq⟩
  · rintro ⟨j, hj, h | h⟩
    · left; rw [← h]; exact List.getElem_mem hj
    · right; rw [← h]; exact List.getElem_mem hj

theorem unique_edge_of_endpoints {G : FinGraph} {j1 j2 : Nat}
    (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length) {u v : Nat}
    (he1 : G.edges[j1]'h1 = (u, v) ∨ G.edges[j1]'h1 = (v, u))
    (he2 : G.edges[j2]'h2 = (u, v) ∨ G.edges[j2]'h2 = (v, u)) : j1 = j2 := by
  have hmem1 : G.edges[j1]'h1 ∈ G.edges := List.getElem_mem h1
  have hmem2 : G.edges[j2]'h2 ∈ G.edges := List.getElem_mem h2
  have hinj : ∀ a b (ha : a < G.edges.length) (hb : b < G.edges.length),
      G.edges[a]'ha = G.edges[b]'hb → a = b := by
    have haux : ∀ (l : List (Nat × Nat)), l.Nodup →
        ∀ a b (ha : a < l.length) (hb : b < l.length), l[a]'ha = l[b]'hb → a = b := by
      intro l; induction l with
      | nil => intro _ a _ ha; simp at ha
      | cons x xs ih =>
        intro hnd a b ha hb heq
        rw [List.nodup_cons] at hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact (hnd.1 (heq ▸ List.getElem_mem (by simp at hb; omega))).elim
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact (hnd.1 (heq.symm ▸ List.getElem_mem (by simp at ha; omega))).elim
          | succ b' =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq)
    exact haux G.edges G.wf_nodup
  rcases he1 with h1' | h1' <;> rcases he2 with h2' | h2'
  · exact hinj j1 j2 h1 h2 (h1'.trans h2'.symm)
  · rw [h1'] at hmem1; rw [h2'] at hmem2
    exact (G.wf_no_rev (u, v) hmem1 hmem2).elim
  · rw [h1'] at hmem1; rw [h2'] at hmem2
    exact (G.wf_no_rev (v, u) hmem1 hmem2).elim
  · exact hinj j1 j2 h1 h2 (h1'.trans h2'.symm)

def _root_.FcKernel.GraphIso.symm {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : GraphIso G2 G1 where
  vn := iso.vn.symm
  en := iso.en.symm
  vfwd := iso.vbwd
  vbwd := iso.vfwd
  efwd := iso.ebwd
  ebwd := iso.efwd
  vfwd_lt := iso.vbwd_lt
  vbwd_lt := iso.vfwd_lt
  v_left := iso.v_right
  v_right := iso.v_left
  efwd_lt := iso.ebwd_lt
  ebwd_lt := iso.efwd_lt
  e_left := iso.e_right
  e_right := iso.e_left
  inc_iff := fun j hj v hv => by
    have h0 := iso.inc_iff (iso.ebwd j) (iso.ebwd_lt j hj) (iso.vbwd v) (iso.vbwd_lt v hv)
    have he : iso.efwd (iso.ebwd j) = j := iso.e_right j hj
    have hv' : iso.vfwd (iso.vbwd v) = v := iso.v_right v hv
    simp only [he, hv'] at h0
    exact h0.symm

theorem _root_.FcKernel.GraphIso.nu_le {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.nu ≤ G2.nu := by
  rcases exists_max_matching G1 with ⟨M, hM, hMlen⟩
  let M2 := M.map iso.efwd
  have hM2_nd : M2.Nodup := by
    have haux : ∀ (l : List Nat), l.Nodup → (∀ j ∈ l, j < G1.edges.length) → (l.map iso.efwd).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have ha := hlt a (List.mem_cons_self ..)
        have hb' := hlt b (List.mem_cons_of_mem _ hb)
        have heq : b = a := by
          have := congrArg iso.ebwd hab
          rw [iso.e_left b hb', iso.e_left a ha] at this; exact this
        exact hnd.1 (heq ▸ hb)
    exact haux M hM.1 hM.2.1
  have hM2_match : G2.IsMatching M2 := by
    refine ⟨hM2_nd, ?_, ?_⟩
    · intro j2 hj2; rcases List.mem_map.mp hj2 with ⟨j1, hj1, rfl⟩
      exact iso.efwd_lt j1 (hM.2.1 j1 hj1)
    · intro k1 hk1 k2 hk2 hkne hlt1 hlt2
      rcases List.mem_map.mp hk1 with ⟨j1, hj1, rfl⟩
      rcases List.mem_map.mp hk2 with ⟨j2, hj2, rfl⟩
      have hj1_lt := hM.2.1 j1 hj1
      have hj2_lt := hM.2.1 j2 hj2
      have hjne : j1 ≠ j2 := fun e => hkne (by rw [e])
      have hdis := hM.2.2 j1 hj1 j2 hj2 hjne hj1_lt hj2_lt
      have hno_share : ∀ w < G2.n,
          ¬ (edgeIncident (G2.edges[iso.efwd j1]'hlt1) w = true ∧
             edgeIncident (G2.edges[iso.efwd j2]'hlt2) w = true) := by
        intro w hw ⟨hi1, hi2⟩
        let v := iso.vbwd w
        have hv := iso.vbwd_lt w hw
        have hv1 : edgeIncident (G1.edges[j1]'hj1_lt) v = true := by
          have h0 := iso.inc_iff j1 hj1_lt v hv
          simp only [v, iso.v_right w hw] at h0; rw [h0]; exact hi1
        have hv2 : edgeIncident (G1.edges[j2]'hj2_lt) v = true := by
          have h0 := iso.inc_iff j2 hj2_lt v hv
          simp only [v, iso.v_right w hw] at h0; rw [h0]; exact hi2
        rw [edgeIncident_iff] at hv1 hv2
        rcases hv1 with e1 | e1 <;> rcases hv2 with e2 | e2
        · exact hdis.1 (e1.trans e2.symm)
        · exact hdis.2.1 (e1.trans e2.symm)
        · exact hdis.2.2.1 (e1.trans e2.symm)
        · exact hdis.2.2.2 (e1.trans e2.symm)
      have hl1 := G2.wf_lt (G2.edges[iso.efwd j1]'hlt1) (List.getElem_mem hlt1)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; exact hno_share _ hl1.1 ⟨by simp [edgeIncident], by rw [edgeIncident_iff]; exact Or.inl heq.symm⟩
      · intro heq; exact hno_share _ hl1.1 ⟨by simp [edgeIncident], by rw [edgeIncident_iff]; exact Or.inr heq.symm⟩
      · intro heq; exact hno_share _ hl1.2.1 ⟨by simp [edgeIncident], by rw [edgeIncident_iff]; exact Or.inl heq.symm⟩
      · intro heq; exact hno_share _ hl1.2.1 ⟨by simp [edgeIncident], by rw [edgeIncident_iff]; exact Or.inr heq.symm⟩
  have := matching_le_nu hM2_match
  simp only [M2, List.length_map, hMlen] at this
  exact this

theorem _root_.FcKernel.GraphIso.nu_eq {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.nu = G2.nu :=
  Nat.le_antisymm iso.nu_le iso.symm.nu_le

theorem _root_.FcKernel.GraphIso.phi_eq {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.phi = G2.phi := by
  unfold FinGraph.phi; rw [iso.vn, iso.en, iso.nu_eq]

/-- Construct a `GraphIso G1 G2` purely from an adjacency-preserving vertex bijection! -/
noncomputable def graphIso_of_vertBij {G1 G2 : FinGraph}
    (hvn : G1.n = G2.n) (vfwd vbwd : Nat → Nat)
    (vfwd_lt : ∀ v < G1.n, vfwd v < G2.n)
    (vbwd_lt : ∀ v < G2.n, vbwd v < G1.n)
    (v_left : ∀ v < G1.n, vbwd (vfwd v) = v)
    (v_right : ∀ v < G2.n, vfwd (vbwd v) = v)
    (hadj : ∀ u v, u < G1.n → v < G1.n → (G1.adj u v ↔ G2.adj (vfwd u) (vfwd v))) :
    GraphIso G1 G2 := by
  have hef_ex : ∀ (j : Nat) (hj : j < G1.edges.length), ∃ (j2 : Nat) (hj2 : j2 < G2.edges.length),
      (G2.edges[j2]'hj2 = (vfwd (G1.edges[j]'hj).1, vfwd (G1.edges[j]'hj).2) ∨
       G2.edges[j2]'hj2 = (vfwd (G1.edges[j]'hj).2, vfwd (G1.edges[j]'hj).1)) := by
    intro j hj
    have hlt := G1.wf_lt (G1.edges[j]'hj) (List.getElem_mem hj)
    have h1 : G1.adj (G1.edges[j]'hj).1 (G1.edges[j]'hj).2 := Or.inl (List.getElem_mem hj)
    have h2 : G2.adj (vfwd (G1.edges[j]'hj).1) (vfwd (G1.edges[j]'hj).2) := (hadj _ _ hlt.1 hlt.2.1).mp h1
    rcases adj_iff_exists_edge.mp h2 with ⟨j2, hj2, he2⟩
    exact ⟨j2, hj2, he2⟩
  have heb_ex : ∀ (j2 : Nat) (hj2 : j2 < G2.edges.length), ∃ (j1 : Nat) (hj1 : j1 < G1.edges.length),
      (G1.edges[j1]'hj1 = (vbwd (G2.edges[j2]'hj2).1, vbwd (G2.edges[j2]'hj2).2) ∨
       G1.edges[j1]'hj1 = (vbwd (G2.edges[j2]'hj2).2, vbwd (G2.edges[j2]'hj2).1)) := by
    intro j2 hj2
    have hlt := G2.wf_lt (G2.edges[j2]'hj2) (List.getElem_mem hj2)
    have ha := vbwd_lt _ hlt.1; have hb := vbwd_lt _ hlt.2.1
    have h2 : G2.adj (vfwd (vbwd (G2.edges[j2]'hj2).1)) (vfwd (vbwd (G2.edges[j2]'hj2).2)) := by
      rw [v_right _ hlt.1, v_right _ hlt.2.1]; exact Or.inl (List.getElem_mem hj2)
    have h1 : G1.adj (vbwd (G2.edges[j2]'hj2).1) (vbwd (G2.edges[j2]'hj2).2) := (hadj _ _ ha hb).mpr h2
    rcases adj_iff_exists_edge.mp h1 with ⟨j1, hj1, he1⟩
    exact ⟨j1, hj1, he1⟩
  let efwd : Nat → Nat := fun j => if hj : j < G1.edges.length then Classical.choose (hef_ex j hj) else 0
  let ebwd : Nat → Nat := fun j2 => if hj2 : j2 < G2.edges.length then Classical.choose (heb_ex j2 hj2) else 0
  have hef_lt : ∀ j < G1.edges.length, efwd j < G2.edges.length := fun j hj => by
    simp only [efwd, hj, dite_true]
    rcases Classical.choose_spec (hef_ex j hj) with ⟨h, _⟩; exact h
  have heb_lt : ∀ j2 < G2.edges.length, ebwd j2 < G1.edges.length := fun j2 hj2 => by
    simp only [ebwd, hj2, dite_true]
    rcases Classical.choose_spec (heb_ex j2 hj2) with ⟨h, _⟩; exact h
  have hef_eq : ∀ j (hj : j < G1.edges.length),
      G2.edges[efwd j]'(hef_lt j hj) = (vfwd (G1.edges[j]'hj).1, vfwd (G1.edges[j]'hj).2) ∨
      G2.edges[efwd j]'(hef_lt j hj) = (vfwd (G1.edges[j]'hj).2, vfwd (G1.edges[j]'hj).1) := fun j hj => by
    simp only [efwd, hj, dite_true]
    rcases Classical.choose_spec (hef_ex j hj) with ⟨_, h⟩; exact h
  have heb_eq : ∀ j2 (hj2 : j2 < G2.edges.length),
      G1.edges[ebwd j2]'(heb_lt j2 hj2) = (vbwd (G2.edges[j2]'hj2).1, vbwd (G2.edges[j2]'hj2).2) ∨
      G1.edges[ebwd j2]'(heb_lt j2 hj2) = (vbwd (G2.edges[j2]'hj2).2, vbwd (G2.edges[j2]'hj2).1) := fun j2 hj2 => by
    simp only [ebwd, hj2, dite_true]
    rcases Classical.choose_spec (heb_ex j2 hj2) with ⟨_, h⟩; exact h
  have he_left : ∀ j < G1.edges.length, ebwd (efwd j) = j := by
    intro j hj
    have hlt := G1.wf_lt G1.edges[j] (List.getElem_mem hj)
    have h2 := hef_eq j hj
    have h1 := heb_eq (efwd j) (hef_lt j hj)
    have h1' : G1.edges[ebwd (efwd j)]'(heb_lt _ (hef_lt j hj)) = ((G1.edges[j]'hj).1, (G1.edges[j]'hj).2) ∨
               G1.edges[ebwd (efwd j)]'(heb_lt _ (hef_lt j hj)) = ((G1.edges[j]'hj).2, (G1.edges[j]'hj).1) := by
      rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
      · left; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · right; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · right; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · left; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
    exact unique_edge_of_endpoints (heb_lt _ (hef_lt j hj)) hj h1' (Or.inl rfl)
  have he_right : ∀ j2 < G2.edges.length, efwd (ebwd j2) = j2 := by
    intro j2 hj2
    have hlt := G2.wf_lt G2.edges[j2] (List.getElem_mem hj2)
    have h1 := heb_eq j2 hj2
    have h2 := hef_eq (ebwd j2) (heb_lt j2 hj2)
    have h2' : G2.edges[efwd (ebwd j2)]'(hef_lt _ (heb_lt j2 hj2)) = ((G2.edges[j2]'hj2).1, (G2.edges[j2]'hj2).2) ∨
               G2.edges[efwd (ebwd j2)]'(hef_lt _ (heb_lt j2 hj2)) = ((G2.edges[j2]'hj2).2, (G2.edges[j2]'hj2).1) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · right; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · right; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · left; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
    exact unique_edge_of_endpoints (hef_lt _ (heb_lt j2 hj2)) hj2 h2' (Or.inl rfl)
  have hen : G1.edges.length = G2.edges.length := by
    have hnd : ((List.range G1.edges.length).map efwd).Nodup := by
      have haux : ∀ (l : List Nat), l.Nodup → (∀ j ∈ l, j < G1.edges.length) → (l.map efwd).Nodup := by
        intro l; induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have heq : b = a := by
            have := congrArg ebwd hab
            rw [he_left b (hlt b (List.mem_cons_of_mem _ hb)), he_left a (hlt a (List.mem_cons_self ..))] at this
            exact this
          exact hnd.1 (heq ▸ hb)
      exact haux (List.range G1.edges.length) List.nodup_range (fun _ hx => List.mem_range.mp hx)
    have hiff : ∀ y, y ∈ (List.range G1.edges.length).map efwd ↔ y ∈ List.range G2.edges.length := by
      intro y; simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hef_lt j hj
      · intro hy; exact ⟨ebwd y, heb_lt y hy, he_right y hy⟩
    have := nodup_length_eq hnd List.nodup_range hiff
    simpa [List.length_map, List.length_range] using this
  refine ⟨hvn, hen, vfwd, vbwd, efwd, ebwd, vfwd_lt, vbwd_lt, v_left, v_right,
          hef_lt, heb_lt, he_left, he_right, ?_⟩
  intro j hj v hv
  have hlt := G1.wf_lt G1.edges[j] (List.getElem_mem hj)
  have hinj : ∀ a b, a < G1.n → b < G1.n → vfwd a = vfwd b → a = b := fun a b ha hb h => by
    have := congrArg vbwd h; rw [v_left a ha, v_left b hb] at this; exact this
  apply Bool.eq_iff_iff.mpr
  rw [edgeIncident_iff, edgeIncident_iff]
  rcases hef_eq j hj with he | he <;> rw [he]
  · constructor
    · rintro (h | h); exact Or.inl (by rw [h]); exact Or.inr (by rw [h])
    · rintro (h | h); exact Or.inl (hinj _ _ hlt.1 hv h); exact Or.inr (hinj _ _ hlt.2.1 hv h)
  · constructor
    · rintro (h | h); exact Or.inr (by rw [h]); exact Or.inl (by rw [h])
    · rintro (h | h); exact Or.inr (hinj _ _ hlt.2.1 hv h); exact Or.inl (hinj _ _ hlt.1 hv h)

/-! ### Neighbors, Simple Paths, Cycles, `IsForest`, and `IsTree` -/

def _root_.FcKernel.FinGraph.neighbors (G : FinGraph) (u : Nat) : List Nat :=
  (incidentEdgeIdxs G.edges u).map (fun j =>
    if h : j < G.edges.length then
      if (G.edges[j]'h).1 = u then (G.edges[j]'h).2 else (G.edges[j]'h).1
    else 0)

theorem neighbors_length (G : FinGraph) (u : Nat) : (G.neighbors u).length = G.deg u := by
  simp [FinGraph.neighbors, FinGraph.deg]

theorem mem_neighbors_iff (G : FinGraph) (u w : Nat) : w ∈ G.neighbors u ↔ G.adj u w := by
  simp only [FinGraph.neighbors, List.mem_map]
  constructor
  · rintro ⟨j, hj_mem, rfl⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hj_mem with ⟨hj, hinc⟩
    simp only [hj, dite_true]
    rw [edgeIncident_iff] at hinc
    by_cases h1 : (G.edges[j]'hj).1 = u
    · simp only [h1, ite_true]; left; rw [← h1]; exact List.getElem_mem hj
    · simp only [h1, ite_false]
      have h2 : (G.edges[j]'hj).2 = u := by rcases hinc with h | h; exact (h1 h).elim; exact h
      right; rw [← h2]; exact List.getElem_mem hj
  · intro hadj
    rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he | he⟩
    · refine ⟨j, (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by rw [he]; simp [edgeIncident]⟩, ?_⟩
      simp [hj, he]
    · have hne : w ≠ u := Ne.symm (adj_ne hadj)
      refine ⟨j, (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by rw [he]; simp [edgeIncident]⟩, ?_⟩
      simp [hj, he, hne]

theorem neighbors_nodup (G : FinGraph) (u : Nat) : (G.neighbors u).Nodup := by
  unfold FinGraph.neighbors
  have haux : ∀ (l : List Nat), l.Nodup →
      (∀ j ∈ l, ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) u = true) →
      (l.map (fun j => if h : j < G.edges.length then
        if (G.edges[j]'h).1 = u then (G.edges[j]'h).2 else (G.edges[j]'h).1 else 0)).Nodup := by
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hinc; rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun j hj => hinc j (List.mem_cons_of_mem _ hj))⟩
      intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
      rcases hinc a (List.mem_cons_self ..) with ⟨ha1, ha2⟩
      rcases hinc b (List.mem_cons_of_mem _ hb) with ⟨hb1, hb2⟩
      simp only [ha1, hb1, dite_true] at hab
      have hinc_a := (edgeIncident_iff _ _).mp ha2
      have hinc_b := (edgeIncident_iff _ _).mp hb2
      have he_a : G.edges[a]'ha1 = (u, if (G.edges[a]'ha1).1 = u then (G.edges[a]'ha1).2 else (G.edges[a]'ha1).1) ∨
                  G.edges[a]'ha1 = (if (G.edges[a]'ha1).1 = u then (G.edges[a]'ha1).2 else (G.edges[a]'ha1).1, u) := by
        by_cases h1 : (G.edges[a]'ha1).1 = u
        · left; simp only [h1, ite_true]; exact Prod.ext h1 rfl
        · right; simp only [h1, ite_false]
          have h2 : (G.edges[a]'ha1).2 = u := by rcases hinc_a with h | h; exact (h1 h).elim; exact h
          exact Prod.ext rfl h2
      have he_b : G.edges[b]'hb1 = (u, if (G.edges[b]'hb1).1 = u then (G.edges[b]'hb1).2 else (G.edges[b]'hb1).1) ∨
                  G.edges[b]'hb1 = (if (G.edges[b]'hb1).1 = u then (G.edges[b]'hb1).2 else (G.edges[b]'hb1).1, u) := by
        by_cases h1 : (G.edges[b]'hb1).1 = u
        · left; simp only [h1, ite_true]; exact Prod.ext h1 rfl
        · right; simp only [h1, ite_false]
          have h2 : (G.edges[b]'hb1).2 = u := by rcases hinc_b with h | h; exact (h1 h).elim; exact h
          exact Prod.ext rfl h2
      rw [hab] at he_b
      have hba : b = a := unique_edge_of_endpoints hb1 ha1 he_b he_a
      exact hnd.1 (hba ▸ hb)
  exact haux (incidentEdgeIdxs G.edges u) (incidentEdgeIdxs_nodup G.edges u)
    (fun j hj => (mem_incidentEdgeIdxs_iff G.edges u j).mp hj)

theorem exists_neighbor_of_deg_pos {G : FinGraph} {u : Nat} (hd : 1 ≤ G.deg u) :
    ∃ w, G.adj u w := by
  have hlen : 1 ≤ (G.neighbors u).length := by rw [neighbors_length]; exact hd
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons w _ => exact ⟨w, (mem_neighbors_iff G u w).mp (by rw [hn]; exact List.mem_cons_self ..)⟩

theorem exists_other_neighbor_of_deg_ge2 {G : FinGraph} {u w : Nat} (hd : 2 ≤ G.deg u) :
    ∃ z, G.adj u z ∧ z ≠ w := by
  have hlen : 2 ≤ (G.neighbors u).length := by rw [neighbors_length]; exact hd
  have hnd := neighbors_nodup G u
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil => rw [hn] at hlen; simp at hlen
    | cons b _ =>
      rw [hn, List.nodup_cons] at hnd
      have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
      by_cases haw : a = w
      · exact ⟨b, (mem_neighbors_iff G u b).mp (by rw [hn]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)),
               by omega⟩
      · exact ⟨a, (mem_neighbors_iff G u a).mp (by rw [hn]; exact List.mem_cons_self ..), haw⟩

theorem unique_neighbor_of_deg_one {G : FinGraph} {u w z : Nat}
    (hd : G.deg u = 1) (hw : G.adj u w) (hz : G.adj u z) : z = w := by
  have hlen : (G.neighbors u).length = 1 := by rw [neighbors_length]; exact hd
  have hwm := (mem_neighbors_iff G u w).mpr hw
  have hzm := (mem_neighbors_iff G u z).mpr hz
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hn, List.mem_singleton] at hwm hzm
      exact hzm.trans hwm.symm
    | cons _ _ => rw [hn] at hlen; simp at hlen

/-- A walk in `G`: every consecutive pair is adjacent. -/
def IsWalk (G : FinGraph) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ IsWalk G (v :: rest)

/-- A simple path in `G`: a nodup walk of valid vertices `< G.n`. -/
def IsSimplePath (G : FinGraph) (ps : List Nat) : Prop :=
  ps.Nodup ∧ (∀ v ∈ ps, v < G.n) ∧ IsWalk G ps

/-- `G` contains a simple cycle (`v_0 - v_1 - ... - v_{L-1} - v_0`, `L ≥ 3`, all distinct). -/
def HasCycle (G : FinGraph) : Prop :=
  ∃ (u v : Nat) (ps : List Nat),
    3 ≤ ps.length ∧ IsSimplePath G ps ∧ ps.head? = some u ∧ ps.getLast? = some v ∧ G.adj v u

/-- A finite simple graph `G` is a **forest** iff it contains no simple cycle. -/
def IsForest (G : FinGraph) : Prop := ¬ HasCycle G

/-- `G` is **connected** iff every two vertices `< G.n` are joined by a walk. -/
def IsConnected (G : FinGraph) : Prop :=
  ∀ u v, u < G.n → v < G.n → ∃ ps, IsSimplePath G ps ∧ ps.head? = some u ∧ ps.getLast? = some v

/-- A finite simple graph `G` is a **tree** iff it is nonempty, connected, and acyclic. -/
def IsTree (G : FinGraph) : Prop :=
  1 ≤ G.n ∧ IsConnected G ∧ IsForest G

theorem isWalk_append_left {G : FinGraph} : ∀ {l1 l2 : List Nat},
    IsWalk G (l1 ++ l2) → IsWalk G l1 := by
  intro l1; induction l1 with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    intro l2 hw
    cases rest with
    | nil => trivial
    | cons b tail =>
      simp only [List.cons_append, IsWalk] at hw ⊢
      exact ⟨hw.1, ih hw.2⟩

theorem isWalk_append_right {G : FinGraph} : ∀ {l1 l2 : List Nat},
    IsWalk G (l1 ++ l2) → IsWalk G l2 := by
  intro l1; induction l1 with
  | nil => intro _ hw; exact hw
  | cons a rest ih =>
    intro l2 hw
    cases rest with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons b tail => exact hw.2
    | cons b tail =>
      exact ih hw.2

theorem isWalk_snoc {G : FinGraph} : ∀ {l : List Nat} {a b : Nat},
    IsWalk G l → l.getLast? = some a → G.adj a b → IsWalk G (l ++ [b]) := by
  intro l; induction l with
  | nil => intro _ _ _ hl; simp at hl
  | cons x rest ih =>
    intro a b hw hlast hadj
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact ⟨hadj, trivial⟩
    | cons y tail =>
      simp only [List.cons_append, IsWalk] at hw ⊢
      refine ⟨hw.1, ih hw.2 ?_ hadj⟩
      simpa [List.getLast?_cons_cons] using hlast

theorem list_getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.cons_append, List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem list_split_last3 {α : Type} : ∀ (l : List α), 3 ≤ l.length →
    ∃ pre a b c, l = pre ++ [a, b, c] := by
  intro l; induction l with
  | nil => intro h; simp at h
  | cons x rest ih =>
    intro h
    cases rest with
    | nil => simp at h
    | cons y tail =>
      cases tail with
      | nil => simp at h
      | cons z tail2 =>
        cases tail2 with
        | nil => exact ⟨[], x, y, z, rfl⟩
        | cons w tail3 =>
          rcases ih (by simp) with ⟨pre, a, b, c, heq⟩
          exact ⟨x :: pre, a, b, c, by rw [heq]; rfl⟩

/-- An injective adjacency-preserving vertex embedding preserves `IsForest`. -/
theorem isForest_of_inj_embed {G1 G2 : FinGraph} (φ : Nat → Nat)
    (hlt : ∀ v < G1.n, φ v < G2.n)
    (hinj : ∀ u v, u < G1.n → v < G1.n → φ u = φ v → u = v)
    (hadj : ∀ u v, u < G1.n → v < G1.n → G1.adj u v → G2.adj (φ u) (φ v))
    (hf : IsForest G2) : IsForest G1 := by
  intro ⟨u, v, ps, hlen, ⟨hnd, hvlt, hwalk⟩, hhead, hlast, hvu⟩
  apply hf
  refine ⟨φ u, φ v, ps.map φ, by simpa using hlen, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have haux : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < G1.n) → (l.map φ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd' hl'; rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2 (fun x hx => hl' x (List.mem_cons_of_mem _ hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        exact hnd'.1 ((hinj b a (hl' b (List.mem_cons_of_mem _ hb)) (hl' a (List.mem_cons_self ..)) hab) ▸ hb)
    exact haux ps hnd hvlt
  · intro w hw; rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hlt x (hvlt x hx)
  · have haux : ∀ (l : List Nat), (∀ x ∈ l, x < G1.n) → IsWalk G1 l → IsWalk G2 (l.map φ) := by
      intro l; induction l with
      | nil => intro _ _; trivial
      | cons a rest ih =>
        intro hl' hw'
        cases rest with
        | nil => trivial
        | cons b tail =>
          simp only [List.map_cons, IsWalk] at hw' ⊢
          exact ⟨hadj a b (hl' a (List.mem_cons_self ..)) (hl' b (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hw'.1,
                 ih (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) hw'.2⟩
    exact haux ps hvlt hwalk
  · cases ps with
    | nil => simp at hhead
    | cons a _ => simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
  · have haux : ∀ (l : List Nat), l.getLast? = some v → (l.map φ).getLast? = some (φ v) := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a rest ih =>
        cases rest with
        | nil => intro h; simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; rfl
        | cons b tail =>
          intro h; simp only [List.map_cons, List.getLast?_cons_cons] at h ⊢; exact ih h
    exact haux ps hlast
  · exact hadj v u (adj_lt hvu).1 (adj_lt hvu).2 hvu

theorem isSimplePath_length_le {G : FinGraph} {ps : List Nat} (hp : IsSimplePath G ps) :
    ps.length ≤ G.n := by
  have := nodup_length_le_of_subset hp.1 (fun v hv => List.mem_range.mpr (hp.2.1 v hv))
  simpa [List.length_range] using this

theorem exists_max_simplePath {G : FinGraph} (hex3 : ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length) :
    ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length ∧ ∀ ps', IsSimplePath G ps' → ps'.length ≤ ps.length := by
  have hub : ∃ d, ∀ ps, IsSimplePath G ps → ps.length ≤ d :=
    ⟨G.n, fun ps hp => isSimplePath_length_le hp⟩
  rcases exists_min_nat hub with ⟨L, hL_ub, hL_min⟩
  rcases hex3 with ⟨ps0, hp0, hlen0⟩
  have hL_ge3 : 3 ≤ L := Nat.le_trans hlen0 (hL_ub ps0 hp0)
  have hexL : ∃ ps, IsSimplePath G ps ∧ ps.length = L := by
    apply Classical.byContradiction
    intro hno
    have hle' : ∀ ps, IsSimplePath G ps → ps.length ≤ L - 1 := by
      intro ps hp
      have h := hL_ub ps hp
      by_cases heq : ps.length = L
      · exact (hno ⟨ps, hp, heq⟩).elim
      · omega
    have := hL_min (L - 1) hle'
    omega
  rcases hexL with ⟨ps, hps, hlen⟩
  exact ⟨ps, hps, by omega, fun ps' hp' => by rw [hlen]; exact hL_ub ps' hp'⟩

/-- **Unified Longest-Simple-Path Star Peeling Lemma for Forests:**
    If `G` is a forest with `|V| ≥ 2`, no isolated vertices (`deg ≥ 1`), and no isolated `K_2` edge
    (`deg u = 1 ∧ deg v = 1`), then there exist adjacent `p ≠ u < G.n` such that EVERY neighbor
    `w ≠ p` of `u` has degree `1`, and `u` has at least one such leaf neighbor! -/
theorem forest_star_witness {G : FinGraph} (hf : IsForest G) (hn : 2 ≤ G.n)
    (hdeg1 : ∀ v < G.n, 1 ≤ G.deg v)
    (hno_K2 : ∀ (j : Nat) (hj : j < G.edges.length), ¬ (G.deg (G.edges[j]'hj).1 = 1 ∧ G.deg (G.edges[j]'hj).2 = 1)) :
    ∃ (p u : Nat), p < G.n ∧ u < G.n ∧ p ≠ u ∧ G.adj p u ∧
      1 ≤ ((G.neighbors u).erase p).length ∧
      ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w := by
  -- Step 1: Exhibit a simple path of length 3
  have hex3 : ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length := by
    rcases exists_neighbor_of_deg_pos (hdeg1 0 (by omega)) with ⟨a, h0a⟩
    have ha_lt := (adj_lt h0a).2
    have h0a_ne := adj_ne h0a
    rcases adj_iff_exists_edge.mp h0a with ⟨j, hj, he⟩
    have hnot_both1 : ¬ (G.deg 0 = 1 ∧ G.deg a = 1) := by
      have hnk := hno_K2 j hj
      rcases he with he | he <;> rw [he] at hnk
      · exact hnk
      · rintro ⟨h1, h2⟩; exact hnk ⟨h2, h1⟩
    by_cases hd0 : 2 ≤ G.deg 0
    · rcases exists_other_neighbor_of_deg_ge2 (w := a) hd0 with ⟨c, h0c, hca⟩
      have hc_lt := (adj_lt h0c).2; have h0c_ne := adj_ne h0c
      refine ⟨[a, 0, c], ⟨?_, ?_, ⟨adj_symm h0a, h0c, trivial⟩⟩, Nat.le_refl 3⟩
      · simp [h0a_ne.symm, hca.symm, h0c_ne]
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega
    · have hda : 2 ≤ G.deg a := by
        have h1 := hdeg1 0 (by omega); have h2 := hdeg1 a ha_lt; omega
      rcases exists_other_neighbor_of_deg_ge2 (w := 0) hda with ⟨c, hac, hc0⟩
      have hc_lt := (adj_lt hac).2; have hac_ne := adj_ne hac
      refine ⟨[0, a, c], ⟨?_, ?_, ⟨h0a, hac, trivial⟩⟩, Nat.le_refl 3⟩
      · simp [h0a_ne, hc0.symm, hac_ne]
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega
  -- Step 2: Take a maximum-length simple path `ps = pre ++ [p, u, w0]`
  rcases exists_max_simplePath hex3 with ⟨ps, hps, hlen3, hmax⟩
  rcases list_split_last3 ps hlen3 with ⟨pre, p, u, w0, hps_eq⟩
  rw [hps_eq] at hps
  rcases hps with ⟨hnd, hvlt, hwalk⟩
  have hp_lt : p < G.n := hvlt p (by simp)
  have hu_lt : u < G.n := hvlt u (by simp)
  have hw0_lt : w0 < G.n := hvlt w0 (by simp)
  have hwalk_tail : IsWalk G [p, u, w0] := isWalk_append_right hwalk
  have hpu : G.adj p u := hwalk_tail.1
  have huw0 : G.adj u w0 := hwalk_tail.2.1
  have hpu_ne : p ≠ u := adj_ne hpu
  have hnd_tail : [p, u, w0].Nodup := (List.nodup_append.mp hnd).2.1
  have hw0_ne_p : w0 ≠ p := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_tail
    exact fun e => hnd_tail.1 (Or.inr e.symm)
  -- Helper: NO vertex `v ∈ pre ++ [p]` other than `p` can be adjacent to `u`, and NO `w ∈ neighbors(u) \ {p}` can lie in `pre ++ [p]`
  have hpre_p_walk : IsWalk G ((pre ++ [p]) ++ [u]) := by
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit] at hwalk; exact isWalk_append_left hwalk
  have hpre_p_nd : ((pre ++ [p]) ++ [u]).Nodup := by
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).1
  have hpre_p_lt : ∀ v ∈ (pre ++ [p]) ++ [u], v < G.n := by
    intro v hv; apply hvlt v
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit]; exact List.mem_append_left _ hv
  have hno_back_to_u : ∀ w, G.adj u w → w ≠ p → w ∉ pre ++ [p] := by
    intro w huw hwp hmem
    have hmem_pre : w ∈ pre := by
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h | h; exact h; exact (hwp h).elim
    rcases List.append_of_mem hmem_pre with ⟨l1, l2, rfl⟩
    -- Cycle `w :: l2 ++ [p, u]` has length `≥ 3` and closes with `G.adj u w`!
    let cyc := (w :: l2) ++ [p, u]
    have hsplit : (l1 ++ w :: l2) ++ [p, u, w0] = l1 ++ cyc ++ [w0] := by simp [cyc, List.append_assoc]
    rw [hsplit] at hnd hwalk hvlt
    have hcyc_nd : cyc.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    have hcyc_lt : ∀ v ∈ cyc, v < G.n := fun v hv => hvlt v (List.mem_append_left _ (List.mem_append_right _ hv))
    have hcyc_walk : IsWalk G cyc := isWalk_append_right (isWalk_append_left hwalk)
    apply hf
    refine ⟨w, u, cyc, by simp [cyc], ⟨hcyc_nd, hcyc_lt, hcyc_walk⟩, rfl, ?_, huw⟩
    have : cyc = ((w :: l2) ++ [p]) ++ [u] := by simp [cyc, List.append_assoc]
    rw [this]; exact list_getLast?_append_singleton _ u
  -- Step 3: Every `w ∈ (G.neighbors u).erase p` has `G.deg w = 1`!
  have hW_leaf : ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w := by
    intro w hw_mem
    have ⟨hw_nb, hwp⟩ := (mem_erase_iff_of_nodup _ p w (neighbors_nodup G u)).mp hw_mem
    have huw : G.adj u w := (mem_neighbors_iff G u w).mp hw_nb
    have hw_lt : w < G.n := (adj_lt huw).2
    have hwu_ne : w ≠ u := Ne.symm (adj_ne huw)
    have hw_not_pre : w ∉ pre ++ [p] := hno_back_to_u w huw hwp
    refine ⟨?_, huw⟩
    have hge1 := hdeg1 w hw_lt
    apply Classical.byContradiction
    intro hne1
    have hge2 : 2 ≤ G.deg w := by omega
    rcases exists_other_neighbor_of_deg_ge2 (w := u) hge2 with ⟨z, hwz, hzu⟩
    have hz_lt : z < G.n := (adj_lt hwz).2
    have hzw_ne : z ≠ w := Ne.symm (adj_ne hwz)
    by_cases hz_in : z ∈ pre ++ [p]
    · -- Cycle `z :: l2 ++ [u, w]` closes with `G.adj w z`!
      rcases List.append_of_mem hz_in with ⟨l1, l2, hl12⟩
      let cyc0 := (z :: l2) ++ [u]
      let cyc := cyc0 ++ [w]
      have hsplit : (pre ++ [p]) ++ [u] = l1 ++ cyc0 := by rw [hl12]; simp [cyc0, List.append_assoc]
      have h0_nd : cyc0.Nodup := by rw [hsplit] at hpre_p_nd; exact (List.nodup_append.mp hpre_p_nd).2.1
      have h0_walk : IsWalk G cyc0 := by rw [hsplit] at hpre_p_walk; exact isWalk_append_right hpre_p_walk
      have h0_lt : ∀ v ∈ cyc0, v < G.n := fun v hv => hpre_p_lt v (by rw [hsplit]; exact List.mem_append_right _ hv)
      have hw_not_0 : w ∉ cyc0 := by
        intro hm
        have hmem_all : w ∈ (pre ++ [p]) ++ [u] := by rw [hsplit]; exact List.mem_append_right _ hm
        rw [List.mem_append, List.mem_singleton] at hmem_all
        rcases hmem_all with h | h; exact hw_not_pre h; exact hwu_ne h
      have hcyc_nd : cyc.Nodup := by
        rw [List.nodup_append]; refine ⟨h0_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hw_not_0 ha
      have hcyc_walk : IsWalk G cyc := isWalk_snoc h0_walk (list_getLast?_append_singleton _ u) huw
      have hcyc_lt : ∀ v ∈ cyc, v < G.n := fun v hv => by
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with h | rfl; exact h0_lt v h; exact hw_lt
      apply hf
      refine ⟨z, w, cyc, by simp [cyc, cyc0], ⟨hcyc_nd, hcyc_lt, hcyc_walk⟩, rfl,
              list_getLast?_append_singleton cyc0 w, hwz⟩
    · -- `z ∉ pre ++ [p]`, `z ≠ u`, `z ≠ w` -> simple path `(pre ++ [p, u]) ++ [w, z]` has length `ps.length + 1`!
      let ps1 := ((pre ++ [p]) ++ [u]) ++ [w]
      let ps2 := ps1 ++ [z]
      have hw_not_pu : w ∉ (pre ++ [p]) ++ [u] := by
        rw [List.mem_append, List.mem_singleton]; rintro (h | h); exact hw_not_pre h; exact hwu_ne h
      have hz_not_ps1 : z ∉ ps1 := by
        simp only [ps1, List.mem_append, List.mem_singleton]
        rintro ((h | h) | h)
        · exact hz_in (by simp [h])
        · exact hzu h
        · exact hzw_ne h
      have hps1_nd : ps1.Nodup := by
        rw [List.nodup_append]; refine ⟨hpre_p_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hw_not_pu ha
      have hps2_nd : ps2.Nodup := by
        rw [List.nodup_append]; refine ⟨hps1_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hz_not_ps1 ha
      have hps1_walk : IsWalk G ps1 := isWalk_snoc hpre_p_walk (list_getLast?_append_singleton _ u) huw
      have hps2_walk : IsWalk G ps2 := isWalk_snoc hps1_walk (list_getLast?_append_singleton _ w) hwz
      have hps2_lt : ∀ v ∈ ps2, v < G.n := by
        intro v hv; simp only [ps2, ps1, List.mem_append, List.mem_singleton] at hv
        rcases hv with ((h | rfl) | rfl) | rfl
        · exact hpre_p_lt v (List.mem_append_left _ (by simp [h]))
        · exact hu_lt
        · exact hw_lt
        · exact hz_lt
      have hle := hmax ps2 ⟨hps2_nd, hps2_lt, hps2_walk⟩
      rw [hps_eq] at hle
      simp only [ps2, ps1, List.length_append, List.length_cons, List.length_nil] at hle
      omega
  have hw0_in : w0 ∈ (G.neighbors u).erase p :=
    (mem_erase_iff_of_nodup _ p w0 (neighbors_nodup G u)).mpr ⟨(mem_neighbors_iff G u w0).mpr huw0, hw0_ne_p⟩
  have hW_pos : 1 ≤ ((G.neighbors u).erase p).length := by
    cases he : (G.neighbors u).erase p with
    | nil => rw [he] at hw0_in; simp at hw0_in
    | cons _ _ => simp
  exact ⟨p, u, hp_lt, hu_lt, hpu_ne, hpu, hW_pos, hW_leaf⟩

/-! ### Induced Subgraphs, Isolated Vertex Deletion, and Disjoint `K_2` -/

private theorem findPosAux_lt_of_mem {l : List Nat} (hnd : l.Nodup) {x : Nat} (hx : x ∈ l) :
    findPosAux l 0 x < l.length ∧ l[findPosAux l 0 x]'(by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rw [findPosAux_get hnd 0 i hi]; omega) = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hpos := findPosAux_get hnd 0 i hi
  simp only [Nat.zero_add] at hpos
  exact ⟨by rw [hpos]; exact hi, by simp [hpos]⟩

private theorem findPosAux_inj {l : List Nat} (hnd : l.Nodup) {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (heq : findPosAux l 0 a = findPosAux l 0 b) : a = b := by
  have ha' := (findPosAux_lt_of_mem hnd ha).2
  have hb' := (findPosAux_lt_of_mem hnd hb).2
  rw [← ha', ← hb']
  congr 1

/-- Induced subgraph of `G` on a nodup list `V` of vertices `< G.n`. -/
def _root_.FcKernel.FinGraph.inducedSubgraph (G : FinGraph) (V : List Nat)
    (hnd : V.Nodup) (_hlt : ∀ v ∈ V, v < G.n) : FinGraph where
  n := V.length
  edges := (G.edges.filter (fun e => V.contains e.1 && V.contains e.2)).map
    (fun e => (findPosAux V 0 e.1, findPosAux V 0 e.2))
  wf_lt := by
    intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    rcases List.mem_filter.mp he0f with ⟨he0, hcond⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
    have h1 := (findPosAux_lt_of_mem hnd hcond.1).1
    have h2 := (findPosAux_lt_of_mem hnd hcond.2).1
    have hne := (G.wf_lt e0 he0).2.2
    exact ⟨h1, h2, fun h => hne (findPosAux_inj hnd hcond.1 hcond.2 h)⟩
  wf_nodup := by
    have hfnd : (G.edges.filter (fun e => V.contains e.1 && V.contains e.2)).Nodup :=
      nodup_filter _ G.wf_nodup
    have haux : ∀ (l : List (Nat × Nat)), l.Nodup → (∀ e ∈ l, e.1 ∈ V ∧ e.2 ∈ V) →
        (l.map (fun e => (findPosAux V 0 e.1, findPosAux V 0 e.2))).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd' hm; rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2 (fun e he => hm e (List.mem_cons_of_mem _ he))⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨b, hb, hpair⟩
        have ha := hm a (List.mem_cons_self ..)
        have hb' := hm b (List.mem_cons_of_mem _ hb)
        have h1 := findPosAux_inj hnd hb'.1 ha.1 (congrArg Prod.fst hpair)
        have h2 := findPosAux_inj hnd hb'.2 ha.2 (congrArg Prod.snd hpair)
        exact hnd'.1 ((Prod.ext h1 h2) ▸ hb)
    exact haux _ hfnd (fun e he => by
      have hc := (List.mem_filter.mp he).2
      simpa [Bool.and_eq_true, List.contains_iff_mem] using hc)
  wf_no_rev := by
    intro e he hrev
    rcases List.mem_map.mp he with ⟨e1, he1f, rfl⟩
    rcases List.mem_map.mp hrev with ⟨e2, he2f, hpair⟩
    rcases List.mem_filter.mp he1f with ⟨he1, hc1⟩
    rcases List.mem_filter.mp he2f with ⟨he2, hc2⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc1 hc2
    have h1 := findPosAux_inj hnd hc2.1 hc1.2 (congrArg Prod.fst hpair)
    have h2 := findPosAux_inj hnd hc2.2 hc1.1 (congrArg Prod.snd hpair)
    have he2_eq : e2 = (e1.2, e1.1) := Prod.ext h1 h2
    exact G.wf_no_rev e1 he1 (he2_eq ▸ he2)

theorem inducedSubgraph_adj {G : FinGraph} {V : List Nat} {hnd : V.Nodup} {hlt : ∀ v ∈ V, v < G.n}
    {i j : Nat} (hi : i < V.length) (hj : j < V.length) :
    (G.inducedSubgraph V hnd hlt).adj i j ↔ G.adj (V[i]'hi) (V[j]'hj) := by
  have hpi : findPosAux V 0 (V[i]'hi) = i := by simpa using findPosAux_get hnd 0 i hi
  have hpj : findPosAux V 0 (V[j]'hj) = j := by simpa using findPosAux_get hnd 0 j hj
  constructor
  · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨e, hef, hpair⟩ <;>
      rcases List.mem_filter.mp hef with ⟨heG, hc⟩ <;>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    · have h1 := findPosAux_inj hnd hc.1 (List.getElem_mem hi) ((congrArg Prod.fst hpair).trans hpi.symm)
      have h2 := findPosAux_inj hnd hc.2 (List.getElem_mem hj) ((congrArg Prod.snd hpair).trans hpj.symm)
      have he_eq : e = (V[i]'hi, V[j]'hj) := Prod.ext h1 h2
      exact Or.inl (he_eq ▸ heG)
    · have h1 := findPosAux_inj hnd hc.1 (List.getElem_mem hj) ((congrArg Prod.fst hpair).trans hpj.symm)
      have h2 := findPosAux_inj hnd hc.2 (List.getElem_mem hi) ((congrArg Prod.snd hpair).trans hpi.symm)
      have he_eq : e = (V[j]'hj, V[i]'hi) := Prod.ext h1 h2
      exact Or.inr (he_eq ▸ heG)
  · rintro (h | h)
    · left; refine List.mem_map.mpr ⟨(V[i]'hi, V[j]'hj), List.mem_filter.mpr ⟨h, ?_⟩, Prod.ext hpi hpj⟩
      simp [List.getElem_mem hi, List.getElem_mem hj]
    · right; refine List.mem_map.mpr ⟨(V[j]'hj, V[i]'hi), List.mem_filter.mpr ⟨h, ?_⟩, Prod.ext hpj hpi⟩
      simp [List.getElem_mem hi, List.getElem_mem hj]

theorem inducedSubgraph_isForest {G : FinGraph} {V : List Nat} {hnd : V.Nodup}
    {hlt : ∀ v ∈ V, v < G.n} (hf : IsForest G) :
    IsForest (G.inducedSubgraph V hnd hlt) := by
  refine isForest_of_inj_embed (fun i => V.getD i 0) ?_ ?_ ?_ hf
  · intro i hi; rw [getD_eq_getElem V i 0 hi]; exact hlt _ (List.getElem_mem hi)
  · intro i j hi hj heq
    rw [getD_eq_getElem V i 0 hi, getD_eq_getElem V j 0 hj] at heq
    have := congrArg (findPosAux V 0) heq
    simpa [findPosAux_get hnd 0 i hi, findPosAux_get hnd 0 j hj] using this
  · intro i j hi hj hadj
    rw [getD_eq_getElem V i 0 hi, getD_eq_getElem V j 0 hj]
    exact (inducedSubgraph_adj hi hj).mp hadj

/-- Disjoint union of `G` with a fresh `K_2` edge `(G.n, G.n + 1)`. -/
def _root_.FcKernel.FinGraph.addDisjointK2 (G : FinGraph) : FinGraph where
  n := G.n + 2
  edges := G.edges ++ [(G.n, G.n + 1)]
  wf_lt := by
    intro e he; rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have := G.wf_lt e he; exact ⟨by omega, by omega, this.2.2⟩
    · exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨G.wf_nodup, by simp, fun a ha b hb heq => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst heq
    have := (G.wf_lt (G.n, G.n + 1) ha).1; omega
  wf_no_rev := by
    intro e he hrev; rw [List.mem_append, List.mem_singleton] at he hrev
    rcases he with he | rfl <;> rcases hrev with hr | hr
    · exact G.wf_no_rev e he hr
    · have := (G.wf_lt e he).1; have := congrArg Prod.snd hr; omega
    · have := (G.wf_lt (G.n + 1, G.n) hr).1; omega
    · have := congrArg Prod.fst hr; omega

theorem addDisjointK2_nu (G : FinGraph) : G.addDisjointK2.nu = G.nu + 1 := by
  let G' := G.addDisjointK2
  have he_lt : ∀ (j : Nat) (hj : j < G.edges.length),
      G'.edges[j]'(by simp [G', FinGraph.addDisjointK2]; omega) = G.edges[j]'hj := fun j hj => by
    simp only [G', FinGraph.addDisjointK2]; exact List.getElem_append_left hj
  have he_last : G'.edges[G.edges.length]'(by simp [G', FinGraph.addDisjointK2]) = (G.n, G.n + 1) := by
    simp only [G', FinGraph.addDisjointK2]
    rw [List.getElem_append_right (Nat.le_refl _)]; simp
  have hge : G.nu + 1 ≤ G'.nu := by
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    have hM' : G'.IsMatching (G.edges.length :: M) := by
      refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := hM.2.1 _ hm; omega, hM.1⟩, ?_, ?_⟩
      · intro j hj; rw [List.mem_cons] at hj
        rcases hj with rfl | hj; simp [G', FinGraph.addDisjointK2]
        have := hM.2.1 j hj; simp [G', FinGraph.addDisjointK2]; omega
      · intro j1 h1 j2 h2 hne hj1 hj2
        rw [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact (hne rfl).elim
        · have hj2G := hM.2.1 j2 h2; have hl := G.wf_lt G.edges[j2] (List.getElem_mem hj2G)
          rw [he_last, he_lt j2 hj2G]; exact ⟨by omega, by omega, by omega, by omega⟩
        · have hj1G := hM.2.1 j1 h1; have hl := G.wf_lt G.edges[j1] (List.getElem_mem hj1G)
          rw [he_last, he_lt j1 hj1G]; exact ⟨by omega, by omega, by omega, by omega⟩
        · have hj1G := hM.2.1 j1 h1; have hj2G := hM.2.1 j2 h2
          rw [he_lt j1 hj1G, he_lt j2 hj2G]; exact hM.2.2 j1 h1 j2 h2 hne hj1G hj2G
    have := matching_le_nu hM'; simp only [List.length_cons, hlen] at this; exact this
  have hle : G'.nu ≤ G.nu + 1 := by
    rcases exists_max_matching G' with ⟨M', hM', hlen⟩
    let M0 := M'.erase G.edges.length
    have hM0 : G.IsMatching M0 := by
      refine ⟨?_, ?_, ?_⟩
      · have hsub : ∀ (xs : List Nat), xs.Nodup → (xs.erase G.edges.length).Nodup := by
          intro xs; induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons y ys ih =>
            intro h; rw [List.nodup_cons] at h
            by_cases hy : y = G.edges.length
            · subst hy; simp [h.2]
            · simp only [List.erase, beq_false_of_ne hy, List.nodup_cons]
              exact ⟨fun hm => h.1 ((mem_erase_iff_of_nodup ys _ y h.2).mp hm).1, ih h.2⟩
        exact hsub M' hM'.1
      · intro j hj
        have ⟨hjm, hjne⟩ := (mem_erase_iff_of_nodup M' _ j hM'.1).mp hj
        have hjlt := hM'.2.1 j hjm; simp [G', FinGraph.addDisjointK2] at hjlt; omega
      · intro j1 h1 j2 h2 hne hj1 hj2
        have h1' := ((mem_erase_iff_of_nodup M' _ j1 hM'.1).mp h1).1
        have h2' := ((mem_erase_iff_of_nodup M' _ j2 hM'.1).mp h2).1
        have h := hM'.2.2 j1 h1' j2 h2' hne (by simp [G', FinGraph.addDisjointK2]; omega)
                    (by simp [G', FinGraph.addDisjointK2]; omega)
        rwa [he_lt j1 hj1, he_lt j2 hj2] at h
    have hM0_le := matching_le_nu hM0
    by_cases hmem : G.edges.length ∈ M'
    · have := erase_length_of_mem M' G.edges.length hmem
      simp only [M0] at hM0_le; omega
    · have : M0 = M' := by
        have haux : ∀ (xs : List Nat), G.edges.length ∉ xs → xs.erase G.edges.length = xs := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons y ys ih =>
            intro h; simp only [List.mem_cons, not_or] at h
            simp [List.erase, beq_false_of_ne (Ne.symm h.1), ih h.2]
        exact haux M' hmem
      rw [this] at hM0_le; omega
  exact Nat.le_antisymm hle hge

theorem addDisjointK2_phi (G : FinGraph) (hn : 1 ≤ G.n) :
    G.addDisjointK2.phi = G.phi + 3 := by
  unfold FinGraph.phi
  rw [addDisjointK2_nu]
  have hnu := two_mul_nu_le_n G
  simp only [FinGraph.addDisjointK2, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Lower bound for `G.addDisjointK2` via `lemma_P1_K2`! -/
theorem addDisjointK2_lb (G : FinGraph) (hn : 1 ≤ G.n) {k : Nat}
    (hlb : FcLB (protectedFn G) k) :
    FcLB (protectedFn G.addDisjointK2) (k + 3) := by
  let G' := G.addDisjointK2
  let h : BoolFn Nat := fun env => protectedFn G (fun y => if y < G.n then env y else env (y + 2))
  let x := G.n
  let y := G.n + 1
  let e := G.n + 2 + G.edges.length
  have heq : protectedFn G' = fun env => h env && (env x || env e) && (env y || env e) := by
    funext env
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, h, protectedFn_iff]
    have he_lt : ∀ (j : Nat) (hj : j < G.edges.length),
        G'.edges[j]'(by simp [G', FinGraph.addDisjointK2]; omega) = G.edges[j]'hj := fun j hj => by
      simp only [G', FinGraph.addDisjointK2]; exact List.getElem_append_left hj
    have he_last : G'.edges[G.edges.length]'(by simp [G', FinGraph.addDisjointK2]) = (G.n, G.n + 1) := by
      simp only [G', FinGraph.addDisjointK2]
      rw [List.getElem_append_right (Nat.le_refl _)]; simp
    constructor
    · intro hG'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro v hv
        rcases hG' v (by simp [G', FinGraph.addDisjointK2]; omega) with hsw | ⟨j, hj, hinc, henv⟩
        · left; simp [hv, hsw]
        · by_cases hjG : j < G.edges.length
          · right; rw [he_lt j hjG] at hinc
            refine ⟨j, hjG, hinc, ?_⟩
            have hnot : ¬ (G.n + j < G.n) := by omega
            have heq_idx : G.n + j + 2 = G'.n + j := by simp [G', FinGraph.addDisjointK2]; omega
            simp [hnot, heq_idx, henv]
          · exfalso
            have hj_eq : j = G.edges.length := by simp [G', FinGraph.addDisjointK2] at hj; omega
            subst hj_eq; rw [he_last, edgeIncident_iff] at hinc; omega
      · rcases hG' x (by simp [G', FinGraph.addDisjointK2, x]) with hsw | ⟨j, hj, hinc, henv⟩
        · exact Or.inl hsw
        · right
          have hj_eq : j = G.edges.length := by
            by_cases hjG : j < G.edges.length
            · exfalso; rw [he_lt j hjG, edgeIncident_iff] at hinc
              have := G.wf_lt G.edges[j] (List.getElem_mem hjG); omega
            · simp [G', FinGraph.addDisjointK2] at hj; omega
          subst hj_eq; exact henv
      · rcases hG' y (by simp [G', FinGraph.addDisjointK2, y]) with hsw | ⟨j, hj, hinc, henv⟩
        · exact Or.inl hsw
        · right
          have hj_eq : j = G.edges.length := by
            by_cases hjG : j < G.edges.length
            · exfalso; rw [he_lt j hjG, edgeIncident_iff] at hinc
              have := G.wf_lt G.edges[j] (List.getElem_mem hjG); omega
            · simp [G', FinGraph.addDisjointK2] at hj; omega
          subst hj_eq; exact henv
    · rintro ⟨⟨hB, hx⟩, hy⟩ v hv
      by_cases hvG : v < G.n
      · rcases hB v hvG with hsw | ⟨j, hj, hinc, henv⟩
        · left; simp [hvG] at hsw; exact hsw
        · right
          have hnot : ¬ (G.n + j < G.n) := by omega
          have heq_idx : G.n + j + 2 = G'.n + j := by simp [G', FinGraph.addDisjointK2]; omega
          simp only [hnot, ite_false, heq_idx] at henv
          exact ⟨j, by simp [G', FinGraph.addDisjointK2]; omega, by rw [he_lt j hj]; exact hinc, henv⟩
      · by_cases hvx : v = G.n
        · subst hvx
          rcases hx with hsw | hev
          · exact Or.inl hsw
          · exact Or.inr ⟨G.edges.length, by simp [G', FinGraph.addDisjointK2],
              by rw [he_last, edgeIncident_iff]; exact Or.inl rfl, hev⟩
        · have hvy : v = G.n + 1 := by simp [G', FinGraph.addDisjointK2] at hv; omega
          subst hvy
          rcases hy with hsw | hev
          · exact Or.inl hsw
          · exact Or.inr ⟨G.edges.length, by simp [G', FinGraph.addDisjointK2],
              by rw [he_last, edgeIncident_iff]; exact Or.inr rfl, hev⟩
  rw [heq]
  have hh_ind : ∀ (w : Nat), w = x ∨ w = y ∨ w = e → ∀ env c, h (update env w c) = h env := by
    intro w hw env c
    simp only [h]
    apply Bool.eq_iff_iff.mpr; rw [protectedFn_iff, protectedFn_iff]
    have hsw : ∀ v < G.n, update env w c v = env v := fun v hv => by
      apply update_other; rcases hw with rfl | rfl | rfl <;> omega
    have hed : ∀ j < G.edges.length, update env w c (G.n + j + 2) = env (G.n + j + 2) := fun j hj => by
      apply update_other; rcases hw with rfl | rfl | rfl <;> omega
    constructor <;> intro hm v hv <;> rcases hm v hv with h1 | ⟨j, hj, hinc, h2⟩
    · left; simp only [hv, ite_true] at h1 ⊢; rw [hsw v hv] at h1; exact h1
    · right; refine ⟨j, hj, hinc, ?_⟩
      simp only [show ¬ (G.n + j < G.n) by omega, ite_false] at h2 ⊢; rw [hed j hj] at h2; exact h2
    · left; simp only [hv, ite_true] at h1 ⊢; rw [hsw v hv]; exact h1
    · right; refine ⟨j, hj, hinc, ?_⟩
      simp only [show ¬ (G.n + j < G.n) by omega, ite_false] at h2 ⊢; rw [hed j hj]; exact h2
  have hh_lb : FcLB h k := by
    refine fcLB_of_mapVars (fun z => if z < G.n then z else z - 2) ?_ hlb
    intro env; simp only [h]; congr 1; funext z
    by_cases hz : z < G.n
    · simp [hz]
    · simp [hz, show ¬ (z + 2 < G.n) by omega]
  have hh_nc : NonConst h := by
    rcases protectedFn_nonConst hn with ⟨e1, e2, hne⟩
    refine ⟨fun z => if z < G.n then e1 z else e1 (z - 2),
            fun z => if z < G.n then e2 z else e2 (z - 2), ?_⟩
    simp only [h]
    have hcongr : ∀ (f : Nat → Bool),
        (fun z => if z < G.n then (if z < G.n then f z else f (z - 2)) else (if z + 2 < G.n then f (z + 2) else f (z + 2 - 2))) = f := by
      intro f; funext z; by_cases hz : z < G.n
      · simp [hz]
      · simp [hz, show ¬ (z + 2 < G.n) by omega]
    rw [hcongr e1, hcongr e2]; exact hne
  have hh_nodep : ∀ (w : Nat), w = x ∨ w = y ∨ w = e → ¬ DependsOn h w := fun w hw ⟨env, hne⟩ =>
    hne (by rw [hh_ind w hw env false, hh_ind w hw env true])
  exact lemma_P1_K2 (by omega) (by omega) (by omega) hh_nc
    (hh_nodep x (Or.inl rfl)) (hh_nodep y (Or.inr (Or.inl rfl))) (hh_nodep e (Or.inr (Or.inr rfl)))
    hh_lb

/-- Deleting an isolated vertex (`deg v = 0`) preserves `|E|` and `ν`, decreasing `Φ` by `1`. -/
theorem deleteIsolated_phi {G : FinGraph} {v : Nat} (hv : v < G.n)
    (hd : G.deg v = 0) (hn : 2 ≤ G.n) :
    (G.deleteVertex v hv).phi + 1 = G.phi := by
  let G0 := G.deleteVertex v hv
  have hno_inc : ∀ e ∈ G.edges, edgeIncident e v = false := by
    intro e he
    cases h : edgeIncident e v
    · rfl
    · exfalso
      rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
      have hj_mem := (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, h⟩
      have : 1 ≤ G.deg v := by
        unfold FinGraph.deg
        cases hinc : incidentEdgeIdxs G.edges v with
        | nil => rw [hinc] at hj_mem; simp at hj_mem
        | cons _ _ => simp
      omega
  have hfilt : G.edges.filter (fun e => !edgeIncident e v) = G.edges := by
    have haux : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, edgeIncident e v = false) →
        l.filter (fun e => !edgeIncident e v) = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro h; simp [List.filter, h a (List.mem_cons_self ..), ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    exact haux G.edges hno_inc
  have he_len : G0.edges.length = G.edges.length := by
    simp [G0, FinGraph.deleteVertex, deleteVertexEdges, hfilt]
  have he_get : ∀ (j : Nat) (hj : j < G.edges.length),
      G0.edges[j]'(by rw [he_len]; exact hj) = (shiftDownVert v (G.edges[j]'hj).1, shiftDownVert v (G.edges[j]'hj).2) := by
    intro j hj
    simp only [G0, FinGraph.deleteVertex, deleteVertexEdges, hfilt, List.getElem_map]
  have hnu : G0.nu = G.nu := by
    have h1 : G0.nu ≤ G.nu := by
      rcases exists_max_matching G0 with ⟨M, hM, hlen⟩
      have hMG : G.IsMatching M := by
        refine ⟨hM.1, fun j hj => he_len ▸ hM.2.1 j hj, ?_⟩
        intro j1 h1 j2 h2 hne hj1 hj2
        have h := hM.2.2 j1 h1 j2 h2 hne (he_len.symm ▸ hj1) (he_len.symm ▸ hj2)
        rw [he_get j1 hj1, he_get j2 hj2] at h
        exact ⟨fun e => h.1 (congrArg (shiftDownVert v) e),
               fun e => h.2.1 (congrArg (shiftDownVert v) e),
               fun e => h.2.2.1 (congrArg (shiftDownVert v) e),
               fun e => h.2.2.2 (congrArg (shiftDownVert v) e)⟩
      have := matching_le_nu hMG; omega
    have h2 : G.nu ≤ G0.nu := by
      rcases exists_max_matching G with ⟨M, hM, hlen⟩
      have hM0 : G0.IsMatching M := by
        refine ⟨hM.1, fun j hj => he_len.symm ▸ hM.2.1 j hj, ?_⟩
        intro j1 h1 j2 h2 hne hj1 hj2
        have hj1G : j1 < G.edges.length := he_len ▸ hj1
        have hj2G : j2 < G.edges.length := he_len ▸ hj2
        have h := hM.2.2 j1 h1 j2 h2 hne hj1G hj2G
        have hi1 := hno_inc _ (List.getElem_mem hj1G)
        have hi2 := hno_inc _ (List.getElem_mem hj2G)
        have hne11 : (G.edges[j1]'hj1G).1 ≠ v := fun e => by simp [edgeIncident, e] at hi1
        have hne12 : (G.edges[j1]'hj1G).2 ≠ v := fun e => by simp [edgeIncident, e] at hi1
        have hne21 : (G.edges[j2]'hj2G).1 ≠ v := fun e => by simp [edgeIncident, e] at hi2
        have hne22 : (G.edges[j2]'hj2G).2 ≠ v := fun e => by simp [edgeIncident, e] at hi2
        rw [he_get j1 hj1G, he_get j2 hj2G]
        exact ⟨fun e => h.1 (shiftDown_inj hne11 hne21 e),
               fun e => h.2.1 (shiftDown_inj hne11 hne22 e),
               fun e => h.2.2.1 (shiftDown_inj hne12 hne21 e),
               fun e => h.2.2.2 (shiftDown_inj hne12 hne22 e)⟩
      have := matching_le_nu hM0; omega
    omega
  change G0.phi + 1 = G.phi
  unfold FinGraph.phi
  rw [he_len, hnu]
  have hnu_le := two_mul_nu_le_n G0
  rw [hnu] at hnu_le
  simp only [G0, FinGraph.deleteVertex] at hnu_le ⊢
  omega

theorem deleteIsolated_lb {G : FinGraph} {v k : Nat} (hv : v < G.n)
    (hd : G.deg v = 0) (hn : 2 ≤ G.n)
    (hlb : FcLB (protectedFn (G.deleteVertex v hv)) k) :
    FcLB (protectedFn G) (k + 1) := by
  have hres := fcLB_restrict_switch_true_of_deleteVertex hv hlb
  rw [hd, Nat.add_zero] at hres
  have hnc : NonConst (restrictFn (protectedFn G) v true) := by
    let w := if v = 0 then 1 else 0
    have hw_lt : w < G.n := by unfold w; split <;> omega
    have hw_ne : w ≠ v := by unfold w; split <;> omega
    refine ⟨fun _ => true, fun y => decide (y < G.n ∧ y ≠ w), ?_⟩
    simp only [restrictFn]
    have ht : protectedFn G (update (fun _ => true) v true) = true :=
      (protectedFn_iff G _).mpr (fun z _ => Or.inl (by by_cases h : z = v <;> simp [update, h]))
    have hf : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ w)) v true) = false := by
      cases h : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ w)) v true)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp h w hw_lt with h1 | ⟨j, _, _, h2⟩
        · simp [update, hw_ne] at h1
        · simp [update, show G.n + j ≠ v by omega, show ¬ (G.n + j < G.n) by omega] at h2
    rw [ht, hf]; decide
  exact pin1_add (protectedFn_dependsOn_switch hv) hnc hres

/-! ### Theorem 2: Exact `FC` Complexity of ALL Protected Trees & Forests -/

theorem theorem2_forests_lb : ∀ (n : Nat) (G : FinGraph),
    G.n = n → 1 ≤ G.n → IsForest G → FcLB (protectedFn G) G.phi := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro G hGn hn hf
    -- Case 0: `G.n = 1`
    by_cases hn1 : G.n = 1
    · have hemp : G.edges = [] := by
        cases he : G.edges with
        | nil => rfl
        | cons e _ =>
          have ⟨h1, h2, h3⟩ := G.wf_lt e (by rw [he]; exact List.mem_cons_self ..)
          omega
      have hphi0 : G.phi = 0 := by
        unfold FinGraph.phi; rw [hemp, hn1]; simp
      rw [hphi0]; exact fcLB_zero _
    have hn2 : 2 ≤ G.n := by omega
    -- Case 1: Isolated vertex (`∃ v < G.n, G.deg v = 0`)
    by_cases hiso : ∃ v < G.n, G.deg v = 0
    · rcases hiso with ⟨v, hv, hdv⟩
      let G0 := G.deleteVertex v hv
      have hG0_lt : G0.n < n := by simp [G0, FinGraph.deleteVertex]; omega
      have hG0_pos : 1 ≤ G0.n := by simp [G0, FinGraph.deleteVertex]; omega
      have hG0_f : IsForest G0 := by
        refine isForest_of_inj_embed (shiftUpVert v) ?_ ?_ ?_ hf
        · intro a ha; simp only [G0, FinGraph.deleteVertex] at ha
          unfold shiftUpVert; split <;> omega
        · intro a b _ _ heq
          have := congrArg (shiftDownVert v) heq
          simpa [shiftDownVert_shiftUpVert] using this
        · intro a b _ _ hadj
          rcases hadj with h | h <;>
            rcases List.mem_map.mp h with ⟨e, hef, hpair⟩ <;>
            rcases List.mem_filter.mp hef with ⟨heG, hnot⟩
          · simp only [Bool.not_eq_true'] at hnot
            have h1 : e.1 ≠ v := fun z => by simp [edgeIncident, z] at hnot
            have h2 : e.2 ≠ v := fun z => by simp [edgeIncident, z] at hnot
            have h1' : shiftDownVert v e.1 = a := congrArg Prod.fst hpair
            have h2' : shiftDownVert v e.2 = b := congrArg Prod.snd hpair
            have ha' : shiftUpVert v a = e.1 := by rw [← h1', shiftUpVert_shiftDownVert h1]
            have hb' : shiftUpVert v b = e.2 := by rw [← h2', shiftUpVert_shiftDownVert h2]
            exact Or.inl (by rw [ha', hb']; exact heG)
          · simp only [Bool.not_eq_true'] at hnot
            have h1 : e.1 ≠ v := fun z => by simp [edgeIncident, z] at hnot
            have h2 : e.2 ≠ v := fun z => by simp [edgeIncident, z] at hnot
            have h1' : shiftDownVert v e.1 = b := congrArg Prod.fst hpair
            have h2' : shiftDownVert v e.2 = a := congrArg Prod.snd hpair
            have ha' : shiftUpVert v a = e.2 := by rw [← h2', shiftUpVert_shiftDownVert h2]
            have hb' : shiftUpVert v b = e.1 := by rw [← h1', shiftUpVert_shiftDownVert h1]
            exact Or.inr (by rw [ha', hb']; exact heG)
      have hlb0 := ih G0.n hG0_lt G0 rfl hG0_pos hG0_f
      have hlb := deleteIsolated_lb hv hdv hn2 hlb0
      rw [deleteIsolated_phi hv hdv hn2] at hlb
      exact hlb
    have hdeg1 : ∀ v < G.n, 1 ≤ G.deg v := fun v hv =>
      Classical.byContradiction fun h => hiso ⟨v, hv, by omega⟩
    -- Case 2: Isolated `K_2` component (`∃ j < |E|, deg e.1 = 1 ∧ deg e.2 = 1`)
    by_cases hK2 : ∃ (j : Nat) (hj : j < G.edges.length),
        G.deg (G.edges[j]'hj).1 = 1 ∧ G.deg (G.edges[j]'hj).2 = 1
    · rcases hK2 with ⟨j, hj, hd1, hd2⟩
      let u := (G.edges[j]'hj).1
      let v := (G.edges[j]'hj).2
      have hlt := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
      have hu : u < G.n := hlt.1; have hv : v < G.n := hlt.2.1; have huv : u ≠ v := hlt.2.2
      have huv_adj : G.adj u v := Or.inl (List.getElem_mem hj)
      by_cases hn_eq2 : G.n = 2
      · -- `G = K_2`: `|E| = 1`, `ν = 1`, `Φ = 2`, proved by `ess_rule` on `[0, 1, 2]`!
        have he1 : G.edges.length = 1 := by
          have hs := sum_deg_eq_two_edges G
          have hrange2 : List.range G.n = [0, 1] := by rw [hn_eq2]; rfl
          rw [hrange2] at hs
          have hdu_eq : G.deg 0 = 1 ∧ G.deg 1 = 1 := by
            have : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by omega
            rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact ⟨h0 ▸ hd1, h1 ▸ hd2⟩
            · exact ⟨h1 ▸ hd2, h0 ▸ hd1⟩
          simp [hdu_eq.1, hdu_eq.2] at hs; omega
        have hnu1 : G.nu = 1 := by
          have hle := two_mul_nu_le_n G
          have hge : 1 ≤ G.nu := matching_le_nu (M := [0])
            ⟨by simp, fun x hx => by simp at hx; subst hx; omega, fun x hx y hy hne => by simp at hx hy; omega⟩
          omega
        have hphi2 : G.phi = 2 := by unfold FinGraph.phi; rw [he1, hn_eq2, hnu1]
        rw [hphi2]
        have hess := ess_rule (f := protectedFn G) (vars := [0, 1, 2]) (by decide) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact protectedFn_dependsOn_switch (by omega)
          · exact protectedFn_dependsOn_switch (by omega)
          · have h2eq : G.n + 0 = 2 := by omega
            rw [← h2eq]
            exact protectedFn_dependsOn_edge (G := G) (j := 0) (by omega))
        simpa using hess
      · -- `G.n ≥ 3`: peel `{u, v}` via `inducedSubgraph` + `addDisjointK2` + `lemma_P1_K2`!
        let V0 := (List.range G.n).filter (fun w => decide (w ≠ u ∧ w ≠ v))
        have hV0_nd : V0.Nodup := nodup_filter _ List.nodup_range
        have hV0_lt : ∀ w ∈ V0, w < G.n := fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1
        have hV0_mem : ∀ w, w ∈ V0 ↔ w < G.n ∧ w ≠ u ∧ w ≠ v := fun w => by
          simp [V0, List.mem_filter, List.mem_range]
        have hV0_len : V0.length + 2 = G.n := by
          have hnd_all : (V0 ++ [u, v]).Nodup := by
            rw [List.nodup_append]; refine ⟨hV0_nd, by simp [huv], fun a ha b hb heq => ?_⟩
            subst heq; have h := (hV0_mem a).mp ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl; exact h.2.1 rfl; exact h.2.2 rfl
          have hiff : ∀ w, w ∈ V0 ++ [u, v] ↔ w ∈ List.range G.n := fun w => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hV0_mem, List.mem_range]
            constructor
            · rintro (⟨h, _, _⟩ | rfl | rfl); exact h; exact hu; exact hv
            · intro h; by_cases h1 : w = u; exact Or.inr (Or.inl h1)
              by_cases h2 : w = v; exact Or.inr (Or.inr h2)
              exact Or.inl ⟨h, h1, h2⟩
          have := nodup_length_eq hnd_all List.nodup_range hiff
          simpa [List.length_append, List.length_range] using this
        let G0 := G.inducedSubgraph V0 hV0_nd hV0_lt
        have hG0_lt : G0.n < n := by simp [G0, FinGraph.inducedSubgraph]; omega
        have hG0_pos : 1 ≤ G0.n := by simp [G0, FinGraph.inducedSubgraph]; omega
        have hG0_f : IsForest G0 := inducedSubgraph_isForest hf
        have hlb0 := ih G0.n hG0_lt G0 rfl hG0_pos hG0_f
        have hlbK2 := addDisjointK2_lb G0 hG0_pos hlb0
        -- Build `GraphIso G0.addDisjointK2 G` via `graphIso_of_vertBij`!
        let vfwd : Nat → Nat := fun i =>
          if i < V0.length then V0.getD i 0 else if i = V0.length then u else v
        let vbwd : Nat → Nat := fun w =>
          if w = u then V0.length else if w = v then V0.length + 1 else findPosAux V0 0 w
        have hiso : GraphIso G0.addDisjointK2 G := by
          refine graphIso_of_vertBij (by simp [G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph]; omega)
            vfwd vbwd ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph] at hi
            by_cases h1 : i < V0.length
            · simp only [vfwd, h1, ite_true, getD_eq_getElem V0 i 0 h1]; exact hV0_lt _ (List.getElem_mem h1)
            · by_cases h2 : i = V0.length
              · simp [vfwd, h2, hu]
              · simp [vfwd, h1, h2, hv]
          · intro w hw
            by_cases h1 : w = u
            · simp [vbwd, h1, G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph]
            · by_cases h2 : w = v
              · subst h2
                simp only [vbwd, h1, ite_false, ite_true, G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph]
                omega
              · have hmem : w ∈ V0 := (hV0_mem w).mpr ⟨hw, h1, h2⟩
                have := (findPosAux_lt_of_mem hV0_nd hmem).1
                simp only [vbwd, h1, h2, ite_false, G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph]; omega
          · intro i hi; simp only [G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph] at hi
            by_cases h1 : i < V0.length
            · have hm := List.getElem_mem h1; have hne := (hV0_mem _).mp hm
              simp only [vfwd, h1, ite_true, getD_eq_getElem V0 i 0 h1, vbwd, hne.2.1, hne.2.2, ite_false]
              simpa using findPosAux_get hV0_nd 0 i h1
            · by_cases h2 : i = V0.length
              · subst h2; simp [vfwd, vbwd]
              · have h3 : i = V0.length + 1 := by omega
                simp only [vfwd, h1, h2, ite_false, vbwd, huv.symm, ite_true]
                omega
          · intro w hw
            by_cases h1 : w = u
            · subst h1; simp [vbwd, vfwd]
            · by_cases h2 : w = v
              · subst h2; simp [vbwd, vfwd, h1, show ¬ (V0.length + 1 < V0.length) by omega]
              · have hmem : w ∈ V0 := (hV0_mem w).mpr ⟨hw, h1, h2⟩
                have hp := findPosAux_lt_of_mem hV0_nd hmem
                simp only [vbwd, h1, h2, ite_false, vfwd, hp.1, ite_true, getD_eq_getElem V0 _ 0 hp.1, hp.2]
          · intro a b ha hb
            simp only [G0, FinGraph.addDisjointK2, FinGraph.inducedSubgraph] at ha hb
            have hK2_adj : ∀ x y, G0.addDisjointK2.adj x y ↔
                G0.adj x y ∨ (x = V0.length ∧ y = V0.length + 1) ∨ (x = V0.length + 1 ∧ y = V0.length) := by
              intro x y; unfold FinGraph.adj; simp only [FinGraph.addDisjointK2, List.mem_append, List.mem_singleton,
                G0, FinGraph.inducedSubgraph, Prod.mk.injEq]
              constructor
              · rintro ((h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩))
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · rintro ((h | h) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            rw [hK2_adj]
            by_cases ha1 : a < V0.length <;> by_cases hb1 : b < V0.length
            · simp only [vfwd, ha1, hb1, ite_true, getD_eq_getElem V0 a 0 ha1, getD_eq_getElem V0 b 0 hb1]
              have hne_a : a ≠ V0.length ∧ a ≠ V0.length + 1 := ⟨by omega, by omega⟩
              simp only [hne_a.1, hne_a.2, false_and, or_false]
              exact inducedSubgraph_adj ha1 hb1
            · have ha_mem := List.getElem_mem ha1; have ha_p := (hV0_mem _).mp ha_mem
              have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).2; simp [G0, FinGraph.inducedSubgraph] at this; omega
              simp only [hno_G0, show a ≠ V0.length by omega, show a ≠ V0.length + 1 by omega, false_and, or_false]
              simp only [vfwd, ha1, hb1, ite_true, ite_false, getD_eq_getElem V0 a 0 ha1]
              constructor
              · intro hf'; cases hf'
              · intro hadj'
                by_cases hb2 : b = V0.length
                · simp only [hb2, ite_true] at hadj'
                  exact ha_p.2.2 (unique_neighbor_of_deg_one hd1 huv_adj (adj_symm hadj'))
                · simp only [hb2, ite_false] at hadj'
                  exact ha_p.2.1 (unique_neighbor_of_deg_one hd2 (adj_symm huv_adj) (adj_symm hadj'))
            · have hb_mem := List.getElem_mem hb1; have hb_p := (hV0_mem _).mp hb_mem
              have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).1; simp [G0, FinGraph.inducedSubgraph] at this; omega
              simp only [hno_G0, show b ≠ V0.length by omega, show b ≠ V0.length + 1 by omega, and_false, or_false]
              simp only [vfwd, ha1, hb1, ite_true, ite_false, getD_eq_getElem V0 b 0 hb1]
              constructor
              · intro hf'; cases hf'
              · intro hadj'
                by_cases ha2 : a = V0.length
                · simp only [ha2, ite_true] at hadj'
                  exact hb_p.2.2 (unique_neighbor_of_deg_one hd1 huv_adj hadj')
                · simp only [ha2, ite_false] at hadj'
                  exact hb_p.2.1 (unique_neighbor_of_deg_one hd2 (adj_symm huv_adj) hadj')
            · have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).1; simp [G0, FinGraph.inducedSubgraph] at this; omega
              simp only [hno_G0, false_or, vfwd, ha1, hb1, ite_false]
              by_cases ha2 : a = V0.length <;> by_cases hb2 : b = V0.length
              · simp [ha2, hb2]; exact fun h => adj_ne h rfl
              · have hb3 : b = V0.length + 1 := by omega
                simp [ha2, hb3, huv_adj]
              · have ha3 : a = V0.length + 1 := by omega
                simp [hb2, ha3, adj_symm huv_adj]
              · have ha3 : a = V0.length + 1 := by omega
                have hb3 : b = V0.length + 1 := by omega
                simp [ha3, hb3]; exact fun h => adj_ne h rfl
        have hlbG := fcLB_of_graphIso hiso hlbK2
        rw [← addDisjointK2_phi G0 hG0_pos, hiso.phi_eq] at hlbG
        exact hlbG
    -- Case 3: Unified Longest-Simple-Path Star Peeling via Theorem 1!
    · have hno_K2' : ∀ (j : Nat) (hj : j < G.edges.length),
          ¬ (G.deg (G.edges[j]'hj).1 = 1 ∧ G.deg (G.edges[j]'hj).2 = 1) :=
        fun j hj h => hK2 ⟨j, hj, h⟩
      rcases forest_star_witness hf hn2 hdeg1 hno_K2' with ⟨p, u, hp, hu, hpu_ne, hpu_adj, hW_pos, hW_leaf⟩
      let W := (G.neighbors u).erase p
      have hW_nd : W.Nodup := by
        have hsub : ∀ (xs : List Nat), xs.Nodup → (xs.erase p).Nodup := by
          intro xs; induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons y ys ih =>
            intro h; rw [List.nodup_cons] at h
            by_cases hy : y = p
            · subst hy; simp [h.2]
            · simp only [List.erase, beq_false_of_ne hy, List.nodup_cons]
              exact ⟨fun hm => h.1 ((mem_erase_iff_of_nodup ys p y h.2).mp hm).1, ih h.2⟩
        exact hsub _ (neighbors_nodup G u)
      have hW_lt : ∀ w ∈ W, w < G.n := fun w hw => (adj_lt (hW_leaf w hw).2).2
      have hW_no_u : u ∉ W := fun hm => adj_ne (hW_leaf u hm).2 rfl
      have hW_no_p : p ∉ W := fun hm => ((mem_erase_iff_of_nodup _ p p (neighbors_nodup G u)).mp hm).2 rfl
      let V0 := (List.range G.n).filter (fun v => decide (v ≠ u ∧ !W.contains v))
      have hV0_nd : V0.Nodup := nodup_filter _ List.nodup_range
      have hV0_lt : ∀ v ∈ V0, v < G.n := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
      have hV0_mem : ∀ v, v ∈ V0 ↔ v < G.n ∧ v ≠ u ∧ v ∉ W := fun v => by
        simp [V0, List.mem_filter, List.mem_range]
      have hp_in_V0 : p ∈ V0 := (hV0_mem p).mpr ⟨hp, hpu_ne, hW_no_p⟩
      have hV0_len : V0.length + 1 + W.length = G.n := by
        have hnd_all : (V0 ++ (u :: W)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hV0_nd, List.nodup_cons.mpr ⟨hW_no_u, hW_nd⟩, fun a ha b hb heq => ?_⟩
          subst heq; have h := (hV0_mem a).mp ha
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb; exact h.2.1 rfl; exact h.2.2 hb
        have hiff : ∀ v, v ∈ V0 ++ (u :: W) ↔ v ∈ List.range G.n := fun v => by
          simp only [List.mem_append, List.mem_cons, hV0_mem, List.mem_range]
          constructor
          · rintro (⟨h, _, _⟩ | rfl | hw); exact h; exact hu; exact hW_lt v hw
          · intro h; by_cases h1 : v = u; exact Or.inr (Or.inl h1)
            by_cases h2 : v ∈ W; exact Or.inr (Or.inr h2)
            exact Or.inl ⟨h, h1, h2⟩
        have := nodup_length_eq hnd_all List.nodup_range hiff
        simp only [List.length_append, List.length_cons, List.length_range] at this
        omega
      let G0 := G.inducedSubgraph V0 hV0_nd hV0_lt
      have hG0_lt : G0.n < n := by simp [G0, FinGraph.inducedSubgraph]; omega
      have hp'_spec := findPosAux_lt_of_mem hV0_nd hp_in_V0
      let p' := findPosAux V0 0 p
      have hp'_lt : p' < G0.n := hp'_spec.1
      have hG0_pos : 1 ≤ G0.n := by omega
      have hG0_f : IsForest G0 := inducedSubgraph_isForest hf
      have hlb0 := ih G0.n hG0_lt G0 rfl hG0_pos hG0_f
      have hlbStar := (theorem1_star_attach_lb G0 hp'_lt hW_pos hlb0).1
      -- Build `GraphIso (G0.starAttach p' hp'_lt W.length) G` via `graphIso_of_vertBij`!
      let Gstar := G0.starAttach p' hp'_lt W.length
      let vfwd : Nat → Nat := fun i =>
        if i < V0.length then V0.getD i 0
        else if i = V0.length then u
        else W.getD (i - (V0.length + 1)) 0
      let vbwd : Nat → Nat := fun v =>
        if v = u then V0.length
        else if W.contains v then V0.length + 1 + findPosAux W 0 v
        else findPosAux V0 0 v
      have hiso : GraphIso Gstar G := by
        refine graphIso_of_vertBij (by simp [Gstar, G0, FinGraph.starAttach, FinGraph.inducedSubgraph]; omega)
          vfwd vbwd ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Gstar, G0, FinGraph.starAttach, FinGraph.inducedSubgraph] at hi
          by_cases h1 : i < V0.length
          · simp only [vfwd, h1, ite_true, getD_eq_getElem V0 i 0 h1]; exact hV0_lt _ (List.getElem_mem h1)
          · by_cases h2 : i = V0.length
            · simp [vfwd, h2, hu]
            · have hiW : i - (V0.length + 1) < W.length := by omega
              simp only [vfwd, h1, h2, ite_false, getD_eq_getElem W _ 0 hiW]; exact hW_lt _ (List.getElem_mem hiW)
        · intro v hv
          simp only [Gstar, G0, FinGraph.starAttach, FinGraph.inducedSubgraph]
          by_cases h1 : v = u
          · simp [vbwd, h1]; omega
          · by_cases h2 : v ∈ W
            · have hpW := (findPosAux_lt_of_mem hW_nd h2).1
              have hc : W.contains v = true := List.contains_iff_mem.mpr h2
              simp only [vbwd, h1, hc, ite_false, ite_true]; omega
            · have hc : W.contains v = false := by
                cases h : W.contains v; rfl; exact (h2 (List.contains_iff_mem.mp h)).elim
              have hm : v ∈ V0 := (hV0_mem v).mpr ⟨hv, h1, h2⟩
              have hp0 := (findPosAux_lt_of_mem hV0_nd hm).1
              simp only [vbwd, h1, hc, Bool.false_eq_true, ite_false]; omega
        · intro i hi; simp only [Gstar, G0, FinGraph.starAttach, FinGraph.inducedSubgraph] at hi
          by_cases h1 : i < V0.length
          · have hm := List.getElem_mem h1; have hp0 := (hV0_mem _).mp hm
            have hc : W.contains (V0[i]'h1) = false := by
              cases h : W.contains (V0[i]'h1); rfl; exact (hp0.2.2 (List.contains_iff_mem.mp h)).elim
            simp only [vfwd, h1, ite_true, getD_eq_getElem V0 i 0 h1, vbwd, hp0.2.1, hc, Bool.false_eq_true, ite_false]
            simpa using findPosAux_get hV0_nd 0 i h1
          · by_cases h2 : i = V0.length
            · subst h2; simp [vfwd, vbwd]
            · have hiW : i - (V0.length + 1) < W.length := by omega
              have hm := List.getElem_mem hiW
              have hneu : W[i - (V0.length + 1)]'hiW ≠ u := fun e => hW_no_u (e ▸ hm)
              have hc : W.contains (W[i - (V0.length + 1)]'hiW) = true := List.contains_iff_mem.mpr hm
              simp only [vfwd, h1, h2, ite_false, getD_eq_getElem W _ 0 hiW, vbwd, hneu, hc, ite_true]
              have hpos := findPosAux_get hW_nd 0 (i - (V0.length + 1)) hiW
              simp only [Nat.zero_add] at hpos; rw [hpos]; omega
        · intro v hv
          by_cases h1 : v = u
          · subst h1; simp [vbwd, vfwd]
          · by_cases h2 : v ∈ W
            · have hc : W.contains v = true := List.contains_iff_mem.mpr h2
              have hpW := findPosAux_lt_of_mem hW_nd h2
              have hnot1 : ¬ (V0.length + 1 + findPosAux W 0 v < V0.length) := by omega
              have hne2 : V0.length + 1 + findPosAux W 0 v ≠ V0.length := by omega
              have hsub : V0.length + 1 + findPosAux W 0 v - (V0.length + 1) = findPosAux W 0 v := by omega
              simp only [vbwd, h1, hc, ite_false, ite_true, vfwd, hnot1, hne2, hsub,
                getD_eq_getElem W _ 0 hpW.1, hpW.2]
            · have hc : W.contains v = false := by
                cases h : W.contains v; rfl; exact (h2 (List.contains_iff_mem.mp h)).elim
              have hm : v ∈ V0 := (hV0_mem v).mpr ⟨hv, h1, h2⟩
              have hp0 := findPosAux_lt_of_mem hV0_nd hm
              simp only [vbwd, h1, hc, Bool.false_eq_true, ite_false, vfwd, hp0.1, ite_true,
                getD_eq_getElem V0 _ 0 hp0.1, hp0.2]
        · intro a b ha hb
          simp only [Gstar, G0, FinGraph.starAttach, FinGraph.inducedSubgraph] at ha hb
          have hStar_adj : ∀ x y, Gstar.adj x y ↔
              G0.adj x y ∨
              (x = p' ∧ y = V0.length) ∨ (x = V0.length ∧ y = p') ∨
              (x = V0.length ∧ V0.length + 1 ≤ y ∧ y < V0.length + 1 + W.length) ∨
              (y = V0.length ∧ V0.length + 1 ≤ x ∧ x < V0.length + 1 + W.length) := by
            intro x y
            unfold FinGraph.adj
            simp only [Gstar, FinGraph.starAttach, G0, FinGraph.inducedSubgraph, List.mem_append,
              List.mem_singleton, List.mem_map, List.mem_range, Prod.mk.injEq]
            constructor
            · rintro (((h | h) | ⟨k, hk, h⟩) | ((h | h) | ⟨k, hk, h⟩))
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.symm, by omega, by omega⟩)))
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.symm, by omega, by omega⟩)))
            · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
              · rcases h with h | h
                · exact Or.inl (Or.inl (Or.inl h))
                · exact Or.inr (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inl (Or.inr ⟨y - (V0.length + 1), by omega, rfl, by omega⟩)
              · exact Or.inr (Or.inr ⟨x - (V0.length + 1), by omega, rfl, by omega⟩)
          rw [hStar_adj]
          -- Helper: for `v ∈ V0`, `G.adj v u ↔ v = p`!
          have hadj_V0_u : ∀ v ∈ V0, G.adj v u ↔ v = p := by
            intro v hv0
            have hv_p := (hV0_mem v).mp hv0
            constructor
            · intro hvu
              have hvn : v ∈ G.neighbors u := (mem_neighbors_iff G u v).mpr (adj_symm hvu)
              apply Classical.byContradiction; intro hvp
              exact hv_p.2.2 ((mem_erase_iff_of_nodup _ p v (neighbors_nodup G u)).mpr ⟨hvn, hvp⟩)
            · intro hvp; subst hvp; exact hpu_adj
          -- Helper: for `w ∈ W`, `G.adj w z ↔ z = u`!
          have hadj_W : ∀ w ∈ W, ∀ z, G.adj w z ↔ z = u := by
            intro w hw z
            have ⟨hdw, huw⟩ := hW_leaf w hw
            constructor
            · intro hwz; exact unique_neighbor_of_deg_one hdw (adj_symm huw) hwz
            · intro hzu; subst hzu; exact adj_symm huw
          by_cases ha0 : a < V0.length <;> by_cases hb0 : b < V0.length
          · simp only [vfwd, ha0, hb0, ite_true, getD_eq_getElem V0 a 0 ha0, getD_eq_getElem V0 b 0 hb0]
            have : ¬ (a = V0.length) ∧ ¬ (b = V0.length) := ⟨by omega, by omega⟩
            simp only [this.1, this.2, false_and, and_false, or_false]
            exact inducedSubgraph_adj ha0 hb0
          · have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).2; simp [G0, FinGraph.inducedSubgraph] at this; omega
            have ha_mem := List.getElem_mem ha0
            by_cases hb1 : b = V0.length
            · subst hb1
              simp only [vfwd, ha0, ite_true, Nat.lt_irrefl, ite_false, getD_eq_getElem V0 a 0 ha0,
                hno_G0, false_or, show a ≠ V0.length by omega, show ¬ (V0.length + 1 ≤ a) by omega,
                false_and, and_false, or_false, and_true]
              rw [hadj_V0_u _ ha_mem]
              constructor
              · intro hap'; subst hap'; exact hp'_spec.2
              · intro hap
                have := congrArg (findPosAux V0 0) hap
                simpa [p', findPosAux_get hV0_nd 0 a ha0] using this
            · have hbW : b - (V0.length + 1) < W.length := by omega
              have hbm := List.getElem_mem hbW
              simp only [vfwd, ha0, hb0, hb1, ite_true, ite_false, getD_eq_getElem V0 a 0 ha0, getD_eq_getElem W _ 0 hbW,
                hno_G0, show a ≠ V0.length by omega, false_and, and_false, or_false]
              rw [adj_symm_iff, hadj_W _ hbm]
              have hne : V0[a]'ha0 ≠ u := ((hV0_mem _).mp ha_mem).2.1
              simp [hne]
          · have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).1; simp [G0, FinGraph.inducedSubgraph] at this; omega
            have hb_mem := List.getElem_mem hb0
            by_cases ha1 : a = V0.length
            · subst ha1
              simp only [vfwd, hb0, ite_true, Nat.lt_irrefl, ite_false, getD_eq_getElem V0 b 0 hb0,
                hno_G0, false_or, show b ≠ V0.length by omega, show ¬ (V0.length + 1 ≤ b) by omega,
                false_and, and_false, or_false, true_and]
              rw [adj_symm_iff, hadj_V0_u _ hb_mem]
              constructor
              · intro hbp'; subst hbp'; exact hp'_spec.2
              · intro hbp
                have := congrArg (findPosAux V0 0) hbp
                simpa [p', findPosAux_get hV0_nd 0 b hb0] using this
            · have haW : a - (V0.length + 1) < W.length := by omega
              have ham := List.getElem_mem haW
              simp only [vfwd, ha0, ha1, hb0, ite_true, ite_false, getD_eq_getElem W _ 0 haW, getD_eq_getElem V0 b 0 hb0,
                hno_G0, show b ≠ V0.length by omega, false_and, and_false, or_false]
              rw [hadj_W _ ham]
              have hne : V0[b]'hb0 ≠ u := ((hV0_mem _).mp hb_mem).2.1
              simp [hne]
          · have hno_G0 : ¬ G0.adj a b := fun h => by have := (adj_lt h).1; simp [G0, FinGraph.inducedSubgraph] at this; omega
            have hne_p' : a ≠ p' ∧ b ≠ p' := ⟨by omega, by omega⟩
            simp only [hno_G0, hne_p'.1, hne_p'.2, false_or, false_and, and_false, vfwd, ha0, hb0, ite_false]
            by_cases ha1 : a = V0.length <;> by_cases hb1 : b = V0.length
            · subst ha1; subst hb1
              simp [show ¬ (V0.length + 1 ≤ V0.length) by omega]
              exact fun h => adj_ne h rfl
            · subst ha1
              have hbW : b - (V0.length + 1) < W.length := by omega
              have hbm := List.getElem_mem hbW
              simp only [ite_true, hb1, ite_false, getD_eq_getElem W _ 0 hbW,
                show V0.length + 1 ≤ b by omega, hb, and_self, true_or]
              exact ⟨fun _ => (hW_leaf _ hbm).2, fun _ => trivial⟩
            · subst hb1
              have haW : a - (V0.length + 1) < W.length := by omega
              have ham := List.getElem_mem haW
              simp only [ha1, ite_false, ite_true, getD_eq_getElem W _ 0 haW,
                show V0.length + 1 ≤ a by omega, ha, and_self, or_true]
              exact ⟨fun _ => adj_symm (hW_leaf _ ham).2, fun _ => trivial⟩
            · have haW : a - (V0.length + 1) < W.length := by omega
              have hbW : b - (V0.length + 1) < W.length := by omega
              have ham := List.getElem_mem haW
              have hbm := List.getElem_mem hbW
              simp only [ha1, hb1, ite_false, false_and, or_false, getD_eq_getElem W _ 0 haW, getD_eq_getElem W _ 0 hbW]
              rw [hadj_W _ ham]
              have hne : W[b - (V0.length + 1)]'hbW ≠ u := fun e => hW_no_u (e ▸ hbm)
              simp [hne]
      have hlbG := fcLB_of_graphIso hiso hlbStar
      rw [← starAttach_phi G0 hG0_pos hp'_lt hW_pos, hiso.phi_eq] at hlbG
      exact hlbG
where
  adj_symm_iff {G : FinGraph} {x y : Nat} : G.adj x y ↔ G.adj y x :=
    ⟨adj_symm, adj_symm⟩

/-- **Milestone 2 — Theorem 2 (All Protected Forests: Simultaneous Exact Complexity):**
    For EVERY finite simple forest `T` (`1 ≤ T.n`),
      `ExactComplexity (protectedFn T) T.phi`
    where `T.phi = 2 * T.edges.length + T.n - 1 - T.nu`. -/
theorem theorem2_forests_exact (T : FinGraph) (hn : 1 ≤ T.n) (hf : IsForest T) :
    ExactComplexity (protectedFn T) T.phi :=
  exactComplexity_of_bounds (theorem2_forests_lb T.n T rfl hn hf) (protectedFn_monUB hn)

/-- Direct numeric equality formulation of Theorem 2 for ALL protected forests. -/
theorem theorem2_forests_exact_eq (T : FinGraph) (hn : 1 ≤ T.n) (hf : IsForest T) :
    B (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu ∧
    C_size (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu ∧
    B_mon (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu :=
  exact_eq_of_exactComplexity (theorem2_forests_exact T hn hf)

/-- Direct corollary of Theorem 2 for ALL protected trees. -/
theorem theorem2_trees_exact (T : FinGraph) (ht : IsTree T) :
    ExactComplexity (protectedFn T) T.phi :=
  theorem2_forests_exact T ht.1 ht.2.2

theorem theorem2_trees_exact_eq (T : FinGraph) (ht : IsTree T) :
    B (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu ∧
    C_size (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu ∧
    B_mon (protectedFn T) = 2 * T.edges.length + T.n - 1 - T.nu :=
  theorem2_forests_exact_eq T ht.1 ht.2.2

end FcLadder
