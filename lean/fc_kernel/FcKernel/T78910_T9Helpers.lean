/-
  FcKernel/T78910_T9Helpers.lean
  Graph definitions, isomorphisms, matching numbers, and pinning helpers
  for Theorem 9 (ALL Protected Roses + Hub Tree & ALL Protected Barbells).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.Theorem8

namespace FcKernel

open Classical

/-! ## Section 1: General Pinning, Deletion, Pair-Matching, and Single-Pin Monotone UB Helpers -/

/-- Pairwise disjointness iff indexed disjointness (for symmetric relation on `Nat × Nat`). -/
theorem pairwise_disj_iff_idx (L : List (Nat × Nat)) :
    L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) ↔
    (∀ a b (ha : a < L.length) (hb : b < L.length), a ≠ b →
      L[a].1 ≠ L[b].1 ∧ L[a].1 ≠ L[b].2 ∧ L[a].2 ≠ L[b].1 ∧ L[a].2 ≠ L[b].2) := by
  induction L with
  | nil =>
    constructor
    · intro _ a _ ha; simp at ha
    · intro _; exact List.Pairwise.nil
  | cons x r ih =>
    rw [List.pairwise_cons, ih]
    constructor
    · rintro ⟨hx, hr⟩ a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => exact (hab rfl).elim
        | succ b' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hx _ (List.getElem_mem (by simp at hb; omega))
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have h := hx _ (List.getElem_mem (by simp at ha; omega))
          exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
        | succ b' =>
          simp only [List.getElem_cons_succ]
          exact hr a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
    · intro h
      refine ⟨fun e he => ?_, fun a b ha hb hab => ?_⟩
      · rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
        have h0 := h 0 (j + 1) (by simp) (by simp; omega) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0; exact h0
      · have h1 := h (a + 1) (b + 1) (by simp; omega) (by simp; omega) (by omega)
        simp only [List.getElem_cons_succ] at h1; exact h1

theorem disj_idx_filter (L : List (Nat × Nat)) (q : Nat × Nat → Bool)
    (hd : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≠ b →
      L[a].1 ≠ L[b].1 ∧ L[a].1 ≠ L[b].2 ∧ L[a].2 ≠ L[b].1 ∧ L[a].2 ≠ L[b].2) :
    ∀ a b (ha : a < (L.filter q).length) (hb : b < (L.filter q).length), a ≠ b →
      (L.filter q)[a].1 ≠ (L.filter q)[b].1 ∧ (L.filter q)[a].1 ≠ (L.filter q)[b].2 ∧
      (L.filter q)[a].2 ≠ (L.filter q)[b].1 ∧ (L.filter q)[a].2 ≠ (L.filter q)[b].2 :=
  (pairwise_disj_iff_idx (L.filter q)).mp (List.Pairwise.filter q ((pairwise_disj_iff_idx L).mpr hd))

theorem matching_to_pairs_idx {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    ∃ L : List (Nat × Nat), L.length = M.length ∧ (∀ e ∈ L, G.adj e.1 e.2) ∧
      ∀ a b (ha : a < L.length) (hb : b < L.length), a ≠ b →
        L[a].1 ≠ L[b].1 ∧ L[a].1 ≠ L[b].2 ∧ L[a].2 ≠ L[b].1 ∧ L[a].2 ≠ L[b].2 := by
  rcases matching_to_pairs hM with ⟨L, hlen, hmem, hpw⟩
  exact ⟨L, hlen, fun e he => Or.inl (hmem e he), (pairwise_disj_iff_idx L).mp hpw⟩

theorem nu_ge_of_pairs_idx (G : FinGraph) (L : List (Nat × Nat))
    (hadj : ∀ e ∈ L, G.adj e.1 e.2)
    (hdisj : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≠ b →
      L[a].1 ≠ L[b].1 ∧ L[a].1 ≠ L[b].2 ∧ L[a].2 ≠ L[b].1 ∧ L[a].2 ≠ L[b].2) :
    L.length ≤ G.nu := by
  rcases exists_matching_of_pairs G L hadj ((pairwise_disj_iff_idx L).mpr hdisj) with ⟨M, hM, hMlen⟩
  have := matching_le_nu hM; omega

theorem attachLeaves_deg_u (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r : Nat) :
    (attachLeaves G0 u hu r).deg u = G0.deg u + r := by
  rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
  let newLeaves := (List.range r).map (fun i => G0.n + i)
  have hnl_nd : newLeaves.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => G0.n + i)).Nodup := by
      intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hnd.1 ((by omega : b = a) ▸ hb)
    exact haux _ List.nodup_range
  have hnd_app : (G0.neighbors u ++ newLeaves).Nodup := by
    rw [List.nodup_append]
    refine ⟨neighbors_nodup G0 u, hnl_nd, fun a ha b hb e => ?_⟩
    subst e
    have ha_lt := (adj_lt ((mem_neighbors_iff G0 u a).mp ha)).2
    rcases List.mem_map.mp hb with ⟨i, _, hi⟩; omega
  have hiff : ∀ w, w ∈ (attachLeaves G0 u hu r).neighbors u ↔ w ∈ G0.neighbors u ++ newLeaves := fun w => by
    rw [mem_neighbors_iff, List.mem_append, mem_neighbors_iff]
    simp only [FinGraph.adj, attachLeaves, newLeaves, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro ((h | ⟨i, hi, he⟩) | (h | ⟨i, hi, he⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨i, hi, (Prod.mk.inj he).2⟩
      · exact Or.inl (Or.inr h)
      · have := (Prod.mk.inj he).2; omega
    · rintro ((h | h) | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have hlen := nodup_length_eq (neighbors_nodup _ u) hnd_app hiff
  simp only [newLeaves, List.length_append, List.length_map, List.length_range] at hlen; exact hlen

theorem attachLeaves_deg_other (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r v : Nat)
    (hv : v < G0.n) (hvu : v ≠ u) :
    (attachLeaves G0 u hu r).deg v = G0.deg v := by
  rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
  apply nodup_length_eq (neighbors_nodup _ v) (neighbors_nodup G0 v)
  intro w; rw [mem_neighbors_iff, mem_neighbors_iff]
  simp only [FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ((h | ⟨i, _, he⟩) | (h | ⟨i, _, he⟩))
    · exact Or.inl h
    · exact (hvu (Prod.mk.inj he).1.symm).elim
    · exact Or.inr h
    · have := (Prod.mk.inj he).2; omega
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem attachLeaves_deg_leaf (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r k : Nat) (hk : k < r) :
    (attachLeaves G0 u hu r).deg (G0.n + k) = 1 := by
  rw [deg_eq_neighbors_length]
  have hiff : ∀ w, w ∈ (attachLeaves G0 u hu r).neighbors (G0.n + k) ↔ w ∈ [u] := fun w => by
    rw [mem_neighbors_iff, List.mem_singleton]
    simp only [FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro ((h | ⟨i, _, he⟩) | (h | ⟨i, _, he⟩))
      · have := (G0.wf_lt _ h).1; omega
      · have := (Prod.mk.inj he).1; omega
      · have := (G0.wf_lt _ h).2.1; omega
      · exact (Prod.mk.inj he).1.symm
    · rintro rfl; right; right; exact ⟨k, hk, rfl⟩
  have hlen := nodup_length_eq (neighbors_nodup _ (G0.n + k)) (by simp) hiff
  simpa using hlen

/-- Deleting a degree-2 vertex drops `phi` by at most `5` (`G.phi ≤ (G.deleteVertex u hu).phi + 5`). -/
theorem deleteVertex_phi_ge_of_deg2 {G : FinGraph} {u : Nat} (hu : u < G.n) (hdeg : G.deg u = 2) :
    G.phi ≤ (G.deleteVertex u hu).phi + 5 := by
  have he := deleteVertex_edges_length G u hu
  have hnu := deleteVertex_nu_le G u hu
  have h2 := two_mul_nu_le_n (G.deleteVertex u hu)
  have h2G := two_mul_nu_le_n G
  have hn : (G.deleteVertex u hu).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
  unfold FinGraph.phi; omega

/-- Any vertex `v` of degree `≥ 3` has an incident edge avoiding any two other vertices `a, b`. -/
theorem exists_edge_inc_not_two_of_deg3 {G : FinGraph} {v a b : Nat}
    (hdeg : 3 ≤ G.deg v) (hva : v ≠ a) (hvb : v ≠ b) :
    ∃ (j : Nat) (hj : j < G.edges.length),
      edgeIncident (G.edges[j]'hj) v = true ∧
      edgeIncident (G.edges[j]'hj) a = false ∧
      edgeIncident (G.edges[j]'hj) b = false := by
  have hex : ∃ z ∈ G.neighbors v, z ≠ a ∧ z ≠ b := by
    apply Classical.byContradiction; intro hnone
    have hsub : ∀ z ∈ G.neighbors v, z ∈ [a, b] := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr hzb
        · exact (hnone ⟨z, hz, hza, hzb⟩).elim
    have hle := nodup_length_le_of_subset (neighbors_nodup G v) hsub
    rw [← deg_eq_neighbors_length] at hle; simp at hle; omega
  rcases hex with ⟨z, hz, hza, hzb⟩
  have hvz : G.adj v z := (mem_neighbors_iff G v z).mp hz
  rcases adj_iff_exists_edge.mp hvz with ⟨j, hj, he⟩
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · rcases he with h | h <;> simp [edgeIncident, h]
  · rcases he with h | h <;> simp [edgeIncident, h, hva, hza]
  · rcases he with h | h <;> simp [edgeIncident, h, hvb, hzb]

/-- If every `s ∈ S` has `s < G.n` and `2 ≤ G.deg s`, then `pinSwitches (protectedFn G) S`
    depends on every unpinned vertex `u < G.n` (`u ∉ S`)! -/
theorem pinSwitches_dependsOn_switch_of_deg2 {G : FinGraph} {S : List Nat}
    (hS_lt : ∀ s ∈ S, s < G.n) (hS_deg2 : ∀ s ∈ S, 2 ≤ G.deg s)
    {u : Nat} (hu : u < G.n) (hu_notS : u ∉ S) :
    DependsOn (pinSwitches (protectedFn G) S) u := by
  let env : Nat → Bool := fun y =>
    if y < G.n then true
    else if h : y - G.n < G.edges.length then !edgeIncident (G.edges[y - G.n]'h) u else true
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  refine ⟨env, ?_⟩
  have hf : pinSwitches (protectedFn G) S (update env u false) = false := by
    cases hc : pinSwitches (protectedFn G) S (update env u false); · rfl
    · exfalso; simp only [pinSwitches_eval] at hc
      rcases (protectedFn_iff G _).mp hc u hu with hsw | ⟨k, hk, hinc, hEk⟩
      · simp [hu_notS, update] at hsw
      · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega,
              env, show ¬ (G.n + k < G.n) by omega, hk, hinc] at hEk
  have ht : pinSwitches (protectedFn G) S (update env u true) = true := by
    simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
    by_cases hvu : v = u
    · rw [hvu]; left; simp [hu_notS, update]
    · by_cases hvS : v ∈ S
      · rcases exists_edge_inc_not_inc_of_deg_ge_two G hvu (hS_deg2 v hvS) with ⟨k, hk, hinc_v, hnot_u⟩
        right; refine ⟨k, hk, hinc_v, ?_⟩
        simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega,
              env, show ¬ (G.n + k < G.n) by omega, hk, hnot_u]
      · left; simp [hvS, update, hvu, env, hv]
  rw [hf, ht]; simp

/-- Non-constancy of `pinSwitches (protectedFn G) S` whenever `1 ≤ G.n` and every `s ∈ S` has `1 ≤ G.deg s`. -/
theorem pinSwitches_nonConst_of_deg1 {G : FinGraph} {S : List Nat}
    (hS_lt : ∀ s ∈ S, s < G.n) (hS_deg1 : ∀ s ∈ S, 1 ≤ G.deg s)
    (hn : 1 ≤ G.n) :
    NonConst (pinSwitches (protectedFn G) S) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hf : pinSwitches (protectedFn G) S (fun _ => false) = false := by
    cases hc : pinSwitches (protectedFn G) S (fun _ => false); · rfl
    · exfalso; simp only [pinSwitches_eval] at hc
      rcases (protectedFn_iff G _).mp hc 0 (by omega) with h | ⟨_, _, _, h⟩ <;> simp at h
  have ht : pinSwitches (protectedFn G) S (fun _ => true) = true := by
    simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
    by_cases hvS : v ∈ S
    · rcases exists_edge_incident_of_deg_pos G v (by have := hS_deg1 v hvS; omega) with ⟨k, hk, hinc⟩
      have hge : G.n + k ∉ S := fun hm => by have := hS_lt _ hm; omega
      right; exact ⟨k, hk, hinc, by simp [hge]⟩
    · left; simp [hvS]
  rw [hf, ht]; simp

/-- Distributive matching factor for a matched pair `(a, b)` where ONE endpoint `a ∈ S` (`2 ≤ deg a`)
    and `b ∉ S` (NO `deg b = 1` requirement!): costs `deg a + deg b - 1` monotone gates! -/
theorem monUB_matched_pair_pinned_one (G : FinGraph) (S : List Nat) (hS_lt : ∀ w ∈ S, w < G.n)
    {j : Nat} (hj : j < G.edges.length) {a b : Nat}
    (heq : (G.edges[j]'hj = (a, b)) ∨ (G.edges[j]'hj = (b, a)))
    (haS : a ∈ S) (hdega : 2 ≤ G.deg a) (hbNotS : b ∉ S) :
    MonUB (fun env =>
      evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) &&
      evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y))
      (G.deg a + G.deg b - 1) := by
  have hja : j ∈ incidentEdgeIdxs G.edges a :=
    (mem_incidentEdgeIdxs_iff G.edges a j).mpr ⟨hj, by rcases heq with h | h <;> simp [edgeIncident, h]⟩
  have hjb : j ∈ incidentEdgeIdxs G.edges b :=
    (mem_incidentEdgeIdxs_iff G.edges b j).mpr ⟨hj, by rcases heq with h | h <;> simp [edgeIncident, h]⟩
  let la := ((incidentEdgeIdxs G.edges a).erase j).map (fun k => G.n + k)
  let lb := b :: ((incidentEdgeIdxs G.edges b).erase j).map (fun k => G.n + k)
  have hla_len : la.length + 1 = G.deg a := by
    simp only [la, List.length_map, FinGraph.deg]; exact erase_length_of_mem _ j hja
  have hlb_len : lb.length = G.deg b := by
    have h1 := erase_length_of_mem (incidentEdgeIdxs G.edges b) j hjb
    simp only [lb, List.length_cons, List.length_map, FinGraph.deg]; omega
  have hla_ne : la ≠ [] := by intro e; rw [e] at hla_len; simp at hla_len; omega
  have hlb_ne : lb ≠ [] := List.cons_ne_nil _ _
  have hcomb := monUB_or (monUB_var (G.n + j)) (monUB_and (monUB_orList la hla_ne) (monUB_orList lb hlb_ne))
  apply monUB_mono
  · apply monUB_eq hcomb; intro env
    have hnotS_edge : ∀ k, G.n + k ∉ S := fun k hm => by have := hS_lt _ hm; omega
    have hcl_a : (env (G.n + j) || la.any env) =
        evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, haS, ite_true, Bool.false_eq_true, false_or, la]
      constructor
      · rintro (hej | ⟨k, hk_er, hk_env⟩)
        · exact ⟨j, hja, by simp [hnotS_edge j, hej]⟩
        · exact ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges a)).mp hk_er).1, by simp [hnotS_edge k, hk_env]⟩
      · rintro ⟨k, hk, hk_env⟩
        simp only [hnotS_edge k, ite_false] at hk_env
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hk_env
        · exact Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges a)).mpr ⟨hk, hkj⟩, hk_env⟩
    have hcl_b : (env (G.n + j) || lb.any env) =
        evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, hbNotS, ite_false, lb]
      constructor
      · rintro (hej | hb | ⟨k, hk_er, hk_env⟩)
        · exact Or.inr ⟨j, hjb, by simp [hnotS_edge j, hej]⟩
        · exact Or.inl hb
        · exact Or.inr ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges b)).mp hk_er).1, by simp [hnotS_edge k, hk_env]⟩
      · rintro (hb | ⟨k, hk, hk_env⟩)
        · exact Or.inr (Or.inl hb)
        · simp only [hnotS_edge k, ite_false] at hk_env
          by_cases hkj : k = j
          · subst hkj; exact Or.inl hk_env
          · exact Or.inr (Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges b)).mpr ⟨hk, hkj⟩, hk_env⟩)
    show (env (G.n + j) || (la.any env && lb.any env)) = _
    rw [← hcl_a, ← hcl_b]
    cases env (G.n + j) <;> cases la.any env <;> cases lb.any env <;> rfl
  · change 0 + ((la.length - 1) + (lb.length - 1) + 1) + 1 ≤ G.deg a + G.deg b - 1
    have hdegb : 1 ≤ G.deg b := by
      unfold FinGraph.deg; cases hl : incidentEdgeIdxs G.edges b with
      | nil => rw [hl] at hjb; simp at hjb
      | cons _ _ => simp
    omega

/-- Monotone upper bound for pinning a single vertex `u` with `2 ≤ G.deg u`:
    `MonUB (restrictFn (protectedFn G) u false) (G.phi - 1)`! -/
theorem monUB_restrict_switch_false_of_deg2 {G : FinGraph} {u : Nat}
    (hn : 1 ≤ G.n) (hu : u < G.n) (hdeg : 2 ≤ G.deg u) :
    MonUB (restrictFn (protectedFn G) u false) (G.phi - 1) := by
  rcases exists_max_matching G with ⟨M, hM, hMlen⟩
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  have hmv_nd : mv.Nodup := matchingVerts_nodup hM
  have hmv_lt : ∀ v ∈ mv, v < G.n := by
    intro v hv; simp only [mv, matchingVerts, List.mem_flatMap] at hv
    rcases hv with ⟨j, hjM, hvj⟩
    have hj := hM.2.1 j hjM
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hvj
    rcases hvj with rfl | rfl
    · exact (G.wf_lt _ (List.getElem_mem hj)).1
    · exact (G.wf_lt _ (List.getElem_mem hj)).2.1
  have hunm_nd : unmatched.Nodup := nodup_filter _ List.nodup_range
  have hdisj : ∀ v ∈ mv, v ∉ unmatched := fun v hv hm => by
    have := (List.mem_filter.mp hm).2; rw [List.contains_iff_mem.mpr hv] at this; cases this
  have hpart_mem : ∀ v, v ∈ mv ++ unmatched ↔ v ∈ List.range G.n := fun v => by
    rw [List.mem_append, List.mem_range]; constructor
    · rintro (h | h); exact hmv_lt v h; exact List.mem_range.mp (List.mem_filter.mp h).1
    · intro hv; by_cases hm : v ∈ mv
      · exact Or.inl hm
      · exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hv, by cases hc : mv.contains v; rfl; exact (hm (List.contains_iff_mem.mp hc)).elim⟩)
  have hpart_nd : (mv ++ unmatched).Nodup :=
    List.nodup_append.mpr ⟨hmv_nd, hunm_nd, fun a ha b hb e => hdisj a ha (e ▸ hb)⟩
  have hdeg_mv : (mv.map G.deg).sum = (M.map (fun j => if h : j < G.edges.length then G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 else 0)).sum := by
    have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
        ((matchingVerts G L).map G.deg).sum =
        (L.map (fun j => if h : j < G.edges.length then G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 else 0)).sum := by
      intro L; induction L with | nil => intro _; rfl | cons a r ih =>
        intro hlt; have ha := hlt a (List.mem_cons_self ..)
        have hrec := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        simp only [matchingVerts, List.flatMap_cons, ha, dite_true, List.map_append, List.map_cons,
                   List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hrec ⊢
        omega
    exact haux M hM.2.1
  have hsum_deg_perm : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map f).sum = (l2.map f).sum := by
    intro l1; induction l1 with
    | nil => intro l2 f _ _ hiff; cases l2 with | nil => rfl | cons b _ => exact ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil).elim
    | cons a r ih =>
      intro l2 f hnd1 hnd2 hiff; rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
      have hnd_er : (l2.erase a).Nodup := list_nodup_erase hnd2
      have hiff' : ∀ x, x ∈ r ↔ x ∈ l2.erase a := fun x => by
        rw [mem_erase_iff_of_nodup l2 a x hnd2, ← hiff x, List.mem_cons]
        exact ⟨fun hx => ⟨Or.inr hx, fun e => hnd1.1 (e ▸ hx)⟩, fun ⟨h, hne⟩ => h.resolve_left hne⟩
      have hsum_er : ∀ (xs : List Nat), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
        intro xs; induction xs with | nil => intro h; simp at h | cons y ys ihy =>
          intro h; by_cases hya : y = a
          · subst hya; simp
          · have ha_ys : a ∈ ys := by rw [List.mem_cons] at h; exact h.resolve_left (Ne.symm hya)
            simp only [List.erase, beq_false_of_ne hya, List.map_cons, List.sum_cons, ihy ha_ys]; omega
      rw [List.map_cons, List.sum_cons, ih (l2.erase a) f hnd1.2 hnd_er hiff', ← hsum_er l2 ha2]
  have hdeg_sum_total : (mv.map G.deg).sum + (unmatched.map G.deg).sum = 2 * G.edges.length := by
    have h1 := hsum_deg_perm (mv ++ unmatched) (List.range G.n) G.deg hpart_nd List.nodup_range hpart_mem
    rw [List.map_append, List.sum_append, sum_deg_eq_two_edges G] at h1; exact h1
  have hmv_len : mv.length = 2 * M.length := matchingVerts_length hM
  have hunm_len : unmatched.length + 2 * M.length = G.n := by
    have h1 := nodup_length_eq hpart_nd List.nodup_range hpart_mem
    rw [List.length_append, List.length_range, hmv_len] at h1; omega
  let S := [u]
  have hS_lt : ∀ s ∈ S, s < G.n := fun s hs => by simp [S] at hs; subst hs; exact hu
  have hpin_eq : restrictFn (protectedFn G) u false = pinSwitches (protectedFn G) S := by
    funext env; simp only [restrictFn, pinSwitches_eval, S]; congr 1; funext y
    by_cases hyu : y = u <;> simp [update, hyu]
  rw [hpin_eq]
  let edgeHasU (j : Nat) : Bool := if h : j < G.edges.length then edgeIncident (G.edges[j]'h) u else false
  let pairFactors : List (BoolFn Nat × Nat) := M.map (fun j =>
    if h : j < G.edges.length then
      (fun env => evalClause (protectedClause G (G.edges[j]'h).1) (fun y => if y ∈ S then false else env y) &&
                  evalClause (protectedClause G (G.edges[j]'h).2) (fun y => if y ∈ S then false else env y),
       G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasU j then 1 else 0))
    else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) := unmatched.map (fun v =>
    (fun env => evalClause (protectedClause G v) (fun y => if y ∈ S then false else env y),
     G.deg v - (if v = u then 1 else 0)))
  let allFactors := pairFactors ++ singleFactors
  have hall_ne : allFactors ≠ [] := by
    intro hnil
    have hlen : allFactors.length = 0 := by rw [hnil]; rfl
    simp only [allFactors, pairFactors, singleFactors, List.length_append, List.length_map] at hlen; omega
  have hsum_cost : (allFactors.map Prod.snd).sum + (allFactors.length - 1) = G.phi - 1 := by
    have hall_len : allFactors.length = M.length + unmatched.length := by
      simp [allFactors, pairFactors, singleFactors]
    have hpair_sum : (pairFactors.map Prod.snd).sum + (M.filter edgeHasU).length = (mv.map G.deg).sum := by
      rw [hdeg_mv]
      have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
          ((L.map (fun j => if h : j < G.edges.length then G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasU j then 1 else 0) else 0)).sum) +
          (L.filter edgeHasU).length =
          (L.map (fun j => if h : j < G.edges.length then G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 else 0)).sum := by
        intro L; induction L with | nil => intro _; rfl | cons a r ih =>
          intro hlt; have ha := hlt a (List.mem_cons_self ..)
          have hrec := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
          have hdeg_pos : 1 ≤ G.deg (G.edges[a]'ha).1 + G.deg (G.edges[a]'ha).2 := by
            have hm : a ∈ incidentEdgeIdxs G.edges (G.edges[a]'ha).1 :=
              (mem_incidentEdgeIdxs_iff G.edges _ a).mpr ⟨ha, by simp [edgeIncident]⟩
            unfold FinGraph.deg; cases hl : incidentEdgeIdxs G.edges (G.edges[a]'ha).1 with
            | nil => rw [hl] at hm; simp at hm
            | cons _ _ => simp; omega
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ha, dite_true]
          cases hc : edgeHasU a <;> simp <;> omega
      have hpf : pairFactors.map Prod.snd = M.map (fun j => if h : j < G.edges.length then G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasU j then 1 else 0) else 0) := by
        simp only [pairFactors, List.map_map]; apply List.map_congr_left; intro j _
        by_cases h : j < G.edges.length <;> simp [h]
      rw [hpf]; exact haux M hM.2.1
    have hsingle_sum : (singleFactors.map Prod.snd).sum + (if u ∈ unmatched then 1 else 0) = (unmatched.map G.deg).sum := by
      have hsf : singleFactors.map Prod.snd = unmatched.map (fun v => G.deg v - (if v = u then 1 else 0)) := by
        simp [singleFactors, List.map_map, Function.comp_def]
      rw [hsf]
      have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v = u → 1 ≤ G.deg v) →
          (L.map (fun v => G.deg v - (if v = u then 1 else 0))).sum + (if u ∈ L then 1 else 0) = (L.map G.deg).sum := by
        intro L; induction L with | nil => intro _ _; simp | cons a r ih =>
          intro hL hd; rw [List.nodup_cons] at hL
          have hrec := ih hL.2 (fun v hv => hd v (List.mem_cons_of_mem _ hv))
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          by_cases hau : a = u
          · subst hau
            have h1 := hd a (List.mem_cons_self ..) rfl
            simp only [ite_true, true_or, hL.1, ite_false] at hrec ⊢; omega
          · have hua : ¬ (u = a) := Ne.symm hau
            simp only [hau, hua, false_or, ite_false] at hrec ⊢; omega
      exact haux unmatched hunm_nd (fun v _ e => by subst e; omega)
    have hsave_one : (M.filter edgeHasU).length + (if u ∈ unmatched then 1 else 0) = 1 := by
      by_cases hum : u ∈ mv
      · have hu_not_unm : u ∉ unmatched := hdisj u hum
        rw [ite_eq_right_of_eq_false _ _ (eq_false hu_not_unm), Nat.add_zero]
        simp only [mv, matchingVerts, List.mem_flatMap] at hum
        rcases hum with ⟨j0, hj0M, hu0⟩
        have hj0 := hM.2.1 j0 hj0M
        simp only [hj0, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hu0
        have hinc0 : edgeHasU j0 = true := by
          simp only [edgeHasU, hj0, dite_true, edgeIncident_iff]; exact hu0.imp Eq.symm Eq.symm
        have hiff : ∀ j, j ∈ M.filter edgeHasU ↔ j ∈ [j0] := fun j => by
          rw [List.mem_filter, List.mem_singleton]; constructor
          · rintro ⟨hjM, hinc⟩
            have hj := hM.2.1 j hjM
            simp only [edgeHasU, hj, dite_true, edgeIncident_iff] at hinc
            apply Classical.byContradiction; intro hne
            have hd := hM.2.2 j hjM j0 hj0M hne hj hj0
            rcases hinc with a | a <;> rcases hu0 with b | b
            · exact hd.1 (a.trans b)
            · exact hd.2.1 (a.trans b)
            · exact hd.2.2.1 (a.trans b)
            · exact hd.2.2.2 (a.trans b)
          · rintro rfl; exact ⟨hj0M, hinc0⟩
        have := nodup_length_eq (nodup_filter _ hM.1) (by simp) hiff; simpa using this
      · have hu_unm : u ∈ unmatched := by
          have := (hpart_mem u).mpr (List.mem_range.mpr hu); rw [List.mem_append] at this; exact this.resolve_left hum
        have hfilt_nil : M.filter edgeHasU = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr; intro j hj
          rcases List.mem_filter.mp hj with ⟨hjM, hinc⟩
          have hj_lt := hM.2.1 j hjM
          simp only [edgeHasU, hj_lt, dite_true, edgeIncident_iff] at hinc
          apply hum; simp only [mv, matchingVerts, List.mem_flatMap]
          exact ⟨j, hjM, by simp only [hj_lt, dite_true, List.mem_cons, List.not_mem_nil, or_false]; exact hinc.imp Eq.symm Eq.symm⟩
        rw [hfilt_nil, ite_eq_left_of_eq_true _ _ (eq_true hu_unm)]; rfl
    have hphi_pos : 1 ≤ G.phi := by
      have h2 := matching_two_mul_le_n hM; unfold FinGraph.phi; omega
    have hmap_all : (allFactors.map Prod.snd).sum = (pairFactors.map Prod.snd).sum + (singleFactors.map Prod.snd).sum := by
      simp [allFactors]
    unfold FinGraph.phi; omega
  have hmon_each : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp; rw [List.mem_append] at hp; rcases hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨j, hjM, rfl⟩
      have hj := hM.2.1 j hjM; simp only [hj, dite_true]
      have hwf := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
      by_cases h1 : (G.edges[j]'hj).1 = u
      · have hu1 : (G.edges[j]'hj).1 ∈ S := by simp [S, h1]
        have hu2 : (G.edges[j]'hj).2 ∉ S := by simp [S]; exact fun e => hwf.2.2 (h1.trans e.symm)
        have htr : edgeHasU j = true := by simp [edgeHasU, hj, edgeIncident, h1]
        rw [ite_eq_left_of_eq_true _ _ (eq_true htr)]
        exact monUB_matched_pair_pinned_one G S hS_lt hj (Or.inl rfl) hu1 (by rw [h1]; exact hdeg) hu2
      · by_cases h2 : (G.edges[j]'hj).2 = u
        · have hu1 : (G.edges[j]'hj).1 ∉ S := by simp [S, h1]
          have hu2 : (G.edges[j]'hj).2 ∈ S := by simp [S, h2]
          have htr : edgeHasU j = true := by simp [edgeHasU, hj, edgeIncident, h2]
          rw [ite_eq_left_of_eq_true _ _ (eq_true htr)]
          have hm := monUB_matched_pair_pinned_one G S hS_lt hj
            (a := (G.edges[j]'hj).2) (b := (G.edges[j]'hj).1) (Or.inr rfl) hu2 (by rw [h2]; exact hdeg) hu1
          apply monUB_mono
          · apply monUB_eq hm; intro env; exact Bool.and_comm _ _
          · omega
        · have hf : edgeHasU j = false := by simp [edgeHasU, hj, edgeIncident, h1, h2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hf]; decide)), Nat.sub_zero]
          apply monUB_eq (monUB_matched_pair G hj); intro env
          have hcl : ∀ w, w ≠ u → evalClause (protectedClause G w) env =
              evalClause (protectedClause G w) (fun y => if y ∈ S then false else env y) := by
            intro w hwu; apply Bool.eq_iff_iff.mpr
            simp only [protectedClause, evalClause, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true, Function.comp_def, S, List.mem_singleton, hwu, ite_false]
            constructor
            · rintro (h | ⟨k, hk, he⟩); exact Or.inl h; exact Or.inr ⟨k, hk, by simp [show G.n + k ≠ u by omega, he]⟩
            · rintro (h | ⟨k, hk, he⟩); exact Or.inl h; exact Or.inr ⟨k, hk, by simp [show G.n + k ≠ u by omega] at he; exact he⟩
          rw [hcl _ h1, hcl _ h2]
    · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
      by_cases hvu : v = u
      · subst hvu; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        let edgeVars := (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)
        have hne : edgeVars ≠ [] := by
          intro hnil; have hlen : edgeVars.length = 0 := by rw [hnil]; rfl
          simp only [edgeVars, List.length_map] at hlen; unfold FinGraph.deg at hdeg; omega
        have hlen_e : edgeVars.length = G.deg v := by simp [edgeVars, FinGraph.deg]
        rw [← hlen_e]
        apply monUB_eq (monUB_orList edgeVars hne); intro env
        apply Bool.eq_iff_iff.mpr
        simp only [protectedClause, evalClause, edgeVars, List.any_cons, List.any_map, Bool.or_eq_true,
                   List.any_eq_true, Function.comp_def, S, List.mem_singleton, ite_true, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨j, hj, he⟩; exact ⟨j, hj, by simp [show G.n + j ≠ v by omega, he]⟩
        · rintro ⟨j, hj, he⟩; exact ⟨j, hj, by simp [show G.n + j ≠ v by omega] at he; exact he⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hvu), Nat.sub_zero]
        apply monUB_eq (monUB_unmatched_vertex G v); intro env
        apply Bool.eq_iff_iff.mpr
        simp only [protectedClause, evalClause, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true, Function.comp_def, S, List.mem_singleton, hvu, ite_false]
        constructor
        · rintro (h | ⟨k, hk, he⟩); exact Or.inl h; exact Or.inr ⟨k, hk, by simp [show G.n + k ≠ u by omega, he]⟩
        · rintro (h | ⟨k, hk, he⟩); exact Or.inl h; exact Or.inr ⟨k, hk, by simp [show G.n + k ≠ u by omega] at he; exact he⟩
  have hcomb := monUB_andPairs allFactors hall_ne hmon_each
  apply monUB_mono
  · apply monUB_eq hcomb; intro env; apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, pinSwitches_eval, protectedFn_iff]
    constructor
    · intro hall v hv
      have hvin := (hpart_mem v).mpr (List.mem_range.mpr hv); rw [List.mem_append] at hvin
      rcases hvin with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hjM, hvj⟩
        have hj := hM.2.1 j hjM
        have hp_in := List.mem_append_left singleFactors (List.mem_map_of_mem (f := fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (protectedClause G (G.edges[j]'h).1) (fun y => if y ∈ S then false else env y) &&
                        evalClause (protectedClause G (G.edges[j]'h).2) (fun y => if y ∈ S then false else env y),
             G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasU j then 1 else 0))
          else (fun _ => true, 0)) hjM)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        rcases hvj with rfl | rfl
        · exact (evalClause_protectedClause G _ _).mp hev.1
        · exact (evalClause_protectedClause G _ _).mp hev.2
      · have hp_in := List.mem_append_right pairFactors (List.mem_map_of_mem (f := fun v =>
          (fun env => evalClause (protectedClause G v) (fun y => if y ∈ S then false else env y),
           G.deg v - (if v = u then 1 else 0))) hvu)
        exact (evalClause_protectedClause G v _).mp (hall _ hp_in)
    · intro hprot p hp; rw [List.mem_append] at hp; rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hjM, rfl⟩
        have hj := hM.2.1 j hjM; simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        exact ⟨(evalClause_protectedClause G _ _).mpr (hprot _ hlt.1),
               (evalClause_protectedClause G _ _).mpr (hprot _ hlt.2.1)⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        exact (evalClause_protectedClause G v _).mpr (hprot v (List.mem_range.mp (List.mem_filter.mp hv_unm).1))
  · have hlen_pos : 1 ≤ allFactors.length := by
      cases hall : allFactors with | nil => exact (hall_ne hall).elim | cons _ _ => simp
    omega

/-! ## Section 2: Rose Graphs `roseGraph`, `roseLeavesGraph`, and `roseTreeGraph` -/

/-- Starting internal vertex index of petal `i` in `roseGraph ms`. -/
def roseOffset (ms : List Nat) (i : Nat) : Nat :=
  1 + ((ms.take i).map (fun m => m - 1)).sum

/-- Total vertex count of `roseGraph ms` (`1 + ∑ (m_i - 1)`). -/
def roseN (ms : List Nat) : Nat :=
  1 + (ms.map (fun m => m - 1)).sum

theorem roseOffset_zero (ms : List Nat) : roseOffset ms 0 = 1 := rfl

theorem roseOffset_len (ms : List Nat) : roseOffset ms ms.length = roseN ms := by
  simp [roseOffset, roseN]

theorem roseOffset_succ {ms : List Nat} {i : Nat} (hi : i < ms.length) :
    roseOffset ms (i + 1) = roseOffset ms i + (ms[i]'hi - 1) := by
  unfold roseOffset
  have htake : ms.take (i + 1) = ms.take i ++ [ms[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
  rw [htake, List.map_append, List.sum_append]; simp; omega

theorem roseOffset_mono {ms : List Nat} {i j : Nat} (hij : i ≤ j) (hj : j ≤ ms.length) :
    roseOffset ms i ≤ roseOffset ms j := by
  induction j with
  | zero => have h0 : i = 0 := by omega
            subst h0; exact Nat.le_refl _
  | succ k ih =>
    by_cases hik : i ≤ k
    · have h1 := ih hik (by omega)
      have h2 := roseOffset_succ (ms := ms) (i := k) (by omega)
      omega
    · have h0 : i = k + 1 := by omega
      subst h0; exact Nat.le_refl _

theorem roseOffset_lt_of_lt {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) {i j : Nat}
    (hij : i < j) (hj : j ≤ ms.length) :
    roseOffset ms i + 1 < roseOffset ms j := by
  have h1 := roseOffset_succ (ms := ms) (i := i) (by omega)
  have h2 := roseOffset_mono (ms := ms) (i := i + 1) (j := j) (by omega) hj
  have h3 := hm3 _ (List.getElem_mem (by omega : i < ms.length))
  omega

/-- Edges of a single `m`-cycle petal (`m ≥ 3`) with hub `0` and internal vertices `b .. b + m - 2`. -/
def petalEdges (b m : Nat) : List (Nat × Nat) :=
  (0, b) :: ((List.range (m - 2)).map (fun t => (b + t, b + t + 1)) ++ [(b + m - 2, 0)])

theorem petalEdges_length {b m : Nat} (hm : 3 ≤ m) : (petalEdges b m).length = m := by
  simp [petalEdges]; omega

theorem mem_petalEdges_iff {b m : Nat} (_hm : 3 ≤ m) (e : Nat × Nat) :
    e ∈ petalEdges b m ↔
      e = (0, b) ∨ (∃ t < m - 2, e = (b + t, b + t + 1)) ∨ e = (b + m - 2, 0) := by
  simp only [petalEdges, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩ | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | ⟨t, ht, rfl⟩ | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inr rfl)

theorem petalEdges_nodup {b m : Nat} (hb : 1 ≤ b) (hm : 3 ≤ m) : (petalEdges b m).Nodup := by
  unfold petalEdges
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, _, heq⟩; have := congrArg Prod.fst heq; omega
    · intro heq; have := congrArg Prod.fst heq; omega
  · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun t => (b + t, b + t + 1))).Nodup := by
      intro L; induction L with | nil => intro _; exact List.nodup_nil | cons x r ih =>
        intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hm' with ⟨y, hy, heq⟩
        have : y = x := by have := congrArg Prod.fst heq; omega
        exact hnd.1 (this ▸ hy)
    exact haux _ List.nodup_range
  · intro x hx y hy heq; subst heq
    simp only [List.mem_singleton] at hy; subst hy
    rcases List.mem_map.mp hx with ⟨t, _, heq⟩
    have := congrArg Prod.snd heq; omega

/-- Every edge in `petalEdges b m` has at least one endpoint in `[b, b + m - 2]` and both endpoints in `{0} ∪ [b, b + m - 2]`. -/
theorem petalEdges_endpoints {b m : Nat} (hb : 1 ≤ b) (hm : 3 ≤ m) {e : Nat × Nat} (he : e ∈ petalEdges b m) :
    (e.1 = 0 ∨ (b ≤ e.1 ∧ e.1 < b + (m - 1))) ∧
    (e.2 = 0 ∨ (b ≤ e.2 ∧ e.2 < b + (m - 1))) ∧
    ((b ≤ e.1 ∧ e.1 < b + (m - 1)) ∨ (b ≤ e.2 ∧ e.2 < b + (m - 1))) ∧
    e.1 ≠ e.2 := by
  rcases (mem_petalEdges_iff hm e).mp he with rfl | ⟨t, ht, rfl⟩ | rfl
  · exact ⟨Or.inl rfl, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, by omega⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, by omega⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, Or.inl rfl, Or.inl ⟨by omega, by omega⟩, by omega⟩

theorem petalEdges_no_rev {b m : Nat} (hb : 1 ≤ b) (hm : 3 ≤ m) {e : Nat × Nat}
    (he : e ∈ petalEdges b m) : (e.2, e.1) ∉ petalEdges b m := by
  intro hrev
  rcases (mem_petalEdges_iff hm e).mp he with rfl | ⟨t, ht, rfl⟩ | rfl <;>
  rcases (mem_petalEdges_iff hm _).mp hrev with h1 | ⟨t2, ht2, h1⟩ | h1
  · have := congrArg Prod.fst h1; omega
  · have := congrArg Prod.snd h1; omega
  · have := congrArg Prod.fst h1; omega
  · have := congrArg Prod.fst h1; omega
  · have hA := congrArg Prod.fst h1; have hB := congrArg Prod.snd h1; omega
  · have := congrArg Prod.snd h1; omega
  · have := congrArg Prod.snd h1; omega
  · have := congrArg Prod.fst h1; omega
  · have := congrArg Prod.fst h1; omega

/-- Edge list of the rose graph `C_{m_1} · ... · C_{m_k}` glued at hub `0`. -/
def roseEdges (ms : List Nat) : List (Nat × Nat) :=
  (List.range ms.length).flatMap (fun i => petalEdges (roseOffset ms i) (ms.getD i 3))

theorem mem_roseEdges_iff {ms : List Nat} (e : Nat × Nat) :
    e ∈ roseEdges ms ↔ ∃ (i : Nat) (hi : i < ms.length), e ∈ petalEdges (roseOffset ms i) (ms[i]'hi) := by
  simp only [roseEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩; rw [getD_eq_getElem ms i 3 hi] at he; exact ⟨i, hi, he⟩
  · rintro ⟨i, hi, he⟩; exact ⟨i, hi, by rw [getD_eq_getElem ms i 3 hi]; exact he⟩

theorem roseEdges_length {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    (roseEdges ms).length = ms.sum := by
  have haux : ∀ k ≤ ms.length,
      ((List.range k).flatMap (fun i => petalEdges (roseOffset ms i) (ms.getD i 3))).length = (ms.take k).sum := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
      have htake : ms.take (k' + 1) = ms.take k' ++ [ms[k']'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k' < ms.length)]; simp
      rw [htake, List.sum_append]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [getD_eq_getElem ms k' 3 (by omega), petalEdges_length (hm3 _ (List.getElem_mem (by omega)))]
  simpa [roseEdges] using haux ms.length (Nat.le_refl _)

theorem roseEdges_nodup {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) : (roseEdges ms).Nodup := by
  have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < ms.length) →
      (L.flatMap (fun i => petalEdges (roseOffset ms i) (ms.getD i 3))).Nodup := by
    intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
      intro hnd hlt; rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.nodup_append]
      have ha := hlt a (List.mem_cons_self ..)
      have hma : 3 ≤ ms[a]'ha := hm3 _ (List.getElem_mem ha)
      have hba : 1 ≤ roseOffset ms a := by unfold roseOffset; omega
      refine ⟨by rw [getD_eq_getElem ms a 3 ha]; exact petalEdges_nodup hba hma,
              ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz)), ?_⟩
      intro e1 he1 e2 he2 heq; subst heq
      rw [getD_eq_getElem ms a 3 ha] at he1
      rcases List.mem_flatMap.mp he2 with ⟨b, hb, he2'⟩
      have hb_lt := hlt b (List.mem_cons_of_mem _ hb)
      rw [getD_eq_getElem ms b 3 hb_lt] at he2'
      have hmb : 3 ≤ ms[b]'hb_lt := hm3 _ (List.getElem_mem hb_lt)
      have hbb : 1 ≤ roseOffset ms b := by unfold roseOffset; omega
      have hne : a ≠ b := fun e => hnd.1 (e ▸ hb)
      have ep1 := petalEdges_endpoints hba hma he1
      have ep2 := petalEdges_endpoints hbb hmb he2'
      have hsucc_a := roseOffset_succ ha; have hsucc_b := roseOffset_succ hb_lt
      have hdisj_int : ∀ x, roseOffset ms a ≤ x → x < roseOffset ms a + (ms[a]'ha - 1) →
          ¬ (roseOffset ms b ≤ x ∧ x < roseOffset ms b + (ms[b]'hb_lt - 1)) := by
        intro x h1 h2 ⟨h3, h4⟩
        by_cases hab : a < b
        · have := roseOffset_mono (ms := ms) (i := a + 1) (j := b) (by omega) (by omega); omega
        · have := roseOffset_mono (ms := ms) (i := b + 1) (j := a) (by omega) (by omega); omega
      rcases ep1.2.2.1 with h1 | h1
      · rcases ep2.1 with h0 | h2; omega; exact hdisj_int e1.1 h1.1 h1.2 h2
      · rcases ep2.2.1 with h0 | h2; omega; exact hdisj_int e1.2 h1.1 h1.2 h2
  exact haux _ List.nodup_range (fun _ hi => List.mem_range.mp hi)

/-- Rose graph `C_{m_1} · ... · C_{m_k}` (`∀ m ∈ ms, 3 ≤ m`) glued at hub `0`. -/
def roseGraph (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) : FinGraph where
  n := roseN ms
  edges := roseEdges ms
  wf_lt := by
    intro e he
    rcases (mem_roseEdges_iff e).mp he with ⟨i, hi, hei⟩
    have hmi := hm3 _ (List.getElem_mem hi)
    have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
    have ep := petalEdges_endpoints hbi hmi hei
    have hsucc := roseOffset_succ hi
    have hle := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
    rw [roseOffset_len] at hle
    refine ⟨?_, ?_, ep.2.2.2⟩
    · rcases ep.1 with h0 | h1; unfold roseN; omega; omega
    · rcases ep.2.1 with h0 | h1; unfold roseN; omega; omega
  wf_nodup := roseEdges_nodup hm3
  wf_no_rev := by
    intro e he hrev
    rcases (mem_roseEdges_iff e).mp he with ⟨i, hi, hei⟩
    rcases (mem_roseEdges_iff (e.2, e.1)).mp hrev with ⟨j, hj, hej⟩
    have hmi := hm3 _ (List.getElem_mem hi); have hmj := hm3 _ (List.getElem_mem hj)
    have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
    have hbj : 1 ≤ roseOffset ms j := by unfold roseOffset; omega
    by_cases hij : i = j
    · subst hij; exact petalEdges_no_rev hbi hmi hei hej
    · have ep1 := petalEdges_endpoints hbi hmi hei
      have ep2 := petalEdges_endpoints hbj hmj hej
      have hsucc_i := roseOffset_succ hi; have hsucc_j := roseOffset_succ hj
      have hdisj_int : ∀ x, roseOffset ms i ≤ x → x < roseOffset ms i + (ms[i]'hi - 1) →
          ¬ (roseOffset ms j ≤ x ∧ x < roseOffset ms j + (ms[j]'hj - 1)) := by
        intro x h1 h2 ⟨h3, h4⟩
        by_cases hlt : i < j
        · have := roseOffset_mono (ms := ms) (i := i + 1) (j := j) (by omega) (by omega); omega
        · have := roseOffset_mono (ms := ms) (i := j + 1) (j := i) (by omega) (by omega); omega
      rcases ep1.2.2.1 with h1 | h1
      · rcases ep2.2.1 with h0 | h2; dsimp only at h0; omega; exact hdisj_int e.1 h1.1 h1.2 h2
      · rcases ep2.1 with h0 | h2; dsimp only at h0; omega; exact hdisj_int e.2 h1.1 h1.2 h2

theorem roseGraph_n (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    (roseGraph ms hm3).n = roseN ms := rfl

theorem roseGraph_edges_length (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    (roseGraph ms hm3).edges.length = ms.sum := roseEdges_length hm3

theorem roseGraph_n_pos (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    1 ≤ (roseGraph ms hm3).n := by
  change 1 ≤ roseN ms; unfold roseN; omega

/-- Every non-zero vertex `v` (`1 ≤ v < roseN ms`) lies in a unique petal `i < ms.length`. -/
theorem rose_locate_vertex {ms : List Nat} {v : Nat} (hv1 : 1 ≤ v) (hv2 : v < roseN ms) :
    ∃ (i : Nat) (hi : i < ms.length), roseOffset ms i ≤ v ∧ v < roseOffset ms i + (ms[i]'hi - 1) := by
  have haux : ∀ k (hk : k ≤ ms.length), v < roseOffset ms k →
      ∃ (i : Nat) (hi : i < k), roseOffset ms i ≤ v ∧ v < roseOffset ms i + (ms[i]'(by omega) - 1) := by
    intro k; induction k with
    | zero => intro _ hlt; simp [roseOffset] at hlt; omega
    | succ k' ih =>
      intro hk hlt
      by_cases hprev : v < roseOffset ms k'
      · rcases ih (by omega) hprev with ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
      · have hsucc := roseOffset_succ (ms := ms) (i := k') (by omega)
        exact ⟨k', by omega, by omega, by omega⟩
  rw [← roseOffset_len ms] at hv2
  rcases haux ms.length (Nat.le_refl _) hv2 with ⟨i, hi, h1, h2⟩
  exact ⟨i, hi, h1, h2⟩

theorem rose_locate_unique {ms : List Nat} {v i j : Nat}
    (hi : i < ms.length) (hj : j < ms.length)
    (h1 : roseOffset ms i ≤ v ∧ v < roseOffset ms i + (ms[i]'hi - 1))
    (h2 : roseOffset ms j ≤ v ∧ v < roseOffset ms j + (ms[j]'hj - 1)) : i = j := by
  have hsi := roseOffset_succ hi; have hsj := roseOffset_succ hj
  by_cases hlt : i < j
  · have := roseOffset_mono (ms := ms) (i := i + 1) (j := j) (by omega) (by omega); omega
  · by_cases hgt : j < i
    · have := roseOffset_mono (ms := ms) (i := j + 1) (j := i) (by omega) (by omega); omega
    · omega

/-- Rose + `r` leaves attached at hub `0`. -/
def roseLeavesGraph (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat) : FinGraph :=
  attachLeaves (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r

theorem roseLeavesGraph_n (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat) :
    (roseLeavesGraph ms hm3 r).n = roseN ms + r := by
  simp [roseLeavesGraph, attachLeaves, roseGraph]

theorem roseLeavesGraph_edges_length (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat) :
    (roseLeavesGraph ms hm3 r).edges.length = ms.sum + r := by
  simp [roseLeavesGraph, attachLeaves, roseGraph, roseEdges_length hm3]

/-- Rose + arbitrary tree attached at hub `0` via `ValidTreeParents (roseN ms) ps`! -/
def roseTreeGraph (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (ps : List Nat) (hvalid : ValidTreeParents (roseN ms) ps) : FinGraph where
  n := roseN ms + ps.length
  edges := roseEdges ms ++ (List.range ps.length).map (fun i => (ps.getD i 0, roseN ms + i))
  wf_lt := by
    intro e he; rw [List.mem_append] at he; rcases he with he | he
    · have h := (roseGraph ms hm3).wf_lt e he; change e.1 < roseN ms ∧ e.2 < roseN ms ∧ e.1 ≠ e.2 at h
      exact ⟨by omega, by omega, h.2.2⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; rw [getD_eq_getElem ps i 0 hi]
      have hv := (hvalid i hi).1; exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨roseEdges_nodup hm3, ?_, ?_⟩
    · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (ps.getD i 0, roseN ms + i))).Nodup := by
        intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
          intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
          have : b = a := by have := congrArg Prod.snd heq; omega
          exact hnd.1 (this ▸ hb)
      exact haux _ List.nodup_range
    · intro e1 he1 e2 he2 heq; subst heq
      have h1 := ((roseGraph ms hm3).wf_lt e1 he1).2.1
      rcases List.mem_map.mp he2 with ⟨i, _, h2⟩
      have := congrArg Prod.snd h2; change e1.2 < roseN ms at h1; omega
  wf_no_rev := by
    intro e he hrev; rw [List.mem_append] at he hrev
    rcases he with he | he <;> rcases hrev with hr | hr
    · exact (roseGraph ms hm3).wf_no_rev e he hr
    · have h1 := ((roseGraph ms hm3).wf_lt e he).1
      rcases List.mem_map.mp hr with ⟨i, _, h2⟩
      have := congrArg Prod.snd h2; change e.1 < roseN ms at h1; omega
    · have h1 := ((roseGraph ms hm3).wf_lt (e.2, e.1) hr).1
      rcases List.mem_map.mp he with ⟨i, _, h2⟩
      have := congrArg Prod.snd h2; change e.2 < roseN ms at h1; omega
    · rcases List.mem_map.mp he with ⟨i, hi, h1⟩
      rcases List.mem_map.mp hr with ⟨j, hj, h2⟩
      rw [List.mem_range] at hi hj
      rw [getD_eq_getElem ps i 0 hi] at h1; rw [getD_eq_getElem ps j 0 hj] at h2
      have hvi := (hvalid i hi).1; have hvj := (hvalid j hj).1
      have hA := congrArg Prod.fst h1; have hB := congrArg Prod.snd h1
      have hC := congrArg Prod.fst h2; have hD := congrArg Prod.snd h2
      dsimp only at hA hB hC hD; omega

/-- Rose + arbitrary `RootedTree` glued at hub `0`. -/
def roseRootedTreeGraph (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (T : RootedTree) : FinGraph :=
  roseTreeGraph ms hm3 (T.toParents (roseN ms)) (RootedTree.toParents_valid (by unfold roseN; omega) T)

theorem roseTreeGraph_n (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps) :
    (roseTreeGraph ms hm3 ps hv).n = roseN ms + ps.length := rfl

theorem roseTreeGraph_edges_length (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m) (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps) :
    (roseTreeGraph ms hm3 ps hv).edges.length = ms.sum + ps.length := by
  simp [roseTreeGraph, roseEdges_length hm3]

theorem roseTreeGraph_all_zero_eq (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps)
    (hall0 : ∀ i (hi : i < ps.length), ps[i]'hi = 0) :
    roseTreeGraph ms hm3 ps hv = roseLeavesGraph ms hm3 ps.length := by
  apply FinGraph.ext; · rfl
  · simp only [roseTreeGraph, roseLeavesGraph, attachLeaves, roseGraph]
    congr 1; apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi; rw [getD_eq_getElem ps i 0 hi, hall0 i hi]

theorem roseGraph_deg_0 {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    (roseGraph ms hm3).deg 0 = 2 * ms.length := by
  rw [deg_eq_neighbors_length]
  let nbs := (List.range ms.length).flatMap (fun i => [roseOffset ms i, roseOffset ms i + (ms.getD i 3) - 2])
  have hnd : nbs.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < ms.length) →
        (L.flatMap (fun i => [roseOffset ms i, roseOffset ms i + (ms.getD i 3) - 2])).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hlt; rw [List.nodup_cons] at hL; simp only [List.flatMap_cons, List.nodup_append]
        have ha := hlt a (List.mem_cons_self ..); have hma := hm3 _ (List.getElem_mem ha)
        rw [getD_eq_getElem ms a 3 ha]
        refine ⟨by simp; omega, ih hL.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz)), ?_⟩
        intro x hx y hy heq; subst heq
        rcases List.mem_flatMap.mp hy with ⟨b, hb, hy'⟩
        have hb_lt := hlt b (List.mem_cons_of_mem _ hb); have hmb := hm3 _ (List.getElem_mem hb_lt)
        rw [getD_eq_getElem ms b 3 hb_lt] at hy'
        have hne : a ≠ b := fun e => hL.1 (e ▸ hb)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy'
        have hsa := roseOffset_succ ha; have hsb := roseOffset_succ hb_lt
        have hxa : roseOffset ms a ≤ x ∧ x < roseOffset ms (a + 1) := by rcases hx with rfl | rfl <;> omega
        have hxb : roseOffset ms b ≤ x ∧ x < roseOffset ms (b + 1) := by rcases hy' with rfl | rfl <;> omega
        by_cases hab : a < b
        · have := roseOffset_mono (ms := ms) (i := a + 1) (j := b) (by omega) (by omega); omega
        · have := roseOffset_mono (ms := ms) (i := b + 1) (j := a) (by omega) (by omega); omega
    exact haux _ List.nodup_range (fun _ hi => List.mem_range.mp hi)
  have hiff : ∀ w, w ∈ (roseGraph ms hm3).neighbors 0 ↔ w ∈ nbs := by
    intro w; rw [mem_neighbors_iff]
    simp only [FinGraph.adj, roseGraph, mem_roseEdges_iff, nbs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · have hmi := hm3 _ (List.getElem_mem hi); have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
        rcases (mem_petalEdges_iff hmi _).mp he with h1 | ⟨t, _, h1⟩ | h1
        · exact ⟨i, hi, Or.inl (congrArg Prod.snd h1)⟩
        · have := congrArg Prod.fst h1; omega
        · have := congrArg Prod.fst h1; omega
      · have hmi := hm3 _ (List.getElem_mem hi); have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
        rcases (mem_petalEdges_iff hmi _).mp he with h1 | ⟨t, _, h1⟩ | h1
        · have := congrArg Prod.snd h1; omega
        · have := congrArg Prod.snd h1; omega
        · exact ⟨i, hi, Or.inr (by rw [getD_eq_getElem ms i 3 hi]; exact congrArg Prod.fst h1)⟩
    · rintro ⟨i, hi, h1 | h1⟩
      · have hmi := hm3 _ (List.getElem_mem hi)
        left; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inl (Prod.ext rfl h1))⟩
      · have hmi := hm3 _ (List.getElem_mem hi); rw [getD_eq_getElem ms i 3 hi] at h1
        right; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext h1 rfl)))⟩
  have hlen := nodup_length_eq (neighbors_nodup _ 0) hnd hiff
  have hnbs_len : nbs.length = 2 * ms.length := by
    have haux : ∀ L : List Nat, (L.flatMap (fun i => [roseOffset ms i, roseOffset ms i + (ms.getD i 3) - 2])).length = 2 * L.length := by
      intro L; induction L with | nil => rfl | cons _ r ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; omega
    simpa [nbs] using haux (List.range ms.length)
  omega

theorem roseGraph_deg_internal {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) {v : Nat}
    (hv1 : 1 ≤ v) (hv2 : v < roseN ms) :
    (roseGraph ms hm3).deg v = 2 := by
  rcases rose_locate_vertex hv1 hv2 with ⟨i, hi, h1, h2⟩
  have hmi := hm3 _ (List.getElem_mem hi)
  have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
  let b := roseOffset ms i
  let prev := if v = b then 0 else v - 1
  let next := if v = b + ms[i]'hi - 2 then 0 else v + 1
  have hpn : prev ≠ next := by dsimp only [prev, next]; split <;> split <;> omega
  rw [deg_eq_neighbors_length]
  have hiff : ∀ w, w ∈ (roseGraph ms hm3).neighbors v ↔ w ∈ [prev, next] := by
    intro w; rw [mem_neighbors_iff]
    simp only [FinGraph.adj, roseGraph, mem_roseEdges_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · have hmj := hm3 _ (List.getElem_mem hj); have hbj : 1 ≤ roseOffset ms j := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbj hmj he
        have hji : i = j := rose_locate_unique hi hj ⟨h1, h2⟩ (ep.1.resolve_left (by omega))
        subst hji
        rcases (mem_petalEdges_iff hmi _).mp he with h' | ⟨t, ht, h'⟩ | h'
        · have := congrArg Prod.fst h'; omega
        · have ha := congrArg Prod.fst h'; have hb' := congrArg Prod.snd h'
          right; dsimp only [next, b]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
        · have ha := congrArg Prod.fst h'; have hb' := congrArg Prod.snd h'
          right; dsimp only [next, b]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact hb'
      · have hmj := hm3 _ (List.getElem_mem hj); have hbj : 1 ≤ roseOffset ms j := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbj hmj he
        have hji : i = j := rose_locate_unique hi hj ⟨h1, h2⟩ (ep.2.1.resolve_left (by omega))
        subst hji
        rcases (mem_petalEdges_iff hmi _).mp he with h' | ⟨t, ht, h'⟩ | h'
        · have ha := congrArg Prod.fst h'; have hb' := congrArg Prod.snd h'
          left; dsimp only [prev, b]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact ha
        · have ha := congrArg Prod.fst h'; have hb' := congrArg Prod.snd h'
          left; dsimp only [prev, b]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
        · have := congrArg Prod.snd h'; omega
    · rintro (rfl | rfl)
      · dsimp only [prev]
        by_cases hvb : v = b
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hvb)]
          right; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inl (Prod.ext rfl hvb))⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hvb)]
          right; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨v - 1 - b, by omega, Prod.ext (by omega) (by omega)⟩))⟩
      · dsimp only [next]
        by_cases hve : v = b + ms[i]'hi - 2
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hve)]
          left; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext hve rfl)))⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hve)]
          left; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨v - b, by omega, Prod.ext (by omega) (by omega)⟩))⟩
  have hlen := nodup_length_eq (neighbors_nodup _ v) (by simp [hpn]) hiff
  simpa using hlen

theorem roseTreeGraph_deg_0_ge {ms : List Nat} (_hpos : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps) :
    2 * ms.length ≤ (roseTreeGraph ms hm3 ps hv).deg 0 := by
  rw [deg_eq_neighbors_length, ← roseGraph_deg_0 hm3, deg_eq_neighbors_length]
  apply nodup_length_le_of_subset (neighbors_nodup (roseGraph ms hm3) 0)
  intro w hw; rw [mem_neighbors_iff] at hw ⊢
  rcases hw with h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (List.mem_append_left _ h)

theorem roseLeavesGraph_deg_0 {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat) :
    (roseLeavesGraph ms hm3 r).deg 0 = 2 * ms.length + r := by
  have h1 := attachLeaves_deg_u (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r
  change (roseLeavesGraph ms hm3 r).deg 0 = (roseGraph ms hm3).deg 0 + r at h1
  rw [h1, roseGraph_deg_0 hm3]

theorem roseLeavesGraph_deg_internal {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    {v : Nat} (hv1 : 1 ≤ v) (hv2 : v < roseN ms) :
    (roseLeavesGraph ms hm3 r).deg v = 2 := by
  have h1 := attachLeaves_deg_other (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r v hv2 (by omega)
  change (roseLeavesGraph ms hm3 r).deg v = (roseGraph ms hm3).deg v at h1
  rw [h1, roseGraph_deg_internal hm3 hv1 hv2]

theorem roseLeavesGraph_deg_leaf {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    {k : Nat} (hk : k < r) :
    (roseLeavesGraph ms hm3 r).deg (roseN ms + k) = 1 :=
  attachLeaves_deg_leaf (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r k hk

/-- Single-petal `roseLeavesGraph [m] r` is isomorphic to `attachLeaves (cycleGraph m) 0 _ r`! -/
noncomputable def roseLeavesGraph_single_iso {m : Nat} (hm : 3 ≤ m) (r : Nat) :
    GraphIso (roseLeavesGraph [m] (fun x hx => by simp at hx; subst hx; exact hm) r)
             (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r) := by
  have hvn : (roseLeavesGraph [m] (fun x hx => by simp at hx; subst hx; exact hm) r).n =
             (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r).n := by
    rw [roseLeavesGraph_n, attachLeaves_n, cycleGraph_n]; simp [roseN]; omega
  refine graphIso_of_vertBij hvn id id (fun _ hv => by simp only [id]; omega) (fun _ hv => by simp only [id]; omega)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro a b ha hb
  have hroseN : roseN [m] = m := by simp [roseN]; omega
  have hrose_adj : ∀ x y, (roseGraph [m] (fun z hz => by simp at hz; subst hz; exact hm)).adj x y ↔
      (cycleGraph m).adj x y := by
    intro x y
    have hmem : ∀ e : Nat × Nat, e ∈ roseEdges [m] ↔ e ∈ (cycleGraph m).edges := by
      intro e; rw [mem_roseEdges_iff]; simp only [cycleGraph, hm, ite_true, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp only [roseOffset_zero, List.getElem_cons_zero] at he
        rcases (mem_petalEdges_iff hm e).mp he with rfl | ⟨t, ht, rfl⟩ | rfl
        · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]⟩
        · exact ⟨1 + t, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 + t + 1 < m)]⟩
        · exact ⟨m - 1, by omega, by
            have hmod : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [hmod]; exact Prod.ext (by omega) rfl⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨0, by simp, ?_⟩
        simp only [roseOffset_zero, List.getElem_cons_zero]
        rw [mem_petalEdges_iff hm]
        by_cases hk0 : k = 0
        · subst hk0; left; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
        · by_cases hkl : k = m - 1
          · subst hkl; right; right
            have hmod : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [hmod]; exact Prod.ext (by omega) rfl
          · right; left; refine ⟨k - 1, by omega, ?_⟩
            rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)]; exact Prod.ext (by omega) (by omega)
    simp only [FinGraph.adj, roseGraph, hmem]
  simp only [id, roseLeavesGraph, FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range,
             roseGraph_n, cycleGraph_n, hroseN]
  have h1 := hrose_adj a b; simp only [FinGraph.adj] at h1
  constructor
  · rintro ((h | h) | (h | h))
    · rcases h1.mp (Or.inl h) with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr h)
    · rcases h1.mp (Or.inr h) with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · rcases h1.mpr (Or.inl h) with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr h)
    · rcases h1.mpr (Or.inr h) with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)

/-- Helper: matching upper bound inside a single petal interval `[b, b + len)` (at most `len / 2` pairs). -/
theorem pairs_in_interval_le (ps : List (Nat × Nat))
    (hpdisj : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≠ j →
      ps[i].1 ≠ ps[j].1 ∧ ps[i].1 ≠ ps[j].2 ∧ ps[i].2 ≠ ps[j].1 ∧ ps[i].2 ≠ ps[j].2)
    (hne : ∀ p ∈ ps, p.1 ≠ p.2)
    {b len : Nat} (hin : ∀ p ∈ ps, b ≤ p.1 ∧ p.1 < b + len ∧ b ≤ p.2 ∧ p.2 < b + len) :
    2 * ps.length ≤ len := by
  let vs := ps.flatMap (fun p => [p.1, p.2])
  have hnd : vs.Nodup := by
    have haux : ∀ L : List (Nat × Nat),
        (∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j →
          L[i].1 ≠ L[j].1 ∧ L[i].1 ≠ L[j].2 ∧ L[i].2 ≠ L[j].1 ∧ L[i].2 ≠ L[j].2) →
        (∀ p ∈ L, p.1 ≠ p.2) → (L.flatMap (fun p => [p.1, p.2])).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hd hn; simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨by simp [hn a (List.mem_cons_self ..)],
                ih (fun i j hi hj hij => by
                  have := hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
                  simpa using this) (fun p hp => hn p (List.mem_cons_of_mem _ hp)), ?_⟩
        intro x hx y hy heq; subst heq
        rcases List.mem_flatMap.mp hy with ⟨p, hp, hy'⟩
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        have hdj := hd 0 (j + 1) (by simp) (by simp; omega) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy'
        rcases hx with rfl | rfl <;> rcases hy' with h' | h'
        · exact hdj.1 h'
        · exact hdj.2.1 h'
        · exact hdj.2.2.1 h'
        · exact hdj.2.2.2 h'
    exact haux ps hpdisj hne
  have hsub : ∀ v ∈ vs, v ∈ (List.range len).map (fun t => b + t) := by
    intro v hv; rcases List.mem_flatMap.mp hv with ⟨p, hp, hv'⟩
    have hpi := hin p hp; rw [List.mem_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl
    · exact ⟨p.1 - b, List.mem_range.mpr (by omega), by omega⟩
    · exact ⟨p.2 - b, List.mem_range.mpr (by omega), by omega⟩
  have hle := nodup_length_le_of_subset hnd hsub
  have hvslen : vs.length = 2 * ps.length := by
    have haux : ∀ L : List (Nat × Nat), (L.flatMap (fun p => [p.1, p.2])).length = 2 * L.length := by
      intro L; induction L with | nil => rfl | cons _ r ih => simp [ih]; omega
    exact haux ps
  rw [hvslen, List.length_map, List.length_range] at hle; exact hle

/-- Helper: partition of pairs NOT touching `0` in `roseLeavesGraph ms r` across petals! -/
theorem rose_non0_pairs_le {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    (ps : List (Nat × Nat))
    (hpadj : ∀ p ∈ ps, (roseLeavesGraph ms hm3 r).adj p.1 p.2)
    (hpdisj : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≠ j →
      ps[i].1 ≠ ps[j].1 ∧ ps[i].1 ≠ ps[j].2 ∧ ps[i].2 ≠ ps[j].1 ∧ ps[i].2 ≠ ps[j].2)
    (hno0 : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ps.length ≤ (ms.map (fun m => (m - 1) / 2)).sum := by
  -- Every pair in `ps` lies in a unique petal `i < ms.length` (since leaf edges touch `0`!).
  have hpet : ∀ p ∈ ps, ∃ (i : Nat) (hi : i < ms.length),
      roseOffset ms i ≤ p.1 ∧ p.1 < roseOffset ms i + (ms[i]'hi - 1) ∧
      roseOffset ms i ≤ p.2 ∧ p.2 < roseOffset ms i + (ms[i]'hi - 1) := by
    intro p hp
    have hadj := hpadj p hp; have h0 := hno0 p hp
    simp only [roseLeavesGraph, FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range] at hadj
    have hrose : (roseGraph ms hm3).adj p.1 p.2 := by
      rcases hadj with (h | ⟨k, _, hpair⟩) | (h | ⟨k, _, hpair⟩)
      · exact Or.inl h
      · exact (h0.1 (congrArg Prod.fst hpair).symm).elim
      · exact Or.inr h
      · exact (h0.2 (congrArg Prod.fst hpair).symm).elim
    rcases hrose with h | h
    · rcases (mem_roseEdges_iff _).mp h with ⟨i, hi, hei⟩
      have hmi := hm3 _ (List.getElem_mem hi); have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
      have ep := petalEdges_endpoints hbi hmi hei
      exact ⟨i, hi, (ep.1.resolve_left h0.1).1, (ep.1.resolve_left h0.1).2,
                    (ep.2.1.resolve_left h0.2).1, (ep.2.1.resolve_left h0.2).2⟩
    · rcases (mem_roseEdges_iff _).mp h with ⟨i, hi, hei⟩
      have hmi := hm3 _ (List.getElem_mem hi); have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
      have ep := petalEdges_endpoints hbi hmi hei
      exact ⟨i, hi, (ep.2.1.resolve_left h0.1).1, (ep.2.1.resolve_left h0.1).2,
                    (ep.1.resolve_left h0.2).1, (ep.1.resolve_left h0.2).2⟩
  let inPetal (i : Nat) (p : Nat × Nat) : Bool :=
    decide (roseOffset ms i ≤ p.1 ∧ p.1 < roseOffset ms i + (ms.getD i 3 - 1))
  have hsum_part : ∀ k ≤ ms.length,
      (ps.filter (fun p => decide (p.1 < roseOffset ms k))).length =
      ((List.range k).map (fun i => (ps.filter (inPetal i)).length)).sum := by
    intro k; induction k with
    | zero =>
      intro _
      have hnil : ps.filter (fun p => decide (p.1 < roseOffset ms 0)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
        rcases List.mem_filter.mp hp with ⟨hp', hlt⟩
        have := hno0 p hp'; simp [roseOffset] at hlt; omega
      simp [hnil]
    | succ k' ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, ← ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton]
      have hsucc := roseOffset_succ (ms := ms) (i := k') (by omega)
      have haux : ∀ L : List (Nat × Nat), (∀ p ∈ L, 1 ≤ p.1) →
          (L.filter (fun p => decide (p.1 < roseOffset ms (k' + 1)))).length =
          (L.filter (fun p => decide (p.1 < roseOffset ms k'))).length + (L.filter (inPetal k')).length := by
        intro L; induction L with | nil => intro _; simp | cons a r ihL =>
          intro h1
          have hrec := ihL (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          have hin_a : inPetal k' a = decide (roseOffset ms k' ≤ a.1 ∧ a.1 < roseOffset ms k' + (ms[k']'(by omega) - 1)) := by
            simp only [inPetal, getD_eq_getElem ms k' 3 (by omega)]
          rw [hin_a]
          by_cases hlt1 : a.1 < roseOffset ms k'
          · simp [hlt1, show a.1 < roseOffset ms (k' + 1) by omega, show ¬ (roseOffset ms k' ≤ a.1) by omega]; omega
          · by_cases hlt2 : a.1 < roseOffset ms (k' + 1)
            · simp [hlt1, hlt2, show roseOffset ms k' ≤ a.1 by omega, show a.1 < roseOffset ms k' + (ms[k']'(by omega) - 1) by omega]; omega
            · simp [hlt1, hlt2, show ¬ (a.1 < roseOffset ms k' + (ms[k']'(by omega) - 1)) by omega]; omega
      exact haux ps (fun p hp => by have := (hno0 p hp).1; omega)
  have hall_lt : ps.filter (fun p => decide (p.1 < roseOffset ms ms.length)) = ps :=
    List.filter_eq_self.mpr (fun p hp => by
      rcases hpet p hp with ⟨i, hi, _, hlt, _, _⟩
      have hsucc := roseOffset_succ hi
      have hle := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
      simp only [decide_eq_true_eq]; omega)
  have hps_eq : ps.length = ((List.range ms.length).map (fun i => (ps.filter (inPetal i)).length)).sum := by
    have := hsum_part ms.length (Nat.le_refl _); rw [hall_lt] at this; exact this
  -- Bound each petal `i`: `(ps.filter (inPetal i)).length ≤ (ms[i] - 1) / 2`!
  have heach : ∀ i (hi : i < ms.length), (ps.filter (inPetal i)).length ≤ (ms[i]'hi - 1) / 2 := by
    intro i hi
    have hdisj_f := disj_idx_filter ps (inPetal i) hpdisj
    have h2 := pairs_in_interval_le (ps.filter (inPetal i)) hdisj_f
      (fun p hp => adj_ne (hpadj p (List.mem_filter.mp hp).1))
      (b := roseOffset ms i) (len := ms[i]'hi - 1) (fun p hp => by
        rcases List.mem_filter.mp hp with ⟨hp', hin⟩
        simp only [inPetal, decide_eq_true_eq, getD_eq_getElem ms i 3 hi] at hin
        rcases hpet p hp' with ⟨j, hj, h1, h2, h3, h4⟩
        have hij : i = j := rose_locate_unique hi hj hin ⟨h1, h2⟩
        subst hij; exact ⟨h1, h2, h3, h4⟩)
    omega
  rw [hps_eq]
  have hsum_le : ∀ k (hk : k ≤ ms.length),
      ((List.range k).map (fun i => (ps.filter (inPetal i)).length)).sum ≤ ((ms.take k).map (fun m => (m - 1) / 2)).sum := by
    intro k; induction k with | zero => intro _; simp | succ k' ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append]
      have htake : ms.take (k' + 1) = ms.take k' ++ [ms[k']'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k' < ms.length)]; simp
      rw [htake, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      have h1 := ih (by omega); have h2 := heach k' (by omega); omega
  simpa using hsum_le ms.length (Nat.le_refl _)

/-- **Exact matching number of `roseLeavesGraph ms hm3 r`:**
    `ν = ∑ (m_i - 1) / 2 + (if 1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0 then 1 else 0)`! -/
theorem roseLeavesGraph_nu {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat) :
    (roseLeavesGraph ms hm3 r).nu =
      (ms.map (fun m => (m - 1) / 2)).sum + (if 1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0 then 1 else 0) := by
  let G := roseLeavesGraph ms hm3 r
  apply Nat.le_antisymm
  · -- Upper bound (`G.nu ≤ ...`):
    rcases exists_max_matching G with ⟨M, hM, hMlen⟩
    rcases matching_to_pairs_idx hM with ⟨ps, hplen, hpadj, hpdisj⟩
    let isZero (p : Nat × Nat) : Bool := decide (p.1 = 0 ∨ p.2 = 0)
    let ps0 := ps.filter isZero
    let psN := ps.filter (fun p => !isZero p)
    have hsplit : ps0.length + psN.length = ps.length := by
      have haux : ∀ L : List (Nat × Nat), (L.filter isZero).length + (L.filter (fun p => !isZero p)).length = L.length := by
        intro L; induction L with | nil => rfl | cons a t ih => simp only [List.filter_cons]; cases isZero a <;> simp <;> omega
      exact haux ps
    have hps0_le1 : ps0.length ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      have h0 : 0 < ps0.length := by omega
      have h1 : 1 < ps0.length := by omega
      have hd01 := disj_idx_filter ps isZero hpdisj 0 1 h0 h1 (by omega)
      have hz0 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem h0)).2
      have hz1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem h1)).2
      rcases hz0 with a | a <;> rcases hz1 with b | b
      · exact hd01.1 (a.trans b.symm)
      · exact hd01.2.1 (a.trans b.symm)
      · exact hd01.2.2.1 (a.trans b.symm)
      · exact hd01.2.2.2 (a.trans b.symm)
    have hpsN_le := rose_non0_pairs_le hm3 r psN
      (fun p hp => hpadj p (List.mem_filter.mp hp).1) (disj_idx_filter ps (fun p => !isZero p) hpdisj)
      (fun p hp => by have h := (List.mem_filter.mp hp).2; simp only [isZero, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at h; exact h)
    have hGnu : G.nu = ps.length := by omega
    by_cases hcond : 1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; change G.nu ≤ _; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Nat.add_zero]
      have hr0 : r = 0 := by omega
      have hall_odd : ∀ m ∈ ms, m % 2 = 1 := fun m hm => by
        by_cases hev : m % 2 = 0; exact (hcond (Or.inr ⟨m, hm, hev⟩)).elim; omega
      have hsum_even : (ms.map (fun m => m - 1)).sum = 2 * (ms.map (fun m => (m - 1) / 2)).sum := by
        have haux : ∀ L : List Nat, (∀ m ∈ L, m % 2 = 1) →
            (L.map (fun m => m - 1)).sum = 2 * (L.map (fun m => (m - 1) / 2)).sum := by
          intro L; induction L with | nil => intro _; simp | cons a t ih =>
            intro ho; have ha := ho a (List.mem_cons_self ..)
            have ht := ih (fun x hx => ho x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]; omega
        exact haux ms hall_odd
      have h2nu := two_mul_nu_le_n G
      have hGn : G.n = roseN ms + r := roseLeavesGraph_n ms hm3 r
      unfold roseN at hGn; change G.nu ≤ _; omega
  · -- Lower bound (`... ≤ G.nu`): build explicit disjoint pairs!
    let petalPairs (i : Nat) (skipFirst : Bool) : List (Nat × Nat) :=
      let b := roseOffset ms i
      let m := ms.getD i 3
      if skipFirst then
        (0, b) :: (List.range ((m - 2) / 2)).map (fun t => (b + 1 + 2 * t, b + 2 + 2 * t))
      else
        (List.range ((m - 1) / 2)).map (fun t => (b + 2 * t, b + 1 + 2 * t))
    have hpet_adj : ∀ i (hi : i < ms.length) (sf : Bool) (p : Nat × Nat),
        p ∈ petalPairs i sf → G.adj p.1 p.2 := by
      intro i hi sf p hp
      have hmi := hm3 _ (List.getElem_mem hi)
      have hrose : (roseGraph ms hm3).adj p.1 p.2 := by
        cases sf
        · dsimp only [petalPairs] at hp; rw [getD_eq_getElem ms i 3 hi] at hp; simp only [Bool.false_eq_true, ite_false] at hp
          rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          left; change _ ∈ roseEdges ms; rw [mem_roseEdges_iff]
          exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨2 * t, by omega, Prod.ext rfl (by omega)⟩))⟩
        · dsimp only [petalPairs] at hp; rw [getD_eq_getElem ms i 3 hi] at hp; simp only [ite_true] at hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · left; change _ ∈ roseEdges ms; rw [mem_roseEdges_iff]; exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inl rfl)⟩
          · rcases List.mem_map.mp hp' with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
            left; change _ ∈ roseEdges ms; rw [mem_roseEdges_iff]
            exact ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨1 + 2 * t, by omega, Prod.ext (by omega) (by omega)⟩))⟩
      rcases hrose with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_left _ h)
    have hpet_verts : ∀ i (hi : i < ms.length) (sf : Bool) (p : Nat × Nat),
        p ∈ petalPairs i sf →
        (p.1 = 0 ∨ (roseOffset ms i ≤ p.1 ∧ p.1 < roseOffset ms i + (ms[i]'hi - 1))) ∧
        (roseOffset ms i ≤ p.2 ∧ p.2 < roseOffset ms i + (ms[i]'hi - 1)) ∧
        (sf = false → roseOffset ms i ≤ p.1) := by
      intro i hi sf p hp; have hmi := hm3 _ (List.getElem_mem hi)
      cases sf
      · dsimp only [petalPairs] at hp; rw [getD_eq_getElem ms i 3 hi] at hp; simp only [Bool.false_eq_true, ite_false] at hp
        rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
        exact ⟨Or.inr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => by omega⟩
      · dsimp only [petalPairs] at hp; rw [getD_eq_getElem ms i 3 hi] at hp; simp only [ite_true] at hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨Or.inl rfl, ⟨by omega, by omega⟩, fun h => by cases h⟩
        · rcases List.mem_map.mp hp' with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
          exact ⟨Or.inr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun h => by cases h⟩
    have hpet_disj : ∀ i (hi : i < ms.length) (sf : Bool) a b (ha : a < (petalPairs i sf).length) (hb : b < (petalPairs i sf).length),
        a ≠ b → (petalPairs i sf)[a].1 ≠ (petalPairs i sf)[b].1 ∧ (petalPairs i sf)[a].1 ≠ (petalPairs i sf)[b].2 ∧
                (petalPairs i sf)[a].2 ≠ (petalPairs i sf)[b].1 ∧ (petalPairs i sf)[a].2 ≠ (petalPairs i sf)[b].2 := by
      intro i hi sf; have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
      cases sf
      · intro a b ha hb hab
        simp only [petalPairs, Bool.false_eq_true, ite_false, List.length_map, List.length_range] at ha hb
        simp only [petalPairs, Bool.false_eq_true, ite_false, List.getElem_map, List.getElem_range]; omega
      · intro a b ha hb hab
        simp only [petalPairs, ite_true] at ha hb ⊢
        cases a with
        | zero => cases b with | zero => exact (hab rfl).elim | succ b' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
        | succ a' => cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
          | succ b' =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
    let buildAll (chosen : Option Nat) : List (Nat × Nat) :=
      (List.range ms.length).flatMap (fun i => petalPairs i (chosen == some i))
    have hbuild_disj : ∀ (chosen : Option Nat),
        ∀ a b (ha : a < (buildAll chosen).length) (hb : b < (buildAll chosen).length), a ≠ b →
          (buildAll chosen)[a].1 ≠ (buildAll chosen)[b].1 ∧ (buildAll chosen)[a].1 ≠ (buildAll chosen)[b].2 ∧
          (buildAll chosen)[a].2 ≠ (buildAll chosen)[b].1 ∧ (buildAll chosen)[a].2 ≠ (buildAll chosen)[b].2 := by
      intro chosen
      have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < ms.length) →
          ∀ a b (ha : a < (L.flatMap (fun i => petalPairs i (chosen == some i))).length)
                (hb : b < (L.flatMap (fun i => petalPairs i (chosen == some i))).length), a ≠ b →
            (L.flatMap (fun i => petalPairs i (chosen == some i)))[a].1 ≠ (L.flatMap (fun i => petalPairs i (chosen == some i)))[b].1 ∧
            (L.flatMap (fun i => petalPairs i (chosen == some i)))[a].1 ≠ (L.flatMap (fun i => petalPairs i (chosen == some i)))[b].2 ∧
            (L.flatMap (fun i => petalPairs i (chosen == some i)))[a].2 ≠ (L.flatMap (fun i => petalPairs i (chosen == some i)))[b].1 ∧
            (L.flatMap (fun i => petalPairs i (chosen == some i)))[a].2 ≠ (L.flatMap (fun i => petalPairs i (chosen == some i)))[b].2 := by
        intro L; induction L with | nil => intro _ _ a _ ha; exact (Nat.not_lt_zero a ha).elim | cons x t ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd
          have hx := hlt x (List.mem_cons_self ..)
          have iht := ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
          let P1 := petalPairs x (chosen == some x)
          let P2 := t.flatMap (fun i => petalPairs i (chosen == some i))
          have hcross : ∀ p ∈ P1, ∀ q ∈ P2, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
            intro p hp q hq
            rcases List.mem_flatMap.mp hq with ⟨y, hy, hqy⟩
            have hy_lt := hlt y (List.mem_cons_of_mem _ hy)
            have hxy : x ≠ y := fun e => hnd.1 (e ▸ hy)
            have vp := hpet_verts x hx _ p hp; have vq := hpet_verts y hy_lt _ q hqy
            have hbx : 1 ≤ roseOffset ms x := by unfold roseOffset; omega
            have hby : 1 ≤ roseOffset ms y := by unfold roseOffset; omega
            have hsx := roseOffset_succ hx; have hsy := roseOffset_succ hy_lt
            have hdisj_v : ∀ u1 u2, roseOffset ms x ≤ u1 → u1 < roseOffset ms x + (ms[x]'hx - 1) →
                roseOffset ms y ≤ u2 → u2 < roseOffset ms y + (ms[y]'hy_lt - 1) → u1 ≠ u2 := by
              intro u1 u2 a1 a2 b1 b2 e; subst e; exact hxy (rose_locate_unique hx hy_lt ⟨a1, a2⟩ ⟨b1, b2⟩)
            have hnot_both0 : ¬ (p.1 = 0 ∧ q.1 = 0) := by
              rintro ⟨hp0, hq0⟩
              cases hcx : (chosen == some x)
              · have := vp.2.2 hcx; omega
              · cases hcy : (chosen == some y)
                · have := vq.2.2 hcy; omega
                · simp only [beq_iff_eq] at hcx hcy; rw [hcx] at hcy; exact hxy (Option.some.inj hcy)
            refine ⟨?_, ?_, ?_, hdisj_v _ _ vp.2.1.1 vp.2.1.2 vq.2.1.1 vq.2.1.2⟩
            · rcases vp.1 with h0 | h1 <;> rcases vq.1 with h0' | h2
              · exact fun _ => hnot_both0 ⟨h0, h0'⟩
              · omega
              · omega
              · exact hdisj_v _ _ h1.1 h1.2 h2.1 h2.2
            · rcases vp.1 with h0 | h1; omega; exact hdisj_v _ _ h1.1 h1.2 vq.2.1.1 vq.2.1.2
            · rcases vq.1 with h0 | h2; omega; exact hdisj_v _ _ vp.2.1.1 vp.2.1.2 h2.1 h2.2
          intro a b ha hb hab
          have hP1 : P1 = petalPairs x (chosen == some x) := rfl
          have hP2 : P2 = t.flatMap (fun i => petalPairs i (chosen == some i)) := rfl
          have ha' : a < P1.length + P2.length := by rw [List.flatMap_cons, List.length_append] at ha; exact ha
          have hb' : b < P1.length + P2.length := by rw [List.flatMap_cons, List.length_append] at hb; exact hb
          have hgetL : ∀ k (hk1 : k < P1.length) (hk2 : k < ((x :: t).flatMap (fun i => petalPairs i (chosen == some i))).length),
              ((x :: t).flatMap (fun i => petalPairs i (chosen == some i)))[k]'hk2 = P1[k]'hk1 := fun k hk1 _ => by
            simp only [List.flatMap_cons]; exact List.getElem_append_left hk1
          have hgetR : ∀ k (hk1 : P1.length ≤ k) (hk2 : k < ((x :: t).flatMap (fun i => petalPairs i (chosen == some i))).length),
              ((x :: t).flatMap (fun i => petalPairs i (chosen == some i)))[k]'hk2 = P2[k - P1.length]'(by rw [List.flatMap_cons, List.length_append, ← hP1, ← hP2] at hk2; omega) := fun k hk1 _ => by
            simp only [List.flatMap_cons]; exact List.getElem_append_right hk1
          by_cases ha1 : a < P1.length <;> by_cases hb1 : b < P1.length
          · rw [hgetL a ha1 ha, hgetL b hb1 hb]
            exact hpet_disj x hx _ a b ha1 hb1 hab
          · rw [hgetL a ha1 ha, hgetR b (by omega) hb]
            exact hcross _ (List.getElem_mem ha1) _ (List.getElem_mem (by omega : b - P1.length < P2.length))
          · rw [hgetR a (by omega) ha, hgetL b hb1 hb]
            have hc := hcross _ (List.getElem_mem hb1) _ (List.getElem_mem (by omega : a - P1.length < P2.length))
            exact ⟨hc.1.symm, hc.2.2.1.symm, hc.2.1.symm, hc.2.2.2.symm⟩
          · rw [hgetR a (by omega) ha, hgetR b (by omega) hb]
            exact iht (a - P1.length) (b - P1.length) (by rw [← hP2]; omega) (by rw [← hP2]; omega) (by omega)
      exact haux _ List.nodup_range (fun _ hi => List.mem_range.mp hi)
    have hbuild_none_len : (buildAll none).length = (ms.map (fun m => (m - 1) / 2)).sum := by
      have haux : ∀ k ≤ ms.length,
          ((List.range k).flatMap (fun i => petalPairs i false)).length = ((ms.take k).map (fun m => (m - 1) / 2)).sum := by
        intro k; induction k with | zero => intro _; simp | succ k' ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
          have htake : ms.take (k' + 1) = ms.take k' ++ [ms[k']'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k' < ms.length)]; simp
          rw [htake, List.map_append, List.sum_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_singleton, List.sum_singleton]
          dsimp only [petalPairs]; rw [getD_eq_getElem ms k' 3 (by omega)]; simp
      simpa [buildAll] using haux ms.length (Nat.le_refl _)
    by_cases hcond : 1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hcond with hr1 | ⟨m0, hm0, hm0_ev⟩
      · let ps := (0, roseN ms) :: buildAll none
        have hle := nu_ge_of_pairs_idx G ps
          (fun p hp => by
            rw [List.mem_cons] at hp; rcases hp with rfl | hp'
            · left; simp only [G, roseLeavesGraph, attachLeaves, List.mem_append, List.mem_map, List.mem_range]
              right; exact ⟨0, by omega, by simp [roseGraph]⟩
            · rcases List.mem_flatMap.mp hp' with ⟨i, hi, hp''⟩
              exact hpet_adj i (List.mem_range.mp hi) false p hp'')
          (by
            have hno_hit : ∀ p ∈ buildAll none, p.1 ≠ 0 ∧ p.1 ≠ roseN ms ∧ p.2 ≠ 0 ∧ p.2 ≠ roseN ms := by
              intro p hp; rcases List.mem_flatMap.mp hp with ⟨i, hi, hp'⟩
              have hi' := List.mem_range.mp hi
              have vp := hpet_verts i hi' false p hp'
              have hbi : 1 ≤ roseOffset ms i := by unfold roseOffset; omega
              have hsucc := roseOffset_succ hi'
              have hleN := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
              rw [roseOffset_len] at hleN
              have hp1 := vp.1.resolve_left (by have := vp.2.2 rfl; omega)
              exact ⟨by omega, by omega, by omega, by omega⟩
            intro a b ha hb hab
            cases a with
            | zero => cases b with | zero => exact (hab rfl).elim | succ b' =>
              simp only [ps, List.getElem_cons_zero, List.getElem_cons_succ]
              have hn := hno_hit _ (List.getElem_mem (by simp [ps] at hb; omega : b' < (buildAll none).length))
              exact ⟨hn.1.symm, hn.2.2.1.symm, hn.2.1.symm, hn.2.2.2.symm⟩
            | succ a' => cases b with
              | zero =>
                simp only [ps, List.getElem_cons_zero, List.getElem_cons_succ]
                have hn := hno_hit _ (List.getElem_mem (by simp [ps] at ha; omega : a' < (buildAll none).length))
                exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2⟩
              | succ b' =>
                simp only [ps, List.getElem_cons_succ]
                exact hbuild_disj none a' b' (by simp [ps] at ha; omega) (by simp [ps] at hb; omega) (by omega))
        simp only [ps, List.length_cons, hbuild_none_len] at hle; exact hle
      · rcases List.getElem_of_mem hm0 with ⟨i0, hi0, rfl⟩
        have hlen_some : (buildAll (some i0)).length = (ms.map (fun m => (m - 1) / 2)).sum + 1 := by
          have haux : ∀ k (hk : k ≤ ms.length),
              ((List.range k).flatMap (fun i => petalPairs i (some i0 == some i))).length =
              ((ms.take k).map (fun m => (m - 1) / 2)).sum + (if i0 < k then 1 else 0) := by
            intro k; induction k with | zero => intro _; simp | succ k' ih =>
              intro hk
              rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
              have htake : ms.take (k' + 1) = ms.take k' ++ [ms[k']'(by omega)] := by
                rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k' < ms.length)]; simp
              rw [htake, List.map_append, List.sum_append]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_singleton, List.sum_singleton]
              by_cases heq : i0 = k'
              · subst heq
                have hmi := hm3 _ (List.getElem_mem hi0)
                have hpl : (petalPairs i0 (some i0 == some i0)).length = (ms[i0]'hi0 - 2) / 2 + 1 := by
                  dsimp only [petalPairs]; rw [getD_eq_getElem ms i0 3 hi0]; simp
                rw [hpl, ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl i0)),
                    ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_succ_self i0))]; omega
              · have hbf : (some i0 == some k') = false := by simp [heq]
                have hpl : (petalPairs k' (some i0 == some k')).length = (ms[k']'(by omega) - 1) / 2 := by
                  rw [hbf]; dsimp only [petalPairs]; rw [getD_eq_getElem ms k' 3 (by omega)]; simp
                rw [hpl]
                by_cases hlt : i0 < k'
                · simp [hlt, show i0 < k' + 1 by omega]; omega
                · simp [hlt, show ¬ (i0 < k' + 1) by omega]
          have h := haux ms.length (Nat.le_refl _)
          simpa [buildAll, hi0] using h
        have hle := nu_ge_of_pairs_idx G (buildAll (some i0))
          (fun p hp => by rcases List.mem_flatMap.mp hp with ⟨i, hi, hp'⟩; exact hpet_adj i (List.mem_range.mp hi) _ p hp')
          (hbuild_disj (some i0))
        rw [hlen_some] at hle; exact hle
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Nat.add_zero]
      have hle := nu_ge_of_pairs_idx G (buildAll none)
        (fun p hp => by rcases List.mem_flatMap.mp hp with ⟨i, hi, hp'⟩; exact hpet_adj i (List.mem_range.mp hi) _ p hp')
        (hbuild_disj none)
      rw [hbuild_none_len] at hle; exact hle

/-! ### Section 2b: Peeling, Edge-Deletion, and Vertex-Deletion Isos for `roseTreeGraph` & `roseLeavesGraph` -/

/-- Deepest-star peeling isomorphism for `roseTreeGraph ms hm3 ps hv` (for ANY `ms`, `ps` with `∃ i, ps[i] ≠ 0`)! -/
theorem roseTreeGraph_peel_star {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m)
    {ps : List Nat} (hv : ValidTreeParents (roseN ms) ps)
    (hnot0 : ∃ (i : Nat) (hi : i < ps.length), ps[i]'hi ≠ 0) :
    ∃ (ps' : List Nat) (hv' : ValidTreeParents (roseN ms) ps') (p' : Nat) (hp' : p' < (roseTreeGraph ms hm3 ps' hv').n) (r : Nat),
      ps'.length < ps.length ∧ 1 ≤ r ∧
      ∃ iso : GraphIso (starAttach (roseTreeGraph ms hm3 ps' hv') p' hp' r) (roseTreeGraph ms hm3 ps hv),
        iso.vfwd 0 = 0 ∧
        (∀ v, roseN ms ≤ v → v < (roseTreeGraph ms hm3 ps' hv').n → roseN ms ≤ iso.vfwd v) ∧
        (∀ (rest : List Nat), ps = 0 :: rest →
          (∀ (k : Nat) (hk : k < rest.length), roseN ms ≤ rest[k]'hk) →
          (∃ (k : Nat) (hk : k < rest.length), rest[k]'hk ≠ roseN ms) →
          ∃ rest', ps' = 0 :: rest' ∧ (∀ (k : Nat) (hk : k < rest'.length), roseN ms ≤ rest'[k]'hk) ∧
            roseN ms ≤ p' ∧ iso.vfwd (roseN ms) = roseN ms) := by
  let m := roseN ms
  have hm_pos : 0 < m := by dsimp only [m]; unfold roseN; omega
  rcases hnot0 with ⟨i0, hi0, hnz0⟩
  have hge_m0 : m ≤ ps[i0]'hi0 := (hv i0 hi0).2.resolve_left hnz0
  let u := ps.foldl max 0
  have hu_ge_all : ∀ i (hi : i < ps.length), ps[i]'hi ≤ u :=
    fun i hi => foldl_max_ge_mem ps 0 (ps[i]'hi) (List.getElem_mem hi)
  have hu_ge_m : m ≤ u := Nat.le_trans hge_m0 (hu_ge_all i0 hi0)
  have hu_mem : u ∈ ps := by
    rcases foldl_max_mem_or_init ps 0 with h0 | hmem
    · omega
    · exact hmem
  rcases List.getElem_of_mem hu_mem with ⟨ic0, hic0, hic0_eq⟩
  have hu_lt_n : u < m + ps.length := by have := (hv ic0 hic0).1; omega
  let i_u := u - m
  have hi_u : i_u < ps.length := by omega
  have hu_eq : u = m + i_u := by omega
  let p_u := ps[i_u]'hi_u
  have hp_u_lt : p_u < u := by have := (hv i_u hi_u).1; omega
  let isChild (i : Nat) : Bool := ps.getD i 0 == u
  let isKeep (i : Nat) : Bool := (i != i_u) && (ps.getD i 0 != u)
  let children := (List.range ps.length).filter isChild
  let keep := (List.range ps.length).filter isKeep
  have hchild_nd : children.Nodup := nodup_filter _ List.nodup_range
  have hkeep_nd : keep.Nodup := nodup_filter _ List.nodup_range
  have hchild_pos : 1 ≤ children.length := by
    have hm : ic0 ∈ children := List.mem_filter.mpr ⟨List.mem_range.mpr hic0, by
      dsimp only [isChild]; rw [getD_eq_getElem ps ic0 0 hic0, hic0_eq, beq_self_eq_true]⟩
    cases hc : children with | nil => rw [hc] at hm; simp at hm | cons _ _ => simp
  have hpart_len : keep.length + 1 + children.length = ps.length := by
    have hp := filter_partition3_length (List.range ps.length) isKeep (fun i => i == i_u) isChild (by
      intro i hi; rw [List.mem_range] at hi
      by_cases hiu : i = i_u
      · subst i
        have hnc : isChild i_u = false := by dsimp only [isChild]; rw [getD_eq_getElem ps i_u 0 hi]; exact beq_false_of_ne (by omega)
        have hnk : isKeep i_u = false := by simp [isKeep]
        rw [hnk, hnc]; simp
      · have hne_b : (i == i_u) = false := beq_false_of_ne hiu
        by_cases hc : isChild i = true
        · have hnk : isKeep i = false := by
            dsimp only [isKeep, isChild] at hc ⊢; simp only [bne]; rw [hc]; simp
          rw [hnk, hc, hne_b]; simp
        · have hc' : isChild i = false := by cases hx : isChild i <;> simp_all
          have htk : isKeep i = true := by
            dsimp only [isKeep, isChild] at hc' ⊢; simp only [bne]; rw [hc', hne_b]; simp
          rw [htk, hc', hne_b]; simp)
    have hsing := filter_range_eq_singleton ps.length i_u hi_u
    rw [hsing, List.length_singleton, List.length_range] at hp; exact hp
  have hkeep_lt : ∀ a (ha : a < keep.length), keep[a]'ha < ps.length := fun a ha =>
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1
  have hchild_lt : ∀ d (hd : d < children.length), children[d]'hd < ps.length := fun d hd =>
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hd)).1
  have hchild_par : ∀ d (hd : d < children.length), ps[children[d]'hd]'(hchild_lt d hd) = u := fun d hd => by
    have hmem := (List.mem_filter.mp (List.getElem_mem hd)).2
    dsimp only [isChild] at hmem; rw [getD_eq_getElem ps _ 0 (hchild_lt d hd), beq_iff_eq] at hmem; exact hmem
  have hkeep_spec : ∀ a (ha : a < keep.length), keep[a]'ha ≠ i_u ∧ ps[keep[a]'ha]'(hkeep_lt a ha) ≠ u := fun a ha => by
    have hmem := (List.mem_filter.mp (List.getElem_mem ha)).2
    dsimp only [isKeep] at hmem; rw [getD_eq_getElem ps _ 0 (hkeep_lt a ha), Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hmem; exact hmem
  have hlt_u_in_keep : ∀ w, m ≤ w → w < u → w - m ∈ keep := fun w hmw hwu => by
    rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
    have hne_u : ps.getD (w - m) 0 ≠ u := by rw [getD_eq_getElem ps (w - m) 0 (by omega)]; have := (hv (w - m) (by omega)).1; omega
    dsimp only [isKeep]; rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]; exact ⟨by omega, hne_u⟩
  let reidx (w : Nat) : Nat := if w < m then w else m + findPosAux keep 0 (w - m)
  have hreidx_lt : ∀ w, (w = 0 ∨ (m ≤ w ∧ w < u)) → reidx w < m + keep.length := by
    intro w hw; rcases hw with rfl | ⟨hmw, hwu⟩
    · dsimp only [reidx]; rw [ite_eq_left_of_eq_true _ _ (eq_true hm_pos)]; omega
    · dsimp only [reidx]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rcases List.getElem_of_mem (hlt_u_in_keep w hmw hwu) with ⟨b, hb, hbeq⟩
      have hp := findPosAux_get hkeep_nd 0 b hb; rw [hbeq, Nat.zero_add] at hp; omega
  let ps' : List Nat := keep.map (fun j => reidx (ps.getD j 0))
  have hps'_len : ps'.length = keep.length := List.length_map ..
  have hvalid' : ValidTreeParents m ps' := by
    intro a ha; have ha' : a < keep.length := by rw [hps'_len] at ha; exact ha
    have hja := hkeep_lt a ha'
    have hget : ps'[a]'ha = reidx (ps[keep[a]'ha']'hja) := by
      simp only [ps', List.getElem_map]; rw [getD_eq_getElem ps _ 0 hja]
    rw [hget]; have hpar_spec := hv (keep[a]'ha') hja
    have hpar_ne_u := (hkeep_spec a ha').2; have hpar_le_u := hu_ge_all (keep[a]'ha') hja
    rcases hpar_spec.2 with h0 | hm_le
    · rw [h0]; dsimp only [reidx]; rw [ite_eq_left_of_eq_true _ _ (eq_true hm_pos)]; exact ⟨by omega, Or.inl rfl⟩
    · have hpar_lt_u : ps[keep[a]'ha']'hja < u := by omega
      refine ⟨?_, Or.inr (by dsimp only [reidx]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega)⟩
      dsimp only [reidx]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rcases List.getElem_of_mem (hlt_u_in_keep _ hm_le hpar_lt_u) with ⟨b, hb, hbeq⟩
      have hp := findPosAux_get hkeep_nd 0 b hb; rw [hbeq, Nat.zero_add] at hp; rw [hp]
      have hba : b < a := by
        apply Classical.byContradiction; intro hge
        by_cases hab : a = b
        · subst hab; have := hpar_spec.1; omega
        · have hlt_keep : keep[a]'ha' < keep[b]'hb := filter_range_strictMono isKeep ps.length a b ha' hb (by omega)
          have := hpar_spec.1; omega
      omega
  let T0 := roseTreeGraph ms hm3 ps' hvalid'
  let p' := reidx p_u
  have hp'_lt : p' < T0.n := by
    rw [roseTreeGraph_n, hps'_len]; apply hreidx_lt
    rcases (hv i_u hi_u).2 with h0 | hm_le; exact Or.inl h0; exact Or.inr ⟨hm_le, hp_u_lt⟩
  let S := starAttach T0 p' hp'_lt children.length
  let G := roseTreeGraph ms hm3 ps hv
  have hSn : S.n = G.n := by rw [starAttach_n, roseTreeGraph_n, roseTreeGraph_n, hps'_len]; omega
  let vfwd (x : Nat) : Nat :=
    if x < m then x
    else if x < m + keep.length then m + keep.getD (x - m) 0
    else if x = m + keep.length then u
    else m + children.getD (x - (m + keep.length + 1)) 0
  let vbwd (y : Nat) : Nat :=
    if y < m then y
    else if y = u then m + keep.length
    else if ps.getD (y - m) 0 == u then m + keep.length + 1 + findPosAux children 0 (y - m)
    else m + findPosAux keep 0 (y - m)
  have hT0n : T0.n = m + keep.length := by rw [roseTreeGraph_n, hps'_len]
  have hvfwd_lt : ∀ x < S.n, vfwd x < G.n := by
    intro x hx; rw [hSn] at hx; change x < m + ps.length at hx; change vfwd x < m + ps.length
    dsimp only [vfwd]
    by_cases h1 : x < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : x < m + keep.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), getD_eq_getElem keep (x - m) 0 (by omega)]
        have := hkeep_lt (x - m) (by omega); omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        by_cases h3 : x = m + keep.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact hu_lt_n
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), getD_eq_getElem children (x - (m + keep.length + 1)) 0 (by omega)]
          have := hchild_lt (x - (m + keep.length + 1)) (by omega); omega
  have hvbwd_lt : ∀ y < G.n, vbwd y < S.n := by
    intro y hy; rw [hSn]; change y < m + ps.length at hy; change vbwd y < m + ps.length
    dsimp only [vbwd]
    by_cases h1 : y < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : y = u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        by_cases h3 : (ps.getD (y - m) 0 == u) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          have hm : y - m ∈ children := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), h3⟩
          rcases List.getElem_of_mem hm with ⟨d, hd, hdeq⟩
          have hfp := findPosAux_get hchild_nd 0 d hd; rw [hdeq, Nat.zero_add] at hfp; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          have hne_c : (ps.getD (y - m) 0 != u) = true := by cases hc : (ps.getD (y - m) 0 == u) <;> simp_all
          have hm : y - m ∈ keep := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by
            dsimp only [isKeep]; rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨by omega, hne_c⟩⟩
          rcases List.getElem_of_mem hm with ⟨a, ha, haeq⟩
          have hfp := findPosAux_get hkeep_nd 0 a ha; rw [haeq, Nat.zero_add] at hfp; omega
  have hv_left : ∀ x < S.n, vbwd (vfwd x) = x := by
    intro x hx; rw [hSn] at hx; change x < m + ps.length at hx
    dsimp only [vfwd, vbwd]
    by_cases h1 : x < m
    · simp [h1]
    · by_cases h2 : x < m + keep.length
      · simp only [h1, h2, ite_false, ite_true]
        have ha : x - m < keep.length := by omega
        rw [getD_eq_getElem keep (x - m) 0 ha]
        have hks := hkeep_spec (x - m) ha; have hklt := hkeep_lt (x - m) ha
        have hnc : (ps.getD (keep[x - m]'ha) 0 == u) = false := by
          rw [getD_eq_getElem ps _ 0 hklt]; exact beq_false_of_ne hks.2
        simp only [show ¬ (m + keep[x - m]'ha < m) by omega, show m + keep[x - m]'ha ≠ u by omega,
                   Nat.add_sub_cancel_left, hnc, Bool.false_eq_true, ite_false]
        have hfp := findPosAux_get hkeep_nd 0 (x - m) ha; omega
      · by_cases h3 : x = m + keep.length
        · subst h3; simp [h1, show ¬ (u < m) by omega]
        · simp only [h1, h2, h3, ite_false]
          have hd : x - (m + keep.length + 1) < children.length := by omega
          rw [getD_eq_getElem children _ 0 hd]
          have hclt := hchild_lt _ hd; have hcp := hchild_par _ hd
          have hne_u : m + children[x - (m + keep.length + 1)]'hd ≠ u := fun e => by
            have h1' : children[x - (m + keep.length + 1)]'hd = i_u := by omega
            have hcp' : ps[i_u]'hi_u = u := by rw [← hcp]; congr 1; exact h1'.symm
            have := (hv i_u hi_u).1; omega
          have hc_t : (ps.getD (children[x - (m + keep.length + 1)]'hd) 0 == u) = true := by
            rw [getD_eq_getElem ps _ 0 hclt, hcp, beq_self_eq_true]
          simp only [show ¬ (m + children[x - (m + keep.length + 1)]'hd < m) by omega, hne_u, ite_false,
                     Nat.add_sub_cancel_left, hc_t, ite_true]
          have hfp := findPosAux_get hchild_nd 0 (x - (m + keep.length + 1)) hd
          rw [Nat.zero_add] at hfp; rw [hfp]; omega
  have hv_right : ∀ y < G.n, vfwd (vbwd y) = y := by
    intro y hy; change y < m + ps.length at hy; dsimp only [vfwd, vbwd]
    by_cases h1 : y < m
    · simp [h1]
    · by_cases h2 : y = u
      · subst h2; simp [h1, show ¬ (m + keep.length < m) by omega]
      · by_cases h3 : (ps.getD (y - m) 0 == u) = true
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hm : y - m ∈ children := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), h3⟩
          rcases List.getElem_of_mem hm with ⟨d, hd, hdeq⟩
          have hfp := findPosAux_get hchild_nd 0 d hd; rw [hdeq, Nat.zero_add] at hfp
          simp only [hfp, show ¬ (m + keep.length + 1 + d < m) by omega,
                     show ¬ (m + keep.length + 1 + d < m + keep.length) by omega,
                     show m + keep.length + 1 + d ≠ m + keep.length by omega, ite_false,
                     Nat.add_sub_cancel_left, getD_eq_getElem children d 0 hd, hdeq]; omega
        · simp only [h1, h2, h3, ite_false]
          have hne_c : (ps.getD (y - m) 0 != u) = true := by cases hc : (ps.getD (y - m) 0 == u) <;> simp_all
          have hm : y - m ∈ keep := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by
            dsimp only [isKeep]; rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨by omega, hne_c⟩⟩
          rcases List.getElem_of_mem hm with ⟨a, ha, haeq⟩
          have hfp := findPosAux_get hkeep_nd 0 a ha; rw [haeq, Nat.zero_add] at hfp
          simp only [hfp, Bool.false_eq_true, ite_false,
                     show ¬ (m + a < m) by omega, show m + a < m + keep.length by omega, ite_true,
                     Nat.add_sub_cancel_left, getD_eq_getElem keep a 0 ha, haeq]; omega
  have hvfwd_reidx : ∀ w, (w = 0 ∨ (m ≤ w ∧ w < u)) → vfwd (reidx w) = w := by
    intro w hw; rcases hw with rfl | ⟨hmw, hwu⟩
    · simp [reidx, vfwd, hm_pos]
    · simp only [reidx, show ¬ (w < m) by omega, ite_false]
      rcases List.getElem_of_mem (hlt_u_in_keep w hmw hwu) with ⟨a, ha, haeq⟩
      have hfp := findPosAux_get hkeep_nd 0 a ha; rw [haeq, Nat.zero_add] at hfp
      simp only [vfwd, hfp, show ¬ (m + a < m) by omega, show m + a < m + keep.length by omega, ite_false, ite_true,
                 Nat.add_sub_cancel_left, getD_eq_getElem keep a 0 ha, haeq]; omega
  have hG_adj_iff : ∀ y1 y2, G.adj y1 y2 ↔
      (roseGraph ms hm3).adj y1 y2 ∨
      (∃ (i : Nat) (hi : i < ps.length), (y1 = ps[i]'hi ∧ y2 = m + i) ∨ (y1 = m + i ∧ y2 = ps[i]'hi)) := by
    intro y1 y2; simp only [G, roseTreeGraph, FinGraph.adj, roseGraph, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro ((h | ⟨i, hi, he⟩) | (h | ⟨i, hi, he⟩))
      · exact Or.inl (Or.inl h)
      · rw [getD_eq_getElem ps i 0 hi] at he; exact Or.inr ⟨i, hi, Or.inl ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩⟩
      · exact Or.inl (Or.inr h)
      · rw [getD_eq_getElem ps i 0 hi] at he; exact Or.inr ⟨i, hi, Or.inr ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩⟩
    · rintro ((h | h) | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨i, hi, by rw [getD_eq_getElem ps i 0 hi]⟩)
      · exact Or.inr (Or.inr ⟨i, hi, by rw [getD_eq_getElem ps i 0 hi]⟩)
  have hT0_adj_iff : ∀ x1 x2, T0.adj x1 x2 ↔
      (roseGraph ms hm3).adj x1 x2 ∨
      (∃ (a : Nat) (ha : a < keep.length), (x1 = ps'[a]'(by rw [hps'_len]; exact ha) ∧ x2 = m + a) ∨
                                           (x1 = m + a ∧ x2 = ps'[a]'(by rw [hps'_len]; exact ha))) := by
    intro x1 x2; simp only [T0, roseTreeGraph, FinGraph.adj, roseGraph, List.mem_append, List.mem_map, List.mem_range, hps'_len]
    constructor
    · rintro ((h | ⟨a, ha, he⟩) | (h | ⟨a, ha, he⟩))
      · exact Or.inl (Or.inl h)
      · rw [getD_eq_getElem ps' a 0 (by rw [hps'_len]; exact ha)] at he
        exact Or.inr ⟨a, ha, Or.inl ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩⟩
      · exact Or.inl (Or.inr h)
      · rw [getD_eq_getElem ps' a 0 (by rw [hps'_len]; exact ha)] at he
        exact Or.inr ⟨a, ha, Or.inr ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩⟩
    · rintro ((h | h) | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, ha, by rw [getD_eq_getElem ps' a 0 (by rw [hps'_len]; exact ha)]⟩)
      · exact Or.inr (Or.inr ⟨a, ha, by rw [getD_eq_getElem ps' a 0 (by rw [hps'_len]; exact ha)]⟩)
  have hadj : ∀ x1 x2, x1 < S.n → x2 < S.n → (S.adj x1 x2 ↔ G.adj (vfwd x1) (vfwd x2)) := by
    intro x1 x2 hx1 hx2
    have hdir : ∀ a b, a < S.n → b < S.n → S.adj a b → G.adj (vfwd a) (vfwd b) := by
      intro a b ha hb hSab
      rw [starAttach_adj_iff] at hSab; rw [hG_adj_iff]
      rcases hSab with hT0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hT0_adj_iff] at hT0; rcases hT0 with hr | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hlt := adj_lt hr; left
          have hfa : vfwd a = a := by simp [vfwd, show a < m from hlt.1]
          have hfb : vfwd b = b := by simp [vfwd, show b < m from hlt.2]
          rw [hfa, hfb]; exact hr
        · right; refine ⟨keep[k]'hk, hkeep_lt k hk, Or.inl ⟨?_, ?_⟩⟩
          · have hpar := hv (keep[k]'hk) (hkeep_lt k hk); have hne_u := (hkeep_spec k hk).2; have hle_u := hu_ge_all _ (hkeep_lt k hk)
            have hps'k : ps'[k]'(by rw [hps'_len]; exact hk) = reidx (ps[keep[k]'hk]'(hkeep_lt k hk)) := by
              simp only [ps', List.getElem_map]; rw [getD_eq_getElem ps _ 0 (hkeep_lt k hk)]
            rw [hps'k]; exact hvfwd_reidx _ (by rcases hpar.2 with h0 | hge; exact Or.inl h0; exact Or.inr ⟨hge, by omega⟩)
          · dsimp only [vfwd]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left, getD_eq_getElem keep k 0 hk]
        · right; refine ⟨keep[k]'hk, hkeep_lt k hk, Or.inr ⟨?_, ?_⟩⟩
          · dsimp only [vfwd]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left, getD_eq_getElem keep k 0 hk]
          · have hpar := hv (keep[k]'hk) (hkeep_lt k hk); have hne_u := (hkeep_spec k hk).2; have hle_u := hu_ge_all _ (hkeep_lt k hk)
            have hps'k : ps'[k]'(by rw [hps'_len]; exact hk) = reidx (ps[keep[k]'hk]'(hkeep_lt k hk)) := by
              simp only [ps', List.getElem_map]; rw [getD_eq_getElem ps _ 0 (hkeep_lt k hk)]
            rw [hps'k]; exact hvfwd_reidx _ (by rcases hpar.2 with h0 | hge; exact Or.inl h0; exact Or.inr ⟨hge, by omega⟩)
      · right; refine ⟨i_u, hi_u, Or.inl ⟨?_, ?_⟩⟩
        · exact hvfwd_reidx p_u (by rcases (hv i_u hi_u).2 with h0 | hge; exact Or.inl h0; exact Or.inr ⟨hge, hp_u_lt⟩)
        · rw [hT0n]; simp [vfwd, show ¬ (m + keep.length < m) by omega]; exact hu_eq
      · right; refine ⟨i_u, hi_u, Or.inr ⟨?_, ?_⟩⟩
        · rw [hT0n]; simp [vfwd, show ¬ (m + keep.length < m) by omega]; exact hu_eq
        · exact hvfwd_reidx p_u (by rcases (hv i_u hi_u).2 with h0 | hge; exact Or.inl h0; exact Or.inr ⟨hge, hp_u_lt⟩)
      · right; refine ⟨children[d]'hd, hchild_lt d hd, Or.inl ⟨?_, ?_⟩⟩
        · rw [hT0n]; simp [vfwd, show ¬ (m + keep.length < m) by omega, hchild_par d hd]
        · rw [hT0n]; dsimp only [vfwd]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left, getD_eq_getElem children d 0 hd]
      · right; refine ⟨children[d]'hd, hchild_lt d hd, Or.inr ⟨?_, ?_⟩⟩
        · rw [hT0n]; dsimp only [vfwd]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left, getD_eq_getElem children d 0 hd]
        · rw [hT0n]; simp [vfwd, show ¬ (m + keep.length < m) by omega, hchild_par d hd]
    have hrev : ∀ y1 y2, y1 < G.n → y2 < G.n → G.adj y1 y2 → S.adj (vbwd y1) (vbwd y2) := by
      intro y1 y2 hy1 hy2 hGy
      rw [hG_adj_iff] at hGy; rw [starAttach_adj_iff]
      rcases hGy with hr | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hlt := adj_lt hr; left; rw [hT0_adj_iff]; left
        simp only [vbwd, show y1 < m from hlt.1, show y2 < m from hlt.2, ite_true]; exact hr
      · by_cases hiu : i = i_u
        · subst hiu; right; left
          have h1 : vbwd (ps[i_u]'hi) = p' := by
            dsimp only [p', p_u, reidx, vbwd]
            rcases (hv i_u hi).2 with h0 | hge
            · simp [h0, hm_pos]
            · have hnc : (ps.getD (ps[i_u]'hi - m) 0 == u) = false := by
                rw [getD_eq_getElem ps _ 0 (by omega)]; exact beq_false_of_ne (by have := (hv (ps[i_u]'hi - m) (by omega)).1; omega)
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                  ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)),
                  ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have h2 : vbwd (m + i_u) = T0.n := by rw [← hu_eq, hT0n]; simp [vbwd, show ¬ (u < m) by omega]
          exact ⟨h1, h2⟩
        · by_cases hch : ps[i]'hi = u
          · have hm : i ∈ children := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              dsimp only [isChild]; rw [getD_eq_getElem ps i 0 hi, hch, beq_self_eq_true]⟩
            rcases List.getElem_of_mem hm with ⟨d, hd, hdeq⟩
            right; right; right; refine ⟨d, hd, Or.inl ⟨?_, ?_⟩⟩
            · rw [hch, hT0n]; simp [vbwd, show ¬ (u < m) by omega]
            · have hfp := findPosAux_get hchild_nd 0 d hd; rw [hdeq, Nat.zero_add] at hfp
              have hne : m + i ≠ u := by omega
              have htr : (ps.getD i 0 == u) = true := by rw [getD_eq_getElem ps i 0 hi, hch, beq_self_eq_true]
              rw [hT0n]; dsimp only [vbwd]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false hne),
                  Nat.add_sub_cancel_left, ite_eq_left_of_eq_true _ _ (eq_true htr), hfp]
          · have hm : i ∈ keep := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              dsimp only [isKeep]; rw [getD_eq_getElem ps i 0 hi, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]; exact ⟨hiu, hch⟩⟩
            rcases List.getElem_of_mem hm with ⟨a, ha, haeq⟩
            have hfp := findPosAux_get hkeep_nd 0 a ha; rw [haeq, Nat.zero_add] at hfp
            left; rw [hT0_adj_iff]; right; refine ⟨a, ha, Or.inl ⟨?_, ?_⟩⟩
            · have hps'a : ps'[a]'(by rw [hps'_len]; exact ha) = reidx (ps[i]'hi) := by
                simp only [ps', List.getElem_map, haeq]; rw [getD_eq_getElem ps i 0 hi]
              rw [hps'a]; dsimp only [reidx, vbwd]
              have hle_u := hu_ge_all i hi
              rcases (hv i hi).2 with h0 | hge
              · simp [h0, hm_pos]
              · have hnc : (ps.getD (ps[i]'hi - m) 0 == u) = false := by
                  rw [getD_eq_getElem ps _ 0 (by omega)]; exact beq_false_of_ne (by have := (hv (ps[i]'hi - m) (by omega)).1; omega)
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)),
                    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            · have hnc : (ps.getD i 0 == u) = false := by rw [getD_eq_getElem ps i 0 hi]; exact beq_false_of_ne hch
              dsimp only [vbwd]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                  Nat.add_sub_cancel_left, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)), hfp]
      · by_cases hiu : i = i_u
        · subst hiu; right; right; left
          have h1 : vbwd (ps[i_u]'hi) = p' := by
            dsimp only [p', p_u, reidx, vbwd]
            rcases (hv i_u hi).2 with h0 | hge
            · simp [h0, hm_pos]
            · have hnc : (ps.getD (ps[i_u]'hi - m) 0 == u) = false := by
                rw [getD_eq_getElem ps _ 0 (by omega)]; exact beq_false_of_ne (by have := (hv (ps[i_u]'hi - m) (by omega)).1; omega)
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                  ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)),
                  ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have h2 : vbwd (m + i_u) = T0.n := by rw [← hu_eq, hT0n]; simp [vbwd, show ¬ (u < m) by omega]
          exact ⟨h2, h1⟩
        · by_cases hch : ps[i]'hi = u
          · have hm : i ∈ children := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              dsimp only [isChild]; rw [getD_eq_getElem ps i 0 hi, hch, beq_self_eq_true]⟩
            rcases List.getElem_of_mem hm with ⟨d, hd, hdeq⟩
            right; right; right; refine ⟨d, hd, Or.inr ⟨?_, ?_⟩⟩
            · have hfp := findPosAux_get hchild_nd 0 d hd; rw [hdeq, Nat.zero_add] at hfp
              have hne : m + i ≠ u := by omega
              have htr : (ps.getD i 0 == u) = true := by rw [getD_eq_getElem ps i 0 hi, hch, beq_self_eq_true]
              rw [hT0n]; dsimp only [vbwd]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false hne),
                  Nat.add_sub_cancel_left, ite_eq_left_of_eq_true _ _ (eq_true htr), hfp]
            · rw [hch, hT0n]; simp [vbwd, show ¬ (u < m) by omega]
          · have hm : i ∈ keep := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              dsimp only [isKeep]; rw [getD_eq_getElem ps i 0 hi, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]; exact ⟨hiu, hch⟩⟩
            rcases List.getElem_of_mem hm with ⟨a, ha, haeq⟩
            have hfp := findPosAux_get hkeep_nd 0 a ha; rw [haeq, Nat.zero_add] at hfp
            left; rw [hT0_adj_iff]; right; refine ⟨a, ha, Or.inr ⟨?_, ?_⟩⟩
            · have hnc : (ps.getD i 0 == u) = false := by rw [getD_eq_getElem ps i 0 hi]; exact beq_false_of_ne hch
              dsimp only [vbwd]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                  Nat.add_sub_cancel_left, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)), hfp]
            · have hps'a : ps'[a]'(by rw [hps'_len]; exact ha) = reidx (ps[i]'hi) := by
                simp only [ps', List.getElem_map, haeq]; rw [getD_eq_getElem ps i 0 hi]
              rw [hps'a]; dsimp only [reidx, vbwd]
              have hle_u := hu_ge_all i hi
              rcases (hv i hi).2 with h0 | hge
              · simp [h0, hm_pos]
              · have hnc : (ps.getD (ps[i]'hi - m) 0 == u) = false := by
                  rw [getD_eq_getElem ps _ 0 (by omega)]; exact beq_false_of_ne (by have := (hv (ps[i]'hi - m) (by omega)).1; omega)
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnc]; decide)),
                    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨hdir x1 x2 hx1 hx2, fun hG => by
      have hS := hrev _ _ (hvfwd_lt x1 hx1) (hvfwd_lt x2 hx2) hG
      rwa [hv_left x1 hx1, hv_left x2 hx2] at hS⟩
  let iso := graphIso_of_vertBij hSn vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  refine ⟨ps', hvalid', p', hp'_lt, children.length, by omega, hchild_pos, iso, ?_, ?_, ?_⟩
  · simp [iso, graphIso_of_vertBij, vfwd, hm_pos]
  · intro v hvm hvlt; rw [hT0n] at hvlt
    simp only [iso, graphIso_of_vertBij, vfwd, show ¬ (v < m) by omega, hvlt, ite_false, ite_true]; omega
  · intro rest hps_eq hrest_ge ⟨k0, hk0, hne_m⟩
    have hrest_gt : m < rest[k0]'hk0 := by have := hrest_ge k0 hk0; omega
    have hu_gt_m : m < u := by
      have h1 := hu_ge_all (k0 + 1) (by rw [hps_eq]; simp; omega)
      have h2 : ps[k0 + 1]'(by rw [hps_eq]; simp; omega) = rest[k0]'hk0 := by simp [hps_eq]
      omega
    have hiu_pos : 1 ≤ i_u := by omega
    have h0_in_keep : 0 ∈ keep := by
      rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by rw [hps_eq]; simp), ?_⟩
      dsimp only [isKeep]; rw [getD_eq_getElem ps 0 0 (by rw [hps_eq]; simp), Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
      have hp0 : ps[0]'(by rw [hps_eq]; simp) = 0 := by simp [hps_eq]
      rw [hp0]; exact ⟨by omega, by omega⟩
    have hkeep_eq : ∃ keep_tail, keep = 0 :: keep_tail := by
      cases hk : keep with
      | nil => rw [hk] at h0_in_keep; simp at h0_in_keep
      | cons a kt =>
        have ha0 : a = 0 := by
          rcases List.getElem_of_mem h0_in_keep with ⟨idx, hidx, hget⟩
          cases idx with
          | zero =>
            have h0a : keep[0]'(by rw [hk]; simp) = a := by simp [hk]
            exact h0a.symm.trans hget
          | succ idx' =>
            have hlt : keep[0]'(by rw [hk]; simp) < keep[idx' + 1]'hidx :=
              filter_range_strictMono isKeep ps.length 0 (idx' + 1) (by change 0 < keep.length; rw [hk]; simp) hidx (by omega)
            rw [hget] at hlt; omega
        subst ha0; exact ⟨kt, rfl⟩
    rcases hkeep_eq with ⟨kt, hkt⟩
    have hps'_cons : ps' = 0 :: kt.map (fun j => reidx (ps.getD j 0)) := by
      dsimp only [ps']; rw [hkt, List.map_cons]
      have hp0 : ps.getD 0 0 = 0 := by rw [hps_eq]; rfl
      rw [hp0]; simp [reidx, hm_pos]
    refine ⟨kt.map (fun j => reidx (ps.getD j 0)), hps'_cons, ?_, ?_, ?_⟩
    · intro k hk
      simp only [List.length_map] at hk; simp only [List.getElem_map]
      have hkp : k + 1 < keep.length := by rw [hkt]; simp; omega
      have hkeq : keep[k + 1]'hkp = kt[k]'hk := by simp [hkt]
      have hkt_pos : 1 ≤ kt[k]'hk := by
        have hlt : keep[0]'(by rw [hkt]; simp) < keep[k + 1]'hkp :=
          filter_range_strictMono isKeep ps.length 0 (k + 1) (by change 0 < keep.length; rw [hkt]; simp) hkp (by omega)
        have h0eq : keep[0]'(by rw [hkt]; simp) = 0 := by simp [hkt]
        rw [h0eq, hkeq] at hlt; omega
      have hkt_lt : kt[k]'hk < ps.length := hkeq ▸ hkeep_lt (k + 1) hkp
      rw [getD_eq_getElem ps _ 0 hkt_lt]
      have hps_ge : m ≤ ps[kt[k]'hk]'hkt_lt := by
        have hrest_lt : kt[k]'hk - 1 < rest.length := by rw [hps_eq] at hkt_lt; simp at hkt_lt; omega
        have h1 : ps[kt[k]'hk]'hkt_lt = rest[kt[k]'hk - 1]'hrest_lt := by
          have h2 : ps[kt[k]'hk]'hkt_lt = ps[(kt[k]'hk - 1) + 1]'(by omega) := by congr 1; omega
          rw [h2]; simp [hps_eq]
        rw [h1]; exact hrest_ge _ _
      dsimp only [reidx]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
    · dsimp only [p', p_u, reidx]
      have hpu_ge : m ≤ ps[i_u]'hi_u := by
        have hrest_lt : i_u - 1 < rest.length := by rw [hps_eq] at hi_u; simp at hi_u; omega
        have h1 : ps[i_u]'hi_u = rest[i_u - 1]'hrest_lt := by
          have h2 : ps[i_u]'hi_u = ps[(i_u - 1) + 1]'(by omega) := by congr 1; omega
          rw [h2]; simp [hps_eq]
        rw [h1]; exact hrest_ge _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
    · change vfwd m = m
      dsimp only [vfwd]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl m)),
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [hkt]; simp)),
          Nat.sub_self, hkt]; simp

/-! ### Section 2c: Deleting a Petal Edge or Internal Vertex from `roseLeavesGraph` -/

/-- Parent list for a single path of length `len` rooted at `root` (`root < base`), starting at `base`. -/
def pathParentsAt (base root len : Nat) : List Nat :=
  match len with
  | 0 => []
  | k + 1 => root :: (List.range k).map (fun t => base + t)

theorem pathParentsAt_length (base root len : Nat) : (pathParentsAt base root len).length = len := by
  cases len <;> simp [pathParentsAt]

/-- Parent list for two paths (lengths `a` and `b`) + `r` leaves all rooted at `root`, starting at `base`. -/
def twoPathsParentsAt (base root a b r : Nat) : List Nat :=
  pathParentsAt base root a ++ pathParentsAt (base + a) root b ++ List.replicate r root

theorem twoPathsParentsAt_length (base root a b r : Nat) :
    (twoPathsParentsAt base root a b r).length = a + b + r := by
  simp [twoPathsParentsAt, pathParentsAt_length]; omega

theorem twoPathsParentsAt_valid {base root a b r : Nat} (_hroot : root = 0 ∨ (root < base ∧ base ≤ base))
    (hr_lt : root < base) (hdom : root = 0 ∨ base ≤ root) :
    ValidTreeParents base (twoPathsParentsAt base root a b r) := by
  intro i hi
  rw [twoPathsParentsAt_length] at hi
  by_cases ha : i < a
  · have hget : (twoPathsParentsAt base root a b r)[i]'(by rw [twoPathsParentsAt_length]; omega) =
        (pathParentsAt base root a)[i]'(by rw [pathParentsAt_length]; exact ha) := by
      simp only [twoPathsParentsAt, List.append_assoc]
      exact List.getElem_append_left (by rw [pathParentsAt_length]; exact ha)
    rw [hget]
    cases a with | zero => omega | succ a' =>
      cases i with
      | zero => simp [pathParentsAt]; exact ⟨by omega, hdom⟩
      | succ i' => simp [pathParentsAt]
  · by_cases hb : i < a + b
    · have hget : (twoPathsParentsAt base root a b r)[i]'(by rw [twoPathsParentsAt_length]; omega) =
          (pathParentsAt (base + a) root b)[i - a]'(by rw [pathParentsAt_length]; omega) := by
        simp only [twoPathsParentsAt]
        rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega),
            List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
        simp [pathParentsAt_length]
      rw [hget]
      cases b with | zero => omega | succ b' =>
        by_cases hia : i - a = 0
        · simp only [hia, pathParentsAt, List.getElem_cons_zero]; exact ⟨by omega, hdom⟩
        · have hia_pos : 1 ≤ i - a := by omega
          have heq : i - a = (i - a - 1) + 1 := by omega
          have hget' : (pathParentsAt (base + a) root (b' + 1))[i - a]'(by rw [pathParentsAt_length]; omega) =
              base + a + (i - a - 1) := by
            have h1 : (pathParentsAt (base + a) root (b' + 1))[(i - a - 1) + 1]'(by rw [pathParentsAt_length]; omega) =
                base + a + (i - a - 1) := by simp [pathParentsAt]
            exact (by congr 1 : (pathParentsAt (base + a) root (b' + 1))[i - a]'(by rw [pathParentsAt_length]; omega) =
              (pathParentsAt (base + a) root (b' + 1))[(i - a - 1) + 1]'(by rw [pathParentsAt_length]; omega)).trans h1
          rw [hget']; omega
    · have hget : (twoPathsParentsAt base root a b r)[i]'(by rw [twoPathsParentsAt_length]; omega) = root := by
        simp only [twoPathsParentsAt]
        rw [List.getElem_append_right (by simp [pathParentsAt_length]; omega)]
        simp [List.getElem_replicate]
      rw [hget]; exact ⟨by omega, hdom⟩

/-- Shared edge characterization for `twoPathsParentsAt base root a b r`! -/
theorem twoPathsParentsAt_edges_mem (base root a b r : Nat) (e : Nat × Nat) :
    e ∈ (List.range (twoPathsParentsAt base root a b r).length).map
          (fun t => ((twoPathsParentsAt base root a b r).getD t 0, base + t)) ↔
      (a ≥ 1 ∧ e = (root, base)) ∨
      (∃ t < a - 1, e = (base + t, base + t + 1)) ∨
      (b ≥ 1 ∧ e = (root, base + a)) ∨
      (∃ t < b - 1, e = (base + a + t, base + a + t + 1)) ∨
      (∃ k < r, e = (root, base + a + b + k)) := by
  let ps := twoPathsParentsAt base root a b r
  have hlen : ps.length = a + b + r := twoPathsParentsAt_length base root a b r
  change e ∈ (List.range ps.length).map (fun t => (ps.getD t 0, base + t)) ↔ _
  rw [List.mem_map]; simp only [List.mem_range, hlen]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [getD_eq_getElem ps q 0 (by rw [hlen]; exact hq)]
    by_cases hqa : q < a
    · have hget : ps[q]'(by rw [hlen]; exact hq) = (pathParentsAt base root a)[q]'(by rw [pathParentsAt_length]; exact hqa) := by
        simp only [ps, twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; exact hqa)
      rw [hget]; cases a with | zero => omega | succ a' =>
        cases q with
        | zero => left; simp [pathParentsAt]
        | succ q' => right; left; refine ⟨q', by omega, ?_⟩; simp [pathParentsAt]; omega
    · by_cases hqb : q < a + b
      · have hget : ps[q]'(by rw [hlen]; exact hq) = (pathParentsAt (base + a) root b)[q - a]'(by rw [pathParentsAt_length]; omega) := by
          simp only [ps, twoPathsParentsAt]
          rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
          simp [pathParentsAt_length]
        rw [hget]; cases b with | zero => omega | succ b' =>
          by_cases hqa0 : q - a = 0
          · right; right; left; refine ⟨by omega, Prod.ext ?_ (by omega)⟩
            have h1 : (pathParentsAt (base + a) root (b' + 1))[q - a]'(by rw [pathParentsAt_length]; omega) =
                      (pathParentsAt (base + a) root (b' + 1))[0]'(by rw [pathParentsAt_length]; omega) := by congr 1
            rw [h1]; simp [pathParentsAt]
          · right; right; right; left; refine ⟨q - a - 1, by omega, Prod.ext ?_ (by omega)⟩
            have h1 : (pathParentsAt (base + a) root (b' + 1))[q - a]'(by rw [pathParentsAt_length]; omega) =
                      (pathParentsAt (base + a) root (b' + 1))[(q - a - 1) + 1]'(by rw [pathParentsAt_length]; omega) := by congr 1; omega
            rw [h1]; simp [pathParentsAt]
      · have hget : ps[q]'(by rw [hlen]; exact hq) = root := by
          simp only [ps, twoPathsParentsAt]; rw [List.getElem_append_right (by simp [pathParentsAt_length]; omega)]; simp [List.getElem_replicate]
        rw [hget]; right; right; right; right; exact ⟨q - (a + b), by omega, Prod.ext rfl (by omega)⟩
  · rintro (⟨ha1, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨hb1, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩)
    · refine ⟨0, by omega, ?_⟩
      rw [getD_eq_getElem ps 0 0 (by rw [hlen]; omega)]
      have hget : ps[0]'(by rw [hlen]; omega) = (pathParentsAt base root a)[0]'(by rw [pathParentsAt_length]; omega) := by
        simp only [ps, twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; omega)
      rw [hget]; cases a with | zero => omega | succ a' => simp [pathParentsAt]
    · refine ⟨t + 1, by omega, ?_⟩
      rw [getD_eq_getElem ps (t + 1) 0 (by rw [hlen]; omega)]
      have hget : ps[t + 1]'(by rw [hlen]; omega) = (pathParentsAt base root a)[t + 1]'(by rw [pathParentsAt_length]; omega) := by
        simp only [ps, twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; omega)
      rw [hget]; cases a with | zero => omega | succ a' => simp [pathParentsAt]; omega
    · refine ⟨a, by omega, ?_⟩
      rw [getD_eq_getElem ps a 0 (by rw [hlen]; omega)]
      have hget : ps[a]'(by rw [hlen]; omega) = (pathParentsAt (base + a) root b)[0]'(by rw [pathParentsAt_length]; omega) := by
        simp only [ps, twoPathsParentsAt]
        rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
        simp [pathParentsAt_length]
      rw [hget]; cases b with | zero => omega | succ b' => simp [pathParentsAt]
    · refine ⟨a + t + 1, by omega, ?_⟩
      rw [getD_eq_getElem ps (a + t + 1) 0 (by rw [hlen]; omega)]
      have hget : ps[a + t + 1]'(by rw [hlen]; omega) = (pathParentsAt (base + a) root b)[t + 1]'(by rw [pathParentsAt_length]; omega) := by
        simp only [ps, twoPathsParentsAt]
        rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
        have hsub : a + t + 1 - (pathParentsAt base root a).length = t + 1 := by rw [pathParentsAt_length]; omega
        congr 1
      rw [hget]; cases b with | zero => omega | succ b' => simp [pathParentsAt]; omega
    · refine ⟨a + b + k, by omega, ?_⟩
      rw [getD_eq_getElem ps (a + b + k) 0 (by rw [hlen]; omega)]
      have hget : ps[a + b + k]'(by rw [hlen]; omega) = root := by
        simp only [ps, twoPathsParentsAt]; rw [List.getElem_append_right (by simp [pathParentsAt_length])]; simp [List.getElem_replicate]
      rw [hget]; exact Prod.ext rfl (by omega)

/-- Helper: `removeAt ms i` has length `ms.length - 1`, sum `ms.sum - ms[i]`, and `roseN` = `roseN ms - (ms[i] - 1)`. -/
theorem roseN_removeAt {ms : List Nat} {i : Nat} (hi : i < ms.length) :
    roseN (removeAt ms i) + (ms[i]'hi - 1) = roseN ms := by
  have haux : ∀ (L : List Nat) (k : Nat) (hk : k < L.length),
      ((removeAt L k).map (fun m => m - 1)).sum + (L[k]'hk - 1) = (L.map (fun m => m - 1)).sum := by
    intro L; induction L with | nil => intro _ hk; simp at hk | cons a r ih =>
      intro k hk; cases k with
      | zero => simp [removeAt]; omega
      | succ k' => simp only [removeAt, List.map_cons, List.sum_cons, List.getElem_cons_succ]
                   have := ih k' (by simp at hk; omega); omega
  unfold roseN; have := haux ms i hi; omega

theorem roseOffset_removeAt_lt {ms : List Nat} {i t : Nat} (_hi : i < ms.length) (ht : t ≤ i) :
    roseOffset (removeAt ms i) t = roseOffset ms t := by
  have htake : (removeAt ms i).take t = ms.take t := by
    have haux : ∀ (L : List Nat) (k n : Nat), n ≤ k → (removeAt L k).take n = L.take n := by
      intro L; induction L with | nil => intro _ _ _; simp [removeAt] | cons a r ih =>
        intro k n hnk; cases n with
        | zero => simp
        | succ n' => cases k with | zero => omega | succ k' => simp [removeAt, ih k' n' (by omega)]
    exact haux ms i t ht
  simp [roseOffset, htake]

theorem roseOffset_removeAt_ge {ms : List Nat} {i t : Nat} (hi : i < ms.length) (ht1 : i ≤ t) (ht2 : t < ms.length) :
    roseOffset (removeAt ms i) t + (ms[i]'hi - 1) = roseOffset ms (t + 1) := by
  have haux : ∀ (L : List Nat) (k n : Nat) (hk : k < L.length), k ≤ n → n < L.length →
      (((removeAt L k).take n).map (fun m => m - 1)).sum + (L[k]'hk - 1) =
      ((L.take (n + 1)).map (fun m => m - 1)).sum := by
    intro L; induction L with | nil => intro _ _ h; simp at h | cons a r ih =>
      intro k n hk hkn hn; cases k with
      | zero => simp [removeAt]; omega
      | succ k' => cases n with | zero => omega | succ n' =>
        simp only [removeAt, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih k' n' (by simp at hk; omega) (by omega) (by simp at hn; omega); omega
  unfold roseOffset; have := haux ms i t hi ht1 ht2; omega

/-- Helper: map petal vertices of `removeAt ms i` directly into `roseGraph ms`, skipping petal `i`! -/
theorem rose_removeAt_petal_adj {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) {i : Nat} (hi : i < ms.length) :
    let ms' := removeAt ms i
    let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
    let b := roseOffset ms i
    let L := ms[i]'hi - 1
    let lift (v : Nat) : Nat := if v < b then v else v + L
    let drop (v : Nat) : Nat := if v < b then v else v - L
    (∀ v < roseN ms', lift v < roseN ms ∧ (lift v < b ∨ b + L ≤ lift v)) ∧
    (∀ v < roseN ms, (v < b ∨ b + L ≤ v) → drop v < roseN ms') ∧
    (∀ v < roseN ms', drop (lift v) = v) ∧
    (∀ v < roseN ms, (v < b ∨ b + L ≤ v) → lift (drop v) = v) ∧
    (∀ x y, x < roseN ms' → y < roseN ms' →
      ((roseGraph ms' hm3').adj x y ↔ (roseGraph ms hm3).adj (lift x) (lift y))) := by
  intro ms' hm3' b L lift drop
  have hN : roseN ms' + L = roseN ms := roseN_removeAt hi
  have hbi : 1 ≤ b := by unfold b roseOffset; omega
  have hmi := hm3 _ (List.getElem_mem hi)
  have hLdef : L = ms[i]'hi - 1 := rfl
  have hms'_len : ms'.length + 1 = ms.length := removeAt_length ms i hi
  have hbase_le : b + L ≤ roseN ms := by
    have h1 := roseOffset_succ hi
    have h2 := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
    rw [roseOffset_len] at h2; omega
  have hlift_lt : ∀ v < roseN ms', lift v < roseN ms ∧ (lift v < b ∨ b + L ≤ lift v) := fun v hv => by
    dsimp only [lift]; split <;> omega
  have hdrop_lt : ∀ v < roseN ms, (v < b ∨ b + L ≤ v) → drop v < roseN ms' := fun v hv hlr => by
    dsimp only [drop]; rcases hlr with h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
  have hdl : ∀ v < roseN ms', drop (lift v) = v := fun v _ => by
    dsimp only [lift, drop]; split <;> simp_all; omega
  have hld : ∀ v < roseN ms, (v < b ∨ b + L ≤ v) → lift (drop v) = v := fun v _ hlr => by
    dsimp only [lift, drop]; rcases hlr with h | h
    · simp [h]
    · simp [show ¬ (v < b) by omega, show ¬ (v - L < b) by omega]; omega
  -- Helper: `lift` maps each petal `t` of `ms'` onto petal `(if t < i then t else t + 1)` of `ms`!
  have hlift_off : ∀ t (ht : t < ms'.length),
      lift (roseOffset ms' t) = roseOffset ms (if t < i then t else t + 1) ∧
      ms'[t]'ht = ms[if t < i then t else t + 1]'(by split <;> omega) := by
    intro t ht
    by_cases hti : t < i
    · simp only [hti, ite_true]
      have ho : roseOffset ms' t = roseOffset ms t := roseOffset_removeAt_lt hi (by omega : t ≤ i)
      have hlt_b : roseOffset ms t < b := by
        have h1 := roseOffset_succ (ms := ms) (i := t) (by omega)
        have h2 := roseOffset_mono (ms := ms) (i := t + 1) (j := i) (by omega) (by omega)
        have h3 := hm3 _ (List.getElem_mem (by omega : t < ms.length)); omega
      exact ⟨by dsimp only [lift]; rw [ho, ite_eq_left_of_eq_true _ _ (eq_true hlt_b)], removeAt_getElem_lt ms i t ht (by omega) hti⟩
    · simp only [hti, ite_false]
      have ho : roseOffset ms' t + L = roseOffset ms (t + 1) := roseOffset_removeAt_ge hi (by omega : i ≤ t) (by omega : t < ms.length)
      have hge_b : b ≤ roseOffset ms' t := by
        have h1 := roseOffset_mono (ms := ms') (i := i) (j := t) (by omega) (by omega)
        have h2 : roseOffset ms' i = b := roseOffset_removeAt_lt hi (Nat.le_refl i)
        omega
      exact ⟨by dsimp only [lift]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega, removeAt_getElem_ge ms i t ht (by omega) (by omega)⟩
  have hlift_pet : ∀ t (ht : t < ms'.length) x y, x < roseN ms' → y < roseN ms' →
      ((x, y) ∈ petalEdges (roseOffset ms' t) (ms'[t]'ht) ↔
       (lift x, lift y) ∈ petalEdges (roseOffset ms (if t < i then t else t + 1)) (ms[if t < i then t else t + 1]'(by split <;> omega))) := by
    intro t ht x y hx hy
    have ⟨hoff, hmeq⟩ := hlift_off t ht
    have hmt := hm3' _ (List.getElem_mem ht)
    have hmt' : 3 ≤ ms[if t < i then t else t + 1]'(by split <;> omega) := by rw [← hmeq]; exact hmt
    have hge_or_lt : (roseOffset ms' t + (ms'[t]'ht - 1) ≤ b) ∨ (b ≤ roseOffset ms' t) := by
      by_cases hti : t < i
      · left; have h1 := roseOffset_succ (ms := ms') (i := t) ht
        have h2 := roseOffset_mono (ms := ms') (i := t + 1) (j := i) (by omega) (by omega)
        have h3 : roseOffset ms' i = b := roseOffset_removeAt_lt hi (Nat.le_refl i); omega
      · right; have h1 := roseOffset_mono (ms := ms') (i := i) (j := t) (by omega) (by omega)
        have h2 : roseOffset ms' i = b := roseOffset_removeAt_lt hi (Nat.le_refl i); omega
    have hlift_add : ∀ k < ms'[t]'ht - 1, lift (roseOffset ms' t + k) = roseOffset ms (if t < i then t else t + 1) + k := by
      intro k hk; dsimp only [lift] at hoff ⊢
      rcases hge_or_lt with hlt | hge
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hoff
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hoff]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hoff
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
    have hlift0 : lift 0 = 0 := by simp [lift, show 0 < b by omega]
    have hinj : ∀ u1 u2, u1 < roseN ms' → u2 < roseN ms' → lift u1 = lift u2 → u1 = u2 := fun u1 u2 h1 h2 e => by
      have := congrArg drop e; rwa [hdl u1 h1, hdl u2 h2] at this
    rw [mem_petalEdges_iff hmt, mem_petalEdges_iff hmt', ← hmeq]
    have hro_lt : ∀ k < ms'[t]'ht - 1, roseOffset ms' t + k < roseN ms' := fun k hk => by
      have h1 := roseOffset_succ ht; have h2 := roseOffset_mono (ms := ms') (i := t + 1) (j := ms'.length) (by omega) (Nat.le_refl _)
      rw [roseOffset_len] at h2; omega
    constructor
    · rintro (h | ⟨k, hk, h⟩ | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; left; rw [hlift0, hoff]
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; right; left
        refine ⟨k, hk, Prod.ext (hlift_add k (by omega)) (hlift_add (k + 1) (by omega))⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; right; right
        have := hlift_add (ms'[t]'ht - 2) (by omega)
        rw [show roseOffset ms' t + (ms'[t]'ht - 2) = roseOffset ms' t + ms'[t]'ht - 2 by omega] at this
        exact Prod.ext (by rw [this]; omega) hlift0
    · rintro (h | ⟨k, hk, h⟩ | h)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        left; exact Prod.ext (hinj x 0 hx (by unfold roseN; omega) (h1.trans hlift0.symm))
          (hinj y (roseOffset ms' t) hy (hro_lt 0 (by omega)) (h2.trans hoff.symm))
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        right; left; refine ⟨k, hk, Prod.ext ?_ ?_⟩
        · exact hinj x _ hx (hro_lt k (by omega)) (h1.trans (hlift_add k (by omega)).symm)
        · exact hinj y _ hy (hro_lt (k + 1) (by omega)) (h2.trans (hlift_add (k + 1) (by omega)).symm)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        right; right
        have ha := hlift_add (ms'[t]'ht - 2) (by omega)
        exact Prod.ext (hinj x _ hx (by have := hro_lt (ms'[t]'ht - 2) (by omega); omega)
          (by rw [h1, show roseOffset ms' t + ms'[t]'ht - 2 = roseOffset ms' t + (ms'[t]'ht - 2) by omega, ha]; omega))
          (hinj y 0 hy (by unfold roseN; omega) (h2.trans hlift0.symm))
  refine ⟨hlift_lt, hdrop_lt, hdl, hld, fun x y hx hy => ?_⟩
  have hmem_e : ∀ u v, u < roseN ms' → v < roseN ms' →
      ((u, v) ∈ roseEdges ms' ↔ (lift u, lift v) ∈ roseEdges ms) := by
    intro u v hu hv; rw [mem_roseEdges_iff, mem_roseEdges_iff]; constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨if t < i then t else t + 1, by split <;> omega, (hlift_pet t ht u v hu hv).mp h⟩
    · rintro ⟨j, hj, h⟩
      have hne_i : j ≠ i := fun e => by
        subst e
        have ep := petalEdges_endpoints hbi hmi h
        have hu' := (hlift_lt u hu).2; have hv' := (hlift_lt v hv).2
        rcases ep.2.2.1 with h1 | h1 <;> omega
      let t := if j < i then j else j - 1
      have ht : t < ms'.length := by dsimp only [t]; split <;> omega
      have hjt : (if t < i then t else t + 1) = j := by
        dsimp only [t]; by_cases hji : j < i
        · simp [hji]
        · simp [hji, show ¬ (j - 1 < i) by omega]; omega
      refine ⟨t, ht, (hlift_pet t ht u v hu hv).mpr ?_⟩
      simp only [hjt]; exact h
  simp only [FinGraph.adj, roseGraph, hmem_e x y hx hy, hmem_e y x hy hx]

/-- Deleting ANY cycle edge `j < ms.sum` from `roseLeavesGraph ms hm3 r` produces a graph isomorphic
    to `roseTreeGraph (removeAt ms i) _ (twoPathsParentsAt (roseN ms') 0 a b r) _` (`a + b = ms[i] - 1`)
    with `iso.vfwd 0 = 0`! -/
theorem roseLeavesGraph_deleteEdge_cycle_iso {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    {j : Nat} (hj : j < (roseLeavesGraph ms hm3 r).edges.length)
    (hcyc : j < ms.sum) :
    ∃ (i : Nat) (hi : i < ms.length) (a b : Nat) (_ : a + b = ms[i]'hi - 1),
      let ms' := removeAt ms i
      let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
      let ps := twoPathsParentsAt (roseN ms') 0 a b r
      let hv : ValidTreeParents (roseN ms') ps := twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl)
      ∃ iso : GraphIso ((roseLeavesGraph ms hm3 r).deleteEdge j) (roseTreeGraph ms' hm3' ps hv),
        iso.vfwd 0 = 0 := by
  let G := roseLeavesGraph ms hm3 r
  have hj_rose : j < (roseEdges ms).length := by rw [roseEdges_length hm3]; exact hcyc
  have hedge_eq : G.edges[j]'hj = (roseEdges ms)[j]'hj_rose := by
    simp only [G, roseLeavesGraph, attachLeaves, roseGraph]
    exact List.getElem_append_left hj_rose
  have he_mem : G.edges[j]'hj ∈ roseEdges ms := by rw [hedge_eq]; exact List.getElem_mem hj_rose
  rcases (mem_roseEdges_iff _).mp he_mem with ⟨i, hi, hei⟩
  have hmi := hm3 _ (List.getElem_mem hi)
  let base := roseOffset ms i
  let L := ms[i]'hi - 1
  have hbi : 1 ≤ base := by unfold base roseOffset; omega
  -- Determine `(a, b)` with `a + b = L` from which edge `G.edges[j]` is in `petalEdges base ms[i]`:
  have hcase : ∃ (a b : Nat), a + b = L ∧
      ((a = 0 ∧ G.edges[j]'hj = (0, base)) ∨
       (a = L ∧ G.edges[j]'hj = (base + L - 1, 0)) ∨
       (1 ≤ a ∧ a < L ∧ G.edges[j]'hj = (base + a - 1, base + a))) := by
    rcases (mem_petalEdges_iff hmi _).mp hei with h1 | ⟨t, ht, h1⟩ | h1
    · exact ⟨0, L, by omega, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨t + 1, L - (t + 1), by omega, Or.inr (Or.inr ⟨by omega, by omega, by rw [h1]; exact Prod.ext (by omega) (by omega)⟩)⟩
    · exact ⟨L, 0, by omega, Or.inr (Or.inl ⟨rfl, by rw [h1]; exact Prod.ext (by omega) rfl⟩)⟩
  rcases hcase with ⟨a, b, hab, hedge_form⟩
  let ms' := removeAt ms i
  let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
  let ps := twoPathsParentsAt (roseN ms') 0 a b r
  have hv : ValidTreeParents (roseN ms') ps := twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl)
  let T := roseTreeGraph ms' hm3' ps hv
  have hN : roseN ms' + L = roseN ms := roseN_removeAt hi
  have hrap := rose_removeAt_petal_adj hm3 hi
  let lift (v : Nat) : Nat := if v < base then v else v + L
  let drop (v : Nat) : Nat := if v < base then v else v - L
  -- Map vertices of `G.deleteEdge j` (`n = roseN ms + r`) to `T` (`n = roseN ms' + a + b + r`):
  --   - Outside petal `i` (`v < roseN ms`, `v < base ∨ base + L ≤ v`): `drop v` (`< roseN ms'`)
  --   - Path A (`base ≤ v < base + a`): `roseN ms' + (v - base)`
  --   - Path B (`base + a ≤ v < base + L`, reversed!): `roseN ms' + a + (base + L - 1 - v)`
  --   - Leaves (`roseN ms ≤ v < roseN ms + r`): `roseN ms' + a + b + (v - roseN ms)`
  let vfwd (v : Nat) : Nat :=
    if v < base then v
    else if v < base + a then roseN ms' + (v - base)
    else if v < base + L then roseN ms' + a + (base + L - 1 - v)
    else if v < roseN ms then v - L
    else roseN ms' + a + b + (v - roseN ms)
  let vbwd (x : Nat) : Nat :=
    if x < roseN ms' then lift x
    else if x < roseN ms' + a then base + (x - roseN ms')
    else if x < roseN ms' + a + b then base + L - 1 - (x - (roseN ms' + a))
    else roseN ms + (x - (roseN ms' + a + b))
  have hbase_le : base + L ≤ roseN ms := by
    have h1 := roseOffset_succ hi; have h2 := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
    rw [roseOffset_len] at h2; omega
  have hvn : (G.deleteEdge j).n = T.n := by
    change G.n = roseN ms' + ps.length; rw [roseLeavesGraph_n, twoPathsParentsAt_length]; omega
  have hvfwd_lt : ∀ v < (G.deleteEdge j).n, vfwd v < T.n := by
    intro v hv'; change v < roseN ms + r at hv'; rw [roseTreeGraph_n, twoPathsParentsAt_length]
    dsimp only [vfwd]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hvbwd_lt : ∀ x < T.n, vbwd x < (G.deleteEdge j).n := by
    intro x hx; rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx; change vbwd x < roseN ms + r
    dsimp only [vbwd, lift]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hv_left : ∀ v < (G.deleteEdge j).n, vbwd (vfwd v) = v := by
    intro v hv'; change v < roseN ms + r at hv'
    dsimp only [vfwd, vbwd, lift]
    by_cases h1 : v < base
    · simp [h1, show v < roseN ms' by omega]
    · by_cases h2 : v < base + a
      · simp [h1, h2, show ¬ (roseN ms' + (v - base) < roseN ms') by omega,
              show roseN ms' + (v - base) < roseN ms' + a by omega]; omega
      · by_cases h3 : v < base + L
        · simp [h1, h2, h3, show ¬ (roseN ms' + a + (base + L - 1 - v) < roseN ms') by omega,
                show ¬ (roseN ms' + a + (base + L - 1 - v) < roseN ms' + a) by omega,
                show roseN ms' + a + (base + L - 1 - v) < roseN ms' + a + b by omega]; omega
        · by_cases h4 : v < roseN ms
          · simp [h1, h2, h3, h4, show v - L < roseN ms' by omega, show ¬ (v - L < base) by omega]; omega
          · simp [h1, h2, h3, h4, show ¬ (roseN ms' + a + b + (v - roseN ms) < roseN ms') by omega,
                  show ¬ (roseN ms' + a + b + (v - roseN ms) < roseN ms' + a) by omega,
                  show ¬ (roseN ms' + a + b + (v - roseN ms) < roseN ms' + a + b) by omega]; omega
  have hv_right : ∀ x < T.n, vfwd (vbwd x) = x := by
    intro x hx; rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx
    dsimp only [vfwd, vbwd, lift]
    by_cases h1 : x < roseN ms'
    · by_cases hxb : x < base
      · simp [h1, hxb]
      · simp [h1, hxb, show ¬ (x + L < base) by omega, show ¬ (x + L < base + a) by omega,
              show ¬ (x + L < base + L) by omega, show x + L < roseN ms by omega]
    · by_cases h2 : x < roseN ms' + a
      · simp [h1, h2, show ¬ (base + (x - roseN ms') < base) by omega, show base + (x - roseN ms') < base + a by omega]; omega
      · by_cases h3 : x < roseN ms' + a + b
        · simp [h1, h2, h3, show ¬ (base + L - 1 - (x - (roseN ms' + a)) < base) by omega,
                show ¬ (base + L - 1 - (x - (roseN ms' + a)) < base + a) by omega,
                show base + L - 1 - (x - (roseN ms' + a)) < base + L by omega]; omega
        · simp [h1, h2, h3, show ¬ (roseN ms + (x - (roseN ms' + a + b)) < base) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < base + a) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < base + L) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < roseN ms) by omega]; omega
  -- Clean edge characterization for both `G.deleteEdge j` and `T`:
  have hT_adj : ∀ x y, T.adj x y ↔
      (roseGraph ms' hm3').adj x y ∨
      (a ≥ 1 ∧ ((x = 0 ∧ y = roseN ms') ∨ (x = roseN ms' ∧ y = 0))) ∨
      (∃ t < a - 1, (x = roseN ms' + t ∧ y = roseN ms' + t + 1) ∨ (x = roseN ms' + t + 1 ∧ y = roseN ms' + t)) ∨
      (b ≥ 1 ∧ ((x = 0 ∧ y = roseN ms' + a) ∨ (x = roseN ms' + a ∧ y = 0))) ∨
      (∃ t < b - 1, (x = roseN ms' + a + t ∧ y = roseN ms' + a + t + 1) ∨ (x = roseN ms' + a + t + 1 ∧ y = roseN ms' + a + t)) ∨
      (∃ k < r, (x = 0 ∧ y = roseN ms' + a + b + k) ∨ (x = roseN ms' + a + b + k ∧ y = 0)) := by
    intro x y
    have hps_mem : ∀ e : Nat × Nat,
        e ∈ (List.range ps.length).map (fun t => (ps.getD t 0, roseN ms' + t)) ↔
        (a ≥ 1 ∧ e = (0, roseN ms')) ∨
        (∃ t < a - 1, e = (roseN ms' + t, roseN ms' + t + 1)) ∨
        (b ≥ 1 ∧ e = (0, roseN ms' + a)) ∨
        (∃ t < b - 1, e = (roseN ms' + a + t, roseN ms' + a + t + 1)) ∨
        (∃ k < r, e = (0, roseN ms' + a + b + k)) :=
      twoPathsParentsAt_edges_mem (roseN ms') 0 a b r
    simp only [T, roseTreeGraph, FinGraph.adj, roseGraph, List.mem_append, hps_mem]
    constructor
    · rintro ((h | h1 | ⟨t, ht, h1⟩ | h1 | ⟨t, ht, h1⟩ | ⟨k, hk, h1⟩) | (h | h1 | ⟨t, ht, h1⟩ | h1 | ⟨t, ht, h1⟩ | ⟨k, hk, h1⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl ⟨h1.1, Or.inl (Prod.mk.inj h1.2)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (Prod.mk.inj h1)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, Or.inl (Prod.mk.inj h1.2)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (Prod.mk.inj h1)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inl (Prod.mk.inj h1)⟩))))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨h1.1, Or.inr ⟨(Prod.mk.inj h1.2).2, (Prod.mk.inj h1.2).1⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, Or.inr ⟨(Prod.mk.inj h1.2).2, (Prod.mk.inj h1.2).1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))))
    · rintro ((h | h) | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl ⟨h1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))))
  -- Check adjacency preservation via `vbwd`: `T.adj x y ↔ (G.deleteEdge j).adj (vbwd x) (vbwd y)`!
  have hadj_bwd : ∀ x y, x < T.n → y < T.n → (T.adj x y ↔ (G.deleteEdge j).adj (vbwd x) (vbwd y)) := by
    intro x y hx hy
    rw [hT_adj, deleteEdge_adj_iff hj]
    have hGe_iff : ∀ u v, G.adj u v ↔
        (∃ (i0 : Nat) (hi0 : i0 < ms.length), i0 ≠ i ∧ ((u, v) ∈ petalEdges (roseOffset ms i0) (ms[i0]'hi0) ∨ (v, u) ∈ petalEdges (roseOffset ms i0) (ms[i0]'hi0))) ∨
        ((u, v) ∈ petalEdges base (ms[i]'hi) ∨ (v, u) ∈ petalEdges base (ms[i]'hi)) ∨
        (∃ k < r, (u = 0 ∧ v = roseN ms + k) ∨ (u = roseN ms + k ∧ v = 0)) := by
      intro u v
      simp only [G, roseLeavesGraph, FinGraph.adj, attachLeaves, roseGraph, List.mem_append, List.mem_map, List.mem_range, mem_roseEdges_iff]
      constructor
      · rintro ((⟨i0, hi0, h⟩ | ⟨k, hk, h⟩) | (⟨i0, hi0, h⟩ | ⟨k, hk, h⟩))
        · by_cases h0 : i0 = i; subst h0; exact Or.inr (Or.inl (Or.inl h)); exact Or.inl ⟨i0, hi0, h0, Or.inl h⟩
        · exact Or.inr (Or.inr ⟨k, hk, Or.inl ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩⟩)
        · by_cases h0 : i0 = i; subst h0; exact Or.inr (Or.inl (Or.inr h)); exact Or.inl ⟨i0, hi0, h0, Or.inr h⟩
        · exact Or.inr (Or.inr ⟨k, hk, Or.inr ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩⟩)
      · rintro (⟨i0, hi0, _, h | h⟩ | (h | h) | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inl (Or.inl ⟨i0, hi0, h⟩)
        · exact Or.inr (Or.inl ⟨i0, hi0, h⟩)
        · exact Or.inl (Or.inl ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl ⟨i, hi, h⟩)
        · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
    -- Helper: `vbwd` on `{0} ∪ pathA ∪ pathB ∪ leaves`:
    have hvb0 : vbwd 0 = 0 := by simp [vbwd, lift, show 0 < roseN ms' by unfold roseN; omega, show 0 < base by omega]
    have hneq_e : ∀ u v, (u, v) ∈ petalEdges base (ms[i]'hi) →
        ((G.edges[j]'hj ≠ (u, v) ∧ G.edges[j]'hj ≠ (v, u)) ↔
        ((a ≥ 1 ∧ u = 0 ∧ v = base) ∨
         (∃ t < a - 1, u = base + t ∧ v = base + t + 1) ∨
         (b ≥ 1 ∧ u = base + L - 1 ∧ v = 0) ∨
         (∃ t < b - 1, u = base + a + t ∧ v = base + a + t + 1))) := by
      intro u v huv
      rcases (mem_petalEdges_iff hmi _).mp huv with h' | ⟨t, ht, h'⟩ | h' <;> rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      · rcases hedge_form with ⟨ha0, heq⟩ | ⟨haL, heq⟩ | ⟨ha1, haL, heq⟩ <;> rw [heq]
        · constructor
          · rintro ⟨h1, _⟩; exact (h1 rfl).elim
          · rintro (⟨h1, _, _⟩ | ⟨t, _, h1, _⟩ | ⟨_, h1, _⟩ | ⟨t, _, h1, _⟩) <;> omega
        · constructor
          · intro _; exact Or.inl ⟨by omega, rfl, rfl⟩
          · intro _; exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega⟩
        · constructor
          · intro _; exact Or.inl ⟨by omega, rfl, rfl⟩
          · intro _; exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.snd e; dsimp only [L] at this; omega⟩
      · rcases hedge_form with ⟨ha0, heq⟩ | ⟨haL, heq⟩ | ⟨ha1, haL, heq⟩ <;> rw [heq]
        · constructor
          · intro _; right; right; right; exact ⟨t, by omega, by omega, by omega⟩
          · intro _; exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega⟩
        · constructor
          · intro _; right; left; exact ⟨t, by omega, rfl, rfl⟩
          · intro _; exact ⟨fun e => by have := congrArg Prod.snd e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.snd e; dsimp only [L] at this; omega⟩
        · constructor
          · intro ⟨h1, _⟩
            have hne : t ≠ a - 1 := fun e => h1 (Prod.ext (by omega) (by omega))
            by_cases hlt : t < a - 1
            · right; left; exact ⟨t, hlt, rfl, rfl⟩
            · right; right; right; exact ⟨t - a, by omega, by omega, by omega⟩
          · rintro (⟨_, h1, _⟩ | ⟨t', ht', h1, _⟩ | ⟨_, _, h2⟩ | ⟨t', ht', h1, _⟩)
            · omega
            · exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                     fun e => by have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp only [L] at *; omega⟩
            · omega
            · exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                     fun e => by have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp only [L] at *; omega⟩
      · rcases hedge_form with ⟨ha0, heq⟩ | ⟨haL, heq⟩ | ⟨ha1, haL, heq⟩ <;> rw [heq]
        · constructor
          · intro _; exact Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only [L]; omega, rfl⟩))
          · intro _; exact ⟨fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.snd e; dsimp only [L] at this; omega⟩
        · constructor
          · rintro ⟨h1, _⟩; exact (h1 (Prod.ext (by dsimp only [L]; omega) rfl)).elim
          · rintro (⟨_, h1, _⟩ | ⟨t, _, _, h2⟩ | ⟨hb1, _, _⟩ | ⟨t, _, _, h2⟩) <;> omega
        · constructor
          · intro _; exact Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only [L]; omega, rfl⟩))
          · intro _; exact ⟨fun e => by have := congrArg Prod.snd e; dsimp only [L] at this; omega,
                            fun e => by have := congrArg Prod.fst e; dsimp only [L] at this; omega⟩
    rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx hy
    constructor
    · rintro (hr | ⟨ha1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨hb1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · have hlt := adj_lt hr; change x < roseN ms' ∧ y < roseN ms' at hlt
        have hvx : vbwd x = lift x := by simp [vbwd, hlt.1]
        have hvy : vbwd y = lift y := by simp [vbwd, hlt.2]
        rw [hvx, hvy]
        have hrose : (roseGraph ms hm3).adj (lift x) (lift y) := (hrap.2.2.2.2 x y hlt.1 hlt.2).mp hr
        have hne_ej : G.edges[j]'hj ≠ (lift x, lift y) ∧ G.edges[j]'hj ≠ (lift y, lift x) := by
          have ep := petalEdges_endpoints hbi hmi hei
          have hx' : lift x < base ∨ base + L ≤ lift x := (hrap.1 x hlt.1).2
          have hy' : lift y < base ∨ base + L ≤ lift y := (hrap.1 y hlt.2).2
          dsimp only [base, L] at hx' hy'
          constructor <;> intro e <;> rw [e] at ep <;> rcases ep.2.2.1 with h1 | h1 <;> dsimp only at h1 <;> omega
        exact ⟨by rcases hrose with h | h; exact Or.inl (List.mem_append_left _ h); exact Or.inr (List.mem_append_left _ h), hne_ej.1, hne_ej.2⟩
      · rw [hvb0, show vbwd (roseN ms') = base by simp [vbwd, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]]
        have he0 : (0, base) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inl rfl)
        have hne := (hneq_e 0 base he0).mpr (Or.inl ⟨ha1, rfl, rfl⟩)
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl he0))), hne.1, hne.2⟩
      · rw [hvb0, show vbwd (roseN ms') = base by simp [vbwd, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]]
        have he0 : (0, base) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inl rfl)
        have hne := (hneq_e 0 base he0).mpr (Or.inl ⟨ha1, rfl, rfl⟩)
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr he0))), hne.2, hne.1⟩
      · have h1 : vbwd (roseN ms' + t) = base + t := by simp [vbwd, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega]
        have h2 : vbwd (roseN ms' + t + 1) = base + t + 1 := by
          simp [vbwd, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega
        rw [h1, h2]
        have het : (base + t, base + t + 1) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨t, by omega, rfl⟩))
        have hne := (hneq_e _ _ het).mpr (Or.inr (Or.inl ⟨t, ht, rfl, rfl⟩))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl het))), hne.1, hne.2⟩
      · have h1 : vbwd (roseN ms' + t) = base + t := by simp [vbwd, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega]
        have h2 : vbwd (roseN ms' + t + 1) = base + t + 1 := by
          simp [vbwd, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega
        rw [h1, h2]
        have het : (base + t, base + t + 1) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨t, by omega, rfl⟩))
        have hne := (hneq_e _ _ het).mpr (Or.inr (Or.inl ⟨t, ht, rfl, rfl⟩))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr het))), hne.2, hne.1⟩
      · have h1 : vbwd (roseN ms' + a) = base + L - 1 := by
          simp [vbwd, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]
        rw [hvb0, h1]
        have heb : (base + L - 1, 0) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext (by omega) rfl)))
        have hne := (hneq_e _ _ heb).mpr (Or.inr (Or.inr (Or.inl ⟨hb1, rfl, rfl⟩)))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr heb))), hne.2, hne.1⟩
      · have h1 : vbwd (roseN ms' + a) = base + L - 1 := by
          simp [vbwd, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]
        rw [hvb0, h1]
        have heb : (base + L - 1, 0) ∈ petalEdges base (ms[i]'hi) := (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext (by omega) rfl)))
        have hne := (hneq_e _ _ heb).mpr (Or.inr (Or.inr (Or.inl ⟨hb1, rfl, rfl⟩)))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl heb))), hne.1, hne.2⟩
      · have h1 : vbwd (roseN ms' + a + t) = base + L - 1 - t := by
          simp [vbwd, show ¬ (roseN ms' + a + t < roseN ms') by omega, show ¬ (roseN ms' + a + t < roseN ms' + a) by omega,
                show roseN ms' + a + t < roseN ms' + a + b by omega]
        have h2 : vbwd (roseN ms' + a + t + 1) = base + L - 2 - t := by
          simp [vbwd, show ¬ (roseN ms' + a + t + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t + 1 < roseN ms' + a) by omega,
                show roseN ms' + a + t + 1 < roseN ms' + a + b by omega]; omega
        rw [h1, h2]
        let t' := b - 2 - t
        have het : (base + L - 2 - t, base + L - 1 - t) ∈ petalEdges base (ms[i]'hi) :=
          (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨a + t', by omega, Prod.ext (by omega) (by omega)⟩))
        have hne := (hneq_e _ _ het).mpr (Or.inr (Or.inr (Or.inr ⟨t', by omega, by omega, by omega⟩)))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr het))), hne.2, hne.1⟩
      · have h1 : vbwd (roseN ms' + a + t) = base + L - 1 - t := by
          simp [vbwd, show ¬ (roseN ms' + a + t < roseN ms') by omega, show ¬ (roseN ms' + a + t < roseN ms' + a) by omega,
                show roseN ms' + a + t < roseN ms' + a + b by omega]
        have h2 : vbwd (roseN ms' + a + t + 1) = base + L - 2 - t := by
          simp [vbwd, show ¬ (roseN ms' + a + t + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t + 1 < roseN ms' + a) by omega,
                show roseN ms' + a + t + 1 < roseN ms' + a + b by omega]; omega
        rw [h1, h2]
        let t' := b - 2 - t
        have het : (base + L - 2 - t, base + L - 1 - t) ∈ petalEdges base (ms[i]'hi) :=
          (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨a + t', by omega, Prod.ext (by omega) (by omega)⟩))
        have hne := (hneq_e _ _ het).mpr (Or.inr (Or.inr (Or.inr ⟨t', by omega, by omega, by omega⟩)))
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl het))), hne.1, hne.2⟩
      · have h1 : vbwd (roseN ms' + a + b + k) = roseN ms + k := by
          simp [vbwd, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega,
                show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]
        rw [hvb0, h1]
        have hne_ej : G.edges[j]'hj ≠ (0, roseN ms + k) ∧ G.edges[j]'hj ≠ (roseN ms + k, 0) := by
          have hwf := (roseGraph ms hm3).wf_lt (G.edges[j]'hj) he_mem; change (G.edges[j]'hj).1 < roseN ms ∧ (G.edges[j]'hj).2 < roseN ms ∧ _ at hwf
          exact ⟨fun e => by have := congrArg Prod.snd e; omega, fun e => by have := congrArg Prod.fst e; omega⟩
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)), hne_ej.1, hne_ej.2⟩
      · have h1 : vbwd (roseN ms' + a + b + k) = roseN ms + k := by
          simp [vbwd, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega,
                show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]
        rw [hvb0, h1]
        have hne_ej : G.edges[j]'hj ≠ (roseN ms + k, 0) ∧ G.edges[j]'hj ≠ (0, roseN ms + k) := by
          have hwf := (roseGraph ms hm3).wf_lt (G.edges[j]'hj) he_mem; change (G.edges[j]'hj).1 < roseN ms ∧ (G.edges[j]'hj).2 < roseN ms ∧ _ at hwf
          exact ⟨fun e => by have := congrArg Prod.fst e; omega, fun e => by have := congrArg Prod.snd e; omega⟩
        exact ⟨(hGe_iff _ _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩)), hne_ej.1, hne_ej.2⟩
    · rintro ⟨hGadj, hne1, hne2⟩
      have hvinj : ∀ x1 x2, x1 < roseN ms' + (a + b + r) → x2 < roseN ms' + (a + b + r) → vbwd x1 = vbwd x2 → x1 = x2 := fun x1 x2 h1 h2 e => by
        have := congrArg vfwd e
        rw [hv_right x1 (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; exact h1),
            hv_right x2 (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; exact h2)] at this; exact this
      rcases (hGe_iff _ _).mp hGadj with ⟨i0, hi0, hi0_ne, he0 | he0⟩ | (he_i | he_i) | ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hmi0 := hm3 _ (List.getElem_mem hi0); have hbi0 : 1 ≤ roseOffset ms i0 := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbi0 hmi0 he0
        have hnot_in : ∀ w, (w = 0 ∨ (roseOffset ms i0 ≤ w ∧ w < roseOffset ms i0 + (ms[i0]'hi0 - 1))) →
            w < roseN ms ∧ (w < base ∨ base + L ≤ w) := fun w hw => by
          rcases hw with rfl | ⟨h1, h2⟩
          · exact ⟨by unfold roseN; omega, Or.inl (by omega)⟩
          · have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
            have hleN := roseOffset_mono (ms := ms) (i := i0 + 1) (j := ms.length) (by omega) (Nat.le_refl _)
            rw [roseOffset_len] at hleN
            refine ⟨by omega, ?_⟩
            by_cases hlt : i0 < i
            · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
            · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
        have hx' := hnot_in (vbwd x) ep.1; have hy' := hnot_in (vbwd y) ep.2.1
        have hxl : x < roseN ms' := by
          have hdx : drop (vbwd x) < roseN ms' := hrap.2.1 _ hx'.1 hx'.2
          have h1 : lift (drop (vbwd x)) = vbwd x := hrap.2.2.2.1 _ hx'.1 hx'.2
          have h2 : vbwd (drop (vbwd x)) = vbwd x := by simp only [vbwd, hdx, ite_true, h1]
          rw [← hvinj _ x (by omega) hx h2]; exact hdx
        have hyl : y < roseN ms' := by
          have hdy : drop (vbwd y) < roseN ms' := hrap.2.1 _ hy'.1 hy'.2
          have h1 : lift (drop (vbwd y)) = vbwd y := hrap.2.2.2.1 _ hy'.1 hy'.2
          have h2 : vbwd (drop (vbwd y)) = vbwd y := by simp only [vbwd, hdy, ite_true, h1]
          rw [← hvinj _ y (by omega) hy h2]; exact hdy
        left; apply (hrap.2.2.2.2 x y hxl hyl).mpr
        change (roseGraph ms hm3).adj (lift x) (lift y)
        have hvx : lift x = vbwd x := by simp [vbwd, hxl]
        have hvy : lift y = vbwd y := by simp [vbwd, hyl]
        rw [hvx, hvy]; left; exact (mem_roseEdges_iff _).mpr ⟨i0, hi0, he0⟩
      · have hmi0 := hm3 _ (List.getElem_mem hi0); have hbi0 : 1 ≤ roseOffset ms i0 := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbi0 hmi0 he0
        have hnot_in : ∀ w, (w = 0 ∨ (roseOffset ms i0 ≤ w ∧ w < roseOffset ms i0 + (ms[i0]'hi0 - 1))) →
            w < roseN ms ∧ (w < base ∨ base + L ≤ w) := fun w hw => by
          rcases hw with rfl | ⟨h1, h2⟩
          · exact ⟨by unfold roseN; omega, Or.inl (by omega)⟩
          · have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
            have hleN := roseOffset_mono (ms := ms) (i := i0 + 1) (j := ms.length) (by omega) (Nat.le_refl _)
            rw [roseOffset_len] at hleN
            refine ⟨by omega, ?_⟩
            by_cases hlt : i0 < i
            · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
            · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
        have hy' := hnot_in (vbwd y) ep.1; have hx' := hnot_in (vbwd x) ep.2.1
        have hxl : x < roseN ms' := by
          have hdx : drop (vbwd x) < roseN ms' := hrap.2.1 _ hx'.1 hx'.2
          have h1 : lift (drop (vbwd x)) = vbwd x := hrap.2.2.2.1 _ hx'.1 hx'.2
          have h2 : vbwd (drop (vbwd x)) = vbwd x := by simp only [vbwd, hdx, ite_true, h1]
          rw [← hvinj _ x (by omega) hx h2]; exact hdx
        have hyl : y < roseN ms' := by
          have hdy : drop (vbwd y) < roseN ms' := hrap.2.1 _ hy'.1 hy'.2
          have h1 : lift (drop (vbwd y)) = vbwd y := hrap.2.2.2.1 _ hy'.1 hy'.2
          have h2 : vbwd (drop (vbwd y)) = vbwd y := by simp only [vbwd, hdy, ite_true, h1]
          rw [← hvinj _ y (by omega) hy h2]; exact hdy
        left; apply (hrap.2.2.2.2 x y hxl hyl).mpr
        change (roseGraph ms hm3).adj (lift x) (lift y)
        have hvx : lift x = vbwd x := by simp [vbwd, hxl]
        have hvy : lift y = vbwd y := by simp [vbwd, hyl]
        rw [hvx, hvy]; right; exact (mem_roseEdges_iff _).mpr ⟨i0, hi0, he0⟩
      · rcases (hneq_e _ _ he_i).mp ⟨hne1, hne2⟩ with ⟨ha1, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hb1, h1, h2⟩ | ⟨t, ht, h1, h2⟩
        · right; left; refine ⟨ha1, Or.inl ⟨hvinj x 0 hx (by unfold roseN; omega) (h1.trans hvb0.symm),
            hvinj y (roseN ms') hy (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega])⟩⟩
        · right; right; left; refine ⟨t, ht, Or.inl ⟨
            hvinj x (roseN ms' + t) hx (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega]),
            hvinj y (roseN ms' + t + 1) hy (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega)⟩⟩
        · right; right; right; left; refine ⟨hb1, Or.inr ⟨
            hvinj x (roseN ms' + a) hx (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]),
            hvinj y 0 hy (by unfold roseN; omega) (h2.trans hvb0.symm)⟩⟩
        · right; right; right; right; left; refine ⟨b - 2 - t, by omega, Or.inr ⟨
            hvinj x (roseN ms' + a + (b - 2 - t) + 1) hx (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + a + (b - 2 - t) + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + (b - 2 - t) + 1 < roseN ms' + a) by omega, show roseN ms' + a + (b - 2 - t) + 1 < roseN ms' + a + b by omega]; omega),
            hvinj y (roseN ms' + a + (b - 2 - t)) hy (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' + a + (b - 2 - t) < roseN ms') by omega, show ¬ (roseN ms' + a + (b - 2 - t) < roseN ms' + a) by omega, show roseN ms' + a + (b - 2 - t) < roseN ms' + a + b by omega]; omega)⟩⟩
      · rcases (hneq_e _ _ he_i).mp ⟨hne2, hne1⟩ with ⟨ha1, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨hb1, h1, h2⟩ | ⟨t, ht, h1, h2⟩
        · right; left; refine ⟨ha1, Or.inr ⟨
            hvinj x (roseN ms') hx (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]),
            hvinj y 0 hy (by unfold roseN; omega) (h1.trans hvb0.symm)⟩⟩
        · right; right; left; refine ⟨t, ht, Or.inr ⟨
            hvinj x (roseN ms' + t + 1) hx (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega),
            hvinj y (roseN ms' + t) hy (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega])⟩⟩
        · right; right; right; left; refine ⟨hb1, Or.inl ⟨
            hvinj x 0 hx (by unfold roseN; omega) (h2.trans hvb0.symm),
            hvinj y (roseN ms' + a) hy (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega])⟩⟩
        · right; right; right; right; left; refine ⟨b - 2 - t, by omega, Or.inl ⟨
            hvinj x (roseN ms' + a + (b - 2 - t)) hx (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' + a + (b - 2 - t) < roseN ms') by omega, show ¬ (roseN ms' + a + (b - 2 - t) < roseN ms' + a) by omega, show roseN ms' + a + (b - 2 - t) < roseN ms' + a + b by omega]; omega),
            hvinj y (roseN ms' + a + (b - 2 - t) + 1) hy (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + a + (b - 2 - t) + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + (b - 2 - t) + 1 < roseN ms' + a) by omega, show roseN ms' + a + (b - 2 - t) + 1 < roseN ms' + a + b by omega]; omega)⟩⟩
      · right; right; right; right; right; refine ⟨k, hk, Or.inl ⟨
          hvinj x 0 hx (by unfold roseN; omega) (h1.trans hvb0.symm),
          hvinj y (roseN ms' + a + b + k) hy (by omega) (by rw [h2]; simp [vbwd, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega])⟩⟩
      · right; right; right; right; right; refine ⟨k, hk, Or.inr ⟨
          hvinj x (roseN ms' + a + b + k) hx (by omega) (by rw [h1]; simp [vbwd, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]),
          hvinj y 0 hy (by unfold roseN; omega) (h2.trans hvb0.symm)⟩⟩
  have hadj : ∀ u v, u < (G.deleteEdge j).n → v < (G.deleteEdge j).n →
      ((G.deleteEdge j).adj u v ↔ T.adj (vfwd u) (vfwd v)) := fun u v hu' hv' => by
    have h := hadj_bwd (vfwd u) (vfwd v) (hvfwd_lt u hu') (hvfwd_lt v hv')
    rw [hv_left u hu', hv_left v hv'] at h; exact h.symm
  let iso := graphIso_of_vertBij hvn vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  exact ⟨i, hi, a, b, hab, iso, by simp [iso, graphIso_of_vertBij, vfwd, show 0 < base by omega]⟩

/-- Deleting ANY internal cycle vertex `u` (`1 ≤ u < roseN ms`) from `roseLeavesGraph ms hm3 r`
    produces a graph isomorphic to `roseTreeGraph (removeAt ms i) _ (twoPathsParentsAt (roseN ms') 0 a b r) _`
    with `iso.vfwd 0 = 0`! -/
theorem roseLeavesGraph_deleteVertex_internal_iso {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    {u : Nat} (hu1 : 1 ≤ u) (hu2 : u < roseN ms) :
    let hu : u < (roseLeavesGraph ms hm3 r).n := by rw [roseLeavesGraph_n]; omega
    ∃ (i : Nat) (hi : i < ms.length) (a b : Nat) (_ : a + b = ms[i]'hi - 2),
      let ms' := removeAt ms i
      let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
      let ps := twoPathsParentsAt (roseN ms') 0 a b r
      let hv : ValidTreeParents (roseN ms') ps := twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl)
      ∃ iso : GraphIso ((roseLeavesGraph ms hm3 r).deleteVertex u hu) (roseTreeGraph ms' hm3' ps hv),
        iso.vfwd 0 = 0 := by
  intro hu
  let G := roseLeavesGraph ms hm3 r
  rcases rose_locate_vertex hu1 hu2 with ⟨i, hi, hu_lo, hu_hi⟩
  have hmi := hm3 _ (List.getElem_mem hi)
  let base := roseOffset ms i
  let L := ms[i]'hi - 1
  have hbi : 1 ≤ base := by unfold base roseOffset; omega
  let a := u - base
  let b := base + L - 1 - u
  have hab : a + b = ms[i]'hi - 2 := by omega
  let ms' := removeAt ms i
  let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
  let ps := twoPathsParentsAt (roseN ms') 0 a b r
  have hv : ValidTreeParents (roseN ms') ps := twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl)
  let T := roseTreeGraph ms' hm3' ps hv
  have hN : roseN ms' + L = roseN ms := roseN_removeAt hi
  have hrap := rose_removeAt_petal_adj hm3 hi
  let lift (v : Nat) : Nat := if v < base then v else v + L
  let drop (v : Nat) : Nat := if v < base then v else v - L
  have hbase_le : base + L ≤ roseN ms := by
    have h1 := roseOffset_succ hi; have h2 := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
    rw [roseOffset_len] at h2; omega
  -- Map vertices `v` of `G - u` (`w := shiftUpVert u v ≠ u`, `w < roseN ms + r`) to `T`:
  let mapG (w : Nat) : Nat :=
    if w < base then w
    else if w < u then roseN ms' + (w - base)
    else if w < base + L then roseN ms' + a + (base + L - 1 - w)
    else if w < roseN ms then w - L
    else roseN ms' + a + b + (w - roseN ms)
  let unmapG (x : Nat) : Nat :=
    if x < roseN ms' then lift x
    else if x < roseN ms' + a then base + (x - roseN ms')
    else if x < roseN ms' + a + b then base + L - 1 - (x - (roseN ms' + a))
    else roseN ms + (x - (roseN ms' + a + b))
  let vfwd (v : Nat) : Nat := mapG (shiftUpVert u v)
  let vbwd (x : Nat) : Nat := shiftDownVert u (unmapG x)
  have hvn : (G.deleteVertex u hu).n = T.n := by
    change G.n - 1 = roseN ms' + ps.length; rw [roseLeavesGraph_n, twoPathsParentsAt_length]; omega
  have hunmap_ne_u : ∀ x < T.n, unmapG x < G.n ∧ unmapG x ≠ u := by
    intro x hx; rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx; rw [roseLeavesGraph_n]
    dsimp only [unmapG, lift]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hvfwd_lt : ∀ v < (G.deleteVertex u hu).n, vfwd v < T.n := by
    intro v hv'; have hsu := shiftUpVert_lt (u := u) hv'; have hne := shiftUpVert_ne u v
    rw [roseLeavesGraph_n] at hsu; rw [roseTreeGraph_n, twoPathsParentsAt_length]
    dsimp only [vfwd, mapG]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hvbwd_lt : ∀ x < T.n, vbwd x < (G.deleteVertex u hu).n := fun x hx =>
    shiftDownVert_lt hu (hunmap_ne_u x hx).1 (hunmap_ne_u x hx).2
  have hmap_unmap : ∀ x < T.n, mapG (unmapG x) = x := by
    intro x hx; rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx
    dsimp only [mapG, unmapG, lift]
    by_cases h1 : x < roseN ms'
    · by_cases hxb : x < base
      · simp [h1, hxb]
      · simp [h1, hxb, show ¬ (x + L < base) by omega, show ¬ (x + L < u) by omega,
              show ¬ (x + L < base + L) by omega, show x + L < roseN ms by omega]
    · by_cases h2 : x < roseN ms' + a
      · simp [h1, h2, show ¬ (base + (x - roseN ms') < base) by omega, show base + (x - roseN ms') < u by omega]; omega
      · by_cases h3 : x < roseN ms' + a + b
        · simp [h1, h2, h3, show ¬ (base + L - 1 - (x - (roseN ms' + a)) < base) by omega,
                show ¬ (base + L - 1 - (x - (roseN ms' + a)) < u) by omega,
                show base + L - 1 - (x - (roseN ms' + a)) < base + L by omega]; omega
        · simp [h1, h2, h3, show ¬ (roseN ms + (x - (roseN ms' + a + b)) < base) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < u) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < base + L) by omega,
                show ¬ (roseN ms + (x - (roseN ms' + a + b)) < roseN ms) by omega]; omega
  have hunmap_map : ∀ w < G.n, w ≠ u → unmapG (mapG w) = w := by
    intro w hw hwu; rw [roseLeavesGraph_n] at hw; dsimp only [mapG, unmapG, lift]
    by_cases h1 : w < base
    · simp [h1, show w < roseN ms' by omega]
    · by_cases h2 : w < u
      · simp [h1, h2, show ¬ (roseN ms' + (w - base) < roseN ms') by omega, show roseN ms' + (w - base) < roseN ms' + a by omega]; omega
      · by_cases h3 : w < base + L
        · simp [h1, h2, h3, show ¬ (roseN ms' + a + (base + L - 1 - w) < roseN ms') by omega,
                show ¬ (roseN ms' + a + (base + L - 1 - w) < roseN ms' + a) by omega,
                show roseN ms' + a + (base + L - 1 - w) < roseN ms' + a + b by omega]; omega
        · by_cases h4 : w < roseN ms
          · simp [h1, h2, h3, h4, show w - L < roseN ms' by omega, show ¬ (w - L < base) by omega]; omega
          · simp [h1, h2, h3, h4, show ¬ (roseN ms' + a + b + (w - roseN ms) < roseN ms') by omega,
                  show ¬ (roseN ms' + a + b + (w - roseN ms) < roseN ms' + a) by omega,
                  show ¬ (roseN ms' + a + b + (w - roseN ms) < roseN ms' + a + b) by omega]; omega
  have hv_left : ∀ v < (G.deleteVertex u hu).n, vbwd (vfwd v) = v := fun v hv' => by
    dsimp only [vbwd, vfwd]; rw [hunmap_map _ (shiftUpVert_lt (u := u) hv') (shiftUpVert_ne u v), shiftDownVert_shiftUpVert]
  have hv_right : ∀ x < T.n, vfwd (vbwd x) = x := fun x hx => by
    dsimp only [vfwd, vbwd]; rw [shiftUpVert_shiftDownVert (hunmap_ne_u x hx).2, hmap_unmap x hx]
  -- Check adjacency via `unmapG`: `T.adj x y ↔ G.adj (unmapG x) (unmapG y)` (since `unmapG x, unmapG y ≠ u`)!
  have hT_adj : ∀ x y, T.adj x y ↔
      (roseGraph ms' hm3').adj x y ∨
      (a ≥ 1 ∧ ((x = 0 ∧ y = roseN ms') ∨ (x = roseN ms' ∧ y = 0))) ∨
      (∃ t < a - 1, (x = roseN ms' + t ∧ y = roseN ms' + t + 1) ∨ (x = roseN ms' + t + 1 ∧ y = roseN ms' + t)) ∨
      (b ≥ 1 ∧ ((x = 0 ∧ y = roseN ms' + a) ∨ (x = roseN ms' + a ∧ y = 0))) ∨
      (∃ t < b - 1, (x = roseN ms' + a + t ∧ y = roseN ms' + a + t + 1) ∨ (x = roseN ms' + a + t + 1 ∧ y = roseN ms' + a + t)) ∨
      (∃ k < r, (x = 0 ∧ y = roseN ms' + a + b + k) ∨ (x = roseN ms' + a + b + k ∧ y = 0)) := by
    intro x y
    have hps_mem : ∀ e : Nat × Nat,
        e ∈ (List.range ps.length).map (fun t => (ps.getD t 0, roseN ms' + t)) ↔
        (a ≥ 1 ∧ e = (0, roseN ms')) ∨
        (∃ t < a - 1, e = (roseN ms' + t, roseN ms' + t + 1)) ∨
        (b ≥ 1 ∧ e = (0, roseN ms' + a)) ∨
        (∃ t < b - 1, e = (roseN ms' + a + t, roseN ms' + a + t + 1)) ∨
        (∃ k < r, e = (0, roseN ms' + a + b + k)) :=
      twoPathsParentsAt_edges_mem (roseN ms') 0 a b r
    simp only [T, roseTreeGraph, FinGraph.adj, roseGraph, List.mem_append, hps_mem]
    constructor
    · rintro ((h | h1 | ⟨t, ht, h1⟩ | h1 | ⟨t, ht, h1⟩ | ⟨k, hk, h1⟩) | (h | h1 | ⟨t, ht, h1⟩ | h1 | ⟨t, ht, h1⟩ | ⟨k, hk, h1⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl ⟨h1.1, Or.inl (Prod.mk.inj h1.2)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (Prod.mk.inj h1)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, Or.inl (Prod.mk.inj h1.2)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (Prod.mk.inj h1)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inl (Prod.mk.inj h1)⟩))))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨h1.1, Or.inr ⟨(Prod.mk.inj h1.2).2, (Prod.mk.inj h1.2).1⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, Or.inr ⟨(Prod.mk.inj h1.2).2, (Prod.mk.inj h1.2).1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h1).1⟩⟩))))
    · rintro ((h | h) | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl ⟨h1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))))
  have hadj_bwd : ∀ x y, x < T.n → y < T.n → (T.adj x y ↔ (G.deleteVertex u hu).adj (vbwd x) (vbwd y)) := by
    intro x y hx hy
    rw [deleteVertex_adj_iff hu, shiftUpVert_shiftDownVert (hunmap_ne_u x hx).2, shiftUpVert_shiftDownVert (hunmap_ne_u y hy).2]
    have hGe_iff : ∀ w1 w2, G.adj w1 w2 ↔
        (∃ (i0 : Nat) (hi0 : i0 < ms.length), i0 ≠ i ∧ ((w1, w2) ∈ petalEdges (roseOffset ms i0) (ms[i0]'hi0) ∨ (w2, w1) ∈ petalEdges (roseOffset ms i0) (ms[i0]'hi0))) ∨
        ((w1, w2) ∈ petalEdges base (ms[i]'hi) ∨ (w2, w1) ∈ petalEdges base (ms[i]'hi)) ∨
        (∃ k < r, (w1 = 0 ∧ w2 = roseN ms + k) ∨ (w1 = roseN ms + k ∧ w2 = 0)) := by
      intro w1 w2
      simp only [G, roseLeavesGraph, FinGraph.adj, attachLeaves, roseGraph, List.mem_append, List.mem_map, List.mem_range, mem_roseEdges_iff]
      constructor
      · rintro ((⟨i0, hi0, h⟩ | ⟨k, hk, h⟩) | (⟨i0, hi0, h⟩ | ⟨k, hk, h⟩))
        · by_cases h0 : i0 = i; subst h0; exact Or.inr (Or.inl (Or.inl h)); exact Or.inl ⟨i0, hi0, h0, Or.inl h⟩
        · exact Or.inr (Or.inr ⟨k, hk, Or.inl ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩⟩)
        · by_cases h0 : i0 = i; subst h0; exact Or.inr (Or.inl (Or.inr h)); exact Or.inl ⟨i0, hi0, h0, Or.inr h⟩
        · exact Or.inr (Or.inr ⟨k, hk, Or.inr ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩⟩)
      · rintro (⟨i0, hi0, _, h | h⟩ | (h | h) | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inl (Or.inl ⟨i0, hi0, h⟩)
        · exact Or.inr (Or.inl ⟨i0, hi0, h⟩)
        · exact Or.inl (Or.inl ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl ⟨i, hi, h⟩)
        · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
    have hum0 : unmapG 0 = 0 := by simp [unmapG, lift, show 0 < roseN ms' by unfold roseN; omega, show 0 < base by omega]
    have hbx := hvbwd_lt x hx; have hby := hvbwd_lt y hy
    change vbwd x < G.n - 1 at hbx; change vbwd y < G.n - 1 at hby
    rw [roseTreeGraph_n, twoPathsParentsAt_length] at hx hy
    rw [hT_adj]
    constructor
    · intro hT; refine ⟨hbx, hby, ?_⟩
      rcases hT with hr | ⟨ha1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
              ⟨hb1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hlt := adj_lt hr; change x < roseN ms' ∧ y < roseN ms' at hlt
        have hux : unmapG x = lift x := by simp [unmapG, hlt.1]
        have huy : unmapG y = lift y := by simp [unmapG, hlt.2]
        rw [hux, huy]
        rcases (hrap.2.2.2.2 x y hlt.1 hlt.2).mp hr with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr (List.mem_append_left _ h)
      · rw [hum0, show unmapG (roseN ms') = base by simp [unmapG, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl ((mem_petalEdges_iff hmi _).mpr (Or.inl rfl)))))
      · rw [hum0, show unmapG (roseN ms') = base by simp [unmapG, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr ((mem_petalEdges_iff hmi _).mpr (Or.inl rfl)))))
      · rw [show unmapG (roseN ms' + t) = base + t by simp [unmapG, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega],
            show unmapG (roseN ms' + t + 1) = base + t + 1 by simp [unmapG, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨t, by omega, rfl⟩))))))
      · rw [show unmapG (roseN ms' + t) = base + t by simp [unmapG, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega],
            show unmapG (roseN ms' + t + 1) = base + t + 1 by simp [unmapG, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨t, by omega, rfl⟩))))))
      · rw [hum0, show unmapG (roseN ms' + a) = base + L - 1 by simp [unmapG, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext (by omega) rfl)))))))
      · rw [hum0, show unmapG (roseN ms' + a) = base + L - 1 by simp [unmapG, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inr (Prod.ext (by omega) rfl)))))))
      · rw [show unmapG (roseN ms' + a + t) = base + L - 1 - t by simp [unmapG, show ¬ (roseN ms' + a + t < roseN ms') by omega, show ¬ (roseN ms' + a + t < roseN ms' + a) by omega, show roseN ms' + a + t < roseN ms' + a + b by omega],
            show unmapG (roseN ms' + a + t + 1) = base + L - 2 - t by simp [unmapG, show ¬ (roseN ms' + a + t + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t + 1 < roseN ms' + a) by omega, show roseN ms' + a + t + 1 < roseN ms' + a + b by omega]; omega]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inr ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨L - 2 - t, by omega, Prod.ext (by omega) (by omega)⟩))))))
      · rw [show unmapG (roseN ms' + a + t) = base + L - 1 - t by simp [unmapG, show ¬ (roseN ms' + a + t < roseN ms') by omega, show ¬ (roseN ms' + a + t < roseN ms' + a) by omega, show roseN ms' + a + t < roseN ms' + a + b by omega],
            show unmapG (roseN ms' + a + t + 1) = base + L - 2 - t by simp [unmapG, show ¬ (roseN ms' + a + t + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t + 1 < roseN ms' + a) by omega, show roseN ms' + a + t + 1 < roseN ms' + a + b by omega]; omega]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inl (Or.inl ((mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨L - 2 - t, by omega, Prod.ext (by omega) (by omega)⟩))))))
      · rw [hum0, show unmapG (roseN ms' + a + b + k) = roseN ms + k by simp [unmapG, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩))
      · rw [hum0, show unmapG (roseN ms' + a + b + k) = roseN ms + k by simp [unmapG, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]]
        exact (hGe_iff _ _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩))
    · rintro ⟨_, _, hGadj⟩
      have hxu_ne := (hunmap_ne_u x (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; omega)).2
      have hyu_ne := (hunmap_ne_u y (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; omega)).2
      have hvinj : ∀ x1 x2, x1 < roseN ms' + (a + b + r) → x2 < roseN ms' + (a + b + r) → unmapG x1 = unmapG x2 → x1 = x2 := fun x1 x2 h1 h2 e => by
        have := congrArg mapG e
        rw [hmap_unmap x1 (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; exact h1),
            hmap_unmap x2 (by rw [roseTreeGraph_n, twoPathsParentsAt_length]; exact h2)] at this; exact this
      rcases (hGe_iff _ _).mp hGadj with ⟨i0, hi0, hi0_ne, he0 | he0⟩ | (he_i | he_i) | ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hmi0 := hm3 _ (List.getElem_mem hi0); have hbi0 : 1 ≤ roseOffset ms i0 := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbi0 hmi0 he0
        have hnot_in : ∀ w, (w = 0 ∨ (roseOffset ms i0 ≤ w ∧ w < roseOffset ms i0 + (ms[i0]'hi0 - 1))) →
            w < roseN ms ∧ (w < base ∨ base + L ≤ w) := fun w hw => by
          rcases hw with rfl | ⟨h1, h2⟩
          · exact ⟨by unfold roseN; omega, Or.inl (by omega)⟩
          · have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
            have hleN := roseOffset_mono (ms := ms) (i := i0 + 1) (j := ms.length) (by omega) (Nat.le_refl _)
            rw [roseOffset_len] at hleN; refine ⟨by omega, ?_⟩
            by_cases hlt : i0 < i
            · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
            · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
        have hx' := hnot_in (unmapG x) ep.1; have hy' := hnot_in (unmapG y) ep.2.1
        have hxl : x < roseN ms' := by
          have hdx : drop (unmapG x) < roseN ms' := hrap.2.1 _ hx'.1 hx'.2
          have h1 : lift (drop (unmapG x)) = unmapG x := hrap.2.2.2.1 _ hx'.1 hx'.2
          have h2 : unmapG (drop (unmapG x)) = unmapG x := by simp only [unmapG, hdx, ite_true, h1]
          rw [← hvinj _ x (by omega) hx h2]; exact hdx
        have hyl : y < roseN ms' := by
          have hdy : drop (unmapG y) < roseN ms' := hrap.2.1 _ hy'.1 hy'.2
          have h1 : lift (drop (unmapG y)) = unmapG y := hrap.2.2.2.1 _ hy'.1 hy'.2
          have h2 : unmapG (drop (unmapG y)) = unmapG y := by simp only [unmapG, hdy, ite_true, h1]
          rw [← hvinj _ y (by omega) hy h2]; exact hdy
        left; apply (hrap.2.2.2.2 x y hxl hyl).mpr
        change (roseGraph ms hm3).adj (lift x) (lift y)
        have hux : lift x = unmapG x := by simp [unmapG, hxl]
        have huy : lift y = unmapG y := by simp [unmapG, hyl]
        rw [hux, huy]; left; exact (mem_roseEdges_iff _).mpr ⟨i0, hi0, he0⟩
      · have hmi0 := hm3 _ (List.getElem_mem hi0); have hbi0 : 1 ≤ roseOffset ms i0 := by unfold roseOffset; omega
        have ep := petalEdges_endpoints hbi0 hmi0 he0
        have hnot_in : ∀ w, (w = 0 ∨ (roseOffset ms i0 ≤ w ∧ w < roseOffset ms i0 + (ms[i0]'hi0 - 1))) →
            w < roseN ms ∧ (w < base ∨ base + L ≤ w) := fun w hw => by
          rcases hw with rfl | ⟨h1, h2⟩
          · exact ⟨by unfold roseN; omega, Or.inl (by omega)⟩
          · have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
            have hleN := roseOffset_mono (ms := ms) (i := i0 + 1) (j := ms.length) (by omega) (Nat.le_refl _)
            rw [roseOffset_len] at hleN; refine ⟨by omega, ?_⟩
            by_cases hlt : i0 < i
            · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
            · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
        have hy' := hnot_in (unmapG y) ep.1; have hx' := hnot_in (unmapG x) ep.2.1
        have hxl : x < roseN ms' := by
          have hdx : drop (unmapG x) < roseN ms' := hrap.2.1 _ hx'.1 hx'.2
          have h1 : lift (drop (unmapG x)) = unmapG x := hrap.2.2.2.1 _ hx'.1 hx'.2
          have h2 : unmapG (drop (unmapG x)) = unmapG x := by simp only [unmapG, hdx, ite_true, h1]
          rw [← hvinj _ x (by omega) hx h2]; exact hdx
        have hyl : y < roseN ms' := by
          have hdy : drop (unmapG y) < roseN ms' := hrap.2.1 _ hy'.1 hy'.2
          have h1 : lift (drop (unmapG y)) = unmapG y := hrap.2.2.2.1 _ hy'.1 hy'.2
          have h2 : unmapG (drop (unmapG y)) = unmapG y := by simp only [unmapG, hdy, ite_true, h1]
          rw [← hvinj _ y (by omega) hy h2]; exact hdy
        left; apply (hrap.2.2.2.2 x y hxl hyl).mpr
        change (roseGraph ms hm3).adj (lift x) (lift y)
        have hux : lift x = unmapG x := by simp [unmapG, hxl]
        have huy : lift y = unmapG y := by simp [unmapG, hyl]
        rw [hux, huy]; right; exact (mem_roseEdges_iff _).mpr ⟨i0, hi0, he0⟩
      · rcases (mem_petalEdges_iff hmi _).mp he_i with h' | ⟨t, ht, h'⟩ | h' <;> rcases Prod.mk.inj h' with ⟨h1, h2⟩
        · have ha1 : a ≥ 1 := by omega
          right; left; refine ⟨ha1, Or.inl ⟨hvinj x 0 hx (by unfold roseN; omega) (h1.trans hum0.symm),
            hvinj y (roseN ms') hy (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega])⟩⟩
        · by_cases hlt : t + 1 < a
          · right; right; left; refine ⟨t, by omega, Or.inl ⟨
              hvinj x (roseN ms' + t) hx (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega]),
              hvinj y (roseN ms' + t + 1) hy (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega)⟩⟩
          · have hgt : a < t := by omega
            let t' := L - 2 - t
            right; right; right; right; left; refine ⟨t', by omega, Or.inr ⟨
              hvinj x (roseN ms' + a + t' + 1) hx (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + a + t' + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t' + 1 < roseN ms' + a) by omega, show roseN ms' + a + t' + 1 < roseN ms' + a + b by omega]; omega),
              hvinj y (roseN ms' + a + t') hy (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' + a + t' < roseN ms') by omega, show ¬ (roseN ms' + a + t' < roseN ms' + a) by omega, show roseN ms' + a + t' < roseN ms' + a + b by omega]; omega)⟩⟩
        · have hb1 : b ≥ 1 := by omega
          right; right; right; left; refine ⟨hb1, Or.inr ⟨
            hvinj x (roseN ms' + a) hx (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]; omega),
            hvinj y 0 hy (by unfold roseN; omega) (h2.trans hum0.symm)⟩⟩
      · rcases (mem_petalEdges_iff hmi _).mp he_i with h' | ⟨t, ht, h'⟩ | h' <;> rcases Prod.mk.inj h' with ⟨h1, h2⟩
        · have ha1 : a ≥ 1 := by omega
          right; left; refine ⟨ha1, Or.inr ⟨
            hvinj x (roseN ms') hx (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' < roseN ms') by omega, show roseN ms' < roseN ms' + a by omega]),
            hvinj y 0 hy (by unfold roseN; omega) (h1.trans hum0.symm)⟩⟩
        · by_cases hlt : t + 1 < a
          · right; right; left; refine ⟨t, by omega, Or.inr ⟨
              hvinj x (roseN ms' + t + 1) hx (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' + t + 1 < roseN ms') by omega, show roseN ms' + t + 1 < roseN ms' + a by omega]; omega),
              hvinj y (roseN ms' + t) hy (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + t < roseN ms') by omega, show roseN ms' + t < roseN ms' + a by omega])⟩⟩
          · have hgt : a < t := by omega
            let t' := L - 2 - t
            right; right; right; right; left; refine ⟨t', by omega, Or.inl ⟨
              hvinj x (roseN ms' + a + t') hx (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' + a + t' < roseN ms') by omega, show ¬ (roseN ms' + a + t' < roseN ms' + a) by omega, show roseN ms' + a + t' < roseN ms' + a + b by omega]; omega),
              hvinj y (roseN ms' + a + t' + 1) hy (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + a + t' + 1 < roseN ms') by omega, show ¬ (roseN ms' + a + t' + 1 < roseN ms' + a) by omega, show roseN ms' + a + t' + 1 < roseN ms' + a + b by omega]; omega)⟩⟩
        · have hb1 : b ≥ 1 := by omega
          right; right; right; left; refine ⟨hb1, Or.inl ⟨
            hvinj x 0 hx (by unfold roseN; omega) (h2.trans hum0.symm),
            hvinj y (roseN ms' + a) hy (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + a < roseN ms') by omega, show ¬ (roseN ms' + a < roseN ms' + a) by omega, show roseN ms' + a < roseN ms' + a + b by omega]; omega)⟩⟩
      · right; right; right; right; right; refine ⟨k, hk, Or.inl ⟨
          hvinj x 0 hx (by unfold roseN; omega) (h1.trans hum0.symm),
          hvinj y (roseN ms' + a + b + k) hy (by omega) (by rw [h2]; simp [unmapG, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega])⟩⟩
      · right; right; right; right; right; refine ⟨k, hk, Or.inr ⟨
          hvinj x (roseN ms' + a + b + k) hx (by omega) (by rw [h1]; simp [unmapG, show ¬ (roseN ms' + a + b + k < roseN ms') by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a) by omega, show ¬ (roseN ms' + a + b + k < roseN ms' + a + b) by omega]),
          hvinj y 0 hy (by unfold roseN; omega) (h2.trans hum0.symm)⟩⟩
  have hadj : ∀ v1 v2, v1 < (G.deleteVertex u hu).n → v2 < (G.deleteVertex u hu).n →
      ((G.deleteVertex u hu).adj v1 v2 ↔ T.adj (vfwd v1) (vfwd v2)) := fun v1 v2 h1 h2 => by
    have h := hadj_bwd (vfwd v1) (vfwd v2) (hvfwd_lt v1 h1) (hvfwd_lt v2 h2)
    rw [hv_left v1 h1, hv_left v2 h2] at h; exact h.symm
  let iso := graphIso_of_vertBij hvn vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  refine ⟨i, hi, a, b, hab, iso, ?_⟩
  simp [iso, graphIso_of_vertBij, vfwd, mapG, shiftUpVert, show 0 < u by omega, show 0 < base by omega]

/-- **Case 1 of Theorem 9(1):** If `ms[i]` is ODD and `(1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0)`,
    there is a cycle edge `j < ms.sum` (the 2nd edge `(b_i, b_i + 1)` of petal `i`)
    such that `((roseLeavesGraph ms hm3 r).deleteEdge j).nu + 1 = (roseLeavesGraph ms hm3 r).nu`! -/
theorem roseLeavesGraph_case1_edge_drop_nu {ms : List Nat} (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    {i : Nat} (hi : i < ms.length) (hodd : ms[i]'hi % 2 = 1)
    (hcond : 1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0) :
    ∃ (j : Nat) (_ : j < (roseLeavesGraph ms hm3 r).edges.length),
      j < ms.sum ∧
      ((roseLeavesGraph ms hm3 r).deleteEdge j).nu + 1 = (roseLeavesGraph ms hm3 r).nu := by
  let G := roseLeavesGraph ms hm3 r
  have hmi := hm3 _ (List.getElem_mem hi)
  let base := roseOffset ms i
  have hbi : 1 ≤ base := by unfold base roseOffset; omega
  have he_mem : (base, base + 1) ∈ roseEdges ms :=
    (mem_roseEdges_iff _).mpr ⟨i, hi, (mem_petalEdges_iff hmi _).mpr (Or.inr (Or.inl ⟨0, by omega, by simp [base]⟩))⟩
  rcases List.getElem_of_mem he_mem with ⟨j, hj_rose, hget_rose⟩
  have hj_sum : j < ms.sum := by rw [← roseEdges_length hm3]; exact hj_rose
  have hj : j < G.edges.length := by rw [roseLeavesGraph_edges_length]; omega
  have hedge : G.edges[j]'hj = (base, base + 1) := by
    simp only [G, roseLeavesGraph, attachLeaves, roseGraph]
    rw [List.getElem_append_left hj_rose]; exact hget_rose
  refine ⟨j, hj, hj_sum, ?_⟩
  have hnuG := roseLeavesGraph_nu hm3 r
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hnuG
  have hge : (G.deleteEdge j).nu + 1 ≥ G.nu := by
    rcases exists_max_matching G with ⟨M, hM, hMlen⟩
    have hM' : (G.deleteEdge j).IsMatching ((M.erase j).map (fun k => if k < j then k else k - 1)) := by
      -- Map every edge `k ∈ M \ {j}` to its shifted index in `G.deleteEdge j`!
      have hnd_er : (M.erase j).Nodup := list_nodup_erase (a := j) hM.1
      have hne_j : ∀ k ∈ M.erase j, k ≠ j ∧ k < G.edges.length := fun k hk => by
        have h1 := (mem_erase_iff_of_nodup M j k hM.1).mp hk; exact ⟨h1.2, hM.2.1 k h1.1⟩
      have hlen_rem : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
      have hget_sh : ∀ k (hk : k < G.edges.length) (hkj : k ≠ j),
          (G.deleteEdge j).edges[if k < j then k else k - 1]'(by split <;> omega) = G.edges[k]'hk := fun k hk hkj => by
        by_cases hlt : k < j
        · simp only [hlt, ite_true]; exact removeAt_getElem_lt G.edges j k (by change k < (G.deleteEdge j).edges.length; omega) hk hlt
        · simp only [hlt, ite_false]
          have h := removeAt_getElem_ge G.edges j (k - 1) (by change k - 1 < (G.deleteEdge j).edges.length; omega) (by omega) (by omega)
          have hsub : k - 1 + 1 = k := by omega
          simpa [FinGraph.deleteEdge, hsub] using h
      refine ⟨?_, ?_, ?_⟩
      · have haux : ∀ L : List Nat, L.Nodup → (∀ k ∈ L, k ≠ j) → (L.map (fun k => if k < j then k else k - 1)).Nodup := by
          intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a t ih =>
            intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have ha := hne a (List.mem_cons_self ..); have hb' := hne b (List.mem_cons_of_mem _ hb)
            have : b = a := by split at hba <;> split at hba <;> omega
            exact hL.1 (this ▸ hb)
        exact haux (M.erase j) hnd_er (fun k hk => (hne_j k hk).1)
      · intro k hk; rcases List.mem_map.mp hk with ⟨k0, hk0, rfl⟩; have := hne_j k0 hk0; split <;> omega
      · intro a ha b hb hab ha_lt hb_lt
        rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
        rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
        have ha0' := hne_j a0 ha0; have hb0' := hne_j b0 hb0
        have ha0M := ((mem_erase_iff_of_nodup M j a0 hM.1).mp ha0).1
        have hb0M := ((mem_erase_iff_of_nodup M j b0 hM.1).mp hb0).1
        rw [hget_sh a0 ha0'.2 ha0'.1, hget_sh b0 hb0'.2 hb0'.1]
        exact hM.2.2 a0 ha0M b0 hb0M (fun e => hab (by rw [e])) ha0'.2 hb0'.2
    have hle := matching_le_nu hM'
    rw [List.length_map] at hle
    by_cases hjM : j ∈ M
    · have := list_length_erase_of_mem hjM; omega
    · rw [List.erase_of_not_mem hjM] at hle; omega
  -- Upper bound: `(G.deleteEdge j).nu ≤ ∑ (m - 1) / 2`!
  -- Every pair not touching `0` in `G - j` CANNOT touch `base` (its only remaining neighbor is `0`!),
  -- so inside petal `i` it lies in `[base + 1, base + (ms[i] - 1))` of length `ms[i] - 2` (ODD!), giving `≤ (ms[i] - 2) / 2 = (ms[i] - 1) / 2 - 1`!
  have hle : (G.deleteEdge j).nu ≤ (ms.map (fun m => (m - 1) / 2)).sum := by
    let H := G.deleteEdge j
    rcases exists_max_matching H with ⟨M, hM, hMlen⟩
    rcases matching_to_pairs_idx hM with ⟨ps, hplen, hpadj, hpdisj⟩
    let isZero (p : Nat × Nat) : Bool := decide (p.1 = 0 ∨ p.2 = 0)
    let ps0 := ps.filter isZero
    let psN := ps.filter (fun p => !isZero p)
    have hsplit : ps0.length + psN.length = ps.length := by
      have haux : ∀ L : List (Nat × Nat), (L.filter isZero).length + (L.filter (fun p => !isZero p)).length = L.length := by
        intro L; induction L with | nil => rfl | cons a t ih => simp only [List.filter_cons]; cases isZero a <;> simp <;> omega
      exact haux ps
    have hdisj_filt : ∀ (q : Nat × Nat → Bool),
        ∀ a b (ha : a < (ps.filter q).length) (hb : b < (ps.filter q).length), a ≠ b →
          (ps.filter q)[a].1 ≠ (ps.filter q)[b].1 ∧ (ps.filter q)[a].1 ≠ (ps.filter q)[b].2 ∧
          (ps.filter q)[a].2 ≠ (ps.filter q)[b].1 ∧ (ps.filter q)[a].2 ≠ (ps.filter q)[b].2 :=
      fun q => disj_idx_filter ps q hpdisj
    have hps0_le1 : ps0.length ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      have hd01 := hdisj_filt isZero 0 1 (by change 0 < ps0.length; omega) (by change 1 < ps0.length; omega) (by omega)
      have hz0 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (by omega : 0 < ps0.length))).2
      have hz1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (by omega : 1 < ps0.length))).2
      rcases hz0 with a | a <;> rcases hz1 with b | b
      · exact hd01.1 (a.trans b.symm)
      · exact hd01.2.1 (a.trans b.symm)
      · exact hd01.2.2.1 (a.trans b.symm)
      · exact hd01.2.2.2 (a.trans b.symm)
    -- Split `psN` into petal `i` pairs vs non-petal-`i` pairs!
    let inPi (p : Nat × Nat) : Bool := decide (base ≤ p.1 ∧ p.1 < base + (ms[i]'hi - 1))
    let psN_i := psN.filter inPi
    let psN_other := psN.filter (fun p => !inPi p)
    have hsplitN : psN_i.length + psN_other.length = psN.length := by
      have haux : ∀ L : List (Nat × Nat), (L.filter inPi).length + (L.filter (fun p => !inPi p)).length = L.length := by
        intro L; induction L with | nil => rfl | cons a t ih => simp only [List.filter_cons]; cases inPi a <;> simp <;> omega
      exact haux psN
    -- 1. Inside petal `i`, NO pair in `psN_i` can touch `base` (since its only `G`-neighbors are `0` and `base + 1`, and `(base, base + 1)` was deleted!):
    have hno_base : ∀ p ∈ psN_i, base + 1 ≤ p.1 ∧ p.1 < base + (ms[i]'hi - 1) ∧ base + 1 ≤ p.2 ∧ p.2 < base + (ms[i]'hi - 1) := by
      intro p hp
      rcases List.mem_filter.mp hp with ⟨hpN, hpi⟩
      rcases List.mem_filter.mp hpN with ⟨hp_ps, hp0⟩
      simp only [isZero, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hp0
      simp only [inPi, decide_eq_true_eq] at hpi
      rcases (deleteEdge_adj_iff hj p.1 p.2).mp (hpadj p hp_ps) with ⟨hGadj, hne1, hne2⟩
      rw [hedge] at hne1 hne2
      have hrose : (roseGraph ms hm3).adj p.1 p.2 := by
        simp only [G, roseLeavesGraph, FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range] at hGadj
        rcases hGadj with (h | ⟨_, _, h⟩) | (h | ⟨_, _, h⟩)
        · exact Or.inl h
        · exact (hp0.1 (congrArg Prod.fst h).symm).elim
        · exact Or.inr h
        · exact (hp0.2 (congrArg Prod.fst h).symm).elim
      have hboth_i : (p.1, p.2) ∈ petalEdges base (ms[i]'hi) ∨ (p.2, p.1) ∈ petalEdges base (ms[i]'hi) := by
        rcases hrose with h | h
        · rcases (mem_roseEdges_iff _).mp h with ⟨i0, hi0, he0⟩
          have ep := petalEdges_endpoints (by unfold roseOffset; omega) (hm3 _ (List.getElem_mem hi0)) he0
          have heq := rose_locate_unique hi hi0 hpi (ep.1.resolve_left hp0.1); subst heq; exact Or.inl he0
        · rcases (mem_roseEdges_iff _).mp h with ⟨i0, hi0, he0⟩
          have ep := petalEdges_endpoints (by unfold roseOffset; omega) (hm3 _ (List.getElem_mem hi0)) he0
          have heq := rose_locate_unique hi hi0 hpi (ep.2.1.resolve_left hp0.1); subst heq; exact Or.inr he0
      rcases hboth_i with h | h <;> rcases (mem_petalEdges_iff hmi _).mp h with h' | ⟨t, ht, h'⟩ | h' <;> rcases Prod.mk.inj h' with ⟨h1, h2⟩
      · omega
      · have ht1 : 1 ≤ t := by by_cases ht0 : t = 0; subst ht0; exact (hne1 (Prod.ext (by omega) (by omega))).elim; omega
        omega
      · omega
      · omega
      · have ht1 : 1 ≤ t := by by_cases ht0 : t = 0; subst ht0; exact (hne2 (Prod.ext (by omega) (by omega))).elim; omega
        omega
      · omega
    have hpsNi_le : psN_i.length ≤ (ms[i]'hi - 1) / 2 - 1 := by
      have h2 := pairs_in_interval_le psN_i (by
        have hq : psN_i = ps.filter (fun p => !isZero p && inPi p) := by
          simp only [psN_i, psN, List.filter_filter, Bool.and_comm]
        rw [hq]; exact hdisj_filt _)
        (fun p hp => adj_ne (hpadj p (List.mem_filter.mp (List.mem_filter.mp hp).1).1))
        (b := base + 1) (len := ms[i]'hi - 2) (fun p hp => by have := hno_base p hp; omega)
      omega
    -- 2. Outside petal `i`, `psN_other` maps via `drop` into `roseLeavesGraph (removeAt ms i) _ 0`!
    let ms' := removeAt ms i
    let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
    let L := ms[i]'hi - 1
    let drop (v : Nat) : Nat := if v < base then v else v - L
    have hrap := rose_removeAt_petal_adj hm3 hi
    have hother_in : ∀ p ∈ psN_other,
        p.1 < roseN ms ∧ (p.1 < base ∨ base + L ≤ p.1) ∧
        p.2 < roseN ms ∧ (p.2 < base ∨ base + L ≤ p.2) ∧
        (roseGraph ms hm3).adj p.1 p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      intro p hp
      rcases List.mem_filter.mp hp with ⟨hpN, hnoti⟩
      rcases List.mem_filter.mp hpN with ⟨hp_ps, hp0⟩
      simp only [isZero, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hp0
      simp only [inPi, Bool.not_eq_true', decide_eq_false_iff_not] at hnoti
      have hGadj := ((deleteEdge_adj_iff hj p.1 p.2).mp (hpadj p hp_ps)).1
      have hrose : (roseGraph ms hm3).adj p.1 p.2 := by
        simp only [G, roseLeavesGraph, FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range] at hGadj
        rcases hGadj with (h | ⟨_, _, h⟩) | (h | ⟨_, _, h⟩)
        · exact Or.inl h
        · exact (hp0.1 (congrArg Prod.fst h).symm).elim
        · exact Or.inr h
        · exact (hp0.2 (congrArg Prod.fst h).symm).elim
      have hlt := adj_lt hrose; change p.1 < roseN ms ∧ p.2 < roseN ms at hlt
      have hp1_out : p.1 < base ∨ base + L ≤ p.1 := by omega
      have hp2_out : p.2 < base ∨ base + L ≤ p.2 := by
        rcases hrose with h | h <;> rcases (mem_roseEdges_iff _).mp h with ⟨i0, hi0, he0⟩
        · have ep := petalEdges_endpoints (by unfold roseOffset; omega) (hm3 _ (List.getElem_mem hi0)) he0
          have hi0_ne : i0 ≠ i := fun e => by subst e; have := ep.1.resolve_left hp0.1; omega
          have := ep.2.1.resolve_left hp0.2
          have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
          by_cases hlt' : i0 < i
          · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
          · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
        · have ep := petalEdges_endpoints (by unfold roseOffset; omega) (hm3 _ (List.getElem_mem hi0)) he0
          have hi0_ne : i0 ≠ i := fun e => by subst e; have := ep.2.1.resolve_left hp0.1; omega
          have := ep.1.resolve_left hp0.2
          have hsi0 := roseOffset_succ hi0; have hsi := roseOffset_succ hi
          by_cases hlt' : i0 < i
          · left; have := roseOffset_mono (ms := ms) (i := i0 + 1) (j := i) (by omega) (by omega); omega
          · right; have := roseOffset_mono (ms := ms) (i := i + 1) (j := i0) (by omega) (by omega); omega
      exact ⟨hlt.1, hp1_out, hlt.2, hp2_out, hrose, hp0.1, hp0.2⟩
    let ps_drop := psN_other.map (fun p => (drop p.1, drop p.2))
    have hdrop_le := rose_non0_pairs_le hm3' 0 ps_drop
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have ho := hother_in p hp
        have hd1 := hrap.2.1 p.1 ho.1 ho.2.1; have hd2 := hrap.2.1 p.2 ho.2.2.1 ho.2.2.2.1
        have hr' := (hrap.2.2.2.2 (drop p.1) (drop p.2) hd1 hd2).mpr
          (by rw [hrap.2.2.2.1 p.1 ho.1 ho.2.1, hrap.2.2.2.1 p.2 ho.2.2.1 ho.2.2.2.1]; exact ho.2.2.2.2.1)
        rcases hr' with h | h; exact Or.inl (List.mem_append_left _ h); exact Or.inr (List.mem_append_left _ h))
      (by
        have hdisj_o : ∀ a b (ha : a < psN_other.length) (hb : b < psN_other.length), a ≠ b →
            psN_other[a].1 ≠ psN_other[b].1 ∧ psN_other[a].1 ≠ psN_other[b].2 ∧
            psN_other[a].2 ≠ psN_other[b].1 ∧ psN_other[a].2 ≠ psN_other[b].2 := by
          have hq : psN_other = ps.filter (fun p => !isZero p && !inPi p) := by
            simp only [psN_other, psN, List.filter_filter, Bool.and_comm]
          rw [hq]; exact hdisj_filt _
        intro a b ha hb hab
        simp only [ps_drop, List.length_map] at ha hb; simp only [ps_drop, List.getElem_map]
        have hoa := hother_in _ (List.getElem_mem ha); have hob := hother_in _ (List.getElem_mem hb)
        have hda := hdisj_o a b ha hb hab
        have hinj : ∀ u1 u2, u1 < roseN ms → (u1 < base ∨ base + L ≤ u1) → u2 < roseN ms → (u2 < base ∨ base + L ≤ u2) →
            drop u1 = drop u2 → u1 = u2 := fun u1 u2 h1 h2 h3 h4 e => by
          have ha1 : (if drop u1 < base then drop u1 else drop u1 + L) = u1 := hrap.2.2.2.1 u1 h1 h2
          have ha2 : (if drop u2 < base then drop u2 else drop u2 + L) = u2 := hrap.2.2.2.1 u2 h3 h4
          rw [← ha1, ← ha2, e]
        exact ⟨fun e => hda.1 (hinj _ _ hoa.1 hoa.2.1 hob.1 hob.2.1 e),
               fun e => hda.2.1 (hinj _ _ hoa.1 hoa.2.1 hob.2.2.1 hob.2.2.2.1 e),
               fun e => hda.2.2.1 (hinj _ _ hoa.2.2.1 hoa.2.2.2.1 hob.1 hob.2.1 e),
               fun e => hda.2.2.2 (hinj _ _ hoa.2.2.1 hoa.2.2.2.1 hob.2.2.1 hob.2.2.2.1 e)⟩)
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have ho := hother_in p hp
        dsimp only [drop]; constructor <;> (split <;> omega))
    have hsum_rem : (ms'.map (fun m => (m - 1) / 2)).sum + (ms[i]'hi - 1) / 2 = (ms.map (fun m => (m - 1) / 2)).sum := by
      have haux : ∀ (L : List Nat) (k : Nat) (hk : k < L.length),
          ((removeAt L k).map (fun m => (m - 1) / 2)).sum + (L[k]'hk - 1) / 2 = (L.map (fun m => (m - 1) / 2)).sum := by
        intro L; induction L with | nil => intro _ hk; simp at hk | cons x t ih =>
          intro k hk; cases k with | zero => simp [removeAt]; omega | succ k' =>
            simp only [removeAt, List.map_cons, List.sum_cons, List.getElem_cons_succ]
            have := ih k' (by simp at hk; omega); omega
      exact haux ms i hi
    have hdrop_len : ps_drop.length = psN_other.length := List.length_map ..
    have hHnu : H.nu = ps.length := by rw [hplen, hMlen]
    change H.nu ≤ _
    omega
  change G.nu = _ at hnuG
  change (G.deleteEdge j).nu + 1 = G.nu
  omega

/-- **Case 2 of Theorem 9(1):** If `2 ≤ ms.length` and EITHER `(∀ m ∈ ms, m % 2 = 0)` OR `(r = 0 ∧ ∀ m ∈ ms, m % 2 = 1)`,
    deleting ANY cycle edge `j < ms.sum` from `roseLeavesGraph ms hm3 r` preserves `nu`! -/
theorem roseLeavesGraph_case2_edge_preserves_nu {ms : List Nat} (hk2 : 2 ≤ ms.length)
    (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    (hcase2 : (∀ m ∈ ms, m % 2 = 0) ∨ (r = 0 ∧ ∀ m ∈ ms, m % 2 = 1))
    {j : Nat} (hj : j < (roseLeavesGraph ms hm3 r).edges.length) (hcyc : j < ms.sum) :
    ((roseLeavesGraph ms hm3 r).deleteEdge j).nu = (roseLeavesGraph ms hm3 r).nu := by
  let G := roseLeavesGraph ms hm3 r
  have hle_nu : (G.deleteEdge j).nu ≤ G.nu := deleteEdge_nu_le G j hj
  apply Nat.le_antisymm hle_nu
  -- Construct an explicit matching of size `G.nu` inside `G.deleteEdge j`!
  -- Use `roseLeavesGraph_deleteEdge_cycle_iso` to get `(i, hi, a, b, hab, iso)` with `G.deleteEdge j ≅ T := roseTreeGraph ms' ps`!
  rcases roseLeavesGraph_deleteEdge_cycle_iso hm3 r hj hcyc with ⟨i, hi, a, b, hab, iso, _⟩
  let ms' := removeAt ms i
  let hm3' : ∀ m ∈ ms', 3 ≤ m := fun m hm => hm3 m (mem_removeAt_imp ms i m hm)
  let ps := twoPathsParentsAt (roseN ms') 0 a b r
  have hv : ValidTreeParents (roseN ms') ps := twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl)
  let T := roseTreeGraph ms' hm3' ps hv
  have hnu_iso : (G.deleteEdge j).nu = T.nu := nu_eq_of_graphIso iso
  rw [hnu_iso, roseLeavesGraph_nu hm3 r]
  have hms'_len : ms'.length + 1 = ms.length := removeAt_length ms i hi
  have hsum_rem : (ms'.map (fun m => (m - 1) / 2)).sum + (ms[i]'hi - 1) / 2 = (ms.map (fun m => (m - 1) / 2)).sum := by
    have haux : ∀ (L : List Nat) (k : Nat) (hk : k < L.length),
        ((removeAt L k).map (fun m => (m - 1) / 2)).sum + (L[k]'hk - 1) / 2 = (L.map (fun m => (m - 1) / 2)).sum := by
      intro L; induction L with | nil => intro _ hk; simp at hk | cons x t ih =>
        intro k hk; cases k with | zero => simp [removeAt]; omega | succ k' =>
          simp only [removeAt, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          have := ih k' (by simp at hk; omega); omega
    exact haux ms i hi
  -- Helper: adjacent pairs along the two attached paths of `T`!
  have hpathA_adj : ∀ t < a - 1, T.adj (roseN ms' + t) (roseN ms' + t + 1) := fun t ht => by
    left; apply List.mem_append_right; rw [List.mem_map]
    refine ⟨t + 1, List.mem_range.mpr (by rw [twoPathsParentsAt_length]; omega), ?_⟩
    rw [getD_eq_getElem ps (t + 1) 0 (by rw [twoPathsParentsAt_length]; omega)]
    have hget : ps[t + 1]'(by rw [twoPathsParentsAt_length]; omega) = (pathParentsAt (roseN ms') 0 a)[t + 1]'(by rw [pathParentsAt_length]; omega) := by
      simp only [ps, twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; omega)
    rw [hget]; cases a with | zero => omega | succ a' => simp [pathParentsAt]; omega
  have hpathB_adj : ∀ t < b - 1, T.adj (roseN ms' + a + t) (roseN ms' + a + t + 1) := fun t ht => by
    left; apply List.mem_append_right; rw [List.mem_map]
    refine ⟨a + t + 1, List.mem_range.mpr (by rw [twoPathsParentsAt_length]; omega), ?_⟩
    rw [getD_eq_getElem ps (a + t + 1) 0 (by rw [twoPathsParentsAt_length]; omega)]
    have hget : ps[a + t + 1]'(by rw [twoPathsParentsAt_length]; omega) = (pathParentsAt (roseN ms' + a) 0 b)[t + 1]'(by rw [pathParentsAt_length]; omega) := by
      simp only [ps, twoPathsParentsAt]
      rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
      have hsub : a + t + 1 - (pathParentsAt (roseN ms') 0 a).length = t + 1 := by rw [pathParentsAt_length]; omega
      congr 1
    rw [hget]; cases b with | zero => omega | succ b' => simp [pathParentsAt]; omega
  have hA0_adj : 1 ≤ a → T.adj 0 (roseN ms') := fun ha1 => by
    left; apply List.mem_append_right; rw [List.mem_map]
    refine ⟨0, List.mem_range.mpr (by rw [twoPathsParentsAt_length]; omega), ?_⟩
    cases a with | zero => omega | succ a' => simp [ps, twoPathsParentsAt, pathParentsAt]
  have hB0_adj : 1 ≤ b → T.adj 0 (roseN ms' + a) := fun hb1 => by
    left; apply List.mem_append_right; rw [List.mem_map]
    refine ⟨a, List.mem_range.mpr (by rw [twoPathsParentsAt_length]; omega), ?_⟩
    rw [getD_eq_getElem ps a 0 (by rw [twoPathsParentsAt_length]; omega)]
    have hget : ps[a]'(by rw [twoPathsParentsAt_length]; omega) = (pathParentsAt (roseN ms' + a) 0 b)[0]'(by rw [pathParentsAt_length]; omega) := by
      simp only [ps, twoPathsParentsAt]
      rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
      simp [pathParentsAt_length]
    rw [hget]; cases b with | zero => omega | succ b' => simp [pathParentsAt]
  -- Pull max matching of `roseGraph ms'` (already computed by `roseLeavesGraph_nu hm3' 0`!) into `T`!
  rcases exists_max_matching (roseLeavesGraph ms' hm3' 0) with ⟨M0, hM0, hM0len⟩
  rcases matching_to_pairs_idx hM0 with ⟨ps0, hps0_len, hps0_adj, hps0_disj⟩
  have hps0_in_rose : ∀ p ∈ ps0, (roseGraph ms' hm3').adj p.1 p.2 := fun p hp => by
    have h := hps0_adj p hp; simp only [roseLeavesGraph, attachLeaves, FinGraph.adj, List.range_zero, List.map_nil, List.append_nil] at h; exact h
  have hps0_lt : ∀ p ∈ ps0, p.1 < roseN ms' ∧ p.2 < roseN ms' := fun p hp => adj_lt (hps0_in_rose p hp)
  have hnu0 := roseLeavesGraph_nu hm3' 0
  rcases hcase2 with hall_ev | ⟨hr0, hall_odd⟩
  · -- Subcase 2a: All cycles even! Since `ms'.length ≥ 1`, `ms'` has an even cycle, so `M0` has size `∑_{ms'} (m-1)/2 + 1`!
    -- Add `a / 2` pairs on path A and `b / 2` pairs on path B (all vertices `≥ roseN ms'`, disjoint from `ps0`!).
    -- Since `a + b = ms[i] - 1` is ODD, `a / 2 + b / 2 = (a + b - 1) / 2 = (ms[i] - 1) / 2`!!
    have hex_ev' : ∃ m ∈ ms', m % 2 = 0 := ⟨ms'[0]'(by omega), List.getElem_mem _, hall_ev _ (mem_removeAt_imp ms i _ (List.getElem_mem _))⟩
    have hex_ev : ∃ m ∈ ms, m % 2 = 0 := ⟨ms[i]'hi, List.getElem_mem hi, hall_ev _ (List.getElem_mem hi)⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hex_ev'))] at hnu0
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hex_ev))]
    let psA := (List.range (a / 2)).map (fun t => (roseN ms' + 2 * t, roseN ms' + 2 * t + 1))
    let psB := (List.range (b / 2)).map (fun t => (roseN ms' + a + 2 * t, roseN ms' + a + 2 * t + 1))
    let psAll := ps0 ++ psA ++ psB
    have hle := nu_ge_of_pairs_idx T psAll
      (fun p hp => by
        rw [List.mem_append, List.mem_append] at hp; rcases hp with (hp | hp) | hp
        · rcases hps0_in_rose p hp with h | h; exact Or.inl (List.mem_append_left _ h); exact Or.inr (List.mem_append_left _ h)
        · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; exact hpathA_adj (2 * t) (by omega)
        · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; exact hpathB_adj (2 * t) (by omega))
      (by
        have hdisj_AB : ∀ q1 ∈ ps0, ∀ q2 ∈ psA ++ psB, q1.1 ≠ q2.1 ∧ q1.1 ≠ q2.2 ∧ q1.2 ≠ q2.1 ∧ q1.2 ≠ q2.2 := by
          intro q1 h1 q2 h2; have hlt := hps0_lt q1 h1
          rw [List.mem_append] at h2; rcases h2 with h2 | h2 <;> rcases List.mem_map.mp h2 with ⟨t, _, rfl⟩ <;> omega
        have hdisj_A_B : ∀ q1 ∈ psA, ∀ q2 ∈ psB, q1.1 ≠ q2.1 ∧ q1.1 ≠ q2.2 ∧ q1.2 ≠ q2.1 ∧ q1.2 ≠ q2.2 := by
          intro q1 h1 q2 h2; rcases List.mem_map.mp h1 with ⟨t1, ht1, rfl⟩; rcases List.mem_map.mp h2 with ⟨t2, ht2, rfl⟩
          rw [List.mem_range] at ht1 ht2; omega
        intro x y hx hy hxy
        simp only [psAll, List.length_append] at hx hy
        -- Split cleanly across the 3 blocks `ps0`, `psA`, `psB`:
        have hblk : ∀ (A B : List (Nat × Nat)),
            (∀ x y (hx : x < A.length) (hy : y < A.length), x ≠ y → A[x].1 ≠ A[y].1 ∧ A[x].1 ≠ A[y].2 ∧ A[x].2 ≠ A[y].1 ∧ A[x].2 ≠ A[y].2) →
            (∀ x y (hx : x < B.length) (hy : y < B.length), x ≠ y → B[x].1 ≠ B[y].1 ∧ B[x].1 ≠ B[y].2 ∧ B[x].2 ≠ B[y].1 ∧ B[x].2 ≠ B[y].2) →
            (∀ p ∈ A, ∀ q ∈ B, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
            ∀ x y (hx : x < (A ++ B).length) (hy : y < (A ++ B).length), x ≠ y →
              (A ++ B)[x].1 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].1 ≠ (A ++ B)[y].2 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].2 := by
          intro A B hA hB hAB x y hx hy hxy
          rw [List.length_append] at hx hy
          by_cases hx1 : x < A.length <;> by_cases hy1 : y < A.length
          · rw [List.getElem_append_left hx1, List.getElem_append_left hy1]; exact hA x y hx1 hy1 hxy
          · rw [List.getElem_append_left hx1, List.getElem_append_right (by omega : A.length ≤ y)]; exact hAB _ (List.getElem_mem hx1) _ (List.getElem_mem (by omega : y - A.length < B.length))
          · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_left hy1]
            have h := hAB _ (List.getElem_mem hy1) _ (List.getElem_mem (by omega : x - A.length < B.length)); exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
          · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_right (by omega : A.length ≤ y)]
            exact hB (x - A.length) (y - A.length) (by omega) (by omega) (by omega)
        have hdA : ∀ x y (hx : x < psA.length) (hy : y < psA.length), x ≠ y → psA[x].1 ≠ psA[y].1 ∧ psA[x].1 ≠ psA[y].2 ∧ psA[x].2 ≠ psA[y].1 ∧ psA[x].2 ≠ psA[y].2 := by
          intro x y hx hy hxy; simp only [psA, List.length_map, List.length_range] at hx hy; simp only [psA, List.getElem_map, List.getElem_range]; omega
        have hdB : ∀ x y (hx : x < psB.length) (hy : y < psB.length), x ≠ y → psB[x].1 ≠ psB[y].1 ∧ psB[x].1 ≠ psB[y].2 ∧ psB[x].2 ≠ psB[y].1 ∧ psB[x].2 ≠ psB[y].2 := by
          intro x y hx hy hxy; simp only [psB, List.length_map, List.length_range] at hx hy; simp only [psB, List.getElem_map, List.getElem_range]; omega
        have hd0A := hblk ps0 psA hps0_disj hdA (fun p hp q hq => hdisj_AB p hp q (List.mem_append_left _ hq))
        exact hblk (ps0 ++ psA) psB hd0A hdB (fun p hp q hq => by
          rw [List.mem_append] at hp; rcases hp with hp | hp
          · exact hdisj_AB p hp q (List.mem_append_right _ hq)
          · exact hdisj_A_B p hp q hq) x y (by simp [List.length_append]; omega) (by simp [List.length_append]; omega) hxy)
    have hmi_ev := hall_ev _ (List.getElem_mem hi)
    simp only [psAll, psA, psB, List.length_append, List.length_map, List.length_range] at hle; omega
  · -- Subcase 2b: All cycles odd, `r = 0`!
    -- Build `ps0_no0` on `roseGraph ms'` (ALL vertices `1 .. roseN ms' - 1`, NOT touching `0`!), size `∑_{ms'} (m - 1) / 2`.
    -- On paths A and B (`a + b = ms[i] - 1` EVEN!):
    --   - If `a` even, `b` even: `a / 2 + b / 2 = (a + b) / 2 = (ms[i] - 1) / 2` pairs (don't even need `0`!).
    --   - If `a` odd, `b` odd: pair `(0, roseN ms')`, `(roseN ms' + 1, roseN ms' + 2), ...` (`(a - 1) / 2`), AND `b / 2` pairs on B → `1 + (a - 1) / 2 + b / 2 = (a + b) / 2 = (ms[i] - 1) / 2`!!
    have hnot_cond : ¬ (1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0) := by
      rintro (h | ⟨m, hm, hev⟩); omega; have := hall_odd m hm; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_cond), Nat.add_zero]
    let ps0_no0 : List (Nat × Nat) := (List.range ms'.length).flatMap (fun idx =>
      (List.range ((ms'.getD idx 3 - 1) / 2)).map (fun t => (roseOffset ms' idx + 2 * t, roseOffset ms' idx + 2 * t + 1)))
    have hps0_no0_len : ps0_no0.length = (ms'.map (fun m => (m - 1) / 2)).sum := by
      have haux : ∀ k ≤ ms'.length,
          ((List.range k).flatMap (fun idx => (List.range ((ms'.getD idx 3 - 1) / 2)).map (fun t => (roseOffset ms' idx + 2 * t, roseOffset ms' idx + 2 * t + 1)))).length =
          ((ms'.take k).map (fun m => (m - 1) / 2)).sum := by
        intro k; induction k with | zero => intro _; simp | succ k' ih =>
          intro hk; rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
          have htake : ms'.take (k' + 1) = ms'.take k' ++ [ms'[k']'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k' < ms'.length)]; simp
          rw [htake, List.map_append, List.sum_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range, List.map_singleton, List.sum_singleton]
          rw [getD_eq_getElem ms' k' 3 (by omega)]
      simpa [ps0_no0] using haux ms'.length (Nat.le_refl _)
    have hps0_no0_prop : ∀ p ∈ ps0_no0, T.adj p.1 p.2 ∧ 1 ≤ p.1 ∧ p.1 < roseN ms' ∧ 1 ≤ p.2 ∧ p.2 < roseN ms' := by
      intro p hp; rcases List.mem_flatMap.mp hp with ⟨idx, hidx, hp'⟩; rw [List.mem_range] at hidx
      rw [getD_eq_getElem ms' idx 3 hidx] at hp'; rcases List.mem_map.mp hp' with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
      have hmi' := hm3' _ (List.getElem_mem hidx); have hb' : 1 ≤ roseOffset ms' idx := by unfold roseOffset; omega
      have hsucc := roseOffset_succ hidx
      have hleN := roseOffset_mono (ms := ms') (i := idx + 1) (j := ms'.length) (by omega) (Nat.le_refl _)
      rw [roseOffset_len] at hleN
      refine ⟨Or.inl (List.mem_append_left _ ((mem_roseEdges_iff _).mpr ⟨idx, hidx, (mem_petalEdges_iff hmi' _).mpr (Or.inr (Or.inl ⟨2 * t, by omega, rfl⟩))⟩)),
              by omega, by omega, by omega, by omega⟩
    have hps0_no0_disj : ∀ x y (hx : x < ps0_no0.length) (hy : y < ps0_no0.length), x ≠ y →
        ps0_no0[x].1 ≠ ps0_no0[y].1 ∧ ps0_no0[x].1 ≠ ps0_no0[y].2 ∧ ps0_no0[x].2 ≠ ps0_no0[y].1 ∧ ps0_no0[x].2 ≠ ps0_no0[y].2 := by
      let seg (idx : Nat) : List (Nat × Nat) :=
        (List.range ((ms'.getD idx 3 - 1) / 2)).map (fun t => (roseOffset ms' idx + 2 * t, roseOffset ms' idx + 2 * t + 1))
      have haux : ∀ L : List Nat, L.Nodup → (∀ idx ∈ L, idx < ms'.length) →
          ∀ x y (hx : x < (L.flatMap seg).length) (hy : y < (L.flatMap seg).length), x ≠ y →
            (L.flatMap seg)[x].1 ≠ (L.flatMap seg)[y].1 ∧ (L.flatMap seg)[x].1 ≠ (L.flatMap seg)[y].2 ∧
            (L.flatMap seg)[x].2 ≠ (L.flatMap seg)[y].1 ∧ (L.flatMap seg)[x].2 ≠ (L.flatMap seg)[y].2 := by
        intro L; induction L with | nil => intro _ _ x _ hx; exact (Nat.not_lt_zero x hx).elim | cons k0 rest ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd; have hk0 := hlt k0 (List.mem_cons_self ..)
          have iht := ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
          let P1 := seg k0; let P2 := rest.flatMap seg
          intro x y hx hy hxy
          have hx' : x < P1.length + P2.length := by rw [List.flatMap_cons, List.length_append] at hx; exact hx
          have hy' : y < P1.length + P2.length := by rw [List.flatMap_cons, List.length_append] at hy; exact hy
          have hcross : ∀ p ∈ P1, ∀ q ∈ P2, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
            intro p hp q hq
            rcases List.mem_map.mp hp with ⟨t1, ht1, rfl⟩; rw [List.mem_range, getD_eq_getElem ms' k0 3 hk0] at ht1
            rcases List.mem_flatMap.mp hq with ⟨k1, hk1m, hq'⟩; have hk1 := hlt k1 (List.mem_cons_of_mem _ hk1m)
            rcases List.mem_map.mp hq' with ⟨t2, ht2, rfl⟩; rw [List.mem_range, getD_eq_getElem ms' k1 3 hk1] at ht2
            have hne : k0 ≠ k1 := fun e => hnd.1 (e ▸ hk1m)
            have hdisj : ∀ u1 u2, roseOffset ms' k0 ≤ u1 → u1 < roseOffset ms' k0 + (ms'[k0]'hk0 - 1) →
                roseOffset ms' k1 ≤ u2 → u2 < roseOffset ms' k1 + (ms'[k1]'hk1 - 1) → u1 ≠ u2 := fun u1 u2 a1 a2 b1 b2 e => by
              subst e; exact hne (rose_locate_unique hk0 hk1 ⟨a1, a2⟩ ⟨b1, b2⟩)
            exact ⟨hdisj _ _ (by omega) (by omega) (by omega) (by omega), hdisj _ _ (by omega) (by omega) (by omega) (by omega),
                   hdisj _ _ (by omega) (by omega) (by omega) (by omega), hdisj _ _ (by omega) (by omega) (by omega) (by omega)⟩
          have hP1 : P1 = seg k0 := rfl
          have hP2 : P2 = rest.flatMap seg := rfl
          have hgetL : ∀ z (hz1 : z < P1.length) (hz2 : z < ((k0 :: rest).flatMap seg).length),
              ((k0 :: rest).flatMap seg)[z]'hz2 = P1[z]'hz1 := fun z hz1 _ => by
            simp only [List.flatMap_cons]; exact List.getElem_append_left hz1
          have hgetR : ∀ z (hz1 : P1.length ≤ z) (hz2 : z < ((k0 :: rest).flatMap seg).length),
              ((k0 :: rest).flatMap seg)[z]'hz2 = P2[z - P1.length]'(by rw [List.flatMap_cons, List.length_append, ← hP1, ← hP2] at hz2; omega) := fun z hz1 _ => by
            simp only [List.flatMap_cons]; exact List.getElem_append_right hz1
          by_cases hx1 : x < P1.length <;> by_cases hy1 : y < P1.length
          · rw [hgetL x hx1 hx, hgetL y hy1 hy]
            simp only [P1, seg, List.length_map, List.length_range] at hx1 hy1; simp only [P1, seg, List.getElem_map, List.getElem_range]; omega
          · rw [hgetL x hx1 hx, hgetR y (by omega) hy]
            exact hcross _ (List.getElem_mem hx1) _ (List.getElem_mem (by omega : y - P1.length < P2.length))
          · rw [hgetR x (by omega) hx, hgetL y hy1 hy]
            have h := hcross _ (List.getElem_mem hy1) _ (List.getElem_mem (by omega : x - P1.length < P2.length))
            exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
          · rw [hgetR x (by omega) hx, hgetR y (by omega) hy]
            exact iht (x - P1.length) (y - P1.length) (by rw [← hP2]; omega) (by rw [← hP2]; omega) (by omega)
      exact haux _ List.nodup_range (fun _ hi' => List.mem_range.mp hi')
    have hblk : ∀ (A B : List (Nat × Nat)),
        (∀ x y (hx : x < A.length) (hy : y < A.length), x ≠ y → A[x].1 ≠ A[y].1 ∧ A[x].1 ≠ A[y].2 ∧ A[x].2 ≠ A[y].1 ∧ A[x].2 ≠ A[y].2) →
        (∀ x y (hx : x < B.length) (hy : y < B.length), x ≠ y → B[x].1 ≠ B[y].1 ∧ B[x].1 ≠ B[y].2 ∧ B[x].2 ≠ B[y].1 ∧ B[x].2 ≠ B[y].2) →
        (∀ p ∈ A, ∀ q ∈ B, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
        ∀ x y (hx : x < (A ++ B).length) (hy : y < (A ++ B).length), x ≠ y →
          (A ++ B)[x].1 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].1 ≠ (A ++ B)[y].2 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].2 := by
      intro A B hA hB hAB x y hx hy hxy; rw [List.length_append] at hx hy
      by_cases hx1 : x < A.length <;> by_cases hy1 : y < A.length
      · rw [List.getElem_append_left hx1, List.getElem_append_left hy1]; exact hA x y hx1 hy1 hxy
      · rw [List.getElem_append_left hx1, List.getElem_append_right (by omega : A.length ≤ y)]
        exact hAB _ (List.getElem_mem hx1) _ (List.getElem_mem (by omega : y - A.length < B.length))
      · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_left hy1]
        have h := hAB _ (List.getElem_mem hy1) _ (List.getElem_mem (by omega : x - A.length < B.length))
        exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_right (by omega : A.length ≤ y)]
        exact hB (x - A.length) (y - A.length) (by omega) (by omega) (by omega)
    have hmi_odd := hall_odd _ (List.getElem_mem hi)
    by_cases ha_ev : a % 2 = 0
    · let psA := (List.range (a / 2)).map (fun t => (roseN ms' + 2 * t, roseN ms' + 2 * t + 1))
      let psB := (List.range (b / 2)).map (fun t => (roseN ms' + a + 2 * t, roseN ms' + a + 2 * t + 1))
      have hdA : ∀ x y (hx : x < psA.length) (hy : y < psA.length), x ≠ y → psA[x].1 ≠ psA[y].1 ∧ psA[x].1 ≠ psA[y].2 ∧ psA[x].2 ≠ psA[y].1 ∧ psA[x].2 ≠ psA[y].2 := by
        intro x y hx hy hxy; simp only [psA, List.length_map, List.length_range] at hx hy; simp only [psA, List.getElem_map, List.getElem_range]; omega
      have hdB : ∀ x y (hx : x < psB.length) (hy : y < psB.length), x ≠ y → psB[x].1 ≠ psB[y].1 ∧ psB[x].1 ≠ psB[y].2 ∧ psB[x].2 ≠ psB[y].1 ∧ psB[x].2 ≠ psB[y].2 := by
        intro x y hx hy hxy; simp only [psB, List.length_map, List.length_range] at hx hy; simp only [psB, List.getElem_map, List.getElem_range]; omega
      have hle := nu_ge_of_pairs_idx T (ps0_no0 ++ psA ++ psB)
        (fun p hp => by
          rw [List.mem_append, List.mem_append] at hp; rcases hp with (hp | hp) | hp
          · exact (hps0_no0_prop p hp).1
          · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; exact hpathA_adj (2 * t) (by omega)
          · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; exact hpathB_adj (2 * t) (by omega))
        (hblk (ps0_no0 ++ psA) psB
          (hblk ps0_no0 psA hps0_no0_disj hdA (fun p hp q hq => by
            have h1 := hps0_no0_prop p hp; rcases List.mem_map.mp hq with ⟨t, _, rfl⟩; omega))
          hdB (fun p hp q hq => by
            rw [List.mem_append] at hp; rcases List.mem_map.mp hq with ⟨t2, ht2, rfl⟩; rw [List.mem_range] at ht2
            rcases hp with hp | hp
            · have h1 := hps0_no0_prop p hp; omega
            · rcases List.mem_map.mp hp with ⟨t1, ht1, rfl⟩; rw [List.mem_range] at ht1; omega))
      simp only [psA, psB, List.length_append, List.length_map, List.length_range, hps0_no0_len] at hle; omega
    · -- `a` odd, `b` odd (`1 ≤ a, 1 ≤ b`): use `(0, roseN ms')`, `(roseN ms' + 1 + 2t, roseN ms' + 2 + 2t)` on A, and `b / 2` pairs on B!
      let psA := (0, roseN ms') :: (List.range (a / 2)).map (fun t => (roseN ms' + 1 + 2 * t, roseN ms' + 2 + 2 * t))
      let psB := (List.range (b / 2)).map (fun t => (roseN ms' + a + 2 * t, roseN ms' + a + 2 * t + 1))
      have hroseN1 : 1 ≤ roseN ms' := by unfold roseN; omega
      have hdA : ∀ x y (hx : x < psA.length) (hy : y < psA.length), x ≠ y → psA[x].1 ≠ psA[y].1 ∧ psA[x].1 ≠ psA[y].2 ∧ psA[x].2 ≠ psA[y].1 ∧ psA[x].2 ≠ psA[y].2 := by
        intro x y hx hy hxy
        cases x with
        | zero => cases y with | zero => exact (hxy rfl).elim | succ y' =>
          simp only [psA, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
        | succ x' => cases y with
          | zero =>
            simp only [psA, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
          | succ y' =>
            simp only [psA, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
      have hdB : ∀ x y (hx : x < psB.length) (hy : y < psB.length), x ≠ y → psB[x].1 ≠ psB[y].1 ∧ psB[x].1 ≠ psB[y].2 ∧ psB[x].2 ≠ psB[y].1 ∧ psB[x].2 ≠ psB[y].2 := by
        intro x y hx hy hxy; simp only [psB, List.length_map, List.length_range] at hx hy; simp only [psB, List.getElem_map, List.getElem_range]; omega
      have hle := nu_ge_of_pairs_idx T (ps0_no0 ++ psA ++ psB)
        (fun p hp => by
          rw [List.mem_append, List.mem_append] at hp; rcases hp with (hp | hp) | hp
          · exact (hps0_no0_prop p hp).1
          · simp only [psA, List.mem_cons, List.mem_map, List.mem_range] at hp
            rcases hp with rfl | ⟨t, ht, rfl⟩
            · exact hA0_adj (by omega)
            · have h1 := hpathA_adj (1 + 2 * t) (by omega)
              rw [show roseN ms' + (1 + 2 * t) = roseN ms' + 1 + 2 * t by omega,
                  show roseN ms' + 1 + 2 * t + 1 = roseN ms' + 2 + 2 * t by omega] at h1; exact h1
          · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; exact hpathB_adj (2 * t) (by omega))
        (hblk (ps0_no0 ++ psA) psB
          (hblk ps0_no0 psA hps0_no0_disj hdA (fun p hp q hq => by
            have h1 := hps0_no0_prop p hp
            simp only [psA, List.mem_cons, List.mem_map, List.mem_range] at hq
            rcases hq with rfl | ⟨t, _, rfl⟩ <;> omega))
          hdB (fun p hp q hq => by
            rw [List.mem_append] at hp; rcases List.mem_map.mp hq with ⟨t2, ht2, rfl⟩; rw [List.mem_range] at ht2
            rcases hp with hp | hp
            · have h1 := hps0_no0_prop p hp; omega
            · simp only [psA, List.mem_cons, List.mem_map, List.mem_range] at hp
              rcases hp with rfl | ⟨t1, ht1, rfl⟩ <;> omega))
      simp only [psA, psB, List.length_append, List.length_cons, List.length_map, List.length_range, hps0_no0_len] at hle; omega

/-! ## Section 3: Barbell Graphs `barbellGraph m n hm hn` & Cut-Tree Isos -/

/-- Barbell graph `C_m - e^* - C_n` (`m, n ≥ 3`):
    - Left cycle `C_m` on `0 .. m - 1`, edges `0 .. m - 1`;
    - Right cycle `C_n` on `m .. m + n - 1`, edges `m .. m + n - 1`;
    - Bridge `e^* = (0, m)` at edge index `m + n`. -/
def barbellGraph (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n) : FinGraph where
  n := m + n
  edges :=
    (List.range m).map (fun i => (i, (i + 1) % m)) ++
    (List.range n).map (fun j => (m + j, m + (j + 1) % n)) ++
    [(0, m)]
  wf_lt := by
    intro e he; rw [List.mem_append, List.mem_append] at he
    rcases he with (h | h) | h
    · rcases List.mem_map.mp h with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      have hmod : (i + 1) % m < m := Nat.mod_lt _ (by omega)
      have hne : i ≠ (i + 1) % m := by
        by_cases hlt : i + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show i + 1 = m by omega, Nat.mod_self]; omega
      exact ⟨by omega, by omega, hne⟩
    · rcases List.mem_map.mp h with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have hmod : (j + 1) % n < n := Nat.mod_lt _ (by omega)
      have hne : j ≠ (j + 1) % n := by
        by_cases hlt : j + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show j + 1 = n by omega, Nat.mod_self]; omega
      exact ⟨by omega, by omega, by omega⟩
    · simp at h; subst h; exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append, List.nodup_append]
    have hndL : ((List.range m).map (fun i => (i, (i + 1) % m))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, (i + 1) % m))).Nodup := by
        intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
          intro hL; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hL.2⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hp⟩
          have hba : b = a := congrArg Prod.fst hp
          exact hL.1 (hba ▸ hb)
      exact haux _ List.nodup_range
    have hndR : ((List.range n).map (fun j => (m + j, m + (j + 1) % n))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun j => (m + j, m + (j + 1) % n))).Nodup := by
        intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
          intro hL; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hL.2⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hp⟩
          have : b = a := by have := congrArg Prod.fst hp; omega
          exact hL.1 (this ▸ hb)
      exact haux _ List.nodup_range
    refine ⟨⟨hndL, hndR, fun x hx y hy heq => ?_⟩, by simp, fun x hx y hy heq => ?_⟩
    · subst heq; rcases List.mem_map.mp hx with ⟨i, hi, h1⟩; rcases List.mem_map.mp hy with ⟨j, _, h2⟩
      rw [List.mem_range] at hi; rw [← h1] at h2; have := congrArg Prod.fst h2; omega
    · subst heq; simp only [List.mem_singleton] at hy; subst hy
      rw [List.mem_append] at hx; rcases hx with h | h <;> rcases List.mem_map.mp h with ⟨i, hi, h1⟩ <;> rw [List.mem_range] at hi
      · have := congrArg Prod.snd h1; dsimp only at this; have := Nat.mod_lt (i + 1) (by omega : 0 < m); omega
      · have := congrArg Prod.fst h1; dsimp only at this; omega
  wf_no_rev := by
    intro e he hrev
    have hL : ∀ i < m, ∀ j < m, (i, (i + 1) % m) = ((j + 1) % m, j) → False := by
      intro i hi j hj hp
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp only at h1 h2
      by_cases hlt1 : i + 1 < m <;> by_cases hlt2 : j + 1 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h2; rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · rw [Nat.mod_eq_of_lt hlt1] at h2; rw [show j + 1 = m by omega, Nat.mod_self] at h1; omega
      · rw [show i + 1 = m by omega, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · rw [show i + 1 = m by omega, Nat.mod_self] at h2; rw [show j + 1 = m by omega, Nat.mod_self] at h1; omega
    have hR : ∀ i < n, ∀ j < n, (m + i, m + (i + 1) % n) = (m + (j + 1) % n, m + j) → False := by
      intro i hi j hj hp
      have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp only at h1 h2
      by_cases hlt1 : i + 1 < n <;> by_cases hlt2 : j + 1 < n
      · rw [Nat.mod_eq_of_lt hlt1] at h2; rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · rw [Nat.mod_eq_of_lt hlt1] at h2; rw [show j + 1 = n by omega, Nat.mod_self] at h1; omega
      · rw [show i + 1 = n by omega, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · rw [show i + 1 = n by omega, Nat.mod_self] at h2; rw [show j + 1 = n by omega, Nat.mod_self] at h1; omega
    rw [List.mem_append, List.mem_append] at he hrev
    rcases he with (h1 | h1) | h1 <;> rcases hrev with (h2 | h2) | h2
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩; rcases List.mem_map.mp h2 with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj; exact hL i hi j hj (Prod.ext (congrArg Prod.snd hp).symm (congrArg Prod.fst hp).symm)
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩; rcases List.mem_map.mp h2 with ⟨j, _, hp⟩
      rw [List.mem_range] at hi; have := congrArg Prod.snd hp; omega
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩; simp only [List.mem_singleton] at h2
      rw [List.mem_range] at hi; have := congrArg Prod.snd h2; dsimp only at this; omega
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨j, hj, hp⟩
      rw [List.mem_range] at hj; have := congrArg Prod.fst hp; dsimp only at this; have := Nat.mod_lt (j + 1) (by omega : 0 < m); omega
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩; rcases List.mem_map.mp h2 with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj; exact hR i hi j hj (Prod.ext (congrArg Prod.snd hp).symm (congrArg Prod.fst hp).symm)
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; simp only [List.mem_singleton] at h2
      have := congrArg Prod.fst h2; dsimp only at this; omega
    · simp only [List.mem_singleton] at h1; subst h1; rcases List.mem_map.mp h2 with ⟨j, hj, hp⟩
      rw [List.mem_range] at hj; have := congrArg Prod.fst hp; dsimp only at this; omega
    · simp only [List.mem_singleton] at h1; subst h1; rcases List.mem_map.mp h2 with ⟨j, _, hp⟩
      have := congrArg Prod.snd hp; dsimp only at this; omega
    · simp only [List.mem_singleton] at h1 h2; subst h1; have := congrArg Prod.fst h2; dsimp only at this; omega

theorem barbellGraph_n {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (barbellGraph m n hm hn).n = m + n := rfl

theorem barbellGraph_edges_length {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (barbellGraph m n hm hn).edges.length = m + n + 1 := by
  simp [barbellGraph]; omega

theorem barbellGraph_adj_iff {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (u v : Nat) :
    (barbellGraph m n hm hn).adj u v ↔
      (u < m ∧ v < m ∧ (v = (u + 1) % m ∨ u = (v + 1) % m)) ∨
      (m ≤ u ∧ u < m + n ∧ m ≤ v ∧ v < m + n ∧ (v - m = (u - m + 1) % n ∨ u - m = (v - m + 1) % n)) ∨
      (u = 0 ∧ v = m) ∨ (u = m ∧ v = 0) := by
  simp only [barbellGraph, FinGraph.adj, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · rintro (((⟨i, hi, h⟩ | ⟨j, hj, h⟩) | h) | ((⟨i, hi, h⟩ | ⟨j, hj, h⟩) | h))
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inl ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by have := Nat.mod_lt (j + 1) (by omega : 0 < n); omega, Or.inl (by simp)⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inl ⟨Nat.mod_lt _ (by omega), hi, Or.inr rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨by omega, by have := Nat.mod_lt (j + 1) (by omega : 0 < n); omega, by omega, by omega, Or.inr (by simp)⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨hu, hv, rfl | rfl⟩ | ⟨hu1, hu2, hv1, hv2, h1 | h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨v, hv, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨u - m, by omega, Prod.ext (by omega) (by omega)⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨v - m, by omega, Prod.ext (by omega) (by omega)⟩))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)

/-- Left-right symmetry isomorphism `barbellGraph m n ≅ barbellGraph n m` (`0 ↦ n`, `m ↦ 0`)! -/
noncomputable def barbellGraph_swap_iso {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    GraphIso (barbellGraph m n hm hn) (barbellGraph n m hn hm) :=
  graphIso_of_vertBij (by rw [barbellGraph_n, barbellGraph_n]; omega)
    (fun v => if v < m then n + v else v - m)
    (fun w => if w < n then m + w else w - n)
    (fun v hv => by rw [barbellGraph_n] at hv ⊢; split <;> omega)
    (fun w hw => by rw [barbellGraph_n] at hw ⊢; split <;> omega)
    (fun v hv => by rw [barbellGraph_n] at hv; by_cases h : v < m <;> simp [h, show ¬ (n + v < n) by omega, show v - m < n by omega]; omega)
    (fun w hw => by rw [barbellGraph_n] at hw; by_cases h : w < n <;> simp [h, show ¬ (m + w < m) by omega, show w - n < m by omega]; omega)
    (fun u v hu hv => by
      rw [barbellGraph_n] at hu hv
      rw [barbellGraph_adj_iff hm hn, barbellGraph_adj_iff hn hm]
      by_cases hu' : u < m <;> by_cases hv' : v < m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hu'), ite_eq_left_of_eq_true _ _ (eq_true hv')]; constructor
        · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩); exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simpa using h⟩); omega; omega; omega
        · rintro (⟨h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩); omega; exact Or.inl ⟨hu', hv', by simpa using h⟩; omega; omega
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hu'), ite_eq_right_of_eq_false _ _ (eq_false hv')]; constructor
        · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨h, _⟩); omega; omega; exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)); omega
        · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩); omega; omega; omega; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu'), ite_eq_left_of_eq_true _ _ (eq_true hv')]; constructor
        · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl⟩); omega; omega; omega; exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
        · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h, _⟩); omega; omega; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)); omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu'), ite_eq_right_of_eq_false _ _ (eq_false hv')]; constructor
        · rintro (⟨h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩); omega; exact Or.inl ⟨by omega, by omega, h⟩; omega; omega
        · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩); exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, h⟩); omega; omega; omega)

theorem barbellGraph_deg {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) {v : Nat} (hv : v < m + n) :
    (barbellGraph m n hm hn).deg v = if v = 0 ∨ v = m then 3 else 2 := by
  let G := barbellGraph m n hm hn
  rw [deg_eq_neighbors_length]
  by_cases hvm : v < m
  · let p := (v + m - 1) % m; let q := (v + 1) % m
    have hpq : p ≠ q := (mod_pred_ne_succ hm hvm)
    have hpm : p ≠ m := by have := Nat.mod_lt (v + m - 1) (by omega : 0 < m); omega
    have hqm : q ≠ m := by have := Nat.mod_lt (v + 1) (by omega : 0 < m); omega
    have hcyc_nb : ∀ w, w < m ∧ (w = (v + 1) % m ∨ v = (w + 1) % m) ↔ w = p ∨ w = q := fun w => by
      constructor
      · rintro ⟨hw, rfl | hv'⟩
        · exact Or.inr rfl
        · left; have h1 : ((v + m - 1) % m + 1) % m = (w + 1) % m := by rw [mod_pred_succ hm hvm, hv']
          have hlt := Nat.mod_lt (v + m - 1) (by omega : 0 < m)
          by_cases ha : (v + m - 1) % m + 1 < m <;> by_cases hb : w + 1 < m
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
          · rw [Nat.mod_eq_of_lt ha, show w + 1 = m by omega, Nat.mod_self] at h1; omega
          · rw [show (v + m - 1) % m + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1; omega
          · omega
      · rintro (rfl | rfl)
        · exact ⟨Nat.mod_lt _ (by omega), Or.inr (mod_pred_succ hm hvm).symm⟩
        · exact ⟨Nat.mod_lt _ (by omega), Or.inl rfl⟩
    by_cases hv0 : v = 0
    · subst hv0; simp only [true_or, ite_true]
      have hiff : ∀ w, w ∈ G.neighbors 0 ↔ w ∈ [p, q, m] := fun w => by
        rw [mem_neighbors_iff, barbellGraph_adj_iff hm hn]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨_, hw, h⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
          · rcases (hcyc_nb w).mp ⟨hw, h⟩ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · omega
          · exact Or.inr (Or.inr rfl)
          · omega
        · rintro (hw | hw | hw) <;> rw [hw]
          · have := (hcyc_nb p).mpr (Or.inl rfl); exact Or.inl ⟨by omega, this.1, this.2⟩
          · have := (hcyc_nb q).mpr (Or.inr rfl); exact Or.inl ⟨by omega, this.1, this.2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
      have hlen := nodup_length_eq (neighbors_nodup G 0) (by simp [hpq, hpm, hqm]) hiff; simpa using hlen
    · simp only [hv0, show v ≠ m by omega, or_self, ite_false]
      have hiff : ∀ w, w ∈ G.neighbors v ↔ w ∈ [p, q] := fun w => by
        rw [mem_neighbors_iff, barbellGraph_adj_iff hm hn]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨_, hw, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩); exact (hcyc_nb w).mp ⟨hw, h⟩; omega; exact (hv0 h).elim; omega
        · rintro (hw | hw) <;> rw [hw]; have := (hcyc_nb p).mpr (Or.inl rfl); exact Or.inl ⟨hvm, this.1, this.2⟩
          have := (hcyc_nb q).mpr (Or.inr rfl); exact Or.inl ⟨hvm, this.1, this.2⟩
      have hlen := nodup_length_eq (neighbors_nodup G v) (by simp [hpq]) hiff; simpa using hlen
  · -- Right cycle `m ≤ v < m + n`: transport via `barbellGraph_swap_iso`!
    have h1 := graphIso_deg_eq (barbellGraph_swap_iso hm hn) v hv
    rw [← deg_eq_neighbors_length, h1]
    have hsw : (barbellGraph_swap_iso hm hn).vfwd v = v - m := by simp [barbellGraph_swap_iso, graphIso_of_vertBij, hvm]
    rw [hsw]
    -- Reapply the left-cycle formula on `barbellGraph n m hn hm` for `v - m < n`!
    let v' := v - m
    have hv' : v' < n := by omega
    let p := (v' + n - 1) % n; let q := (v' + 1) % n
    have hpq : p ≠ q := mod_pred_ne_succ hn hv'
    have hpn : p ≠ n := by have := Nat.mod_lt (v' + n - 1) (by omega : 0 < n); omega
    have hqn : q ≠ n := by have := Nat.mod_lt (v' + 1) (by omega : 0 < n); omega
    have hcyc_nb : ∀ w, w < n ∧ (w = (v' + 1) % n ∨ v' = (w + 1) % n) ↔ w = p ∨ w = q := fun w => by
      constructor
      · rintro ⟨hw, rfl | hv2⟩
        · exact Or.inr rfl
        · left; have h1' : ((v' + n - 1) % n + 1) % n = (w + 1) % n := by rw [mod_pred_succ hn hv', hv2]
          have hlt := Nat.mod_lt (v' + n - 1) (by omega : 0 < n)
          by_cases ha : (v' + n - 1) % n + 1 < n <;> by_cases hb : w + 1 < n
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1'; omega
          · rw [Nat.mod_eq_of_lt ha, show w + 1 = n by omega, Nat.mod_self] at h1'; omega
          · rw [show (v' + n - 1) % n + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1'; omega
          · omega
      · rintro (rfl | rfl)
        · exact ⟨Nat.mod_lt _ (by omega), Or.inr (mod_pred_succ hn hv').symm⟩
        · exact ⟨Nat.mod_lt _ (by omega), Or.inl rfl⟩
    rw [deg_eq_neighbors_length]
    by_cases hv_m : v = m
    · rw [hv_m]; simp only [or_true, ite_true]
      have hv'0 : v' = 0 := by omega
      have hiff : ∀ w, w ∈ (barbellGraph n m hn hm).neighbors v' ↔ w ∈ [p, q, n] := fun w => by
        rw [mem_neighbors_iff, barbellGraph_adj_iff hn hm]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨_, hw, h⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
          · rcases (hcyc_nb w).mp ⟨hw, h⟩ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · omega
          · exact Or.inr (Or.inr rfl)
          · omega
        · rintro (hw | hw | hw) <;> rw [hw]
          · have := (hcyc_nb p).mpr (Or.inl rfl); exact Or.inl ⟨hv', this.1, this.2⟩
          · have := (hcyc_nb q).mpr (Or.inr rfl); exact Or.inl ⟨hv', this.1, this.2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hv'0, rfl⟩))
      have hlen := nodup_length_eq (neighbors_nodup _ v') (by simp [hpq, hpn, hqn]) hiff
      rw [Nat.sub_self, ← hv'0]; simpa using hlen
    · simp only [show v ≠ 0 by omega, hv_m, or_self, ite_false]
      have hv'ne0 : v' ≠ 0 := by omega
      have hiff : ∀ w, w ∈ (barbellGraph n m hn hm).neighbors v' ↔ w ∈ [p, q] := fun w => by
        rw [mem_neighbors_iff, barbellGraph_adj_iff hn hm]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨_, hw, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩); exact (hcyc_nb w).mp ⟨hw, h⟩; omega; exact (hv'ne0 h).elim; omega
        · rintro (rfl | rfl); have := (hcyc_nb p).mpr (Or.inl rfl); exact Or.inl ⟨hv', this.1, this.2⟩
          have := (hcyc_nb q).mpr (Or.inr rfl); exact Or.inl ⟨hv', this.1, this.2⟩
      have hlen := nodup_length_eq (neighbors_nodup _ v') (by simp [hpq]) hiff; simpa using hlen

/-- **Exact matching number of `barbellGraph m n hm hn`:**
    `ν = m / 2 + n / 2 + (if m % 2 = 1 ∧ n % 2 = 1 then 1 else 0)`! -/
theorem barbellGraph_nu {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (barbellGraph m n hm hn).nu = m / 2 + n / 2 + (if m % 2 = 1 ∧ n % 2 = 1 then 1 else 0) := by
  let G := barbellGraph m n hm hn
  change G.nu = _
  apply Nat.le_antisymm
  · -- Upper bound:
    rcases exists_max_matching G with ⟨M, hM, hMlen⟩
    rcases matching_to_pairs_idx hM with ⟨ps, hplen, hpadj, hpdisj⟩
    let isBridge (p : Nat × Nat) : Bool := decide ((p.1 = 0 ∧ p.2 = m) ∨ (p.1 = m ∧ p.2 = 0))
    let isLeft (p : Nat × Nat) : Bool := decide (p.1 < m ∧ p.2 < m)
    let isRight (p : Nat × Nat) : Bool := decide (m ≤ p.1 ∧ m ≤ p.2)
    have hdisj_filt : ∀ (q : Nat × Nat → Bool),
        ∀ a b (ha : a < (ps.filter q).length) (hb : b < (ps.filter q).length), a ≠ b →
          (ps.filter q)[a].1 ≠ (ps.filter q)[b].1 ∧ (ps.filter q)[a].1 ≠ (ps.filter q)[b].2 ∧
          (ps.filter q)[a].2 ≠ (ps.filter q)[b].1 ∧ (ps.filter q)[a].2 ≠ (ps.filter q)[b].2 :=
      fun q => disj_idx_filter ps q hpdisj
    have hpart : (ps.filter isLeft).length + (ps.filter isRight).length + (ps.filter isBridge).length = ps.length := by
      apply filter_partition3_length ps isLeft isRight isBridge
      intro p hp
      rcases (barbellGraph_adj_iff hm hn p.1 p.2).mp (hpadj p hp) with ⟨h1, h2, _⟩ | ⟨h1, _, h2, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [isLeft, isRight, isBridge, h1, h2, show ¬ (m ≤ p.1) by omega, show ¬ (p.2 = m) by omega, show ¬ (p.1 = m) by omega]
      · simp [isLeft, isRight, isBridge, h1, h2, show ¬ (p.1 < m) by omega, show ¬ (p.1 = 0) by omega, show ¬ (p.2 = 0) by omega]
      · simp [isLeft, isRight, isBridge, h1, h2, show ¬ (m < m) by omega, show ¬ (m ≤ 0) by omega]
      · simp [isLeft, isRight, isBridge, h1, h2, show ¬ (m < m) by omega, show ¬ (m ≤ 0) by omega]
    by_cases hbr : (ps.filter isBridge).length = 0
    · have hL := pairs_in_interval_le (ps.filter isLeft) (hdisj_filt isLeft)
        (fun p hp => adj_ne (hpadj p (List.mem_filter.mp hp).1)) (b := 0) (len := m)
        (fun p hp => by have h := decide_eq_true_eq.mp (List.mem_filter.mp hp).2; omega)
      have hR := pairs_in_interval_le (ps.filter isRight) (hdisj_filt isRight)
        (fun p hp => adj_ne (hpadj p (List.mem_filter.mp hp).1)) (b := m) (len := n)
        (fun p hp => by have h := decide_eq_true_eq.mp (List.mem_filter.mp hp).2; have hlt := adj_lt (hpadj p (List.mem_filter.mp hp).1); change p.1 < m + n ∧ p.2 < m + n at hlt; omega)
      by_cases hoo : m % 2 = 1 ∧ n % 2 = 1 <;> simp [hoo] <;> omega
    · -- Bridge is in `ps` (`(ps.filter isBridge).length = 1`): left pairs lie in `[1, m)`, right pairs lie in `[m + 1, m + n)`!
      have hbr1 : (ps.filter isBridge).length = 1 := by
        apply Nat.le_antisymm _ (by omega)
        apply Classical.byContradiction; intro hgt
        have hd01 := hdisj_filt isBridge 0 1 (by omega) (by omega) (by omega)
        have hz0 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (by omega : 0 < (ps.filter isBridge).length))).2
        have hz1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (by omega : 1 < (ps.filter isBridge).length))).2
        rcases hz0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hz1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hd01.1 (a1.trans b1.symm)
        · exact hd01.2.1 (a1.trans b2.symm)
        · exact hd01.2.2.1 (a2.trans b1.symm)
        · exact hd01.2.2.2 (a2.trans b2.symm)
      have hb_mem : (ps.filter isBridge)[0]'(by omega) ∈ ps := (List.mem_filter.mp (List.getElem_mem (by omega))).1
      rcases List.getElem_of_mem hb_mem with ⟨ib, hib, hib_eq⟩
      have hb_is := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem (by omega : 0 < (ps.filter isBridge).length))).2
      rw [← hib_eq] at hb_is
      have hno_0m : ∀ p ∈ ps, isBridge p = false → p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ m ∧ p.2 ≠ m := by
        intro p hp hnb
        rcases List.getElem_of_mem hp with ⟨ip, hip, rfl⟩
        have hne_i : ip ≠ ib := fun e => by subst e; rw [show isBridge (ps[ip]'hip) = true by simp [isBridge, hb_is]] at hnb; cases hnb
        have hd := hpdisj ip ib hip hib hne_i
        rcases hb_is with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [← h1]; exact hd.1, by rw [← h1]; exact hd.2.2.1, by rw [← h2]; exact hd.2.1, by rw [← h2]; exact hd.2.2.2⟩
        · exact ⟨by rw [← h2]; exact hd.2.1, by rw [← h2]; exact hd.2.2.2, by rw [← h1]; exact hd.1, by rw [← h1]; exact hd.2.2.1⟩
      have hL := pairs_in_interval_le (ps.filter isLeft) (hdisj_filt isLeft)
        (fun p hp => adj_ne (hpadj p (List.mem_filter.mp hp).1)) (b := 1) (len := m - 1)
        (fun p hp => by
          rcases List.mem_filter.mp hp with ⟨hp', hl⟩; simp only [isLeft, decide_eq_true_eq] at hl
          have hnb : isBridge p = false := by simp [isBridge, show p.1 ≠ m by omega, show p.2 ≠ m by omega]
          have h0m := hno_0m p hp' hnb; omega)
      have hR := pairs_in_interval_le (ps.filter isRight) (hdisj_filt isRight)
        (fun p hp => adj_ne (hpadj p (List.mem_filter.mp hp).1)) (b := m + 1) (len := n - 1)
        (fun p hp => by
          rcases List.mem_filter.mp hp with ⟨hp', hr⟩; simp only [isRight, decide_eq_true_eq] at hr
          have hlt := adj_lt (hpadj p hp'); change p.1 < m + n ∧ p.2 < m + n at hlt
          have hnb : isBridge p = false := by simp [isBridge, show p.1 ≠ 0 by omega, show p.2 ≠ 0 by omega]
          have h0m := hno_0m p hp' hnb; omega)
      by_cases hoo : m % 2 = 1 ∧ n % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hoo)]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hoo), Nat.add_zero]; omega
  · -- Lower bound: construct explicit matching!
    have hblk : ∀ (A B : List (Nat × Nat)),
        (∀ x y (hx : x < A.length) (hy : y < A.length), x ≠ y → A[x].1 ≠ A[y].1 ∧ A[x].1 ≠ A[y].2 ∧ A[x].2 ≠ A[y].1 ∧ A[x].2 ≠ A[y].2) →
        (∀ x y (hx : x < B.length) (hy : y < B.length), x ≠ y → B[x].1 ≠ B[y].1 ∧ B[x].1 ≠ B[y].2 ∧ B[x].2 ≠ B[y].1 ∧ B[x].2 ≠ B[y].2) →
        (∀ p ∈ A, ∀ q ∈ B, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
        ∀ x y (hx : x < (A ++ B).length) (hy : y < (A ++ B).length), x ≠ y →
          (A ++ B)[x].1 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].1 ≠ (A ++ B)[y].2 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].1 ∧ (A ++ B)[x].2 ≠ (A ++ B)[y].2 := by
      intro A B hA hB hAB x y hx hy hxy; rw [List.length_append] at hx hy
      by_cases hx1 : x < A.length <;> by_cases hy1 : y < A.length
      · rw [List.getElem_append_left hx1, List.getElem_append_left hy1]; exact hA x y hx1 hy1 hxy
      · rw [List.getElem_append_left hx1, List.getElem_append_right (by omega : A.length ≤ y)]; exact hAB _ (List.getElem_mem hx1) _ (List.getElem_mem (by omega : y - A.length < B.length))
      · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_left hy1]
        have h := hAB _ (List.getElem_mem hy1) _ (List.getElem_mem (by omega : x - A.length < B.length)); exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      · rw [List.getElem_append_right (by omega : A.length ≤ x), List.getElem_append_right (by omega : A.length ≤ y)]
        exact hB (x - A.length) (y - A.length) (by omega) (by omega) (by omega)
    by_cases hoo : m % 2 = 1 ∧ n % 2 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoo)]
      let psL := (List.range (m / 2)).map (fun t => (1 + 2 * t, 2 + 2 * t))
      let psR := (List.range (n / 2)).map (fun t => (m + 1 + 2 * t, m + 2 + 2 * t))
      let psAll := [(0, m)] ++ psL ++ psR
      have hd0 : ∀ x y (hx : x < ([(0, m)] : List (Nat × Nat)).length) (hy : y < ([(0, m)] : List (Nat × Nat)).length), x ≠ y →
          ([(0, m)] : List (Nat × Nat))[x].1 ≠ ([(0, m)] : List (Nat × Nat))[y].1 ∧
          ([(0, m)] : List (Nat × Nat))[x].1 ≠ ([(0, m)] : List (Nat × Nat))[y].2 ∧
          ([(0, m)] : List (Nat × Nat))[x].2 ≠ ([(0, m)] : List (Nat × Nat))[y].1 ∧
          ([(0, m)] : List (Nat × Nat))[x].2 ≠ ([(0, m)] : List (Nat × Nat))[y].2 := by
        intro x y hx hy hxy; simp at hx hy; omega
      have hdL : ∀ x y (hx : x < psL.length) (hy : y < psL.length), x ≠ y → psL[x].1 ≠ psL[y].1 ∧ psL[x].1 ≠ psL[y].2 ∧ psL[x].2 ≠ psL[y].1 ∧ psL[x].2 ≠ psL[y].2 := by
        intro x y hx hy hxy; simp only [psL, List.length_map, List.length_range] at hx hy; simp only [psL, List.getElem_map, List.getElem_range]; omega
      have hdR : ∀ x y (hx : x < psR.length) (hy : y < psR.length), x ≠ y → psR[x].1 ≠ psR[y].1 ∧ psR[x].1 ≠ psR[y].2 ∧ psR[x].2 ≠ psR[y].1 ∧ psR[x].2 ≠ psR[y].2 := by
        intro x y hx hy hxy; simp only [psR, List.length_map, List.length_range] at hx hy; simp only [psR, List.getElem_map, List.getElem_range]; omega
      have hle := nu_ge_of_pairs_idx G psAll
        (fun p hp => by
          rw [List.mem_append, List.mem_append] at hp; rcases hp with (hp | hp) | hp
          · simp at hp; subst hp; exact (barbellGraph_adj_iff hm hn 0 m).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
            exact (barbellGraph_adj_iff hm hn _ _).mpr (Or.inl ⟨by omega, by omega, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩)
          · rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
            exact (barbellGraph_adj_iff hm hn _ _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by rw [show m + 1 + 2 * t - m + 1 = 2 + 2 * t by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩)))
        (hblk ([(0, m)] ++ psL) psR
          (hblk [(0, m)] psL hd0 hdL (fun p hp q hq => by simp at hp; subst hp; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht; omega))
          hdR (fun p hp q hq => by
            rw [List.mem_append] at hp; rcases List.mem_map.mp hq with ⟨t2, ht2, rfl⟩; rw [List.mem_range] at ht2
            rcases hp with hp | hp
            · simp at hp; subst hp; omega
            · rcases List.mem_map.mp hp with ⟨t1, ht1, rfl⟩; rw [List.mem_range] at ht1; omega))
      simp only [psAll, psL, psR, List.length_append, List.length_singleton, List.length_map, List.length_range] at hle; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoo), Nat.add_zero]
      let psL := (List.range (m / 2)).map (fun t => (2 * t, 2 * t + 1))
      let psR := (List.range (n / 2)).map (fun t => (m + 2 * t, m + 2 * t + 1))
      have hdL : ∀ x y (hx : x < psL.length) (hy : y < psL.length), x ≠ y → psL[x].1 ≠ psL[y].1 ∧ psL[x].1 ≠ psL[y].2 ∧ psL[x].2 ≠ psL[y].1 ∧ psL[x].2 ≠ psL[y].2 := by
        intro x y hx hy hxy; simp only [psL, List.length_map, List.length_range] at hx hy; simp only [psL, List.getElem_map, List.getElem_range]; omega
      have hdR : ∀ x y (hx : x < psR.length) (hy : y < psR.length), x ≠ y → psR[x].1 ≠ psR[y].1 ∧ psR[x].1 ≠ psR[y].2 ∧ psR[x].2 ≠ psR[y].1 ∧ psR[x].2 ≠ psR[y].2 := by
        intro x y hx hy hxy; simp only [psR, List.length_map, List.length_range] at hx hy; simp only [psR, List.getElem_map, List.getElem_range]; omega
      have hle := nu_ge_of_pairs_idx G (psL ++ psR)
        (fun p hp => by
          rw [List.mem_append] at hp; rcases hp with hp | hp <;> rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩ <;> rw [List.mem_range] at ht
          · exact (barbellGraph_adj_iff hm hn _ _).mpr (Or.inl ⟨by omega, by omega, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)])⟩)
          · exact (barbellGraph_adj_iff hm hn _ _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by rw [show m + 2 * t - m + 1 = 2 * t + 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩)))
        (hblk psL psR hdL hdR (fun p hp q hq => by
          rcases List.mem_map.mp hp with ⟨t1, ht1, rfl⟩; rcases List.mem_map.mp hq with ⟨t2, ht2, rfl⟩
          rw [List.mem_range] at ht1 ht2; omega))
      simp only [psL, psR, List.length_append, List.length_map, List.length_range] at hle; exact hle

/-- Deleting the bridge `j = m + n` of `barbellGraph m n` yields a disjoint union `C_m ⊔ C_n`:
    it is a pseudoforest with `nu = m / 2 + n / 2`, AND its `[0, m]`-pinned function is variable-equivalent
    to `conj (shiftFn (2 * m) (restrictFn (protectedFn (cycleGraph n)) 0 false)) (restrictFn (protectedFn (cycleGraph m)) 0 false)`! -/
theorem barbellGraph_deleteBridge_props {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    let G := barbellGraph m n hm hn
    let H := G.deleteEdge (m + n)
    IsPseudoforest H ∧ H.nu = m / 2 + n / 2 ∧
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      pinSwitches (protectedFn H) [0, m] (fun y => env (φ y)) =
        conj (shiftFn (2 * m) (restrictFn (protectedFn (cycleGraph n)) 0 false))
             (restrictFn (protectedFn (cycleGraph m)) 0 false) env := by
  intro G H
  have hj_br : m + n < G.edges.length := by rw [barbellGraph_edges_length]; omega
  have hbr_eq : G.edges[m + n]'hj_br = (0, m) := by
    simp only [G, barbellGraph]
    rw [List.getElem_append_right (by simp)]
    simp
  have hH_edges : H.edges =
      (List.range m).map (fun i => (i, (i + 1) % m)) ++
      (List.range n).map (fun j => (m + j, m + (j + 1) % n)) := by
    have hrem : ∀ (L : List (Nat × Nat)) (x : Nat × Nat), removeAt (L ++ [x]) L.length = L := by
      intro L x; induction L with | nil => rfl | cons a r ih => simp [removeAt, ih]
    have hlen : ((List.range m).map (fun i => (i, (i + 1) % m)) ++
                 (List.range n).map (fun j => (m + j, m + (j + 1) % n))).length = m + n := by simp
    change removeAt G.edges (m + n) = _
    simp only [G, barbellGraph]
    rw [← hlen, hrem]
  have hH_adj : ∀ u v, H.adj u v ↔
      (u < m ∧ v < m ∧ (v = (u + 1) % m ∨ u = (v + 1) % m)) ∨
      (m ≤ u ∧ u < m + n ∧ m ≤ v ∧ v < m + n ∧ (v - m = (u - m + 1) % n ∨ u - m = (v - m + 1) % n)) := by
    intro u v; rw [deleteEdge_adj_iff hj_br, barbellGraph_adj_iff hm hn, hbr_eq]
    constructor
    · rintro ⟨h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · rintro (⟨hu, hv, hcy⟩ | ⟨hu1, hu2, hv1, hv2, hcy⟩)
      · exact ⟨Or.inl ⟨hu, hv, hcy⟩, fun e => by have := congrArg Prod.snd e; dsimp only at this; omega, fun e => by have := congrArg Prod.snd e; dsimp only at this; omega⟩
      · exact ⟨Or.inr (Or.inl ⟨hu1, hu2, hv1, hv2, hcy⟩), fun e => by have := congrArg Prod.fst e; dsimp only at this; omega, fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
  -- Split `H` along `V1 = List.range m` (closed under `H.adj`) into `H1 ≅ cycleGraph m` and `H2 ≅ cycleGraph n`!
  let V1 := List.range m
  have hV1_nd : V1.Nodup := List.nodup_range
  have hV1_lt : ∀ v ∈ V1, v < H.n := fun v hv => by rw [List.mem_range] at hv; change v < m + n; omega
  have hV1_closed : ∀ v ∈ V1, ∀ w, H.adj v w → w ∈ V1 := fun v hv w hvw => by
    rw [List.mem_range] at hv ⊢; rcases (hH_adj v w).mp hvw with h | h <;> omega
  have hsp := disjoint_split_phi_and_equiv hV1_nd hV1_lt (by simp [V1]; omega) (by simp only [V1, List.length_range]; change m < m + n; omega) hV1_closed
  have hsp_p := disjoint_split_pseudo_and_cycleCount hV1_nd hV1_lt (by simp [V1]; omega) (by simp only [V1, List.length_range]; change m < m + n; omega) hV1_closed
  let V2 := (List.range H.n).filter (fun v => !V1.contains v)
  have hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
  have hV2_lt : ∀ v ∈ V2, v < H.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  let H1 := H.inducedSubgraph V1 hV1_nd hV1_lt
  let H2 := H.inducedSubgraph V2 hV2_nd hV2_lt
  have hV2_eq : V2 = (List.range n).map (fun j => m + j) := by
    have haux : ∀ k, (List.range (m + k)).filter (fun v => !(List.range m).contains v) = (List.range k).map (fun j => m + j) := by
      intro k; induction k with
      | zero =>
        apply List.eq_nil_iff_forall_not_mem.mpr; intro x hx
        rcases List.mem_filter.mp hx with ⟨h1, h2⟩
        rw [Nat.add_zero] at h1; rw [List.contains_iff_mem.mpr h1] at h2; cases h2
      | succ k' ih =>
        rw [show m + (k' + 1) = (m + k') + 1 by omega, List.range_succ, List.filter_append, ih,
            List.range_succ, List.map_append]
        congr 1; simp only [List.filter_cons, List.filter_nil, List.map_singleton]
        have hnot : (List.range m).contains (m + k') = false := by
          cases hc : (List.range m).contains (m + k'); rfl
          have := List.mem_range.mp (List.contains_iff_mem.mp hc); omega
        rw [hnot]; simp
    exact haux n
  have hH1_iso : GraphIso H1 (cycleGraph m) :=
    graphIso_of_vertBij (by change (List.range m).length = m; simp) id id
      (fun _ hv => by change _ < (List.range m).length at hv; rw [List.length_range] at hv; exact hv)
      (fun _ hv => by change _ < (List.range m).length; rw [List.length_range]; exact hv)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun a b ha hb => by
        change a < (List.range m).length at ha; change b < (List.range m).length at hb
        rw [inducedSubgraph_adj ha hb]; simp only [id, List.getElem_range]
        rw [hH_adj, List.length_range] at *
        have hc_adj : (cycleGraph m).adj a b ↔ a < m ∧ b < m ∧ (b = (a + 1) % m ∨ a = (b + 1) % m) := by
          simp only [FinGraph.adj, cycleGraph, hm, ite_true, List.mem_map, List.mem_range]
          constructor
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            · exact ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩
            · exact ⟨Nat.mod_lt _ (by omega), hi, Or.inr rfl⟩
          · rintro ⟨ha', hb', rfl | rfl⟩; exact Or.inl ⟨a, ha', rfl⟩; exact Or.inr ⟨b, hb', rfl⟩
        rw [hc_adj]; constructor
        · rintro (h | h); exact h; omega
        · exact Or.inl)
  have hH2_n : H2.n = n := by change V2.length = n; rw [hV2_eq, List.length_map, List.length_range]
  have hH2_iso : GraphIso H2 (cycleGraph n) :=
    graphIso_of_vertBij (by rw [hH2_n, cycleGraph_n]) id id
      (fun _ hv => by rw [hH2_n] at hv; exact hv)
      (fun _ hv => by rw [hH2_n]; exact hv)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun a b ha hb => by
        have ha' : a < V2.length := ha; have hb' : b < V2.length := hb
        have han : a < n := by rw [← hH2_n]; exact ha
        have hbn : b < n := by rw [← hH2_n]; exact hb
        rw [inducedSubgraph_adj ha' hb', hH_adj]
        have hget : ∀ k (hk : k < V2.length), V2[k]'hk = m + k := fun k hk => by
          have hk' : k < ((List.range n).map (fun j => m + j)).length := by rw [← hV2_eq]; exact hk
          have : V2[k]'hk = ((List.range n).map (fun j => m + j))[k]'hk' := by simp [hV2_eq]
          rw [this, List.getElem_map, List.getElem_range]
        rw [hget a ha', hget b hb']
        have hc_adj : (cycleGraph n).adj a b ↔ a < n ∧ b < n ∧ (b = (a + 1) % n ∨ a = (b + 1) % n) := by
          simp only [FinGraph.adj, cycleGraph, hn, ite_true, List.mem_map, List.mem_range]
          constructor
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            · exact ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩
            · exact ⟨Nat.mod_lt _ (by omega), hi, Or.inr rfl⟩
          · rintro ⟨ha1, hb1, rfl | rfl⟩; exact Or.inl ⟨a, ha1, rfl⟩; exact Or.inr ⟨b, hb1, rfl⟩
        simp only [id, hc_adj]; constructor
        · rintro (h | ⟨_, _, _, _, h⟩); omega; exact ⟨han, hbn, by simpa using h⟩
        · rintro ⟨_, _, h⟩; exact Or.inr ⟨by omega, by omega, by omega, by omega, by simpa using h⟩)
  -- `cycleGraph k` is a pseudoforest (`|E| = |V|` and connected) with `nu = k / 2`!
  have hcyc_pseudo : ∀ k (hk : 3 ≤ k), IsPseudoforest (cycleGraph k) := by
    intro k hk u hu
    have hreach : ∀ a < k, ∀ b < k, Reachable (cycleGraph k) a b := by
      have h0 : ∀ t < k, Reachable (cycleGraph k) 0 t := by
        intro t; induction t with | zero => intro _; exact reachable_refl (by rw [cycleGraph_n]; omega) | succ t' ih =>
          intro ht; apply reachable_trans (ih (by omega))
          apply reachable_of_adj; left; simp only [cycleGraph, hk, ite_true, List.mem_map, List.mem_range]
          exact ⟨t', by omega, by rw [Nat.mod_eq_of_lt ht]⟩
      intro a ha b hb; exact reachable_trans (reachable_symm (h0 a ha)) (h0 b hb)
    have hlen : (compVerts (cycleGraph k) u).length = k := by
      have hiff : ∀ v, v ∈ compVerts (cycleGraph k) u ↔ v ∈ List.range k := fun v => by
        rw [compVerts_mem_iff, List.mem_range]; exact ⟨fun h => h.2.1, fun hv => hreach u hu v hv⟩
      have := nodup_length_eq (compVerts_nodup _ u) List.nodup_range hiff; rwa [List.length_range] at this
    rcases inducedSubgraph_full_iso (compVerts_nodup (cycleGraph k) u) (compVerts_lt (cycleGraph k) u) hlen with ⟨iso, _⟩
    change (compGraph (cycleGraph k) u).edges.length ≤ (compGraph (cycleGraph k) u).n
    have h1 : (compGraph (cycleGraph k) u).n = k := iso.vn
    have h2 : (compGraph (cycleGraph k) u).edges.length = k := iso.en.trans (cycleGraph_edges_length hk)
    omega
  have hcyc_nu : ∀ k (hk : 3 ≤ k), (cycleGraph k).nu = k / 2 := by
    intro k hk; apply Nat.le_antisymm
    · have := two_mul_nu_le_n (cycleGraph k); rw [cycleGraph_n] at this; omega
    · let ps := (List.range (k / 2)).map (fun t => (2 * t, 2 * t + 1))
      have hle := nu_ge_of_pairs_idx (cycleGraph k) ps
        (fun p hp => by
          rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
          left; simp only [cycleGraph, hk, ite_true, List.mem_map, List.mem_range]
          exact ⟨2 * t, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩)
        (fun a b ha hb hab => by simp only [ps, List.length_map, List.length_range] at ha hb; simp only [ps, List.getElem_map, List.getElem_range]; omega)
      simp only [ps, List.length_map, List.length_range] at hle; exact hle
  -- `IsPseudoforest H`: since `H` is the disjoint union of `H1` (`≅ C_m`) and `H2` (`≅ C_n`)!
  have hH_pseudo : IsPseudoforest H := by
    intro u hu
    have hV2_closed : ∀ v ∈ V2, ∀ w, H.adj v w → w ∈ V2 := fun v hv w hvw =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (adj_lt hvw).2, by
        cases hc : V1.contains w; rfl
        have hw1 := List.contains_iff_mem.mp hc
        have hv1 := hV1_closed w hw1 v (adj_symm hvw)
        have := (List.mem_filter.mp hv).2; rw [List.contains_iff_mem.mpr hv1] at this; cases this⟩
    have hcomp_le : ∀ (V : List Nat) (hnd : V.Nodup) (hlt : ∀ v ∈ V, v < H.n)
        (hcl : ∀ v ∈ V, ∀ w, H.adj v w → w ∈ V), IsPseudoforest (H.inducedSubgraph V hnd hlt) →
        ∀ i (hi : i < V.length), (compGraph H (V[i]'hi)).edges.length ≤ (compGraph H (V[i]'hi)).n := by
      intro V hnd hlt hcl hpV i hi
      let Sub := H.inducedSubgraph V hnd hlt
      -- Every vertex in `compVerts H V[i]` lies in `V`!
      have hsub_V : ∀ v ∈ compVerts H (V[i]'hi), v ∈ V := fun v hv => by
        rcases (compVerts_mem_iff H _ v).mp hv with ⟨_, _, p, hw, _, hh, hl⟩
        have haux : ∀ q, IsWalk H q → (∀ a, q.head? = some a → a ∈ V) → ∀ z ∈ q, z ∈ V := by
          intro q; induction q with | nil => intro _ _ _ h; simp at h | cons a r ih =>
            intro hwq hhq z hz; rw [List.mem_cons] at hz; have ha := hhq a rfl
            rcases hz with rfl | hzr; exact ha
            cases r with | nil => simp at hzr | cons b t =>
              exact ih hwq.2 (fun b' hb' => by simp at hb'; subst hb'; exact hcl a ha b hwq.1) z hzr
        exact haux p hw (fun a ha => by rw [hh] at ha; cases ha; exact List.getElem_mem hi) v (List.mem_of_getLast? hl)
      have hmap_nd : ((compVerts Sub i).map (fun a => V.getD a 0)).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a < V.length) → (L.map (fun a => V.getD a 0)).Nodup := by
          intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
            intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
            rw [getD_eq_getElem V b 0 (hsub b (List.mem_cons_of_mem _ hb)), getD_eq_getElem V a 0 (hsub a (List.mem_cons_self ..))] at hba
            exact hL.1 ((nodup_getElem_inj hnd _ _ hba) ▸ hb)
        exact haux _ (compVerts_nodup Sub i) (compVerts_lt Sub i)
      have hiff : ∀ v, v ∈ (compVerts Sub i).map (fun a => V.getD a 0) ↔ v ∈ compVerts H (V[i]'hi) := fun v => by
        rw [List.mem_map, compVerts_mem_iff]; constructor
        · rintro ⟨a, ha, rfl⟩; have halt := compVerts_lt Sub i a ha
          rw [getD_eq_getElem V a 0 halt]
          exact (inducedSubgraph_reachable_iff hcl hi halt).mp ((compVerts_mem_iff Sub i a).mp ha)
        · intro hr; rcases List.getElem_of_mem (hsub_V v ((compVerts_mem_iff H _ v).mpr hr)) with ⟨a, ha, rfl⟩
          exact ⟨a, (compVerts_mem_iff Sub i a).mpr ((inducedSubgraph_reachable_iff hcl hi ha).mpr hr), getD_eq_getElem V a 0 ha⟩
      have hlen : (compGraph Sub i).n = (compGraph H (V[i]'hi)).n := by
        change (compVerts Sub i).length = (compVerts H (V[i]'hi)).length
        have := nodup_length_eq hmap_nd (compVerts_nodup H _) hiff; rwa [List.length_map] at this
      let isoC : GraphIso (compGraph Sub i) (compGraph H (V[i]'hi)) := graphIso_of_vertBij hlen
        (fun k => findPosAux (compVerts H (V[i]'hi)) 0 (V.getD ((compVerts Sub i).getD k 0) 0))
        (fun q => findPosAux (compVerts Sub i) 0 (findPosAux V 0 ((compVerts H (V[i]'hi)).getD q 0)))
        (fun k hk => by
          have hk' : k < (compVerts Sub i).length := hk
          have ha := compVerts_lt Sub i _ (List.getElem_mem hk')
          have hvG := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk', getD_eq_getElem V _ 0 ha⟩)
          rcases List.getElem_of_mem hvG with ⟨q, hq, hgq⟩
          rw [getD_eq_getElem _ k 0 hk', getD_eq_getElem V _ 0 ha, ← hgq]
          change findPosAux _ 0 _ < (compVerts H (V[i]'hi)).length
          rw [findPosAux_get (compVerts_nodup H _) 0 q hq]; omega)
        (fun q hq => by
          have hq' : q < (compVerts H (V[i]'hi)).length := hq
          rcases List.getElem_of_mem (hsub_V _ (List.getElem_mem hq')) with ⟨a, ha, hga⟩
          have haS : a ∈ compVerts Sub i := (compVerts_mem_iff Sub i a).mpr ((inducedSubgraph_reachable_iff hcl hi ha).mpr (hga ▸ (compVerts_mem_iff H _ _).mp (List.getElem_mem hq')))
          rcases List.getElem_of_mem haS with ⟨k, hk, hgk⟩
          rw [getD_eq_getElem _ q 0 hq', ← hga]
          have hfp1 : findPosAux V 0 (V[a]'ha) = a := by simpa using findPosAux_get hnd 0 a ha
          rw [hfp1, ← hgk]; change findPosAux _ 0 _ < (compVerts Sub i).length
          rw [findPosAux_get (compVerts_nodup Sub i) 0 k hk]; omega)
        (fun k hk => by
          have hk' : k < (compVerts Sub i).length := hk
          have ha := compVerts_lt Sub i _ (List.getElem_mem hk')
          have hvG := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk', getD_eq_getElem V _ 0 ha⟩)
          rcases List.getElem_of_mem hvG with ⟨q, hq, hgq⟩
          rw [getD_eq_getElem _ k 0 hk', getD_eq_getElem V _ 0 ha, ← hgq]
          have hfp1 : findPosAux (compVerts H (V[i]'hi)) 0 ((compVerts H (V[i]'hi))[q]'hq) = q := by
            simpa using findPosAux_get (compVerts_nodup H _) 0 q hq
          rw [hfp1, getD_eq_getElem _ q 0 hq, hgq]
          have hfp2 : findPosAux V 0 (V[(compVerts Sub i)[k]'hk']'ha) = (compVerts Sub i)[k]'hk' := by
            simpa using findPosAux_get hnd 0 _ ha
          rw [hfp2]; simpa using findPosAux_get (compVerts_nodup Sub i) 0 k hk')
        (fun q hq => by
          have hq' : q < (compVerts H (V[i]'hi)).length := hq
          rcases List.getElem_of_mem (hsub_V _ (List.getElem_mem hq')) with ⟨a, ha, hga⟩
          have haS : a ∈ compVerts Sub i := (compVerts_mem_iff Sub i a).mpr ((inducedSubgraph_reachable_iff hcl hi ha).mpr (hga ▸ (compVerts_mem_iff H _ _).mp (List.getElem_mem hq')))
          rcases List.getElem_of_mem haS with ⟨k, hk, hgk⟩
          rw [getD_eq_getElem _ q 0 hq', ← hga]
          have hfp1 : findPosAux V 0 (V[a]'ha) = a := by simpa using findPosAux_get hnd 0 a ha
          rw [hfp1, ← hgk]
          have hfp2 : findPosAux (compVerts Sub i) 0 ((compVerts Sub i)[k]'hk) = k := by
            simpa using findPosAux_get (compVerts_nodup Sub i) 0 k hk
          rw [hfp2, getD_eq_getElem _ k 0 hk, hgk, getD_eq_getElem V a 0 ha, hga]
          simpa using findPosAux_get (compVerts_nodup H _) 0 q hq')
        (fun k1 k2 hk1 hk2 => by
          have hk1' : k1 < (compVerts Sub i).length := hk1; have hk2' : k2 < (compVerts Sub i).length := hk2
          have ha1 := compVerts_lt Sub i _ (List.getElem_mem hk1'); have ha2 := compVerts_lt Sub i _ (List.getElem_mem hk2')
          rcases List.getElem_of_mem ((hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk1', getD_eq_getElem V _ 0 ha1⟩)) with ⟨q1, hq1, hg1⟩
          rcases List.getElem_of_mem ((hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk2', getD_eq_getElem V _ 0 ha2⟩)) with ⟨q2, hq2, hg2⟩
          rw [getD_eq_getElem _ k1 0 hk1', getD_eq_getElem _ k2 0 hk2', getD_eq_getElem V _ 0 ha1, getD_eq_getElem V _ 0 ha2, ← hg1, ← hg2]
          have hf1 : findPosAux (compVerts H (V[i]'hi)) 0 ((compVerts H (V[i]'hi))[q1]'hq1) = q1 := by
            simpa using findPosAux_get (compVerts_nodup H _) 0 q1 hq1
          have hf2 : findPosAux (compVerts H (V[i]'hi)) 0 ((compVerts H (V[i]'hi))[q2]'hq2) = q2 := by
            simpa using findPosAux_get (compVerts_nodup H _) 0 q2 hq2
          rw [hf1, hf2]
          change (compGraph Sub i).adj k1 k2 ↔ (compGraph H (V[i]'hi)).adj q1 q2
          rw [compGraph, compGraph, inducedSubgraph_adj hk1' hk2', inducedSubgraph_adj hq1 hq2, hg1, hg2, inducedSubgraph_adj ha1 ha2])
      have h1 : (compGraph Sub i).n = (compGraph H (V[i]'hi)).n := isoC.vn
      have h2 : (compGraph Sub i).edges.length = (compGraph H (V[i]'hi)).edges.length := isoC.en
      have hp : (compGraph Sub i).edges.length ≤ (compGraph Sub i).n := hpV i hi
      omega
    by_cases hum : u < m
    · have hu1 : u ∈ V1 := List.mem_range.mpr hum
      rcases List.getElem_of_mem hu1 with ⟨i, hi, hgi⟩
      rw [← hgi]; exact hcomp_le V1 hV1_nd hV1_lt hV1_closed (isPseudoforest_of_graphIso (graphIso_symm hH1_iso) (hcyc_pseudo m hm)) i hi
    · have hu2 : u ∈ V2 := List.mem_filter.mpr ⟨List.mem_range.mpr hu, by
        cases hc : V1.contains u; rfl; have := List.mem_range.mp (List.contains_iff_mem.mp hc); omega⟩
      rcases List.getElem_of_mem hu2 with ⟨i, hi, hgi⟩
      rw [← hgi]; exact hcomp_le V2 hV2_nd hV2_lt hV2_closed (isPseudoforest_of_graphIso (graphIso_symm hH2_iso) (hcyc_pseudo n hn)) i hi
  have hH_nu : H.nu = m / 2 + n / 2 := by
    have h1 := hsp.2.2.2.2.1; change H1.nu + H2.nu = H.nu at h1
    rw [← h1, nu_eq_of_graphIso hH1_iso, nu_eq_of_graphIso hH2_iso, hcyc_nu m hm, hcyc_nu n hn]
  -- Explicit variable map `φ` showing `pinSwitches (protectedFn H) [0, m]` ≅ `conj (shiftFn (2*m) (C_n|_{0=0})) (C_m|_{0=0})`!
  let φ (y : Nat) : Nat :=
    if y < m then y
    else if y < m + n then 2 * m + (y - m)
    else if y < m + n + m then m + (y - (m + n))
    else 2 * m + n + (y - (m + n + m))
  refine ⟨hH_pseudo, hH_nu, φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [pinSwitches_eval, conj, shiftFn, restrictFn, Bool.and_eq_true]
  rw [protectedFn_iff H, protectedFn_iff (cycleGraph n), protectedFn_iff (cycleGraph m)]
  have hHe_len : H.edges.length = m + n := by rw [hH_edges, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  have hcm_e : (cycleGraph m).edges.length = m := cycleGraph_edges_length hm
  have hcn_e : (cycleGraph n).edges.length = n := cycleGraph_edges_length hn
  have hHe_L : ∀ j (hj : j < m) (hjH : j < H.edges.length), H.edges[j]'hjH = (j, (j + 1) % m) := fun j hj hjH => by
    simp only [hH_edges]; rw [List.getElem_append_left (by simp; exact hj)]; simp
  have hHe_R : ∀ j (hj : j < n) (hjH : m + j < H.edges.length), H.edges[m + j]'hjH = (m + j, m + (j + 1) % n) := fun j hj hjH => by
    simp only [hH_edges]; rw [List.getElem_append_right (by simp)]; simp
  have hcm_get : ∀ j (hj : j < m) (hjc : j < (cycleGraph m).edges.length), (cycleGraph m).edges[j]'hjc = (j, (j + 1) % m) := fun j hj _ => by
    simp [cycleGraph, hm]
  have hcn_get : ∀ j (hj : j < n) (hjc : j < (cycleGraph n).edges.length), (cycleGraph n).edges[j]'hjc = (j, (j + 1) % n) := fun j hj _ => by
    simp [cycleGraph, hn]
  have hφ_notS : ∀ y, m + n ≤ y → y ∉ ([0, m] : List Nat) := fun y hy hm' => by simp at hm'; omega
  constructor
  · intro hall; constructor
    · intro v hv; change v < n at hv
      rcases hall (m + v) (by change m + v < m + n; omega) with hsw | ⟨k, hk, hinc, hEk⟩
      · left; by_cases hv0 : v = 0
        · subst hv0; simp at hsw
        · have hnot : m + v ∉ ([0, m] : List Nat) := by simp; omega
          simp only [hnot, ite_false, φ, show ¬ (m + v < m) by omega, show m + v < m + n by omega, Nat.add_sub_cancel_left] at hsw
          rw [update_other _ hv0, show v + 2 * m = 2 * m + v by omega]; exact hsw
      · have hkm : m ≤ k := by
          apply Classical.byContradiction; intro hlt
          rw [hHe_L k (by omega) hk, edgeIncident_iff] at hinc
          have := Nat.mod_lt (k + 1) (by omega : 0 < m); dsimp only at hinc; omega
        have hkn : k - m < n := by rw [hHe_len] at hk; omega
        have hk_eq : m + (k - m) = k := by omega
        have hinc' : edgeIncident ((cycleGraph n).edges[k - m]'(by rw [hcn_e]; exact hkn)) v = true := by
          have heq := hHe_R (k - m) hkn (by omega)
          simp only [hk_eq] at heq; rw [heq] at hinc; rw [hcn_get (k - m) hkn (by rw [hcn_e]; exact hkn)]
          simp only [edgeIncident_iff] at hinc ⊢; omega
        right; refine ⟨k - m, by rw [hcn_e]; exact hkn, hinc', ?_⟩
        have hns := hφ_notS (H.n + k) (by change m + n ≤ m + n + k; omega)
        simp only [hns, ite_false] at hEk
        have hφk : φ (H.n + k) = 2 * m + n + (k - m) := by
          change φ (m + n + k) = _
          simp only [φ, show ¬ (m + n + k < m) by omega, show ¬ (m + n + k < m + n) by omega,
                     show ¬ (m + n + k < m + n + m) by omega, ite_false]; omega
        rw [hφk] at hEk
        rw [update_other _ (by rw [cycleGraph_n]; omega), cycleGraph_n, show n + (k - m) + 2 * m = 2 * m + n + (k - m) by omega]; exact hEk
    · intro v hv; change v < m at hv
      rcases hall v (by change v < m + n; omega) with hsw | ⟨k, hk, hinc, hEk⟩
      · left; by_cases hv0 : v = 0
        · subst hv0; simp at hsw
        · have hnot : v ∉ ([0, m] : List Nat) := by simp; omega
          simp only [hnot, ite_false, φ, hv, ite_true] at hsw
          rw [update_other _ hv0]; exact hsw
      · have hkm : k < m := by
          apply Classical.byContradiction; intro hge
          have hk' : k - m < n := by rw [hHe_len] at hk; omega
          have heq := hHe_R (k - m) hk' (by omega)
          have h1 : H.edges[k]'hk = H.edges[m + (k - m)]'(by omega) := by congr 1; omega
          rw [h1, heq, edgeIncident_iff] at hinc; dsimp only at hinc; omega
        have hinc' : edgeIncident ((cycleGraph m).edges[k]'(by rw [hcm_e]; exact hkm)) v = true := by
          rw [hHe_L k hkm hk] at hinc; rw [hcm_get k hkm (by rw [hcm_e]; exact hkm)]; exact hinc
        right; refine ⟨k, by rw [hcm_e]; exact hkm, hinc', ?_⟩
        have hns := hφ_notS (H.n + k) (by change m + n ≤ m + n + k; omega)
        simp only [hns, ite_false] at hEk
        have hφk : φ (H.n + k) = m + k := by
          change φ (m + n + k) = _
          simp only [φ, show ¬ (m + n + k < m) by omega, show ¬ (m + n + k < m + n) by omega,
                     show m + n + k < m + n + m by omega, ite_false, ite_true]; omega
        rw [hφk] at hEk
        rw [update_other _ (by rw [cycleGraph_n]; omega), cycleGraph_n]; exact hEk
  · rintro ⟨hR, hL⟩ v hv; change v < m + n at hv
    by_cases hvm : v < m
    · rcases hL v hvm with hsw | ⟨k, hk, hinc, hEk⟩
      · by_cases hv0 : v = 0
        · subst hv0; simp [update] at hsw
        · left; have hnot : v ∉ ([0, m] : List Nat) := by simp; omega
          simp only [hnot, ite_false, φ, hvm, ite_true]; rw [update_other _ hv0] at hsw; exact hsw
      · have hkm : k < m := by rw [hcm_e] at hk; exact hk
        right; refine ⟨k, by rw [hHe_len]; omega, ?_, ?_⟩
        · rw [hHe_L k hkm (by rw [hHe_len]; omega)]; rw [hcm_get k hkm hk] at hinc; exact hinc
        · have hns := hφ_notS (H.n + k) (by change m + n ≤ m + n + k; omega)
          simp only [hns, ite_false]
          have hφk : φ (H.n + k) = m + k := by
            change φ (m + n + k) = _
            simp only [φ, show ¬ (m + n + k < m) by omega, show ¬ (m + n + k < m + n) by omega,
                       show m + n + k < m + n + m by omega, ite_false, ite_true]; omega
          rw [hφk]; rw [update_other _ (by rw [cycleGraph_n]; omega), cycleGraph_n] at hEk; exact hEk
    · rcases hR (v - m) (by rw [cycleGraph_n]; omega) with hsw | ⟨k, hk, hinc, hEk⟩
      · by_cases hvm0 : v = m
        · subst hvm0; simp [update] at hsw
        · left; have hnot : v ∉ ([0, m] : List Nat) := by simp; omega
          simp only [hnot, ite_false, φ, hvm, hv, ite_false, ite_true]
          rw [update_other _ (show v - m ≠ 0 by omega), show v - m + 2 * m = 2 * m + (v - m) by omega] at hsw; exact hsw
      · have hkn : k < n := by rw [hcn_e] at hk; exact hk
        right; refine ⟨m + k, by rw [hHe_len]; omega, ?_, ?_⟩
        · rw [hHe_R k hkn (by rw [hHe_len]; omega)]; rw [hcn_get k hkn hk] at hinc
          simp only [edgeIncident_iff] at hinc ⊢; omega
        · have hns := hφ_notS (H.n + (m + k)) (by change m + n ≤ m + n + (m + k); omega)
          simp only [hns, ite_false]
          have hφk : φ (H.n + (m + k)) = 2 * m + n + k := by
            change φ (m + n + (m + k)) = _
            simp only [φ, show ¬ (m + n + (m + k) < m) by omega, show ¬ (m + n + (m + k) < m + n) by omega,
                       show ¬ (m + n + (m + k) < m + n + m) by omega, ite_false]; omega
          rw [hφk]; rw [update_other _ (by rw [cycleGraph_n]; omega), cycleGraph_n,
                        show n + k + 2 * m = 2 * m + n + k by omega] at hEk; exact hEk

/-- Validity of `0 :: twoPathsParentsAt (n + 1) n a b 0` as tree parents over `roseN [n] = n`. -/
theorem bridge_twoPaths_valid (n a b : Nat) (hn : 3 ≤ n) :
    ValidTreeParents (roseN [n]) (0 :: twoPathsParentsAt (n + 1) n a b 0) := by
  have hN : roseN [n] = n := by simp [roseN]; omega
  rw [hN]; intro k hk; cases k with
  | zero => simp; omega
  | succ k' =>
    simp only [List.getElem_cons_succ]; simp only [List.length_cons, twoPathsParentsAt_length] at hk
    by_cases ha : k' < a
    · have hget : (twoPathsParentsAt (n + 1) n a b 0)[k']'(by rw [twoPathsParentsAt_length]; omega) =
          (pathParentsAt (n + 1) n a)[k']'(by rw [pathParentsAt_length]; exact ha) := by
        simp only [twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; exact ha)
      rw [hget]; cases a with | zero => omega | succ a' => cases k' with | zero => simp [pathParentsAt] | succ k'' => simp [pathParentsAt]; omega
    · have hget : (twoPathsParentsAt (n + 1) n a b 0)[k']'(by rw [twoPathsParentsAt_length]; omega) =
          (pathParentsAt (n + 1 + a) n b)[k' - a]'(by rw [pathParentsAt_length]; omega) := by
        simp only [twoPathsParentsAt]
        rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
        simp [pathParentsAt_length]
      rw [hget]; cases b with | zero => omega | succ b' =>
        by_cases hka : k' - a = 0
        · have h1 : (pathParentsAt (n + 1 + a) n (b' + 1))[k' - a]'(by rw [pathParentsAt_length]; omega) =
              (pathParentsAt (n + 1 + a) n (b' + 1))[0]'(by rw [pathParentsAt_length]; omega) := by congr 1
          rw [h1]; simp [pathParentsAt]
        · have h1 : (pathParentsAt (n + 1 + a) n (b' + 1))[k' - a]'(by rw [pathParentsAt_length]; omega) =
              (pathParentsAt (n + 1 + a) n (b' + 1))[(k' - a - 1) + 1]'(by rw [pathParentsAt_length]; omega) := by congr 1; omega
          rw [h1]; simp [pathParentsAt]; omega

/-- Every entry of `twoPathsParentsAt (n + 1) n a b 0` is `≥ n` (`roseN [n]`). -/
theorem bridge_twoPaths_ge_n (n a b : Nat) (k : Nat) (hk : k < (twoPathsParentsAt (n + 1) n a b 0).length) :
    n ≤ (twoPathsParentsAt (n + 1) n a b 0)[k]'hk := by
  have hk' : k < a + b := by rw [twoPathsParentsAt_length] at hk; omega
  by_cases ha : k < a
  · have hget : (twoPathsParentsAt (n + 1) n a b 0)[k]'hk =
        (pathParentsAt (n + 1) n a)[k]'(by rw [pathParentsAt_length]; exact ha) := by
      simp only [twoPathsParentsAt, List.append_assoc]; exact List.getElem_append_left (by rw [pathParentsAt_length]; exact ha)
    rw [hget]; cases a with | zero => omega | succ a' => cases k with | zero => simp [pathParentsAt] | succ k' => simp [pathParentsAt]; omega
  · have hget : (twoPathsParentsAt (n + 1) n a b 0)[k]'hk =
        (pathParentsAt (n + 1 + a) n b)[k - a]'(by rw [pathParentsAt_length]; omega) := by
      simp only [twoPathsParentsAt]
      rw [List.getElem_append_left (by simp [pathParentsAt_length]; omega), List.getElem_append_right (by rw [pathParentsAt_length]; omega)]
      simp [pathParentsAt_length]
    rw [hget]; cases b with | zero => omega | succ b' =>
      by_cases hka : k - a = 0
      · have h1 : (pathParentsAt (n + 1 + a) n (b' + 1))[k - a]'(by rw [pathParentsAt_length]; omega) =
            (pathParentsAt (n + 1 + a) n (b' + 1))[0]'(by rw [pathParentsAt_length]; omega) := by congr 1
        rw [h1]; simp [pathParentsAt]
      · have h1 : (pathParentsAt (n + 1 + a) n (b' + 1))[k - a]'(by rw [pathParentsAt_length]; omega) =
            (pathParentsAt (n + 1 + a) n (b' + 1))[(k - a - 1) + 1]'(by rw [pathParentsAt_length]; omega) := by congr 1; omega
        rw [h1]; simp [pathParentsAt]; omega

/-- Adjacency characterization of `roseTreeGraph [n] _ (0 :: twoPathsParentsAt (n + 1) n a b 0) _`. -/
theorem bridge_twoPaths_adj_iff {n a b : Nat} (hn : 3 ≤ n)
    (hm_n : ∀ k ∈ [n], 3 ≤ k) (hv : ValidTreeParents (roseN [n]) (0 :: twoPathsParentsAt (n + 1) n a b 0))
    (x y : Nat) :
    (roseTreeGraph [n] hm_n (0 :: twoPathsParentsAt (n + 1) n a b 0) hv).adj x y ↔
      (x < n ∧ y < n ∧ (y = (x + 1) % n ∨ x = (y + 1) % n)) ∨
      (x = 0 ∧ y = n) ∨ (x = n ∧ y = 0) ∨
      (a ≥ 1 ∧ ((x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n))) ∨
      (∃ t < a - 1, (x = n + 1 + t ∧ y = n + 1 + t + 1) ∨ (x = n + 1 + t + 1 ∧ y = n + 1 + t)) ∨
      (b ≥ 1 ∧ ((x = n ∧ y = n + 1 + a) ∨ (x = n + 1 + a ∧ y = n))) ∨
      (∃ t < b - 1, (x = n + 1 + a + t ∧ y = n + 1 + a + t + 1) ∨ (x = n + 1 + a + t + 1 ∧ y = n + 1 + a + t)) := by
  have hN : roseN [n] = n := by simp [roseN]; omega
  have hrose_adj : (roseGraph [n] hm_n).adj x y ↔ x < n ∧ y < n ∧ (y = (x + 1) % n ∨ x = (y + 1) % n) := by
    have hmem : ∀ e : Nat × Nat, e ∈ roseEdges [n] ↔ e ∈ (cycleGraph n).edges := by
      intro e; rw [mem_roseEdges_iff]; simp only [cycleGraph, hn, ite_true, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, he⟩; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp only [roseOffset_zero, List.getElem_cons_zero] at he
        rcases (mem_petalEdges_iff hn e).mp he with rfl | ⟨t, ht, rfl⟩ | rfl
        · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]⟩
        · exact ⟨1 + t, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 + t + 1 < n)]⟩
        · exact ⟨n - 1, by omega, by rw [show n - 1 + 1 = n by omega, Nat.mod_self]; exact Prod.ext (by omega) rfl⟩
      · rintro ⟨k, hk, rfl⟩; refine ⟨0, by simp, ?_⟩; simp only [roseOffset_zero, List.getElem_cons_zero, mem_petalEdges_iff hn]
        by_cases hk0 : k = 0; · subst hk0; left; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        · by_cases hkl : k = n - 1
          · subst hkl; right; right; rw [show n - 1 + 1 = n by omega, Nat.mod_self]; exact Prod.ext (by omega) rfl
          · right; left; exact ⟨k - 1, by omega, by rw [Nat.mod_eq_of_lt (by omega : k + 1 < n)]; exact Prod.ext (by omega) (by omega)⟩
    simp only [FinGraph.adj, roseGraph, hmem, cycleGraph, hn, ite_true, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩
      · exact ⟨Nat.mod_lt _ (by omega), hi, Or.inr rfl⟩
    · rintro ⟨hx', hy', rfl | rfl⟩; exact Or.inl ⟨x, hx', rfl⟩; exact Or.inr ⟨y, hy', rfl⟩
  have hps_mem : ∀ e : Nat × Nat,
      e ∈ (List.range (0 :: twoPathsParentsAt (n + 1) n a b 0).length).map
            (fun q => ((0 :: twoPathsParentsAt (n + 1) n a b 0).getD q 0, n + q)) ↔
      e = (0, n) ∨
      (a ≥ 1 ∧ e = (n, n + 1)) ∨
      (∃ t < a - 1, e = (n + 1 + t, n + 1 + t + 1)) ∨
      (b ≥ 1 ∧ e = (n, n + 1 + a)) ∨
      (∃ t < b - 1, e = (n + 1 + a + t, n + 1 + a + t + 1)) := by
    intro e
    have hsplit : e ∈ (List.range (0 :: twoPathsParentsAt (n + 1) n a b 0).length).map
            (fun q => ((0 :: twoPathsParentsAt (n + 1) n a b 0).getD q 0, n + q)) ↔
        e = (0, n) ∨
        e ∈ (List.range (twoPathsParentsAt (n + 1) n a b 0).length).map
              (fun t => ((twoPathsParentsAt (n + 1) n a b 0).getD t 0, (n + 1) + t)) := by
      simp only [List.mem_map, List.mem_range, List.length_cons]
      constructor
      · rintro ⟨q, hq, rfl⟩; cases q with
        | zero => left; simp
        | succ q' =>
          right; refine ⟨q', by omega, ?_⟩
          have h1 : (0 :: twoPathsParentsAt (n + 1) n a b 0).getD (q' + 1) 0 =
                    (twoPathsParentsAt (n + 1) n a b 0).getD q' 0 := by
            rw [getD_eq_getElem _ (q' + 1) 0 (by simp; omega), getD_eq_getElem _ q' 0 (by omega)]; rfl
          exact Prod.ext h1 (by omega)
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · refine ⟨t + 1, by omega, ?_⟩
          have h1 : (0 :: twoPathsParentsAt (n + 1) n a b 0).getD (t + 1) 0 =
                    (twoPathsParentsAt (n + 1) n a b 0).getD t 0 := by
            rw [getD_eq_getElem _ (t + 1) 0 (by simp; omega), getD_eq_getElem _ t 0 ht]; rfl
          exact Prod.ext h1 (by omega)
    rw [hsplit, twoPathsParentsAt_edges_mem (n + 1) n a b 0 e]
    constructor
    · rintro (h | h | h | h | h | ⟨k, hk, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · omega
    · rintro (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  simp only [roseTreeGraph, FinGraph.adj, hN, List.mem_append, hps_mem]
  have hr' : (x, y) ∈ roseEdges [n] ∨ (y, x) ∈ roseEdges [n] ↔ x < n ∧ y < n ∧ (y = (x + 1) % n ∨ x = (y + 1) % n) := hrose_adj
  constructor
  · rintro ((h | h | h | ⟨t, ht, h⟩ | h | ⟨t, ht, h⟩) | (h | h | h | ⟨t, ht, h⟩ | h | ⟨t, ht, h⟩))
    · exact Or.inl (hr'.mp (Or.inl h))
    · exact Or.inr (Or.inl (Prod.mk.inj h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl (Prod.mk.inj h.2)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (Prod.mk.inj h)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl (Prod.mk.inj h.2)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, Or.inl (Prod.mk.inj h)⟩)))))
    · exact Or.inl (hr'.mp (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr ⟨(Prod.mk.inj h.2).2, (Prod.mk.inj h.2).1⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr ⟨(Prod.mk.inj h.2).2, (Prod.mk.inj h.2).1⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩⟩)))))
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨hb1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rcases hr'.mpr h with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, rfl⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))))

/-- Helper: `roseTreeGraph [n] _ (0 :: ps) _` when `∀ i, n ≤ ps[i] < n + 1 + i` represents
    `C_n` (`0..n-1`) joined by bridge `(0, n)` to vertex `n` with a tree `ps` rooted at `n`! -/
theorem barbellGraph_deleteCycleEdge_iso {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {j : Nat} (hj : j < (barbellGraph m n hm hn).edges.length) (hleft : j < m) :
    let hm_n : ∀ k ∈ [n], 3 ≤ k := fun k hk => by simp at hk; subst hk; exact hn
    ∃ (a b : Nat) (_ : a + b = m - 1),
      let ps := 0 :: twoPathsParentsAt (n + 1) n a b 0
      let hv : ValidTreeParents (roseN [n]) ps := bridge_twoPaths_valid n a b hn
      ∃ iso : GraphIso ((barbellGraph m n hm hn).deleteEdge j) (roseTreeGraph [n] hm_n ps hv),
        iso.vfwd m = 0 ∧ iso.vfwd 0 = n := by
  intro hm_n
  let G := barbellGraph m n hm hn
  have hedge_j : G.edges[j]'hj = (j, (j + 1) % m) := by
    simp only [G, barbellGraph]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact hleft)]
    simp
  let a := j; let b := m - 1 - j
  have hab : a + b = m - 1 := by omega
  let ps := 0 :: twoPathsParentsAt (n + 1) n a b 0
  have hN : roseN [n] = n := by simp [roseN]; omega
  have hv : ValidTreeParents (roseN [n]) ps := bridge_twoPaths_valid n a b hn
  let T := roseTreeGraph [n] hm_n ps hv
  -- Map vertices of `G.deleteEdge j` (`0..m+n-1`) to `T` (`0..n+m-1`):
  --   `m + t` (`0 ≤ t < n`) ↦ `t` (cycle `C_n`, with `m ↦ 0`)
  --   `0` ↦ `n` (bridge vertex `n`)
  --   `1 .. a` (`1 ≤ v ≤ j`) ↦ `n + v` (path A of length `a`: `n+1 .. n+a`)
  --   `a + 1 .. m - 1` (`j + 1 ≤ v < m`, reversed!) ↦ `n + 1 + a + (m - 1 - v)` (path B of length `b`)
  let vfwd (v : Nat) : Nat :=
    if v = 0 then n
    else if v ≤ a then n + v
    else if v < m then n + 1 + a + (m - 1 - v)
    else v - m
  let vbwd (x : Nat) : Nat :=
    if x < n then m + x
    else if x = n then 0
    else if x < n + 1 + a then x - n
    else m - 1 - (x - (n + 1 + a))
  have hTn : T.n = m + n := by rw [roseTreeGraph_n, hN]; simp [ps, twoPathsParentsAt_length]; omega
  have hvn : (G.deleteEdge j).n = T.n := by change m + n = T.n; omega
  have hvfwd_lt : ∀ v < (G.deleteEdge j).n, vfwd v < T.n := fun v hv' => by
    change v < m + n at hv'; rw [hTn]; dsimp only [vfwd]; split <;> (try split) <;> (try split) <;> omega
  have hvbwd_lt : ∀ x < T.n, vbwd x < (G.deleteEdge j).n := fun x hx => by
    rw [hTn] at hx; change vbwd x < m + n; dsimp only [vbwd]; split <;> (try split) <;> (try split) <;> omega
  have hv_left : ∀ v < (G.deleteEdge j).n, vbwd (vfwd v) = v := fun v hv' => by
    change v < m + n at hv'; dsimp only [vfwd, vbwd]
    by_cases h0 : v = 0; · subst h0; simp
    · by_cases h1 : v ≤ a
      · simp [h0, h1, show ¬ (n + v < n) by omega, show n + v < n + 1 + a by omega]
      · by_cases h2 : v < m
        · simp [h0, h1, h2, show ¬ (n + 1 + a + (m - 1 - v) < n) by omega, show n + 1 + a + (m - 1 - v) ≠ n by omega,
                show ¬ (n + 1 + a + (m - 1 - v) < n + 1 + a) by omega]; omega
        · simp [h0, h1, h2, show v - m < n by omega]; omega
  have hv_right : ∀ x < T.n, vfwd (vbwd x) = x := fun x hx => by
    rw [hTn] at hx; dsimp only [vfwd, vbwd]
    by_cases h1 : x < n
    · simp [h1, show ¬ (m + x ≤ a) by omega, show ¬ (m + x < m) by omega]; omega
    · by_cases h2 : x = n
      · rw [h2]; simp
      · by_cases h3 : x < n + 1 + a
        · simp [h1, h2, h3, show x - n ≠ 0 by omega, show x - n ≤ a by omega]; omega
        · simp [h1, h2, h3, show m - 1 - (x - (n + 1 + a)) ≠ 0 by omega,
                show ¬ (m - 1 - (x - (n + 1 + a)) ≤ a) by omega, show m - 1 - (x - (n + 1 + a)) < m by omega]; omega
  have hT_adj := bridge_twoPaths_adj_iff (a := a) (b := b) hn hm_n hv
  have hadj_bwd : ∀ x y, x < T.n → y < T.n → (T.adj x y ↔ (G.deleteEdge j).adj (vbwd x) (vbwd y)) := by
    intro x y hx hy
    rw [hT_adj, deleteEdge_adj_iff hj, barbellGraph_adj_iff hm hn, hedge_j]
    rw [hTn] at hx hy
    have hvinj : ∀ x1 x2, x1 < m + n → x2 < m + n → vbwd x1 = vbwd x2 → x1 = x2 := fun x1 x2 h1 h2 e => by
      have := congrArg vfwd e; rw [hv_right x1 (by rw [hTn]; exact h1), hv_right x2 (by rw [hTn]; exact h2)] at this; exact this
    constructor
    · rintro (⟨hx', hy', h⟩ | ⟨hx0, hyn⟩ | ⟨hxn, hy0⟩ | ⟨ha1, ⟨hxn, hy1⟩ | ⟨hx1, hyn⟩⟩ | ⟨t, ht, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩ |
              ⟨hb1, ⟨hxn, hy1⟩ | ⟨hx1, hyn⟩⟩ | ⟨t, ht, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩)
      · simp only [vbwd, hx', hy', ite_true]
        exact ⟨Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simpa using h⟩),
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hx0, hyn]; simp only [vbwd, show 0 < n by omega, show ¬ (n < n) by omega, ite_true, ite_false]
        exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, trivial⟩)),
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have := congrArg Prod.snd e; dsimp only at this; have := Nat.mod_lt (j + 1) (by omega : 0 < m); omega⟩
      · rw [hxn, hy0]; simp only [vbwd, show 0 < n by omega, show ¬ (n < n) by omega, ite_true, ite_false]
        exact ⟨Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)),
               fun e => by have := congrArg Prod.snd e; dsimp only at this; have := Nat.mod_lt (j + 1) (by omega : 0 < m); omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hxn, hy1]; simp only [vbwd, show ¬ (n < n) by omega, show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, show n + 1 < n + 1 + a by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)])⟩,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; by_cases hlt : j + 1 < m; rw [Nat.mod_eq_of_lt hlt] at h2; omega; rw [show j + 1 = m by omega, Nat.mod_self] at h2; omega⟩
      · rw [hx1, hyn]; simp only [vbwd, show ¬ (n < n) by omega, show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, show n + 1 < n + 1 + a by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inr (by rw [Nat.mod_eq_of_lt (by omega)])⟩,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; by_cases hlt : j + 1 < m; rw [Nat.mod_eq_of_lt hlt] at h2; omega; rw [show j + 1 = m by omega, Nat.mod_self] at h2; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hx1, hy1]; simp only [vbwd, show ¬ (n + 1 + t < n) by omega, show n + 1 + t ≠ n by omega, show n + 1 + t < n + 1 + a by omega,
                   show ¬ (n + 1 + t + 1 < n) by omega, show n + 1 + t + 1 ≠ n by omega, show n + 1 + t + 1 < n + 1 + a by omega, ite_false, ite_true]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inl (by rw [show n + 1 + t - n + 1 = t + 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; by_cases hlt : j + 1 < m; rw [Nat.mod_eq_of_lt hlt] at h2; omega; rw [show j + 1 = m by omega, Nat.mod_self] at h2; omega⟩
      · rw [hx1, hy1]; simp only [vbwd, show ¬ (n + 1 + t < n) by omega, show n + 1 + t ≠ n by omega, show n + 1 + t < n + 1 + a by omega,
                   show ¬ (n + 1 + t + 1 < n) by omega, show n + 1 + t + 1 ≠ n by omega, show n + 1 + t + 1 < n + 1 + a by omega, ite_false, ite_true]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inr (by rw [show n + 1 + t - n + 1 = t + 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; by_cases hlt : j + 1 < m; rw [Nat.mod_eq_of_lt hlt] at h2; omega; rw [show j + 1 = m by omega, Nat.mod_self] at h2; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hxn, hy1]; simp only [vbwd, show ¬ (n < n) by omega, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega, show ¬ (n + 1 + a < n + 1 + a) by omega, ite_false, ite_true, Nat.sub_self, Nat.sub_zero]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inr (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])⟩,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; dsimp only [b] at hb1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hx1, hyn]; simp only [vbwd, show ¬ (n < n) by omega, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega, show ¬ (n + 1 + a < n + 1 + a) by omega, ite_false, ite_true, Nat.sub_self, Nat.sub_zero]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inl (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])⟩,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2; dsimp only [b] at hb1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega⟩
      · rw [hx1, hy1]; simp only [vbwd, show ¬ (n + 1 + a + t < n) by omega, show n + 1 + a + t ≠ n by omega, show ¬ (n + 1 + a + t < n + 1 + a) by omega,
                   show ¬ (n + 1 + a + t + 1 < n) by omega, show n + 1 + a + t + 1 ≠ n by omega, show ¬ (n + 1 + a + t + 1 < n + 1 + a) by omega, ite_false]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inr (by rw [show m - 1 - (n + 1 + a + t + 1 - (n + 1 + a)) + 1 = m - 1 - t by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
      · rw [hx1, hy1]; simp only [vbwd, show ¬ (n + 1 + a + t < n) by omega, show n + 1 + a + t ≠ n by omega, show ¬ (n + 1 + a + t < n + 1 + a) by omega,
                   show ¬ (n + 1 + a + t + 1 < n) by omega, show n + 1 + a + t + 1 ≠ n by omega, show ¬ (n + 1 + a + t + 1 < n + 1 + a) by omega, ite_false]
        exact ⟨Or.inl ⟨by omega, by omega, Or.inl (by rw [show m - 1 - (n + 1 + a + t + 1 - (n + 1 + a)) + 1 = m - 1 - t by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩
    · rintro ⟨hGadj, hne1, hne2⟩
      have hvb_lt_n : ∀ z < m + n, vbwd z ≥ m → z < n ∧ vbwd z = m + z := fun z hz hge => by
        dsimp only [vbwd] at hge ⊢; split at hge; exact ⟨by assumption, by simp [*]⟩; split at hge; omega; split at hge; omega; omega
      have hvb_A : ∀ k, 1 ≤ k → k ≤ a → vbwd (n + k) = k := fun k h1 h2 => by
        simp [vbwd, show ¬ (n + k < n) by omega, show n + k < n + 1 + a by omega]; omega
      have hvb_B : ∀ k, k < b → vbwd (n + 1 + a + k) = m - 1 - k := fun k hk => by
        simp [vbwd, show ¬ (n + 1 + a + k < n) by omega, show n + 1 + a + k ≠ n by omega, show ¬ (n + 1 + a + k < n + 1 + a) by omega]
      rcases hGadj with ⟨hu, hv', hcy | hcy⟩ | ⟨hu1, hu2, hv1, hv2, hcy⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- `vbwd x < m`, `vbwd y < m`, `vbwd y = (vbwd x + 1) % m`, `(vbwd x, vbwd y) ≠ (j, (j+1)%m)`!
        have hxne : vbwd x ≠ j := fun e => hne1 (Prod.ext e.symm (by rw [e] at hcy; exact hcy.symm))
        by_cases h0 : vbwd x = 0
        · have ha1 : a ≥ 1 := by omega
          have hy1 : vbwd y = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
          right; right; right; left; refine ⟨ha1, Or.inl ⟨
            hvinj x n hx (by omega) (by rw [h0]; simp [vbwd]),
            hvinj y (n + 1) hy (by omega) (by rw [hy1]; simp [vbwd, show ¬ (n + 1 < n) by omega, show n + 1 < n + 1 + a by omega])⟩⟩
        · by_cases h1 : vbwd x < a
          · have hy1 : vbwd y = vbwd x + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
            right; right; right; right; left; refine ⟨vbwd x - 1, by omega, Or.inl ⟨
              hvinj x (n + 1 + (vbwd x - 1)) hx (by omega) (by rw [show n + 1 + (vbwd x - 1) = n + vbwd x by omega, hvb_A (vbwd x) (by omega) (by omega)]),
              hvinj y (n + 1 + (vbwd x - 1) + 1) hy (by omega) (by rw [hy1, show n + 1 + (vbwd x - 1) + 1 = n + (vbwd x + 1) by omega, hvb_A (vbwd x + 1) (by omega) (by omega)])⟩⟩
          · by_cases hlast : vbwd x = m - 1
            · have hb1 : b ≥ 1 := by omega
              have hy0 : vbwd y = 0 := by rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hcy; exact hcy
              right; right; right; right; right; left; refine ⟨hb1, Or.inr ⟨
                hvinj x (n + 1 + a) hx (by omega) (by rw [hlast]; simp [vbwd, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega]),
                hvinj y n hy (by omega) (by rw [hy0]; simp [vbwd])⟩⟩
            · have hgt : a < vbwd x := by omega
              have hy1 : vbwd y = vbwd x + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
              let t := m - 2 - vbwd x
              right; right; right; right; right; right; refine ⟨t, by dsimp only [t]; omega, Or.inr ⟨
                hvinj x (n + 1 + a + t + 1) hx (by dsimp only [t]; omega) (by rw [show n + 1 + a + t + 1 = n + 1 + a + (t + 1) by omega, hvb_B (t + 1) (by dsimp only [t]; omega)]; dsimp only [t]; omega),
                hvinj y (n + 1 + a + t) hy (by dsimp only [t]; omega) (by rw [hy1, hvb_B t (by dsimp only [t]; omega)]; dsimp only [t]; omega)⟩⟩
      · -- Symmetric `vbwd x = (vbwd y + 1) % m`:
        have hyne : vbwd y ≠ j := fun e => hne2 (Prod.ext e.symm (by rw [e] at hcy; exact hcy.symm))
        by_cases h0 : vbwd y = 0
        · have ha1 : a ≥ 1 := by omega
          have hx1 : vbwd x = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
          right; right; right; left; refine ⟨ha1, Or.inr ⟨
            hvinj x (n + 1) hx (by omega) (by rw [hx1]; simp [vbwd, show ¬ (n + 1 < n) by omega, show n + 1 < n + 1 + a by omega]),
            hvinj y n hy (by omega) (by rw [h0]; simp [vbwd])⟩⟩
        · by_cases h1 : vbwd y < a
          · have hx1 : vbwd x = vbwd y + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
            right; right; right; right; left; refine ⟨vbwd y - 1, by omega, Or.inr ⟨
              hvinj x (n + 1 + (vbwd y - 1) + 1) hx (by omega) (by rw [hx1, show n + 1 + (vbwd y - 1) + 1 = n + (vbwd y + 1) by omega, hvb_A (vbwd y + 1) (by omega) (by omega)]),
              hvinj y (n + 1 + (vbwd y - 1)) hy (by omega) (by rw [show n + 1 + (vbwd y - 1) = n + vbwd y by omega, hvb_A (vbwd y) (by omega) (by omega)])⟩⟩
          · by_cases hlast : vbwd y = m - 1
            · have hb1 : b ≥ 1 := by omega
              have hx0 : vbwd x = 0 := by rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hcy; exact hcy
              right; right; right; right; right; left; refine ⟨hb1, Or.inl ⟨
                hvinj x n hx (by omega) (by rw [hx0]; simp [vbwd]),
                hvinj y (n + 1 + a) hy (by omega) (by rw [hlast]; simp [vbwd, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega])⟩⟩
            · have hgt : a < vbwd y := by omega
              have hx1 : vbwd x = vbwd y + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
              let t := m - 2 - vbwd y
              right; right; right; right; right; right; refine ⟨t, by dsimp only [t]; omega, Or.inl ⟨
                hvinj x (n + 1 + a + t) hx (by dsimp only [t]; omega) (by rw [hx1, hvb_B t (by dsimp only [t]; omega)]; dsimp only [t]; omega),
                hvinj y (n + 1 + a + t + 1) hy (by dsimp only [t]; omega) (by rw [show n + 1 + a + t + 1 = n + 1 + a + (t + 1) by omega, hvb_B (t + 1) (by dsimp only [t]; omega)]; dsimp only [t]; omega)⟩⟩
      · have hxl := hvb_lt_n x hx hu1; have hyl := hvb_lt_n y hy hv1
        rw [hxl.2, hyl.2] at hcy; left; exact ⟨hxl.1, hyl.1, by simpa using hcy⟩
      · right; right; left; exact ⟨hvinj x n hx (by omega) (by rw [h1]; simp [vbwd]), hvinj y 0 hy (by omega) (by rw [h2]; simp [vbwd, show 0 < n by omega])⟩
      · right; left; exact ⟨hvinj x 0 hx (by omega) (by rw [h1]; simp [vbwd, show 0 < n by omega]), hvinj y n hy (by omega) (by rw [h2]; simp [vbwd])⟩
  have hadj : ∀ u v, u < (G.deleteEdge j).n → v < (G.deleteEdge j).n →
      ((G.deleteEdge j).adj u v ↔ T.adj (vfwd u) (vfwd v)) := fun u v hu' hv' => by
    have h := hadj_bwd (vfwd u) (vfwd v) (hvfwd_lt u hu') (hvfwd_lt v hv')
    rw [hv_left u hu', hv_left v hv'] at h; exact h.symm
  let iso := graphIso_of_vertBij hvn vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  refine ⟨a, b, hab, iso, ?_, ?_⟩
  · simp [iso, graphIso_of_vertBij, vfwd, show m ≠ 0 by omega, show ¬ (m ≤ a) by omega]
  · simp [iso, graphIso_of_vertBij, vfwd]

/-- When `m % 2 = 0` (or `n % 2 = 0`), deleting ANY cycle edge `j < m` of `barbellGraph m n` preserves `nu = m / 2 + n / 2`! -/
theorem barbellGraph_deleteCycleEdge_nu {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (heven : m % 2 = 0 ∨ n % 2 = 0)
    {j : Nat} (hj : j < (barbellGraph m n hm hn).edges.length) (hleft : j < m) :
    ((barbellGraph m n hm hn).deleteEdge j).nu = (barbellGraph m n hm hn).nu := by
  let G := barbellGraph m n hm hn
  have hle_nu : (G.deleteEdge j).nu ≤ G.nu := deleteEdge_nu_le G j hj
  apply Nat.le_antisymm hle_nu
  have hnuG : G.nu = m / 2 + n / 2 := by
    have := barbellGraph_nu hm hn; have hnot : ¬ (m % 2 = 1 ∧ n % 2 = 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), Nat.add_zero] at this; exact this
  rw [hnuG]
  -- Left cycle `C_m` minus edge `(j, (j+1)%m)` is a path on `m` vertices (`(j+1+t)%m` for `t = 0..m-1`), holding `m / 2` pairs!
  -- Right cycle `C_n` is untouched, holding `n / 2` pairs!
  have hedge_j : G.edges[j]'hj = (j, (j + 1) % m) := by
    simp only [G, barbellGraph]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact hleft)]; simp
  let psL := (List.range (m / 2)).map (fun t => ((j + 1 + 2 * t) % m, (j + 1 + 2 * t + 1) % m))
  let psR := (List.range (n / 2)).map (fun t => (m + 2 * t, m + 2 * t + 1))
  have hmod_inj : ∀ a b, a < m → b < m → (j + 1 + a) % m = (j + 1 + b) % m → a = b := fun a b ha hb e =>
    mod_add_cancel (by omega) ha hb e
  have hdL : ∀ x y (hx : x < psL.length) (hy : y < psL.length), x ≠ y →
      psL[x].1 ≠ psL[y].1 ∧ psL[x].1 ≠ psL[y].2 ∧ psL[x].2 ≠ psL[y].1 ∧ psL[x].2 ≠ psL[y].2 := by
    intro x y hx hy hxy; simp only [psL, List.length_map, List.length_range] at hx hy; simp only [psL, List.getElem_map, List.getElem_range]
    exact ⟨fun e => hxy (by have := hmod_inj (2 * x) (2 * y) (by omega) (by omega) e; omega),
           fun e => by have := hmod_inj (2 * x) (2 * y + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using e); omega,
           fun e => by have := hmod_inj (2 * x + 1) (2 * y) (by omega) (by omega) (by simpa [Nat.add_assoc] using e); omega,
           fun e => hxy (by have := hmod_inj (2 * x + 1) (2 * y + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using e); omega)⟩
  have hdR : ∀ x y (hx : x < psR.length) (hy : y < psR.length), x ≠ y →
      psR[x].1 ≠ psR[y].1 ∧ psR[x].1 ≠ psR[y].2 ∧ psR[x].2 ≠ psR[y].1 ∧ psR[x].2 ≠ psR[y].2 := by
    intro x y hx hy hxy; simp only [psR, List.length_map, List.length_range] at hx hy; simp only [psR, List.getElem_map, List.getElem_range]; omega
  have hle := nu_ge_of_pairs_idx (G.deleteEdge j) (psL ++ psR)
    (fun p hp => by
      rw [deleteEdge_adj_iff hj, barbellGraph_adj_iff hm hn, hedge_j]
      rw [List.mem_append] at hp; rcases hp with hp | hp <;> rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩ <;> rw [List.mem_range] at ht
      · have hmod_succ : ((j + 1 + 2 * t) % m + 1) % m = (j + 1 + 2 * t + 1) % m := by
          rw [mod_add_mod_left]
        have hne_j1 : (j + 1 + 2 * t) % m ≠ j := fun e => by
          have := mod_add_cancel (by omega : 0 < m) (show 2 * t + 1 < m by omega) (by omega : 0 < m)
            (by rw [show j + (2 * t + 1) = j + 1 + 2 * t by omega, e, Nat.add_zero, Nat.mod_eq_of_lt hleft])
          omega
        have hne_pair2 : (j, (j + 1) % m) ≠ ((j + 1 + 2 * t + 1) % m, (j + 1 + 2 * t) % m) := fun e => by
          have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2
          have ht0 : 2 * t = 0 := mod_add_cancel (by omega : 0 < m) (by omega : 0 < m) (by omega : 2 * t < m)
            (by rw [Nat.add_zero, show j + 1 + 2 * t = (j + 1) + 2 * t by omega] at h2; exact h2) |>.symm
          have h2eq : 0 = 2 := mod_add_cancel (by omega : 0 < m) (by omega : 0 < m) (by omega : 2 < m)
            (by rw [Nat.add_zero, Nat.mod_eq_of_lt hleft]; rw [show j + 1 + 2 * t + 1 = j + 2 by omega] at h1; exact h1)
          omega
        exact ⟨Or.inl ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Or.inl hmod_succ.symm⟩,
               fun e => hne_j1 (congrArg Prod.fst e).symm,
               hne_pair2⟩
      · exact ⟨Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by rw [show m + 2 * t - m + 1 = 2 * t + 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩),
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega,
               fun e => by have := congrArg Prod.fst e; dsimp only at this; omega⟩)
    (by
      intro x y hx hy hxy; rw [List.length_append] at hx hy
      have hcross : ∀ p ∈ psL, ∀ q ∈ psR, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
        intro p hp q hq; rcases List.mem_map.mp hp with ⟨t1, _, rfl⟩; rcases List.mem_map.mp hq with ⟨t2, _, rfl⟩
        have h1 := Nat.mod_lt (j + 1 + 2 * t1) (by omega : 0 < m); have h2 := Nat.mod_lt (j + 1 + 2 * t1 + 1) (by omega : 0 < m); omega
      by_cases hx1 : x < psL.length <;> by_cases hy1 : y < psL.length
      · rw [List.getElem_append_left hx1, List.getElem_append_left hy1]; exact hdL x y hx1 hy1 hxy
      · rw [List.getElem_append_left hx1, List.getElem_append_right (by omega : psL.length ≤ y)]; exact hcross _ (List.getElem_mem hx1) _ (List.getElem_mem (by omega : y - psL.length < psR.length))
      · rw [List.getElem_append_right (by omega : psL.length ≤ x), List.getElem_append_left hy1]
        have h := hcross _ (List.getElem_mem hy1) _ (List.getElem_mem (by omega : x - psL.length < psR.length)); exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
      · rw [List.getElem_append_right (by omega : psL.length ≤ x), List.getElem_append_right (by omega : psL.length ≤ y)]
        exact hdR (x - psL.length) (y - psL.length) (by omega) (by omega) (by omega))
  simp only [psL, psR, List.length_append, List.length_map, List.length_range] at hle; exact hle

/-- Deleting any non-hub left-cycle vertex `w` (`1 ≤ w < m`) from `barbellGraph m n` produces a graph
    isomorphic to `roseTreeGraph [n] _ (0 :: twoPathsParentsAt (n + 1) n a b 0) _` (`a = w - 1, b = m - 1 - w`)
    with `iso.vfwd (shiftDownVert w m) = 0` and `iso.vfwd (shiftDownVert w 0) = n`! -/
theorem barbellGraph_deleteVertex_left_iso {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : Nat} (hw1 : 1 ≤ w) (hwm : w < m) :
    let G := barbellGraph m n hm hn
    let hw : w < G.n := by rw [barbellGraph_n]; omega
    let hm_n : ∀ k ∈ [n], 3 ≤ k := fun k hk => by simp at hk; subst hk; exact hn
    ∃ (a b : Nat) (_ : a + b = m - 2),
      let ps := 0 :: twoPathsParentsAt (n + 1) n a b 0
      let hv : ValidTreeParents (roseN [n]) ps := bridge_twoPaths_valid n a b hn
      ∃ iso : GraphIso (G.deleteVertex w hw) (roseTreeGraph [n] hm_n ps hv),
        iso.vfwd (shiftDownVert w m) = 0 ∧ iso.vfwd (shiftDownVert w 0) = n := by
  intro G hw hm_n
  let a := w - 1; let b := m - 1 - w
  have hab : a + b = m - 2 := by omega
  let ps := 0 :: twoPathsParentsAt (n + 1) n a b 0
  have hN : roseN [n] = n := by simp [roseN]; omega
  have hv : ValidTreeParents (roseN [n]) ps := bridge_twoPaths_valid n a b hn
  let T := roseTreeGraph [n] hm_n ps hv
  let mapG (u : Nat) : Nat :=
    if u = 0 then n
    else if u < w then n + u
    else if u < m then n + 1 + a + (m - 1 - u)
    else u - m
  let unmapG (x : Nat) : Nat :=
    if x < n then m + x
    else if x = n then 0
    else if x < n + 1 + a then x - n
    else m - 1 - (x - (n + 1 + a))
  let vfwd (v : Nat) : Nat := mapG (shiftUpVert w v)
  let vbwd (x : Nat) : Nat := shiftDownVert w (unmapG x)
  have hTn : T.n = m + n - 1 := by rw [roseTreeGraph_n, hN]; simp [ps, twoPathsParentsAt_length]; omega
  have hvn : (G.deleteVertex w hw).n = T.n := by change m + n - 1 = T.n; omega
  have hunmap_ok : ∀ x < T.n, unmapG x < m + n ∧ unmapG x ≠ w := fun x hx => by
    rw [hTn] at hx; dsimp only [unmapG]; split <;> (try split) <;> (try split) <;> omega
  have hvfwd_lt : ∀ v < (G.deleteVertex w hw).n, vfwd v < T.n := fun v hv' => by
    have hsu := shiftUpVert_lt (u := w) hv'; have hne := shiftUpVert_ne w v; rw [barbellGraph_n] at hsu; rw [hTn]
    dsimp only [vfwd, mapG]; split <;> (try split) <;> (try split) <;> omega
  have hvbwd_lt : ∀ x < T.n, vbwd x < (G.deleteVertex w hw).n := fun x hx =>
    shiftDownVert_lt hw (hunmap_ok x hx).1 (hunmap_ok x hx).2
  have hmap_unmap : ∀ x < T.n, mapG (unmapG x) = x := fun x hx => by
    rw [hTn] at hx; dsimp only [mapG, unmapG]
    by_cases h1 : x < n; · simp [h1, show ¬ (m + x < w) by omega, show ¬ (m + x < m) by omega]; omega
    · by_cases h2 : x = n; · rw [h2]; simp
      · by_cases h3 : x < n + 1 + a; · simp [h1, h2, h3, show x - n ≠ 0 by omega, show x - n < w by omega]; omega
        · simp [h1, h2, h3, show m - 1 - (x - (n + 1 + a)) ≠ 0 by omega, show ¬ (m - 1 - (x - (n + 1 + a)) < w) by omega,
                show m - 1 - (x - (n + 1 + a)) < m by omega]; omega
  have hunmap_map : ∀ u < m + n, u ≠ w → unmapG (mapG u) = u := fun u hu huw => by
    dsimp only [mapG, unmapG]
    by_cases h0 : u = 0; · subst h0; simp
    · by_cases h1 : u < w; · simp [h0, h1, show ¬ (n + u < n) by omega, show n + u < n + 1 + a by omega]
      · by_cases h2 : u < m
        · simp [h0, h1, h2, show ¬ (n + 1 + a + (m - 1 - u) < n) by omega, show n + 1 + a + (m - 1 - u) ≠ n by omega,
                show ¬ (n + 1 + a + (m - 1 - u) < n + 1 + a) by omega]; omega
        · simp [h0, h1, h2, show u - m < n by omega]; omega
  have hv_left : ∀ v < (G.deleteVertex w hw).n, vbwd (vfwd v) = v := fun v hv' => by
    dsimp only [vbwd, vfwd]; rw [hunmap_map _ (shiftUpVert_lt (u := w) hv') (shiftUpVert_ne w v), shiftDownVert_shiftUpVert]
  have hv_right : ∀ x < T.n, vfwd (vbwd x) = x := fun x hx => by
    dsimp only [vfwd, vbwd]; rw [shiftUpVert_shiftDownVert (hunmap_ok x hx).2, hmap_unmap x hx]
  have hT_adj := bridge_twoPaths_adj_iff (a := a) (b := b) hn hm_n hv
  have hadj_bwd : ∀ x y, x < T.n → y < T.n → (T.adj x y ↔ (G.deleteVertex w hw).adj (vbwd x) (vbwd y)) := by
    intro x y hx hy
    rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert (hunmap_ok x hx).2, shiftUpVert_shiftDownVert (hunmap_ok y hy).2,
        barbellGraph_adj_iff hm hn, hT_adj]
    have hbx : vbwd x < G.n - 1 := hvbwd_lt x hx; have hby : vbwd y < G.n - 1 := hvbwd_lt y hy
    have hxw := (hunmap_ok x hx).2; have hyw := (hunmap_ok y hy).2
    rw [hTn] at hx hy
    have hvinj : ∀ x1 x2, x1 < m + n - 1 → x2 < m + n - 1 → unmapG x1 = unmapG x2 → x1 = x2 := fun x1 x2 h1 h2 e => by
      have := congrArg mapG e; rw [hmap_unmap x1 (by rw [hTn]; exact h1), hmap_unmap x2 (by rw [hTn]; exact h2)] at this; exact this
    constructor
    · intro hT; refine ⟨hbx, hby, ?_⟩
      rcases hT with ⟨hx', hy', h⟩ | ⟨hx0, hyn⟩ | ⟨hxn, hy0⟩ | ⟨ha1, ⟨hxn, hy1⟩ | ⟨hx1, hyn⟩⟩ | ⟨t, ht, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩ |
              ⟨hb1, ⟨hxn, hy1⟩ | ⟨hx1, hyn⟩⟩ | ⟨t, ht, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩
      · simp only [unmapG, hx', hy', ite_true]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simpa using h⟩)
      · rw [hx0, hyn]; simp only [unmapG, show 0 < n by omega, show ¬ (n < n) by omega, ite_true, ite_false]; exact Or.inr (Or.inr (Or.inr ⟨by omega, trivial⟩))
      · rw [hxn, hy0]; simp only [unmapG, show 0 < n by omega, show ¬ (n < n) by omega, ite_true, ite_false]; exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))
      · rw [hxn, hy1]; simp only [unmapG, show ¬ (n < n) by omega, show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, show n + 1 < n + 1 + a by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
        exact Or.inl ⟨by omega, by omega, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)])⟩
      · rw [hx1, hyn]; simp only [unmapG, show ¬ (n < n) by omega, show ¬ (n + 1 < n) by omega, show n + 1 ≠ n by omega, show n + 1 < n + 1 + a by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
        exact Or.inl ⟨by omega, by omega, Or.inr (by rw [Nat.mod_eq_of_lt (by omega)])⟩
      · rw [hx1, hy1]; simp only [unmapG, show ¬ (n + 1 + t < n) by omega, show n + 1 + t ≠ n by omega, show n + 1 + t < n + 1 + a by omega,
                   show ¬ (n + 1 + t + 1 < n) by omega, show n + 1 + t + 1 ≠ n by omega, show n + 1 + t + 1 < n + 1 + a by omega, ite_false, ite_true]
        exact Or.inl ⟨by omega, by omega, Or.inl (by rw [show n + 1 + t - n + 1 = t + 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩
      · rw [hx1, hy1]; simp only [unmapG, show ¬ (n + 1 + t < n) by omega, show n + 1 + t ≠ n by omega, show n + 1 + t < n + 1 + a by omega,
                   show ¬ (n + 1 + t + 1 < n) by omega, show n + 1 + t + 1 ≠ n by omega, show n + 1 + t + 1 < n + 1 + a by omega, ite_false, ite_true]
        exact Or.inl ⟨by omega, by omega, Or.inr (by rw [show n + 1 + t - n + 1 = t + 2 by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩
      · rw [hxn, hy1]; simp only [unmapG, show ¬ (n < n) by omega, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega, show ¬ (n + 1 + a < n + 1 + a) by omega, ite_false, ite_true, Nat.sub_self, Nat.sub_zero]
        exact Or.inl ⟨by omega, by omega, Or.inr (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])⟩
      · rw [hx1, hyn]; simp only [unmapG, show ¬ (n < n) by omega, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega, show ¬ (n + 1 + a < n + 1 + a) by omega, ite_false, ite_true, Nat.sub_self, Nat.sub_zero]
        exact Or.inl ⟨by omega, by omega, Or.inl (by rw [show m - 1 + 1 = m by omega, Nat.mod_self])⟩
      · rw [hx1, hy1]; simp only [unmapG, show ¬ (n + 1 + a + t < n) by omega, show n + 1 + a + t ≠ n by omega, show ¬ (n + 1 + a + t < n + 1 + a) by omega,
                   show ¬ (n + 1 + a + t + 1 < n) by omega, show n + 1 + a + t + 1 ≠ n by omega, show ¬ (n + 1 + a + t + 1 < n + 1 + a) by omega, ite_false]
        exact Or.inl ⟨by omega, by omega, Or.inr (by rw [show m - 1 - (n + 1 + a + t + 1 - (n + 1 + a)) + 1 = m - 1 - t by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩
      · rw [hx1, hy1]; simp only [unmapG, show ¬ (n + 1 + a + t < n) by omega, show n + 1 + a + t ≠ n by omega, show ¬ (n + 1 + a + t < n + 1 + a) by omega,
                   show ¬ (n + 1 + a + t + 1 < n) by omega, show n + 1 + a + t + 1 ≠ n by omega, show ¬ (n + 1 + a + t + 1 < n + 1 + a) by omega, ite_false]
        exact Or.inl ⟨by omega, by omega, Or.inl (by rw [show m - 1 - (n + 1 + a + t + 1 - (n + 1 + a)) + 1 = m - 1 - t by omega, Nat.mod_eq_of_lt (by omega)]; omega)⟩
    · rintro ⟨_, _, hGadj⟩
      have hum_lt_n : ∀ z < m + n - 1, unmapG z ≥ m → z < n ∧ unmapG z = m + z := fun z hz hge => by
        dsimp only [unmapG] at hge ⊢; split at hge; exact ⟨by assumption, by simp [*]⟩; split at hge; omega; split at hge; omega; omega
      have hum_A : ∀ k, 1 ≤ k → k ≤ a → unmapG (n + k) = k := fun k h1 h2 => by
        simp [unmapG, show ¬ (n + k < n) by omega, show n + k < n + 1 + a by omega]; omega
      have hum_B : ∀ k, k < b → unmapG (n + 1 + a + k) = m - 1 - k := fun k hk => by
        simp [unmapG, show ¬ (n + 1 + a + k < n) by omega, show n + 1 + a + k ≠ n by omega, show ¬ (n + 1 + a + k < n + 1 + a) by omega]
      rcases hGadj with ⟨hu, hv', hcy | hcy⟩ | ⟨hu1, hu2, hv1, hv2, hcy⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases h0 : unmapG x = 0
        · have hy1 : unmapG y = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
          have ha1 : a ≥ 1 := by omega
          right; right; right; left; refine ⟨ha1, Or.inl ⟨
            hvinj x n hx (by omega) (by rw [h0]; simp [unmapG]),
            hvinj y (n + 1) hy (by omega) (by rw [hy1]; simp [unmapG, show ¬ (n + 1 < n) by omega, show n + 1 < n + 1 + a by omega])⟩⟩
        · by_cases h1 : unmapG x < a
          · have hy1 : unmapG y = unmapG x + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
            right; right; right; right; left; refine ⟨unmapG x - 1, by omega, Or.inl ⟨
              hvinj x (n + 1 + (unmapG x - 1)) hx (by omega) (by rw [show n + 1 + (unmapG x - 1) = n + unmapG x by omega, hum_A (unmapG x) (by omega) (by omega)]),
              hvinj y (n + 1 + (unmapG x - 1) + 1) hy (by omega) (by rw [hy1, show n + 1 + (unmapG x - 1) + 1 = n + (unmapG x + 1) by omega, hum_A (unmapG x + 1) (by omega) (by omega)])⟩⟩
          · by_cases hlast : unmapG x = m - 1
            · have hy0 : unmapG y = 0 := by rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hcy; exact hcy
              have hb1 : b ≥ 1 := by omega
              right; right; right; right; right; left; refine ⟨hb1, Or.inr ⟨
                hvinj x (n + 1 + a) hx (by omega) (by rw [hlast]; simp [unmapG, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega]),
                hvinj y n hy (by omega) (by rw [hy0]; simp [unmapG])⟩⟩
            · have hgt : w < unmapG x := by
                have hy1 : unmapG y = unmapG x + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
                omega
              have hy1 : unmapG y = unmapG x + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
              let t := m - 2 - unmapG x
              right; right; right; right; right; right; refine ⟨t, by dsimp only [t]; omega, Or.inr ⟨
                hvinj x (n + 1 + a + t + 1) hx (by dsimp only [t]; omega) (by rw [show n + 1 + a + t + 1 = n + 1 + a + (t + 1) by omega, hum_B (t + 1) (by dsimp only [t]; omega)]; dsimp only [t]; omega),
                hvinj y (n + 1 + a + t) hy (by dsimp only [t]; omega) (by rw [hy1, hum_B t (by dsimp only [t]; omega)]; dsimp only [t]; omega)⟩⟩
      · by_cases h0 : unmapG y = 0
        · have hx1 : unmapG x = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
          have ha1 : a ≥ 1 := by omega
          right; right; right; left; refine ⟨ha1, Or.inr ⟨
            hvinj x (n + 1) hx (by omega) (by rw [hx1]; simp [unmapG, show ¬ (n + 1 < n) by omega, show n + 1 < n + 1 + a by omega]),
            hvinj y n hy (by omega) (by rw [h0]; simp [unmapG])⟩⟩
        · by_cases h1 : unmapG y < a
          · have hx1 : unmapG x = unmapG y + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
            right; right; right; right; left; refine ⟨unmapG y - 1, by omega, Or.inr ⟨
              hvinj x (n + 1 + (unmapG y - 1) + 1) hx (by omega) (by rw [hx1, show n + 1 + (unmapG y - 1) + 1 = n + (unmapG y + 1) by omega, hum_A (unmapG y + 1) (by omega) (by omega)]),
              hvinj y (n + 1 + (unmapG y - 1)) hy (by omega) (by rw [show n + 1 + (unmapG y - 1) = n + unmapG y by omega, hum_A (unmapG y) (by omega) (by omega)])⟩⟩
          · by_cases hlast : unmapG y = m - 1
            · have hx0 : unmapG x = 0 := by rw [hlast, show m - 1 + 1 = m by omega, Nat.mod_self] at hcy; exact hcy
              have hb1 : b ≥ 1 := by omega
              right; right; right; right; right; left; refine ⟨hb1, Or.inl ⟨
                hvinj x n hx (by omega) (by rw [hx0]; simp [unmapG]),
                hvinj y (n + 1 + a) hy (by omega) (by rw [hlast]; simp [unmapG, show ¬ (n + 1 + a < n) by omega, show n + 1 + a ≠ n by omega])⟩⟩
            · have hgt : w < unmapG y := by
                have hx1 : unmapG x = unmapG y + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
                omega
              have hx1 : unmapG x = unmapG y + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hcy; exact hcy
              let t := m - 2 - unmapG y
              right; right; right; right; right; right; refine ⟨t, by dsimp only [t]; omega, Or.inl ⟨
                hvinj x (n + 1 + a + t) hx (by dsimp only [t]; omega) (by rw [hx1, hum_B t (by dsimp only [t]; omega)]; dsimp only [t]; omega),
                hvinj y (n + 1 + a + t + 1) hy (by dsimp only [t]; omega) (by rw [show n + 1 + a + t + 1 = n + 1 + a + (t + 1) by omega, hum_B (t + 1) (by dsimp only [t]; omega)]; dsimp only [t]; omega)⟩⟩
      · have hxl := hum_lt_n x hx hu1; have hyl := hum_lt_n y hy hv1
        rw [hxl.2, hyl.2] at hcy; left; exact ⟨hxl.1, hyl.1, by simpa using hcy⟩
      · right; right; left; exact ⟨hvinj x n hx (by omega) (by rw [h1]; simp [unmapG]), hvinj y 0 hy (by omega) (by rw [h2]; simp [unmapG, show 0 < n by omega])⟩
      · right; left; exact ⟨hvinj x 0 hx (by omega) (by rw [h1]; simp [unmapG, show 0 < n by omega]), hvinj y n hy (by omega) (by rw [h2]; simp [unmapG])⟩
  have hadj : ∀ v1 v2, v1 < (G.deleteVertex w hw).n → v2 < (G.deleteVertex w hw).n →
      ((G.deleteVertex w hw).adj v1 v2 ↔ T.adj (vfwd v1) (vfwd v2)) := fun v1 v2 h1 h2 => by
    have h := hadj_bwd (vfwd v1) (vfwd v2) (hvfwd_lt v1 h1) (hvfwd_lt v2 h2)
    rw [hv_left v1 h1, hv_left v2 h2] at h; exact h.symm
  let iso := graphIso_of_vertBij hvn vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  refine ⟨a, b, hab, iso, ?_, ?_⟩
  · simp [iso, graphIso_of_vertBij, vfwd, shiftUpVert_shiftDownVert (show m ≠ w by omega), mapG, show m ≠ 0 by omega, show ¬ (m < w) by omega]
  · simp [iso, graphIso_of_vertBij, vfwd, shiftUpVert_shiftDownVert (show 0 ≠ w by omega), mapG]

/-- Base isomorphism for barbell-cut induction: `starAttach (roseGraph [n] _) 0 _ r` is isomorphic
    (via `vfwd = id`) to `roseTreeGraph [n] _ (0 :: List.replicate r n) _`! -/
noncomputable def roseTreeGraph_bridge_leaves_iso {n : Nat} (hn : 3 ≤ n) (r : Nat)
    (hm_n : ∀ k ∈ [n], 3 ≤ k)
    (hv : ValidTreeParents (roseN [n]) (0 :: List.replicate r n)) :
    GraphIso (starAttach (roseGraph [n] hm_n) 0 (by rw [roseGraph_n]; unfold roseN; omega) r)
             (roseTreeGraph [n] hm_n (0 :: List.replicate r n) hv) :=
  have hN : roseN [n] = n := by simp [roseN]; omega
  graphIso_of_vertBij (by simp [starAttach, attachLeaves, attachEdgeVertex, roseTreeGraph, roseGraph, hN]; omega)
    id id
    (fun _ h => by simp [starAttach, attachLeaves, attachEdgeVertex, roseTreeGraph, roseGraph, hN] at h ⊢; omega)
    (fun _ h => by simp [starAttach, attachLeaves, attachEdgeVertex, roseTreeGraph, roseGraph, hN] at h ⊢; omega)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y _ _ => by
      have hmem : ∀ e : Nat × Nat,
          e ∈ (starAttach (roseGraph [n] hm_n) 0 (by rw [roseGraph_n]; unfold roseN; omega) r).edges ↔
          e ∈ (roseTreeGraph [n] hm_n (0 :: List.replicate r n) hv).edges := fun e => by
        simp only [starAttach, attachLeaves, attachEdgeVertex, roseTreeGraph, roseGraph, hN,
                   List.mem_append, List.mem_singleton, List.mem_map, List.mem_range,
                   List.length_cons, List.length_replicate]
        constructor
        · rintro ((h | rfl) | ⟨k, hk, rfl⟩)
          · exact Or.inl h
          · right; exact ⟨0, by omega, by simp⟩
          · right; refine ⟨k + 1, by omega, ?_⟩
            rw [getD_eq_getElem (0 :: List.replicate r n) (k + 1) 0 (by simp; omega)]
            simp [List.getElem_replicate]; omega
        · rintro (h | ⟨q, hq, rfl⟩)
          · exact Or.inl (Or.inl h)
          · cases q with
            | zero => exact Or.inl (Or.inr (by simp))
            | succ k =>
              right; refine ⟨k, by omega, ?_⟩
              rw [getD_eq_getElem (0 :: List.replicate r n) (k + 1) 0 (by simp; omega)]
              simp [List.getElem_replicate]; omega
      simp only [FinGraph.adj, id, hmem])

end FcKernel
