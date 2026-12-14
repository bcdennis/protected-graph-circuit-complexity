/-
  FcKernel/Theorem7.lean
  Formalization of **Theorem 7 (Pinned Forest Conjunction Theorem)**:
    For every finite forest `T` (`1 ≤ T.n`), every valid leaf-adjacent hub set `S`,
    and every disjoint function `h` (either `h ≡ true` with `β(h) = 0`, or non-constant `h`
    with `FcLB h B_h` and `β(h) = B_h + 1`):
      `FcLB (conj h (pinSwitches (protectedFn T) S)) (β(h) + T.phi - S.length)`.
    And for `h ≡ true`, exact complexity:
      `ExactComplexity (pinSwitches (protectedFn T) S) (T.phi - S.length)`.
  Also exports the universal `star_peel_iso` and `star_peel_conj_pin_step` lemmas
  (valid for ANY simple graph `G`) for reuse in Theorems 8 and 9.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_StarPin

namespace FcKernel

open Classical

/-! ## Section 1: Universal Star-Peeling Isomorphism & Induction Step (Any Graph `G`) -/

/-- Exact adjacency characterization of `starAttach G0 p0 hp0 r`. -/
theorem starAttach_adj_iff (G0 : FinGraph) (p0 : Nat) (hp0 : p0 < G0.n) (r : Nat) (a b : Nat) :
    (starAttach G0 p0 hp0 r).adj a b ↔
      G0.adj a b ∨
      (a = p0 ∧ b = G0.n) ∨ (a = G0.n ∧ b = p0) ∨
      (∃ k < r, (a = G0.n ∧ b = G0.n + 1 + k) ∨ (a = G0.n + 1 + k ∧ b = G0.n)) := by
  simp only [FinGraph.adj, starAttach, attachLeaves, attachEdgeVertex, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
  constructor
  · rintro (((h0 | h1) | ⟨k, hk, h2⟩) | ((h0 | h1) | ⟨k, hk, h2⟩))
    · exact Or.inl (Or.inl h0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inl (Or.inr h0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩))
  · rintro (hG0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rcases hG0 with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

/-- Helper: in any simple graph `G`, if `deg w = 1` and `G.adj u w`, then `u` is the ONLY neighbor of `w`. -/
theorem eq_of_adj_leaf {G : FinGraph} {u w z : Nat} (hw : G.deg w = 1) (huw : G.adj u w) (hzw : G.adj z w) :
    z = u := by
  rcases deg_eq_one_elim hw with ⟨j0, _, _, hall0⟩
  rcases adj_iff_exists_edge.mp huw with ⟨j1, hj1, he1⟩
  rcases adj_iff_exists_edge.mp hzw with ⟨j2, hj2, he2⟩
  have hi1 : edgeIncident (G.edges[j1]'hj1) w = true := by rcases he1 with h | h <;> simp [edgeIncident, h]
  have hi2 : edgeIncident (G.edges[j2]'hj2) w = true := by rcases he2 with h | h <;> simp [edgeIncident, h]
  have h1 : j1 = j0 := hall0 j1 hj1 hi1
  have h2 : j2 = j0 := hall0 j2 hj2 hi2
  have h12 : j1 = j2 := h1.trans h2.symm
  subst h12
  have hne := (G.wf_lt (G.edges[j1]'hj1) (List.getElem_mem hj1)).2.2
  rcases he1 with a | a <;> rcases he2 with b | b <;> rw [a] at b hne
  · exact (congrArg Prod.fst b).symm
  · exact (hne (congrArg Prod.fst b)).elim
  · exact (hne (congrArg Prod.snd b).symm).elim
  · exact (congrArg Prod.snd b).symm

/-- Helper: `G.deg v = (G.neighbors v).length`. -/
theorem deg_eq_neighbors_length (G : FinGraph) (v : Nat) : G.deg v = (G.neighbors v).length := by
  simp [FinGraph.deg, FinGraph.neighbors]

/-- Helper: in an induced subgraph `G0 = G.inducedSubgraph V`, if `V[i]` has ALL its `G`-neighbors
    inside `V`, then `G0.deg i = G.deg V[i]`! -/
theorem inducedSubgraph_deg_eq_of_closed {G : FinGraph} {V : List Nat} {hnd : V.Nodup}
    {hlt : ∀ v ∈ V, v < G.n} {i : Nat} (hi : i < V.length)
    (hclosed : ∀ w, G.adj (V[i]'hi) w → w ∈ V) :
    (G.inducedSubgraph V hnd hlt).deg i = G.deg (V[i]'hi) := by
  let G0 := G.inducedSubgraph V hnd hlt
  rw [deg_eq_neighbors_length G0 i, deg_eq_neighbors_length G (V[i]'hi)]
  have hmap_nd : ((G0.neighbors i).map (fun k => V.getD k 0)).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ k ∈ L, k < V.length) → (L.map (fun k => V.getD k 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hltL; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun k hk => hltL k (List.mem_cons_of_mem _ hk))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have ha_lt := hltL a (List.mem_cons_self ..)
        have hb_lt := hltL b (List.mem_cons_of_mem _ hb)
        rw [getD_eq_getElem V b 0 hb_lt, getD_eq_getElem V a 0 ha_lt] at hab
        have hpa := findPosAux_get hnd 0 a ha_lt
        have hpb := findPosAux_get hnd 0 b hb_lt
        rw [hab] at hpb
        have hba : b = a := by omega
        exact hL.1 (hba ▸ hb)
    exact haux _ (neighbors_nodup G0 i) (fun k hk => (adj_lt ((mem_neighbors_iff G0 i k).mp hk)).2)
  have hiff : ∀ w, w ∈ (G0.neighbors i).map (fun k => V.getD k 0) ↔ w ∈ G.neighbors (V[i]'hi) := by
    intro w
    rw [List.mem_map, mem_neighbors_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hadj0 := (mem_neighbors_iff G0 i k).mp hk
      have hk_lt : k < V.length := (adj_lt hadj0).2
      rw [getD_eq_getElem V k 0 hk_lt]
      exact (inducedSubgraph_adj hi hk_lt).mp hadj0
    · intro hadjG
      have hwV : w ∈ V := hclosed w hadjG
      rcases List.getElem_of_mem hwV with ⟨k, hk, rfl⟩
      refine ⟨k, (mem_neighbors_iff G0 i k).mpr ((inducedSubgraph_adj hi hk).mpr hadjG),
              getD_eq_getElem V k 0 hk⟩
  have hlen := nodup_length_eq hmap_nd (neighbors_nodup G (V[i]'hi)) hiff
  simpa [List.length_map] using hlen

/-- **Universal Star-Peeling Graph Isomorphism (ANY simple graph `G`):**
    Given `p, u < G.n` with `p ≠ u`, `G.adj p u`, `W := (G.neighbors u).erase p`, `r := W.length ≥ 1`,
    and every `w ∈ W` a leaf adjacent to `u` (`G.deg w = 1 ∧ G.adj u w`):
    Let `V0 := (List.range G.n).filter (fun v => v != u && !W.contains v)` and `G0 := G.inducedSubgraph V0`.
    Then `p ∈ V0` (say `p0 := findPosAux V0 0 p < G0.n`), `G0.n + 1 + r = G.n`, and
    `starAttach G0 p0 hp0 r ≅ G` via an explicit isomorphism sending:
    - `i < G0.n ↦ V0[i]`
    - `G0.n ↦ u`
    - `G0.n + 1 + k ↦ W[k]`. -/
theorem star_peel_iso {G : FinGraph} {p u : Nat}
    (hp : p < G.n) (hu : u < G.n) (hpu : p ≠ u) (hadj_pu : G.adj p u)
    (hW_leaf : ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w) :
    let W := (G.neighbors u).erase p
    let V0 := (List.range G.n).filter (fun v => v != u && !W.contains v)
    let hV0_nd : V0.Nodup := nodup_filter _ List.nodup_range
    let hV0_lt : ∀ v ∈ V0, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let G0 := G.inducedSubgraph V0 hV0_nd hV0_lt
    let p0 := findPosAux V0 0 p
    ∃ (hp0 : p0 < G0.n),
      G0.n + 1 + W.length = G.n ∧
      V0[p0]'hp0 = p ∧
      ∃ iso : GraphIso (starAttach G0 p0 hp0 W.length) G,
        (∀ i (hi : i < G0.n), iso.vfwd i = V0[i]'hi) ∧
        iso.vfwd G0.n = u ∧
        (∀ k (hk : k < W.length), iso.vfwd (G0.n + 1 + k) = W[k]'hk) := by
  intro W V0 hV0_nd hV0_lt G0 p0
  have hW_nd : W.Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (L.erase p).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h; rw [List.nodup_cons] at h
        by_cases hap : a = p
        · subst hap; simp [h.2]
        · simp only [List.erase, beq_false_of_ne hap, List.nodup_cons]
          exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
    exact haux _ (neighbors_nodup G u)
  have hp_not_W : p ∉ W := fun hm => ((mem_erase_iff_of_nodup _ p p (neighbors_nodup G u)).mp hm).2 rfl
  have hu_not_W : u ∉ W := fun hm =>
    adj_ne (hW_leaf u hm).2 rfl
  have hW_lt : ∀ w ∈ W, w < G.n := fun w hw => (adj_lt (hW_leaf w hw).2).2
  have hV0_mem : ∀ v, v ∈ V0 ↔ v < G.n ∧ v ≠ u ∧ v ∉ W := by
    intro v
    simp only [V0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun hm => ?_⟩
      rw [List.contains_iff_mem.mpr hm] at h3; cases h3
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩
      cases hc : W.contains v; rfl; exact (h3 (List.contains_iff_mem.mp hc)).elim
  have hp_in_V0 : p ∈ V0 := (hV0_mem p).mpr ⟨hp, hpu, hp_not_W⟩
  rcases List.getElem_of_mem hp_in_V0 with ⟨idx_p, hidx_p, hV0_idxp⟩
  have hp0_eq : p0 = idx_p := by
    dsimp only [p0]; rw [← hV0_idxp]; simpa using findPosAux_get hV0_nd 0 idx_p hidx_p
  have hp0 : p0 < G0.n := by change p0 < V0.length; rw [hp0_eq]; exact hidx_p
  have hV0_p0 : V0[p0]'hp0 = p := by simp [hp0_eq, hV0_idxp]
  -- Partition `V0 ++ [u] ++ W` = `List.range G.n`!
  have hpart_nd : (V0 ++ u :: W).Nodup := by
    rw [List.nodup_append]
    refine ⟨hV0_nd, List.nodup_cons.mpr ⟨hu_not_W, hW_nd⟩, fun a ha b hb hab => ?_⟩
    subst hab
    have ha' := (hV0_mem a).mp ha
    rw [List.mem_cons] at hb
    rcases hb with rfl | hbW
    · exact ha'.2.1 rfl
    · exact ha'.2.2 hbW
  have hpart_mem : ∀ v, v ∈ V0 ++ u :: W ↔ v ∈ List.range G.n := by
    intro v
    simp only [List.mem_append, List.mem_cons, List.mem_range, hV0_mem]
    constructor
    · rintro (⟨h1, _, _⟩ | rfl | hW); exact h1; exact hu; exact hW_lt v hW
    · intro hv
      by_cases hvu : v = u
      · exact Or.inr (Or.inl hvu)
      · by_cases hvW : v ∈ W
        · exact Or.inr (Or.inr hvW)
        · exact Or.inl ⟨hv, hvu, hvW⟩
  have hG0_len : G0.n + 1 + W.length = G.n := by
    have h := nodup_length_eq hpart_nd List.nodup_range hpart_mem
    simp only [List.length_append, List.length_cons, List.length_range] at h
    change V0.length + 1 + W.length = G.n; omega
  -- Construct `vfwd` and `vbwd`:
  let vfwd : Nat → Nat := fun y =>
    if y < G0.n then V0.getD y 0
    else if y = G0.n then u
    else W.getD (y - (G0.n + 1)) 0
  let vbwd : Nat → Nat := fun v =>
    if v = u then G0.n
    else if W.contains v then G0.n + 1 + findPosAux W 0 v
    else findPosAux V0 0 v
  have hvfwd_lt : ∀ y < (starAttach G0 p0 hp0 W.length).n, vfwd y < G.n := by
    intro y hy; rw [starAttach_n] at hy
    by_cases h1 : y < G0.n
    · simp only [vfwd, h1, ite_true]; rw [getD_eq_getElem V0 y 0 h1]; exact hV0_lt _ (List.getElem_mem h1)
    · by_cases h2 : y = G0.n
      · subst h2; simp [vfwd]; exact hu
      · simp only [vfwd, h1, h2, ite_false]
        have hk : y - (G0.n + 1) < W.length := by omega
        rw [getD_eq_getElem W _ 0 hk]; exact hW_lt _ (List.getElem_mem hk)
  have hvbwd_lt : ∀ v < G.n, vbwd v < (starAttach G0 p0 hp0 W.length).n := by
    intro v hv; rw [starAttach_n]
    by_cases hvu : v = u
    · simp only [vbwd, hvu, ite_true]; omega
    · by_cases hvW : v ∈ W
      · simp only [vbwd, hvu, ite_false, List.contains_iff_mem.mpr hvW, ite_true]
        rcases List.getElem_of_mem hvW with ⟨k, hk, rfl⟩
        have hpos := findPosAux_get hW_nd 0 k hk; omega
      · have hcf : W.contains v = false := by cases hc : W.contains v; rfl; exact (hvW (List.contains_iff_mem.mp hc)).elim
        simp only [vbwd, hvu, hcf, Bool.false_eq_true, ite_false]
        have hvV0 : v ∈ V0 := (hV0_mem v).mpr ⟨hv, hvu, hvW⟩
        rcases List.getElem_of_mem hvV0 with ⟨i, hi, rfl⟩
        have hpos := findPosAux_get hV0_nd 0 i hi; change findPosAux V0 0 V0[i] < V0.length + 1 + W.length; omega
  have hv_left : ∀ y < (starAttach G0 p0 hp0 W.length).n, vbwd (vfwd y) = y := by
    intro y hy; rw [starAttach_n] at hy
    by_cases h1 : y < G0.n
    · simp only [vfwd, h1, ite_true]; rw [getD_eq_getElem V0 y 0 h1]
      have hmem := (hV0_mem (V0[y]'h1)).mp (List.getElem_mem h1)
      have hcf : W.contains (V0[y]'h1) = false := by cases hc : W.contains (V0[y]'h1); rfl; exact (hmem.2.2 (List.contains_iff_mem.mp hc)).elim
      simp only [vbwd, hmem.2.1, hcf, Bool.false_eq_true, ite_false]
      simpa using findPosAux_get hV0_nd 0 y h1
    · by_cases h2 : y = G0.n
      · subst h2; simp [vfwd, vbwd]
      · simp only [vfwd, h1, h2, ite_false]
        have hk : y - (G0.n + 1) < W.length := by omega
        rw [getD_eq_getElem W _ 0 hk]
        have hw_mem : W[y - (G0.n + 1)]'hk ∈ W := List.getElem_mem hk
        have hwu : W[y - (G0.n + 1)]'hk ≠ u := fun e => hu_not_W (e ▸ hw_mem)
        simp only [vbwd, hwu, ite_false, List.contains_iff_mem.mpr hw_mem, ite_true]
        have hpos := findPosAux_get hW_nd 0 (y - (G0.n + 1)) hk; omega
  have hv_right : ∀ v < G.n, vfwd (vbwd v) = v := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu; simp [vbwd, vfwd]
    · by_cases hvW : v ∈ W
      · simp only [vbwd, hvu, ite_false, List.contains_iff_mem.mpr hvW, ite_true]
        rcases List.getElem_of_mem hvW with ⟨k, hk, rfl⟩
        have hpos : findPosAux W 0 W[k] = k := by simpa using findPosAux_get hW_nd 0 k hk
        simp only [vfwd, hpos, show ¬ (G0.n + 1 + k < G0.n) by omega, show G0.n + 1 + k ≠ G0.n by omega, ite_false,
                   Nat.add_sub_cancel_left]
        exact getD_eq_getElem W k 0 hk
      · have hcf : W.contains v = false := by cases hc : W.contains v; rfl; exact (hvW (List.contains_iff_mem.mp hc)).elim
        simp only [vbwd, hvu, hcf, Bool.false_eq_true, ite_false]
        have hvV0 : v ∈ V0 := (hV0_mem v).mpr ⟨hv, hvu, hvW⟩
        rcases List.getElem_of_mem hvV0 with ⟨i, hi, rfl⟩
        have hpos : findPosAux V0 0 V0[i] = i := by simpa using findPosAux_get hV0_nd 0 i hi
        have hi0 : i < G0.n := hi
        simp only [vfwd, hpos, hi0, ite_true]
        exact getD_eq_getElem V0 i 0 hi
  have hadj : ∀ a b, a < (starAttach G0 p0 hp0 W.length).n → b < (starAttach G0 p0 hp0 W.length).n →
      ((starAttach G0 p0 hp0 W.length).adj a b ↔ G.adj (vfwd a) (vfwd b)) := by
    intro a b ha hb
    rw [starAttach_n] at ha hb
    rw [starAttach_adj_iff]
    by_cases ha0 : a < G0.n <;> by_cases hb0 : b < G0.n
    · -- Both in `G0`:
      simp only [vfwd, ha0, hb0, ite_true]
      rw [getD_eq_getElem V0 a 0 ha0, getD_eq_getElem V0 b 0 hb0, ← inducedSubgraph_adj ha0 hb0]
      constructor
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩)
        · exact h
        · omega
        · omega
        · omega
        · omega
      · exact Or.inl
    · by_cases hbu : b = G0.n
      · -- `a < G0.n`, `b = G0.n` (`u`):
        subst hbu
        simp only [vfwd, ha0, ite_true, show ¬ (G0.n < G0.n) by omega, ite_false]
        rw [getD_eq_getElem V0 a 0 ha0]
        constructor
        · rintro (h | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩)
          · have := (adj_lt h).2; omega
          · rw [hV0_p0]; exact hadj_pu
          · omega
          · omega
          · omega
        · intro hadjG
          have hmem_nb : V0[a]'ha0 ∈ G.neighbors u := (mem_neighbors_iff G u _).mpr (adj_symm hadjG)
          have hnotW : V0[a]'ha0 ∉ W := ((hV0_mem _).mp (List.getElem_mem ha0)).2.2
          have heq_p : V0[a]'ha0 = p := by
            apply Classical.byContradiction; intro hne
            exact hnotW ((mem_erase_iff_of_nodup _ p _ (neighbors_nodup G u)).mpr ⟨hmem_nb, hne⟩)
          have hap0 : a = p0 := by
            have h1 := findPosAux_get hV0_nd 0 a ha0
            have h2 := findPosAux_get hV0_nd 0 p0 hp0
            rw [heq_p, ← hV0_p0] at h1; omega
          exact Or.inr (Or.inl ⟨hap0, trivial⟩)
      · -- `a < G0.n`, `b = G0.n + 1 + k` (`W[k]`):
        have hk : b - (G0.n + 1) < W.length := by omega
        simp only [vfwd, ha0, hb0, hbu, ite_true, ite_false]
        rw [getD_eq_getElem V0 a 0 ha0, getD_eq_getElem W _ 0 hk]
        constructor
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩)
          · have := (adj_lt h).2; omega
          · exact h.elim
          · omega
          · omega
          · omega
        · intro hadjG
          have hlf := hW_leaf _ (List.getElem_mem hk)
          have heq := eq_of_adj_leaf hlf.1 hlf.2 hadjG
          exact (((hV0_mem _).mp (List.getElem_mem ha0)).2.1 heq).elim
    · by_cases hau : a = G0.n
      · -- `a = G0.n` (`u`), `b < G0.n`:
        subst hau
        simp only [vfwd, hb0, ite_true, show ¬ (G0.n < G0.n) by omega, ite_false]
        rw [getD_eq_getElem V0 b 0 hb0]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩)
          · have := (adj_lt h).1; omega
          · omega
          · rw [hV0_p0]; exact adj_symm hadj_pu
          · omega
          · omega
        · intro hadjG
          have hmem_nb : V0[b]'hb0 ∈ G.neighbors u := (mem_neighbors_iff G u _).mpr hadjG
          have hnotW : V0[b]'hb0 ∉ W := ((hV0_mem _).mp (List.getElem_mem hb0)).2.2
          have heq_p : V0[b]'hb0 = p := by
            apply Classical.byContradiction; intro hne
            exact hnotW ((mem_erase_iff_of_nodup _ p _ (neighbors_nodup G u)).mpr ⟨hmem_nb, hne⟩)
          have hbp0 : b = p0 := by
            have h1 := findPosAux_get hV0_nd 0 b hb0
            have h2 := findPosAux_get hV0_nd 0 p0 hp0
            rw [heq_p, ← hV0_p0] at h1; omega
          exact Or.inr (Or.inr (Or.inl ⟨trivial, hbp0⟩))
      · -- `a = G0.n + 1 + k`, `b < G0.n`:
        have hk : a - (G0.n + 1) < W.length := by omega
        simp only [vfwd, ha0, hau, hb0, ite_true, ite_false]
        rw [getD_eq_getElem W _ 0 hk, getD_eq_getElem V0 b 0 hb0]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩)
          · have := (adj_lt h).1; omega
          · omega
          · exact h.elim
          · omega
          · omega
        · intro hadjG
          have hlf := hW_leaf _ (List.getElem_mem hk)
          have heq := eq_of_adj_leaf hlf.1 hlf.2 (adj_symm hadjG)
          exact (((hV0_mem _).mp (List.getElem_mem hb0)).2.1 heq).elim
    · -- Both `≥ G0.n`:
      by_cases hau : a = G0.n <;> by_cases hbu : b = G0.n
      · subst hau; subst hbu
        simp only [vfwd, show ¬ (G0.n < G0.n) by omega, ite_false, ite_true]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩)
          · have := (adj_lt h).1; omega
          · omega
          · omega
          · omega
          · omega
        · intro h; exact (adj_ne h rfl).elim
      · subst hau
        have hk : b - (G0.n + 1) < W.length := by omega
        simp only [vfwd, show ¬ (G0.n < G0.n) by omega, hb0, hbu, ite_false, ite_true]
        rw [getD_eq_getElem W _ 0 hk]
        exact ⟨fun _ => (hW_leaf _ (List.getElem_mem hk)).2,
               fun _ => Or.inr (Or.inr (Or.inr ⟨b - (G0.n + 1), hk, Or.inl ⟨trivial, by omega⟩⟩))⟩
      · subst hbu
        have hk : a - (G0.n + 1) < W.length := by omega
        simp only [vfwd, show ¬ (G0.n < G0.n) by omega, ha0, hau, ite_false, ite_true]
        rw [getD_eq_getElem W _ 0 hk]
        exact ⟨fun _ => adj_symm (hW_leaf _ (List.getElem_mem hk)).2,
               fun _ => Or.inr (Or.inr (Or.inr ⟨a - (G0.n + 1), hk, Or.inr ⟨by omega, trivial⟩⟩))⟩
      · have hka : a - (G0.n + 1) < W.length := by omega
        have hkb : b - (G0.n + 1) < W.length := by omega
        simp only [vfwd, ha0, hau, hb0, hbu, ite_false]
        rw [getD_eq_getElem W _ 0 hka, getD_eq_getElem W _ 0 hkb]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩)
          · have := (adj_lt h).1; omega
          · omega
          · exact h.elim
          · exact h.elim
          · exact h.elim
        · intro hadjG
          have hlf := hW_leaf _ (List.getElem_mem hkb)
          have heq := eq_of_adj_leaf hlf.1 hlf.2 hadjG
          exact (hu_not_W (heq ▸ List.getElem_mem hka)).elim
  let iso := graphIso_of_vertBij (by rw [starAttach_n]; exact hG0_len) vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj
  refine ⟨hp0, hG0_len, hV0_p0, iso, ?_, ?_, ?_⟩
  · intro i hi; simp only [iso, graphIso_of_vertBij, vfwd, hi, ite_true]; exact getD_eq_getElem V0 i 0 hi
  · simp [iso, graphIso_of_vertBij, vfwd]
  · intro k hk
    simp only [iso, graphIso_of_vertBij, vfwd, show ¬ (G0.n + 1 + k < G0.n) by omega,
               show G0.n + 1 + k ≠ G0.n by omega, ite_false, Nat.add_sub_cancel_left]
    exact getD_eq_getElem W k 0 hk

/-- **Universal Star-Peeling Reduction Step (`star_peel_conj_pin_step`):**
    Given ANY simple graph `G` with star witness `(p, u, W)` (`W.length ≥ 1`), valid pinned set `S`,
    and disjoint satisfiable `h`, reduces `FcLB (conj h (pinSwitches (protectedFn G) S)) (beta + G.phi - S.length)`
    PURELY to the inductive hypothesis on the strictly smaller induced subgraph `G0` (with `S0 := S_star.erase G0.n`
    if `p0 ∉ S0`, or `S0.erase p0` if `p0 ∈ S0`)! -/
theorem star_peel_conj_pin_step {G : FinGraph} {p u : Nat}
    (hp : p < G.n) (hu : u < G.n) (hpu : p ≠ u) (hadj_pu : G.adj p u)
    (hW_pos : 1 ≤ ((G.neighbors u).erase p).length)
    (hW_leaf : ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {h : BoolFn Nat} {M beta : Nat}
    (hM : G.n + G.edges.length ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    (hIH : ∀ (G0 : FinGraph) (S0 : List Nat),
      G0 = G.inducedSubgraph ((List.range G.n).filter (fun v => v != u && !((G.neighbors u).erase p).contains v))
             (nodup_filter _ List.nodup_range) (fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1) →
      ValidPinnedSet G0 S0 →
      FcLB (conj h (pinSwitches (protectedFn G0) S0)) (beta + G0.phi - S0.length)) :
    FcLB (conj h (pinSwitches (protectedFn G) S)) (beta + G.phi - S.length) := by
  let W := (G.neighbors u).erase p
  let V0 := (List.range G.n).filter (fun v => v != u && !W.contains v)
  let hV0_nd : V0.Nodup := nodup_filter _ List.nodup_range
  let hV0_lt : ∀ v ∈ V0, v < G.n := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  let G0 := G.inducedSubgraph V0 hV0_nd hV0_lt
  let p0 := findPosAux V0 0 p
  rcases star_peel_iso hp hu hpu hadj_pu hW_leaf with ⟨hp0, hG0_len, hV0_p0, iso, hvf_V0, hvf_u, hvf_W⟩
  change p0 < G0.n at hp0
  change G0.n + 1 + W.length = G.n at hG0_len
  change V0[p0]'hp0 = p at hV0_p0
  change GraphIso (starAttach G0 p0 hp0 W.length) G at iso
  change ∀ i (hi : i < G0.n), iso.vfwd i = V0[i]'hi at hvf_V0
  change iso.vfwd G0.n = u at hvf_u
  change ∀ k (hk : k < W.length), iso.vfwd (G0.n + 1 + k) = W[k]'hk at hvf_W
  change 1 ≤ W.length at hW_pos
  let Gstar := starAttach G0 p0 hp0 W.length
  have hS_lt : ∀ w ∈ S, w < G.n := fun w hw => (hS.2 w hw).1
  -- Pull `S` back across `iso` to `S_star := S.map iso.vbwd`!
  let S_star := S.map iso.vbwd
  have hSstar_len : S_star.length = S.length := List.length_map _
  have hSstar_nd : S_star.Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < G.n) → (L.map iso.vbwd).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hltL; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun x hx => hltL x (List.mem_cons_of_mem _ hx))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b = a := by
          have := congrArg iso.vfwd hab
          rw [iso.v_right b (hltL b (List.mem_cons_of_mem _ hb)), iso.v_right a (hltL a (List.mem_cons_self ..))] at this
          exact this
        exact hL.1 (hba ▸ hb)
    exact haux S hS.1 hS_lt
  have hSstar_lt : ∀ v ∈ S_star, v < Gstar.n := fun v hv => by
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩; exact iso.vbwd_lt w (hS_lt w hw)
  have hSstar_le_G0n : ∀ v ∈ S_star, v ≤ G0.n := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨w, hwS, rfl⟩
    have hv_lt := iso.vbwd_lt w (hS_lt w hwS)
    rw [starAttach_n] at hv_lt
    apply Classical.byContradiction; intro hgt
    have hk : iso.vbwd w - (G0.n + 1) < W.length := by omega
    have hvf := hvf_W (iso.vbwd w - (G0.n + 1)) hk
    have hidx : G0.n + 1 + (iso.vbwd w - (G0.n + 1)) = iso.vbwd w := by omega
    rw [hidx, iso.v_right w (hS_lt w hwS)] at hvf
    have hdeg1 := (hW_leaf w (hvf ▸ List.getElem_mem hk)).1
    have hdeg2 := (hS.2 w hwS).2.1
    omega
  have hS_iff_star : ∀ w < G.n, w ∈ S ↔ iso.vbwd w ∈ S_star := by
    intro w hw; constructor
    · intro h; exact List.mem_map.mpr ⟨w, h, rfl⟩
    · intro h; rcases List.mem_map.mp h with ⟨a, ha, hab⟩
      have haw : a = w := by
        have := congrArg iso.vfwd hab; rw [iso.v_right a (hS_lt a ha), iso.v_right w hw] at this; exact this
      exact haw ▸ ha
  let S0 := S_star.erase G0.n
  have hS0_nd : S0.Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (L.erase G0.n).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h; rw [List.nodup_cons] at h
        by_cases ha : a = G0.n
        · subst ha; simp [h.2]
        · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
          exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
    exact haux S_star hSstar_nd
  have hS0_lt : ∀ v ∈ S0, v < G0.n := fun v hv => by
    have ⟨h1, h2⟩ := (mem_erase_iff_of_nodup S_star G0.n v hSstar_nd).mp hv
    have := hSstar_le_G0n v h1; omega
  have hV0_mem : ∀ v, v ∈ V0 ↔ v < G.n ∧ v ≠ u ∧ v ∉ W := by
    intro v; simp only [V0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun hm => ?_⟩; rw [List.contains_iff_mem.mpr hm] at h3; cases h3
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩; cases hc : W.contains v; rfl; exact (h3 (List.contains_iff_mem.mp hc)).elim
  -- Every `v ∈ S0` has `V0[v] ∈ S`, has a leaf neighbor in `V0` (hence `1 ≤ G0.deg v`), and if `v ≠ p0` then `2 ≤ G0.deg v`!
  have hS0_leaf : ∀ v ∈ S0, ∃ (hv : v < G0.n),
      (∃ w0 < G0.n, G0.adj v w0 ∧ G0.deg w0 = 1) ∧
      (v ≠ p0 → 2 ≤ G0.deg v) := by
    intro v hvS0
    have hv_lt : v < G0.n := hS0_lt v hvS0
    have hv_star : v ∈ S_star := ((mem_erase_iff_of_nodup S_star G0.n v hSstar_nd).mp hvS0).1
    have hV0v_S : V0[v]'hv_lt ∈ S := by
      have h1 := hvf_V0 v hv_lt
      have hv_in : iso.vbwd (V0[v]'hv_lt) = v := by rw [← h1]; exact iso.v_left v (by rw [starAttach_n]; omega)
      exact (hS_iff_star _ (hV0_lt _ (List.getElem_mem hv_lt))).mpr (by rw [hv_in]; exact hv_star)
    rcases (hS.2 _ hV0v_S).2.2 with ⟨w, hw_lt, hvw, hw_deg⟩
    -- `w` has `G.deg w = 1`, while `G.deg u ≥ 2`, so `w ≠ u`; and `w`'s ONLY neighbor is `V0[v] ≠ u`, so `w ∉ W`!
    have hdeg_u_ge2 : 2 ≤ G.deg u := by
      rw [deg_eq_neighbors_length]
      have hp_nb : p ∈ G.neighbors u := (mem_neighbors_iff G u p).mpr (adj_symm hadj_pu)
      have := erase_length_of_mem (G.neighbors u) p hp_nb
      change W.length + 1 = (G.neighbors u).length at this; omega
    have hwu : w ≠ u := fun e => by subst e; omega
    have hw_not_W : w ∉ W := by
      intro hm
      have huw := (hW_leaf w hm).2
      have hV0v_eq_u := eq_of_adj_leaf hw_deg huw hvw
      exact ((hV0_mem _).mp (List.getElem_mem hv_lt)).2.1 hV0v_eq_u
    have hw_V0 : w ∈ V0 := (hV0_mem w).mpr ⟨hw_lt, hwu, hw_not_W⟩
    rcases List.getElem_of_mem hw_V0 with ⟨w0, hw0_lt, hV0_w0⟩
    have hadj0 : G0.adj v w0 := (inducedSubgraph_adj hv_lt hw0_lt).mpr (hV0_w0.symm ▸ hvw)
    have hw0_deg : G0.deg w0 = 1 := by
      have hclosed_w : ∀ z, G.adj (V0[w0]'hw0_lt) z → z ∈ V0 := by
        intro z hz; rw [hV0_w0] at hz
        have hzv : z = V0[v]'hv_lt := eq_of_adj_leaf hw_deg hvw (adj_symm hz)
        exact hzv ▸ List.getElem_mem hv_lt
      rw [inducedSubgraph_deg_eq_of_closed hw0_lt hclosed_w, hV0_w0, hw_deg]
    refine ⟨hv_lt, ⟨w0, hw0_lt, hadj0, hw0_deg⟩, fun hvp0 => ?_⟩
    -- For `v ≠ p0`, `V0[v]` is NOT adjacent to `u` and NOT adjacent to any `w' ∈ W`!
    have hclosed_v : ∀ z, G.adj (V0[v]'hv_lt) z → z ∈ V0 := by
      intro z hz
      have hz_lt := (adj_lt hz).2
      refine (hV0_mem z).mpr ⟨hz_lt, ?_, ?_⟩
      · intro hzu; subst z
        have hnb : V0[v]'hv_lt ∈ G.neighbors u := (mem_neighbors_iff G u _).mpr (adj_symm hz)
        have hnotW := ((hV0_mem _).mp (List.getElem_mem hv_lt)).2.2
        have hvp : V0[v]'hv_lt = p := by
          apply Classical.byContradiction; intro hne
          exact hnotW ((mem_erase_iff_of_nodup _ p _ (neighbors_nodup G u)).mpr ⟨hnb, hne⟩)
        have hv_eq : v = p0 := by
          have h1 := findPosAux_get hV0_nd 0 v hv_lt
          have h2 := findPosAux_get hV0_nd 0 p0 hp0
          rw [hvp, ← hV0_p0] at h1; omega
        exact hvp0 hv_eq
      · intro hzW
        have hlf := hW_leaf z hzW
        have heq_u := eq_of_adj_leaf hlf.1 hlf.2 hz
        exact ((hV0_mem _).mp (List.getElem_mem hv_lt)).2.1 heq_u
    rw [inducedSubgraph_deg_eq_of_closed hv_lt hclosed_v]
    exact (hS.2 _ hV0v_S).2.1
  have hS0_deg1 : ∀ v ∈ S0, v < G0.n ∧ 1 ≤ G0.deg v := by
    intro v hv
    rcases hS0_leaf v hv with ⟨hv_lt, ⟨w0, _, hadj0, _⟩, _⟩
    refine ⟨hv_lt, ?_⟩
    rw [deg_eq_neighbors_length]
    have hm : w0 ∈ G0.neighbors v := (mem_neighbors_iff G0 v w0).mpr hadj0
    cases hn : G0.neighbors v with | nil => rw [hn] at hm; simp at hm | cons _ _ => simp
  have hM_star : G0.n + G0.edges.length + 2 * W.length + 2 ≤ M := by
    have h1 : Gstar.n + Gstar.edges.length = G.n + G.edges.length := by rw [iso.vn, iso.en]
    rw [starAttach_n, starAttach_edges_length] at h1; omega
  -- Split on `p0 ∈ S0` vs `p0 ∉ S0` to bound `H_p`!
  let G0_e := attachEdgeVertex G0 p0 hp0
  let H_p := restrictFn (conj h (pinSwitches (protectedFn G0_e) S0)) G0.n true
  have hHp_bound : ∃ B_Hp : Nat,
      (B_Hp + 3 * W.length + 1 = beta + Gstar.phi - S0.length) ∧
      (B_Hp + 3 * W.length = beta + Gstar.phi - (S0.length + 1)) ∧
      FcLB H_p B_Hp ∧ NonConst H_p := by
    have hphi_star : Gstar.phi = G0.phi + 3 * W.length + 2 := starAttach_phi G0 p0 hp0 hW_pos
    by_cases hp0S : p0 ∈ S0
    · let S0' := S0.erase p0
      have hS0'_len : S0'.length + 1 = S0.length := erase_length_of_mem S0 p0 hp0S
      have hS0'_valid : ValidPinnedSet G0 S0' := by
        refine ⟨?_, fun v hv => ?_⟩
        · have haux : ∀ (L : List Nat), L.Nodup → (L.erase p0).Nodup := by
            intro L; induction L with
            | nil => intro _; exact List.nodup_nil
            | cons a r ih =>
              intro h; rw [List.nodup_cons] at h
              by_cases ha : a = p0
              · subst ha; simp [h.2]
              · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
                exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
          exact haux S0 hS0_nd
        · have ⟨hvS0, hvp0⟩ := (mem_erase_iff_of_nodup S0 p0 v hS0_nd).mp hv
          rcases hS0_leaf v hvS0 with ⟨hv_lt, hlf, hdeg2⟩
          exact ⟨hv_lt, hdeg2 hvp0, hlf⟩
      have hS0'_le_phi : S0'.length ≤ G0.phi := validPinnedSet_le_phi hS0'_valid
      have hlb_T0 := hIH G0 S0' rfl hS0'_valid
      rcases attachEdgeVertex_Hp_of_mem_S0 G0 p0 hp0 S0 hS0_nd hS0_lt hp0S (by omega) hdisj with ⟨φp, hφp⟩
      have hnc_T0' : NonConst (conj h (pinSwitches (protectedFn G0) S0')) := by
        rcases hh_sat with ⟨env_h, henv_h⟩
        refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
        simp only [conj]
        have hf : pinSwitches (protectedFn G0) S0' (patchEnv env_h M (fun _ => false)) = false := by
          cases hc : pinSwitches (protectedFn G0) S0' (patchEnv env_h M (fun _ => false))
          · rfl
          · exfalso
            rw [pinSwitches_eval, protectedFn_iff] at hc
            rcases hc p0 hp0 with h1 | ⟨j, hj, _, h2⟩
            · have hp0_not' : p0 ∉ S0' := fun hm => ((mem_erase_iff_of_nodup S0 p0 p0 hS0_nd).mp hm).2 rfl
              simp [hp0_not', patchEnv_lt env_h M _ (show p0 < M by omega)] at h1
            · simp [show G0.n + j ∉ S0' from fun hm => by have := (hS0'_valid.2 _ hm).1; omega,
                    patchEnv_lt env_h M _ (show G0.n + j < M by omega)] at h2
        have hht : h (patchEnv env_h M (fun _ => true)) = true := by rw [eval_h_patchEnv hdisj, henv_h]
        have hpt : pinSwitches (protectedFn G0) S0' (patchEnv env_h M (fun _ => true)) = true := by
          rw [pinSwitches_eval, protectedFn_iff]
          intro v hv
          by_cases hvS : v ∈ S0'
          · rcases exists_edge_incident_of_deg_pos G0 v (by have := (hS0'_valid.2 v hvS).2.1; omega) with ⟨j, hj, hinc⟩
            exact Or.inr ⟨j, hj, hinc, by
              simp [show G0.n + j ∉ S0' from fun hm => by have := (hS0'_valid.2 _ hm).1; omega,
                    patchEnv_lt env_h M _ (show G0.n + j < M by omega)]⟩
          · exact Or.inl (by simp [hvS, patchEnv_lt env_h M _ (show v < M by omega)])
        rw [hf, hht, hpt]; simp
      refine ⟨beta + G0.phi - S0'.length, by omega, by omega,
              fcLB_of_var_equiv φp hlb_T0 hφp, nonConst_of_var_equiv φp hnc_T0' hφp⟩
    · have hS0_valid : ValidPinnedSet G0 S0 := by
        refine ⟨hS0_nd, fun v hv => ?_⟩
        rcases hS0_leaf v hv with ⟨hv_lt, hlf, hdeg2⟩
        exact ⟨hv_lt, hdeg2 (fun e => hp0S (e ▸ hv)), hlf⟩
      have hS0_le_phi : S0.length ≤ G0.phi := validPinnedSet_le_phi hS0_valid
      have hlb_T0 := hIH G0 S0 rfl hS0_valid
      have ⟨hHp_lb, hHp_nc⟩ := attachEdgeVertex_Hp_of_not_mem_S0 G0 p0 hp0 S0
        (fun v hv => ⟨(hS0_valid.2 v hv).1, (hS0_valid.2 v hv).2.1⟩) hp0S (by omega) hdisj hh_sat hlb_T0
      refine ⟨beta + G0.phi - S0.length + 1, by omega, by omega, hHp_lb, hHp_nc⟩
  rcases hHp_bound with ⟨B_Hp, hB_unpin, hB_pin, hHp_lb, hHp_nc⟩
  have ⟨hlb_full, hlb_u0⟩ := star_attach_conj_pin_lb G0 p0 hp0 S0 hS0_deg1 W.length hW_pos hM_star hdisj hh_sat hHp_lb hHp_nc
  -- Now transport across `iso` depending on whether `G0.n ∈ S_star` (`u ∈ S`)!
  have hdisj_G : ∀ x < G.n + G.edges.length, ¬ DependsOn h x := fun x hx => hdisj x (by omega)
  rw [← graphIso_phi iso, ← hSstar_len]
  apply fcLB_conj_pin_of_graphIso iso hdisj_G hSstar_lt hS_iff_star hS_lt
  by_cases huS : G0.n ∈ S_star
  · have hSstar_len_eq : S_star.length = S0.length + 1 := (erase_length_of_mem S_star G0.n huS).symm
    rw [hSstar_len_eq, ← hB_pin]
    apply fcLB_of_eq hlb_u0
    intro env
    simp only [restrictFn, conj]
    have hh_u : h (update env G0.n false) = h env := eval_h_update_lt hdisj env (by omega) false
    rw [hh_u]; congr 1
    exact congrFun (pinSwitches_restrict_mem (protectedFn Gstar) huS) env
  · have hS0_eq : S0 = S_star := by
      have haux : ∀ (L : List Nat), G0.n ∉ L → L.erase G0.n = L := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a r ih =>
          intro h; rw [List.mem_cons] at h
          have ha : a ≠ G0.n := fun e => h (Or.inl e.symm)
          simp only [List.erase, beq_false_of_ne ha, ih (fun hm => h (Or.inr hm))]
      exact haux S_star huS
    rw [← hS0_eq, ← hB_unpin]
    exact hlb_full

/-! ## Section 2: Isolated Vertex & Isolated `K_2` Reductions for Theorem 7 -/

/-- Helper: `deleteVertex` of a degree-0 vertex preserves `IsForest`, `ValidPinnedSet`, and `phi = phi' + 1`. -/
theorem isolated_vertex_conj_pin_step {G : FinGraph} {v : Nat} (hv : v < G.n) (hn2 : 2 ≤ G.n)
    (hdeg0 : G.deg v = 0) {S : List Nat} (hS : ValidPinnedSet G S)
    {h : BoolFn Nat} {M B : Nat}
    (hM : G.n + G.edges.length ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    (hdel_lb : FcLB (conj h (pinSwitches (protectedFn (G.deleteVertex v hv)) (S.map (shiftDownVert v)))) B) :
    FcLB (conj h (pinSwitches (protectedFn G) S)) (B + 1) := by
  let G' := G.deleteVertex v hv
  let S' := S.map (shiftDownVert v)
  have hv_notS : v ∉ S := fun hm => by have := (hS.2 v hm).2.1; omega
  have hS_lt : ∀ u ∈ S, u < G.n := fun u hu => (hS.2 u hu).1
  have hS_ne : ∀ u ∈ S, u ≠ v := fun u hu e => hv_notS (e ▸ hu)
  have hno_inc : ∀ (j : Nat) (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) v = false :=
    (deg_eq_zero_iff G v).mp hdeg0
  have hG'e : G'.edges.length = G.edges.length := by
    have h1 := deleteVertex_edges_length G v hv
    change G'.edges.length + G.deg v = G.edges.length at h1; omega
  -- Equivalence: `restrictFn (conj h (pinSwitches (protectedFn G) S)) v true` ≅ `conj h (pinSwitches (protectedFn G') S')`!
  let nonInc := nonIncidentIdxsAux G.edges 0 v
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 v
  have hnonInc_len : nonInc.length = G'.edges.length := by
    simp only [nonInc, G', FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G.edges 0 v
  have hmem_map_sd : ∀ u < G.n, u ≠ v → (shiftDownVert v u ∈ S' ↔ u ∈ S) := by
    intro u _ huv; constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
      exact (shiftDown_inj (hS_ne a ha) huv heq) ▸ ha
    · intro hu; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert v y
    else if y < G.n + G.edges.length then G'.n + findPosAux nonInc 0 (y - G.n)
    else y
  have heq_v1 : ∀ env,
      restrictFn (conj h (pinSwitches (protectedFn G) S)) v true (fun y => env (φ y)) =
      conj h (pinSwitches (protectedFn G') S') env := by
    intro env
    simp only [restrictFn, conj]
    have hh_eq : h (update (fun y => env (φ y)) v true) = h env := by
      apply eq_of_agree_ge M hdisj
      intro y hy
      simp [update, show y ≠ v by omega, φ, show ¬ (y < G.n) by omega,
            show ¬ (y < G.n + G.edges.length) by omega]
    rw [hh_eq]; congr 1
    apply Bool.eq_iff_iff.mpr
    rw [pinSwitches_eval, pinSwitches_eval, protectedFn_iff, protectedFn_iff]
    have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
    have hge_notS' : ∀ y, G'.n ≤ y → y ∉ S' := fun y hy hm => by
      rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
      have ha_lt := hS_lt a ha; have ha_ne := hS_ne a ha
      simp only [G', FinGraph.deleteVertex, shiftDownVert] at hy; split at hy <;> omega
    constructor
    · intro hG u hu
      let w := shiftUpVert v u
      have hw_lt : w < G.n := by unfold w shiftUpVert; simp only [G', FinGraph.deleteVertex] at hu; split <;> omega
      have hw_ne : w ≠ v := by unfold w shiftUpVert; split <;> omega
      have hsd : shiftDownVert v w = u := shiftDownVert_shiftUpVert v u
      rcases hG w hw_lt with hsw | ⟨j, hj, hinc_w, henv⟩
      · left
        simp only [update, hw_ne, ite_false, φ, hw_lt, ite_true, hsd] at hsw
        by_cases huS' : u ∈ S'
        · have hwS : w ∈ S := (hmem_map_sd w hw_lt hw_ne).mp (hsd ▸ huS')
          simp [hwS] at hsw
        · have hwNotS : w ∉ S := fun hm => huS' (hsd ▸ (hmem_map_sd w hw_lt hw_ne).mpr hm)
          simp [hwNotS] at hsw; simp [huS', hsw]
      · simp only [hge_notS (G.n + j) (by omega), ite_false, update, show G.n + j ≠ v by omega,
                   φ, show ¬ (G.n + j < G.n) by omega, show G.n + j < G.n + G.edges.length by omega,
                   ite_true, Nat.add_sub_cancel_left] at henv
        have hj_ni : j ∈ nonInc :=
          (nonIncidentIdxsAux_mem_iff G.edges 0 v j).mpr ⟨Nat.zero_le j, by simpa using hj, by simpa using hno_inc j hj⟩
        rcases List.getElem_of_mem hj_ni with ⟨idx, hidx, hget⟩
        have hpos : findPosAux nonInc 0 j = idx := by rw [← hget]; simpa using findPosAux_get hnonInc_nd 0 idx hidx
        have hidx_del : idx < G'.edges.length := hnonInc_len ▸ hidx
        have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e v)).length := by
          simpa [G', FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
        rcases nonIncidentIdxsAux_get G.edges 0 v idx hidx hidx_f with ⟨_, _, heq_f, _⟩
        have he_del : G'.edges[idx]'hidx_del = (shiftDownVert v (G.edges[j]'hj).1, shiftDownVert v (G.edges[j]'hj).2) := by
          simp only [G', FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have hgf : (G.edges.filter (fun e => !edgeIncident e v))[idx]'hidx_f = G.edges[j]'hj := by
            simpa [nonInc, hget] using heq_f.symm
          rw [hgf]
        have hinc_u : edgeIncident (G'.edges[idx]'hidx_del) u = true := by
          rw [he_del, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_w
          rcases hinc_w with h1 | h2
          · left; rw [h1, hsd]
          · right; rw [h2, hsd]
        right; rw [hpos] at henv
        exact ⟨idx, hidx_del, hinc_u, by simp [hge_notS' (G'.n + idx) (by omega), henv]⟩
    · intro hG' w hw
      by_cases hwv : w = v
      · subst hwv; left; simp [hv_notS, update]
      · let u := shiftDownVert v w
        have hu_lt : u < G'.n := by simp only [G', FinGraph.deleteVertex, u, shiftDownVert]; split <;> omega
        rcases hG' u hu_lt with hsw | ⟨idx, hidx_del, hinc_u, henv⟩
        · left
          by_cases hwS : w ∈ S
          · have huS' : u ∈ S' := (hmem_map_sd w hw hwv).mpr hwS; simp [huS'] at hsw
          · have huNotS' : u ∉ S' := fun hm => hwS ((hmem_map_sd w hw hwv).mp hm)
            simp [huNotS'] at hsw; simp [hwS, update, hwv, φ, hw, u, hsw]
        · have hidx_ni : idx < nonInc.length := hnonInc_len ▸ hidx_del
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e v)).length := by
            simpa [G', FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 v idx hidx_ni hidx_f with ⟨_, hj_lt0, heq_f, hnot_v0⟩
          let j := nonInc[idx]'hidx_ni
          have hj_lt : j < G.edges.length := by simpa [j, nonInc] using hj_lt0
          have hnot_v : edgeIncident (G.edges[j]'hj_lt) v = false := by simpa [j, nonInc] using hnot_v0
          have hpos : findPosAux nonInc 0 j = idx := by simpa [j] using findPosAux_get hnonInc_nd 0 idx hidx_ni
          have he_del : G'.edges[idx]'hidx_del = (shiftDownVert v (G.edges[j]'hj_lt).1, shiftDownVert v (G.edges[j]'hj_lt).2) := by
            simp only [G', FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e v))[idx]'hidx_f = G.edges[j]'hj_lt := by
              simpa [j, nonInc] using heq_f.symm
            rw [hgf]
          have hinc_w : edgeIncident (G.edges[j]'hj_lt) w = true := by
            rw [he_del, edgeIncident_iff] at hinc_u
            have h1_ne : (G.edges[j]'hj_lt).1 ≠ v := fun e => by simp [edgeIncident, e] at hnot_v
            have h2_ne : (G.edges[j]'hj_lt).2 ≠ v := fun e => by simp [edgeIncident, e] at hnot_v
            rw [edgeIncident_iff]
            rcases hinc_u with h1 | h2
            · left; exact shiftDown_inj h1_ne hwv h1
            · right; exact shiftDown_inj h2_ne hwv h2
          right; simp only [hge_notS' (G'.n + idx) (by omega), ite_false] at henv
          exact ⟨j, hj_lt, hinc_w, by
            simp [hge_notS (G.n + j) (by omega), update, show G.n + j ≠ v by omega,
                  φ, show ¬ (G.n + j < G.n) by omega, show G.n + j < G.n + G.edges.length by omega,
                  Nat.add_sub_cancel_left, hpos, henv]⟩
  -- Witnesses: `DependsOn _ v` and `NonConst (conj h (pinSwitches (protectedFn G') S'))`!
  rcases hh_sat with ⟨env_h, henv_h⟩
  have hdep_v : DependsOn (conj h (pinSwitches (protectedFn G) S)) v := by
    let env := patchEnv env_h M (fun _ => true)
    refine ⟨env, ?_⟩
    simp only [conj]
    have hf : pinSwitches (protectedFn G) S (update env v false) = false := by
      cases hc : pinSwitches (protectedFn G) S (update env v false)
      · rfl
      · exfalso
        rw [pinSwitches_eval, protectedFn_iff] at hc
        rcases hc v hv with h1 | ⟨j, hj, hinc, _⟩
        · simp [hv_notS, update] at h1
        · rw [hno_inc j hj] at hinc; cases hinc
    have hht : h (update env v true) = true := by
      rw [eval_h_update_lt hdisj _ (by omega), eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G) S (update env v true) = true := by
      rw [pinSwitches_eval, protectedFn_iff]
      intro u hu
      by_cases huS : u ∈ S
      · rcases exists_edge_incident_of_deg_pos G u (by have := (hS.2 u huS).2.1; omega) with ⟨j, hj, hinc⟩
        exact Or.inr ⟨j, hj, hinc, by
          simp [show G.n + j ∉ S from fun hm => by have := hS_lt _ hm; omega,
                update, show G.n + j ≠ v by omega, env, patchEnv_lt env_h M _ (show G.n + j < M by omega)]⟩
      · left; by_cases huv : u = v
        · subst huv; simp [huS, update]
        · simp [huS, update, huv, env, patchEnv_lt env_h M _ (show u < M by omega)]
    rw [hf, hht, hpt]; simp
  have hnc_del : NonConst (conj h (pinSwitches (protectedFn G') S')) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [conj]
    have hG'n : G'.n = G.n - 1 := rfl
    have h0G' : 0 < G'.n := by omega
    have hf : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => false)) = false := by
      cases hc : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => false))
      · rfl
      · exfalso
        rw [pinSwitches_eval, protectedFn_iff] at hc
        rcases hc 0 h0G' with h1 | ⟨j, hj, _, h2⟩
        · by_cases h0S : 0 ∈ S' <;> simp [h0S, patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at h1
        · by_cases hjS : G'.n + j ∈ S' <;> simp [hjS, patchEnv_lt env_h M _ (show G'.n + j < M by omega)] at h2
    have hht : h (patchEnv env_h M (fun _ => true)) = true := by rw [eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => true)) = true := by
      rw [pinSwitches_eval, protectedFn_iff]
      intro u hu
      by_cases huS' : u ∈ S'
      · rcases List.mem_map.mp huS' with ⟨a, haS, rfl⟩
        rcases exists_edge_incident_of_deg_pos G a (by have := (hS.2 a haS).2.1; omega) with ⟨j, hj, hinc_a⟩
        have hj_ni : j ∈ nonInc :=
          (nonIncidentIdxsAux_mem_iff G.edges 0 v j).mpr ⟨Nat.zero_le j, by simpa using hj, by simpa using hno_inc j hj⟩
        rcases List.getElem_of_mem hj_ni with ⟨idx, hidx, hget⟩
        have hidx_del : idx < G'.edges.length := hnonInc_len ▸ hidx
        have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e v)).length := by
          simpa [G', FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
        rcases nonIncidentIdxsAux_get G.edges 0 v idx hidx hidx_f with ⟨_, _, heq_f, _⟩
        have he_del : G'.edges[idx]'hidx_del = (shiftDownVert v (G.edges[j]'hj).1, shiftDownVert v (G.edges[j]'hj).2) := by
          simp only [G', FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have hgf : (G.edges.filter (fun e => !edgeIncident e v))[idx]'hidx_f = G.edges[j]'hj := by
            simpa [nonInc, hget] using heq_f.symm
          rw [hgf]
        have hinc_sd : edgeIncident (G'.edges[idx]'hidx_del) (shiftDownVert v a) = true := by
          rw [he_del, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_a
          rcases hinc_a with h1 | h2
          · left; simp [h1]
          · right; simp [h2]
        have hnotS' : G'.n + idx ∉ S' := fun hm => by
          rcases List.mem_map.mp hm with ⟨b, hbS, hbeq⟩
          have hb_lt := hS_lt b hbS; have hb_ne := hS_ne b hbS
          simp only [G', FinGraph.deleteVertex, shiftDownVert] at hbeq; split at hbeq <;> omega
        exact Or.inr ⟨idx, hidx_del, hinc_sd, by simp [hnotS', patchEnv_lt env_h M _ (show G'.n + idx < M by omega)]⟩
      · exact Or.inl (by simp [huS', patchEnv_lt env_h M _ (show u < M by omega)])
    rw [hf, hht, hpt]; simp
  exact pin1_add hdep_v (nonConst_of_var_equiv φ hnc_del heq_v1) (fcLB_of_var_equiv φ hdel_lb heq_v1)

/-- Helper: peeling an isolated `K_2` component `{a, b}` (`deg a = deg b = 1`, `G.n ≥ 3`) via `lemma_P1_K2`! -/
theorem isolated_K2_conj_pin_step {G : FinGraph} {j0 : Nat} (hj0 : j0 < G.edges.length)
    (hn3 : 3 ≤ G.n)
    (hd1 : G.deg (G.edges[j0]'hj0).1 = 1) (hd2 : G.deg (G.edges[j0]'hj0).2 = 1)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {h : BoolFn Nat} {M B : Nat}
    (hM : G.n + G.edges.length ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (hh_sat : ∃ env_h, h env_h = true)
    (hIH : let a := (G.edges[j0]'hj0).1
           let b := (G.edges[j0]'hj0).2
           let V := (List.range G.n).filter (fun v => v != a && v != b)
           let G' := G.inducedSubgraph V (nodup_filter _ List.nodup_range)
                       (fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1)
           let S' := S.map (fun v => findPosAux V 0 v)
           FcLB (conj h (pinSwitches (protectedFn G') S')) B) :
    FcLB (conj h (pinSwitches (protectedFn G) S)) (B + 3) := by
  let a := (G.edges[j0]'hj0).1
  let b := (G.edges[j0]'hj0).2
  change G.deg a = 1 at hd1
  change G.deg b = 1 at hd2
  have hwf0 := G.wf_lt (G.edges[j0]'hj0) (List.getElem_mem hj0)
  have ha_lt : a < G.n := hwf0.1
  have hb_lt : b < G.n := hwf0.2.1
  have hab : a ≠ b := hwf0.2.2
  have ha_notS : a ∉ S := fun hm => by have := (hS.2 a hm).2.1; omega
  have hb_notS : b ∉ S := fun hm => by have := (hS.2 b hm).2.1; omega
  have hS_lt : ∀ v ∈ S, v < G.n := fun v hv => (hS.2 v hv).1
  -- Every edge `i ≠ j0` is incident to NEITHER `a` NOR `b`!
  have honly_a : ∀ (i : Nat) (hi : i < G.edges.length), edgeIncident (G.edges[i]'hi) a = true → i = j0 := by
    rcases deg_eq_one_elim hd1 with ⟨k0, _, _, hall0⟩
    have hj0_k0 : j0 = k0 := hall0 j0 hj0 (by simp [edgeIncident, a])
    intro i hi hinc; exact (hall0 i hi hinc).trans hj0_k0.symm
  have honly_b : ∀ (i : Nat) (hi : i < G.edges.length), edgeIncident (G.edges[i]'hi) b = true → i = j0 := by
    rcases deg_eq_one_elim hd2 with ⟨k0, _, _, hall0⟩
    have hj0_k0 : j0 = k0 := hall0 j0 hj0 (by simp [edgeIncident, b])
    intro i hi hinc; exact (hall0 i hi hinc).trans hj0_k0.symm
  let V := (List.range G.n).filter (fun v => v != a && v != b)
  have hV_nd : V.Nodup := nodup_filter _ List.nodup_range
  have hV_lt : ∀ v ∈ V, v < G.n := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hV_mem : ∀ v, v ∈ V ↔ v < G.n ∧ v ≠ a ∧ v ≠ b := by
    intro v; simp [V]
  have hV_len : V.length + 2 = G.n := by
    have hnd : (a :: b :: V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons]
      refine ⟨fun h => ?_, fun h => ?_, hV_nd⟩
      · rcases h with h1 | h2; exact hab h1; exact ((hV_mem a).mp h2).2.1 rfl
      · exact ((hV_mem b).mp h).2.2 rfl
    have hiff : ∀ v, v ∈ a :: b :: V ↔ v ∈ List.range G.n := by
      intro v; simp only [List.mem_cons, List.mem_range, hV_mem]
      constructor
      · rintro (rfl | rfl | ⟨h, _, _⟩); exact ha_lt; exact hb_lt; exact h
      · intro hv
        by_cases hva : v = a
        · exact Or.inl hva
        · by_cases hvb : v = b
          · exact Or.inr (Or.inl hvb)
          · exact Or.inr (Or.inr ⟨hv, hva, hvb⟩)
    have h := nodup_length_eq hnd List.nodup_range hiff
    simp only [List.length_cons, List.length_range] at h; omega
  let G' := G.inducedSubgraph V hV_nd hV_lt
  let S' := S.map (fun v => findPosAux V 0 v)
  have hG'n : G'.n + 2 = G.n := hV_len
  -- Establish `iso' : GraphIso G' (G.deleteEdge j0)`? Even easier: `G'` has `G.edges.length - 1` edges, and
  -- every edge `i ≠ j0` corresponds to a unique edge `e_of i < G'.edges.length`!
  -- Let's construct `G_del2` (deleting `a` and `b`) = `G'` via `GraphIso` OR directly relate `G'.edges` and `G.edges`!
  -- Actually, construct the exact edge bijection between `removeAt G.edges j0` and `G'.edges`!
  have hedge_G'_iff : ∀ u v (hu : u < G'.n) (hv : v < G'.n),
      G'.adj u v ↔ G.adj (V[u]'hu) (V[v]'hv) := fun _ _ hu hv => inducedSubgraph_adj hu hv
  have hdel_edge_in_V : ∀ (i : Nat) (hi : i < G.edges.length), i ≠ j0 →
      (G.edges[i]'hi).1 ∈ V ∧ (G.edges[i]'hi).2 ∈ V := by
    intro i hi hne
    have hwf := G.wf_lt (G.edges[i]'hi) (List.getElem_mem hi)
    have h1a : (G.edges[i]'hi).1 ≠ a := fun e => hne (honly_a i hi (by simp [edgeIncident, e]))
    have h1b : (G.edges[i]'hi).1 ≠ b := fun e => hne (honly_b i hi (by simp [edgeIncident, e]))
    have h2a : (G.edges[i]'hi).2 ≠ a := fun e => hne (honly_a i hi (by simp [edgeIncident, e]))
    have h2b : (G.edges[i]'hi).2 ≠ b := fun e => hne (honly_b i hi (by simp [edgeIncident, e]))
    exact ⟨(hV_mem _).mpr ⟨hwf.1, h1a, h1b⟩, (hV_mem _).mpr ⟨hwf.2.1, h2a, h2b⟩⟩
  -- For each `i < G.edges.length` with `i ≠ j0`, find its unique index `ef i < G'.edges.length`!
  have hef_ex : ∀ (i : Nat) (hi : i < G.edges.length), i ≠ j0 →
      ∃ (k : Nat) (hk : k < G'.edges.length),
        G'.edges[k]'hk = (findPosAux V 0 (G.edges[i]'hi).1, findPosAux V 0 (G.edges[i]'hi).2) ∨
        G'.edges[k]'hk = (findPosAux V 0 (G.edges[i]'hi).2, findPosAux V 0 (G.edges[i]'hi).1) := by
    intro i hi hne
    have ⟨h1V, h2V⟩ := hdel_edge_in_V i hi hne
    rcases List.getElem_of_mem h1V with ⟨u1, hu1, hget1⟩
    rcases List.getElem_of_mem h2V with ⟨u2, hu2, hget2⟩
    have hp1 : findPosAux V 0 (G.edges[i]'hi).1 = u1 := by rw [← hget1]; simpa using findPosAux_get hV_nd 0 u1 hu1
    have hp2 : findPosAux V 0 (G.edges[i]'hi).2 = u2 := by rw [← hget2]; simpa using findPosAux_get hV_nd 0 u2 hu2
    have hadj_G : G.adj (V[u1]'hu1) (V[u2]'hu2) := by rw [hget1, hget2]; exact Or.inl (List.getElem_mem hi)
    have hadj_G' : G'.adj u1 u2 := (inducedSubgraph_adj hu1 hu2).mpr hadj_G
    rcases adj_iff_exists_edge.mp hadj_G' with ⟨k, hk, hek⟩
    rw [hp1, hp2]; exact ⟨k, hk, hek⟩
  have heb_ex : ∀ (k : Nat) (hk : k < G'.edges.length),
      ∃ (i : Nat) (hi : i < G.edges.length), i ≠ j0 ∧
        (G.edges[i]'hi = (V.getD (G'.edges[k]'hk).1 0, V.getD (G'.edges[k]'hk).2 0) ∨
         G.edges[i]'hi = (V.getD (G'.edges[k]'hk).2 0, V.getD (G'.edges[k]'hk).1 0)) := by
    intro k hk
    have hwf := G'.wf_lt (G'.edges[k]'hk) (List.getElem_mem hk)
    have h1 : (G'.edges[k]'hk).1 < V.length := hwf.1
    have h2 : (G'.edges[k]'hk).2 < V.length := hwf.2.1
    have hadj_G : G.adj (V[(G'.edges[k]'hk).1]'h1) (V[(G'.edges[k]'hk).2]'h2) :=
      (inducedSubgraph_adj h1 h2).mp (Or.inl (List.getElem_mem hk))
    rcases adj_iff_exists_edge.mp hadj_G with ⟨i, hi, hei⟩
    have hne : i ≠ j0 := by
      intro e; subst e
      have hm1 := (hV_mem (V[(G'.edges[k]'hk).1]'h1)).mp (List.getElem_mem h1)
      rcases hei with h' | h'
      · exact hm1.2.1 (congrArg Prod.fst h').symm
      · exact hm1.2.2 (congrArg Prod.snd h').symm
    rw [getD_eq_getElem V _ 0 h1, getD_eq_getElem V _ 0 h2]
    exact ⟨i, hi, hne, hei⟩
  -- `G'.edges.length + 1 = G.edges.length`!
  let ef (i : Nat) : Nat := if h1 : i < G.edges.length then if h2 : i ≠ j0 then Classical.choose (hef_ex i h1 h2) else 0 else 0
  let eb (k : Nat) : Nat := if hk : k < G'.edges.length then Classical.choose (heb_ex k hk) else 0
  have hef_eq : ∀ i (hi : i < G.edges.length) (hne : i ≠ j0), ef i = Classical.choose (hef_ex i hi hne) := fun i hi hne => by
    dsimp only [ef]
    split
    · rfl
    · contradiction
  have heb_eq : ∀ k (hk : k < G'.edges.length), eb k = Classical.choose (heb_ex k hk) := fun k hk => by
    dsimp only [eb]
    split
    · rfl
    · contradiction
  have hef_lt : ∀ i (hi : i < G.edges.length), i ≠ j0 → ef i < G'.edges.length := fun i hi hne => by
    rw [hef_eq i hi hne]; exact (Classical.choose_spec (hef_ex i hi hne)).1
  have heb_spec : ∀ k (hk : k < G'.edges.length),
      ∃ (h1 : eb k < G.edges.length), eb k ≠ j0 ∧
      (G.edges[eb k]'h1 = (V.getD (G'.edges[k]'hk).1 0, V.getD (G'.edges[k]'hk).2 0) ∨
       G.edges[eb k]'h1 = (V.getD (G'.edges[k]'hk).2 0, V.getD (G'.edges[k]'hk).1 0)) := by
    intro k hk
    rcases Classical.choose_spec (heb_ex k hk) with ⟨h1, h2, h3⟩
    have heq := heb_eq k hk
    refine ⟨heq.symm ▸ h1, heq.symm ▸ h2, ?_⟩
    simpa [heq] using h3
  have hef_eb : ∀ k (hk : k < G'.edges.length), ef (eb k) = k := by
    intro k hk
    rcases heb_spec k hk with ⟨hsp1, hsp21, hsp22⟩
    have hwf := G'.wf_lt (G'.edges[k]'hk) (List.getElem_mem hk)
    have h1 : (G'.edges[k]'hk).1 < V.length := hwf.1
    have h2 : (G'.edges[k]'hk).2 < V.length := hwf.2.1
    have hp1 : findPosAux V 0 (V.getD (G'.edges[k]'hk).1 0) = (G'.edges[k]'hk).1 := by
      rw [getD_eq_getElem V _ 0 h1]; simpa using findPosAux_get hV_nd 0 _ h1
    have hp2 : findPosAux V 0 (V.getD (G'.edges[k]'hk).2 0) = (G'.edges[k]'hk).2 := by
      rw [getD_eq_getElem V _ 0 h2]; simpa using findPosAux_get hV_nd 0 _ h2
    have hef_sp := Classical.choose_spec (hef_ex (eb k) hsp1 hsp21)
    rw [hef_eq (eb k) hsp1 hsp21]
    apply unique_edge_of_endpoints hef_sp.1 hk (u := (G'.edges[k]'hk).1) (v := (G'.edges[k]'hk).2) _ (Or.inl rfl)
    rcases hsp22 with h' | h' <;> rcases hef_sp.2 with h'' | h''
    · left; rw [h'', h', hp1, hp2]
    · right; rw [h'', h', hp1, hp2]
    · right; rw [h'', h', hp1, hp2]
    · left; rw [h'', h', hp1, hp2]
  have heb_ef : ∀ i (hi : i < G.edges.length), i ≠ j0 → eb (ef i) = i := by
    intro i hi hne
    have hk := hef_lt i hi hne
    rcases heb_spec (ef i) hk with ⟨hsp1, _, hsp22⟩
    have hef_sp := Classical.choose_spec (hef_ex i hi hne)
    have heq_f := hef_eq i hi hne
    have ⟨h1V, h2V⟩ := hdel_edge_in_V i hi hne
    rcases List.getElem_of_mem h1V with ⟨u1, hu1, hget1⟩
    rcases List.getElem_of_mem h2V with ⟨u2, hu2, hget2⟩
    have hp1 : findPosAux V 0 (G.edges[i]'hi).1 = u1 := by rw [← hget1]; simpa using findPosAux_get hV_nd 0 u1 hu1
    have hp2 : findPosAux V 0 (G.edges[i]'hi).2 = u2 := by rw [← hget2]; simpa using findPosAux_get hV_nd 0 u2 hu2
    have he_k : G'.edges[ef i]'hk = (u1, u2) ∨ G'.edges[ef i]'hk = (u2, u1) := by
      rcases hef_sp.2 with h' | h'
      · left; rw [← hp1, ← hp2]; simpa [heq_f] using h'
      · right; rw [← hp1, ← hp2]; simpa [heq_f] using h'
    apply unique_edge_of_endpoints hsp1 hi (u := (G.edges[i]'hi).1) (v := (G.edges[i]'hi).2) _ (Or.inl rfl)
    rcases he_k with h' | h' <;> rcases hsp22 with h'' | h''
    · left; rw [h'', h']; dsimp only; rw [getD_eq_getElem V u1 0 hu1, getD_eq_getElem V u2 0 hu2, hget1, hget2]
    · right; rw [h'', h']; dsimp only; rw [getD_eq_getElem V u2 0 hu2, getD_eq_getElem V u1 0 hu1, hget1, hget2]
    · right; rw [h'', h']; dsimp only; rw [getD_eq_getElem V u2 0 hu2, getD_eq_getElem V u1 0 hu1, hget1, hget2]
    · left; rw [h'', h']; dsimp only; rw [getD_eq_getElem V u1 0 hu1, getD_eq_getElem V u2 0 hu2, hget1, hget2]
  have hG'e : G'.edges.length + 1 = G.edges.length := by
    have hnd_eb : ((List.range G'.edges.length).map eb).Nodup := by
      have haux : ∀ (L : List Nat), L.Nodup → (∀ k ∈ L, k < G'.edges.length) → (L.map eb).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons x r ih =>
          intro hL hltL; rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun k hk => hltL k (List.mem_cons_of_mem _ hk))⟩
          rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
          have heq := congrArg ef hyx
          rw [hef_eb y (hltL y (List.mem_cons_of_mem _ hy)), hef_eb x (hltL x (List.mem_cons_self ..))] at heq
          exact hL.1 (heq ▸ hy)
      exact haux _ List.nodup_range (fun k hk => List.mem_range.mp hk)
    have hnd_all : (j0 :: (List.range G'.edges.length).map eb).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, hnd_eb⟩
      rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
      rcases heb_spec k (List.mem_range.mp hk) with ⟨_, hne, _⟩
      exact hne heq
    have hiff : ∀ i, i ∈ j0 :: (List.range G'.edges.length).map eb ↔ i ∈ List.range G.edges.length := by
      intro i; simp only [List.mem_cons, List.mem_map, List.mem_range]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩); exact hj0; exact (heb_spec k hk).1
      · intro hi
        by_cases hij : i = j0
        · exact Or.inl hij
        · exact Or.inr ⟨ef i, hef_lt i hi hij, heb_ef i hi hij⟩
    have h := nodup_length_eq hnd_all List.nodup_range hiff
    simp only [List.length_cons, List.length_map, List.length_range] at h; omega
  -- Apply `lemma_P1_K2` on `F' := conj h (pinSwitches (protectedFn G') S')` with fresh slots `x0, y0, e0 < M`!
  let x0 := G'.n + G'.edges.length
  let y0 := x0 + 1
  let e0 := x0 + 2
  have hx0_ltM : x0 < M := by dsimp only [x0]; omega
  have hy0_ltM : y0 < M := by dsimp only [y0, x0]; omega
  have he0_ltM : e0 < M := by dsimp only [e0, x0]; omega
  let F' := conj h (pinSwitches (protectedFn G') S')
  have hS'_lt : ∀ u ∈ S', u < G'.n := fun u hu => by
    rcases List.mem_map.mp hu with ⟨w, hwS, rfl⟩
    have hwV : w ∈ V := (hV_mem w).mpr ⟨hS_lt w hwS, fun e => ha_notS (e ▸ hwS), fun e => hb_notS (e ▸ hwS)⟩
    rcases List.getElem_of_mem hwV with ⟨idx, hidx, rfl⟩
    have hpos := findPosAux_get hV_nd 0 idx hidx
    change findPosAux V 0 V[idx] < V.length; omega
  have hF'_indep : ∀ z, G'.n + G'.edges.length ≤ z → z < M → ¬ DependsOn F' z := by
    intro z hz1 hz2 ⟨env, hne⟩
    apply hne
    simp only [F', conj]
    have hh_eq : h (update env z false) = h (update env z true) := by
      rw [eval_h_update_lt hdisj env hz2 false, eval_h_update_lt hdisj env hz2 true]
    rw [hh_eq]; congr 1
    rw [pinSwitches_eval, pinSwitches_eval]
    have hnotS' : z ∉ S' := fun hm => by have := hS'_lt z hm; omega
    have h0 := protectedFn_not_dependsOn_ge G' hz1
    have hnot_dep_eq : ∀ e : Nat → Bool, protectedFn G' (update e z false) = protectedFn G' (update e z true) :=
      fun e => by
        apply Classical.byContradiction; intro hne'; exact h0 ⟨e, hne'⟩
    have hrew : ∀ b : Bool, (fun y => if y ∈ S' then false else update env z b y) =
        update (fun y => if y ∈ S' then false else env y) z b := fun b => by
      funext y; by_cases hyz : y = z
      · subst hyz; simp [hnotS', update]
      · simp [update, hyz]
    rw [hrew false, hrew true, hnot_dep_eq]
  rcases hh_sat with ⟨env_h, henv_h⟩
  have hnc_F' : NonConst F' := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [F', conj]
    have h0G' : 0 < G'.n := by omega
    have hf : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => false)) = false := by
      cases hc : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => false))
      · rfl
      · exfalso; rw [pinSwitches_eval, protectedFn_iff] at hc
        rcases hc 0 h0G' with h1 | ⟨k, hk, _, h2⟩
        · by_cases h0S : 0 ∈ S' <;> simp [h0S, patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at h1
        · by_cases hkS : G'.n + k ∈ S' <;> simp [hkS, patchEnv_lt env_h M _ (show G'.n + k < M by omega)] at h2
    have hht : h (patchEnv env_h M (fun _ => true)) = true := by rw [eval_h_patchEnv hdisj, henv_h]
    have hpt : pinSwitches (protectedFn G') S' (patchEnv env_h M (fun _ => true)) = true := by
      rw [pinSwitches_eval, protectedFn_iff]
      intro u hu
      by_cases huS' : u ∈ S'
      · rcases List.mem_map.mp huS' with ⟨w, hwS, rfl⟩
        rcases exists_edge_incident_of_deg_pos G w (by have := (hS.2 w hwS).2.1; omega) with ⟨i, hi, hinc_w⟩
        have hne_j0 : i ≠ j0 := by
          intro e; subst i
          rw [edgeIncident_iff] at hinc_w
          rcases hinc_w with h1 | h2
          · change a = w at h1; exact ha_notS (h1 ▸ hwS)
          · change b = w at h2; exact hb_notS (h2 ▸ hwS)
        have hk := hef_lt i hi hne_j0
        have hef_sp := Classical.choose_spec (hef_ex i hi hne_j0)
        have heq_f := hef_eq i hi hne_j0
        have hinc_u : edgeIncident (G'.edges[ef i]'hk) (findPosAux V 0 w) = true := by
          have h1 : G'.edges[ef i]'hk = (findPosAux V 0 (G.edges[i]'hi).1, findPosAux V 0 (G.edges[i]'hi).2) ∨
                    G'.edges[ef i]'hk = (findPosAux V 0 (G.edges[i]'hi).2, findPosAux V 0 (G.edges[i]'hi).1) := by
            simpa [heq_f] using hef_sp.2
          rw [edgeIncident_iff] at hinc_w ⊢
          rcases h1 with h' | h' <;> rw [h'] <;> rcases hinc_w with ha' | hb'
          · exact Or.inl (by rw [ha'])
          · exact Or.inr (by rw [hb'])
          · exact Or.inr (by rw [ha'])
          · exact Or.inl (by rw [hb'])
        exact Or.inr ⟨ef i, hk, hinc_u, by
          simp [show G'.n + ef i ∉ S' from fun hm => by have := hS'_lt _ hm; omega,
                patchEnv_lt env_h M _ (show G'.n + ef i < M by omega)]⟩
      · exact Or.inl (by simp [huS', patchEnv_lt env_h M _ (show u < M by omega)])
    rw [hf, hht, hpt]; simp
  have hK2 := lemma_P1_K2 (h := F') (x := x0) (y := y0) (e := e0)
    (by dsimp only [x0, y0]; omega) (by dsimp only [x0, e0]; omega) (by dsimp only [y0, e0]; omega)
    hnc_F' (hF'_indep x0 (by dsimp only [x0]; omega) hx0_ltM)
    (hF'_indep y0 (by dsimp only [y0, x0]; omega) hy0_ltM)
    (hF'_indep e0 (by dsimp only [e0, x0]; omega) he0_ltM) hIH
  -- Variable map `φ` realizing `conj h (pinSwitches (protectedFn G) S) (env ∘ φ) = F' env && (env x0 || env e0) && (env y0 || env e0)`!
  let φ : Nat → Nat := fun y =>
    if y = a then x0
    else if y = b then y0
    else if y < G.n then findPosAux V 0 y
    else if y = G.n + j0 then e0
    else if y < G.n + G.edges.length then G'.n + ef (y - G.n)
    else y
  apply fcLB_of_var_equiv φ hK2
  intro env
  simp only [conj, F']
  have hh_eq : h (fun y => env (φ y)) = h env := by
    apply eq_of_agree_ge M hdisj
    intro y hy
    simp [φ, show y ≠ a by omega, show y ≠ b by omega, show ¬ (y < G.n) by omega,
          show y ≠ G.n + j0 by omega, show ¬ (y < G.n + G.edges.length) by omega]
  rw [hh_eq, Bool.and_assoc, Bool.and_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [pinSwitches_eval, pinSwitches_eval, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  rw [protectedFn_iff, protectedFn_iff]
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  have hge_notS' : ∀ y, G'.n ≤ y → y ∉ S' := fun y hy hm => by have := hS'_lt y hm; omega
  have hmem_S'_iff : ∀ v (hv : v ∈ V), findPosAux V 0 v ∈ S' ↔ v ∈ S := by
    intro v hv; constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨w, hwS, hweq⟩
      have hwV : w ∈ V := (hV_mem w).mpr ⟨hS_lt w hwS, fun e => ha_notS (e ▸ hwS), fun e => hb_notS (e ▸ hwS)⟩
      rcases List.getElem_of_mem hv with ⟨iv, hiv, hgetv⟩
      rcases List.getElem_of_mem hwV with ⟨iw, hiw, hgetw⟩
      have hpv := findPosAux_get hV_nd 0 iv hiv
      have hpw := findPosAux_get hV_nd 0 iw hiw
      rw [hgetv] at hpv; rw [hgetw] at hpw
      have hi_eq : iw = iv := by omega
      have hwv : w = v := by rw [← hgetw, ← hgetv]; congr 1
      exact hwv ▸ hwS
    · intro hvS; exact List.mem_map.mpr ⟨v, hvS, rfl⟩
  have hφ_a : φ a = x0 := by simp [φ]
  have hφ_b : φ b = y0 := by simp [φ, Ne.symm hab]
  have hφ_ej0 : φ (G.n + j0) = e0 := by
    simp [φ, show G.n + j0 ≠ a by omega, show G.n + j0 ≠ b by omega, show ¬ (G.n + j0 < G.n) by omega]
  have hφ_v : ∀ v ∈ V, φ v = findPosAux V 0 v := fun v hv => by
    have h := (hV_mem v).mp hv; simp [φ, h.1, h.2.1, h.2.2]
  have hφ_ei : ∀ i < G.edges.length, i ≠ j0 → φ (G.n + i) = G'.n + ef i := fun i hi hne => by
    simp [φ, show G.n + i ≠ a by omega, show G.n + i ≠ b by omega, show ¬ (G.n + i < G.n) by omega,
          hne, show G.n + i < G.n + G.edges.length by omega]
  constructor
  · intro hG
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have huV : u < V.length := hu
      let v := V[u]'huV
      have hv_V : v ∈ V := List.getElem_mem huV
      have hv_lt : v < G.n := hV_lt v hv_V
      have hpos : findPosAux V 0 v = u := by simpa [v] using findPosAux_get hV_nd 0 u huV
      rcases hG v hv_lt with hsw | ⟨i, hi, hinc_v, henv⟩
      · left
        have hm := hmem_S'_iff v hv_V; rw [hpos] at hm
        rw [hφ_v v hv_V, hpos] at hsw
        by_cases huS' : u ∈ S'
        · simp [hm.mp huS'] at hsw
        · have hvNotS : v ∉ S := fun h => huS' (hm.mpr h)
          simp [hvNotS] at hsw; simp [huS', hsw]
      · have hne_j0 : i ≠ j0 := by
          intro e; subst e; rw [edgeIncident_iff] at hinc_v
          have hm := (hV_mem v).mp hv_V
          rcases hinc_v with h1 | h2; exact hm.2.1 h1.symm; exact hm.2.2 h2.symm
        have hk := hef_lt i hi hne_j0
        have hef_sp := Classical.choose_spec (hef_ex i hi hne_j0)
        have heq_f := hef_eq i hi hne_j0
        have hinc_u : edgeIncident (G'.edges[ef i]'hk) u = true := by
          have h1 : G'.edges[ef i]'hk = (findPosAux V 0 (G.edges[i]'hi).1, findPosAux V 0 (G.edges[i]'hi).2) ∨
                    G'.edges[ef i]'hk = (findPosAux V 0 (G.edges[i]'hi).2, findPosAux V 0 (G.edges[i]'hi).1) := by
            simpa [heq_f] using hef_sp.2
          rw [edgeIncident_iff] at hinc_v ⊢
          rcases h1 with h' | h' <;> rw [h'] <;> rcases hinc_v with ha' | hb'
          · exact Or.inl (by rw [ha', hpos])
          · exact Or.inr (by rw [hb', hpos])
          · exact Or.inr (by rw [ha', hpos])
          · exact Or.inl (by rw [hb', hpos])
        simp only [hge_notS (G.n + i) (by omega), ite_false, hφ_ei i hi hne_j0] at henv
        exact Or.inr ⟨ef i, hk, hinc_u, by simp [hge_notS' (G'.n + ef i) (by omega), henv]⟩
    · rcases hG a ha_lt with hsw | ⟨i, hi, hinc_a, henv⟩
      · left; simp only [ha_notS, ite_false, hφ_a] at hsw; exact hsw
      · have hij := honly_a i hi hinc_a; subst hij
        right; simp only [hge_notS (G.n + i) (by omega), ite_false, hφ_ej0] at henv; exact henv
    · rcases hG b hb_lt with hsw | ⟨i, hi, hinc_b, henv⟩
      · left; simp only [hb_notS, ite_false, hφ_b] at hsw; exact hsw
      · have hij := honly_b i hi hinc_b; subst hij
        right; simp only [hge_notS (G.n + i) (by omega), ite_false, hφ_ej0] at henv; exact henv
  · rintro ⟨hG', hcl_a, hcl_b⟩ v hv
    by_cases hva : v = a
    · subst hva
      rcases hcl_a with ha' | he'
      · left; simp [ha_notS, hφ_a, ha']
      · right; exact ⟨j0, hj0, by simp [edgeIncident, a], by simp [hge_notS (G.n + j0) (by omega), hφ_ej0, he']⟩
    · by_cases hvb : v = b
      · subst hvb
        rcases hcl_b with hb' | he'
        · left; simp [hb_notS, hφ_b, hb']
        · right; exact ⟨j0, hj0, by simp [edgeIncident, b], by simp [hge_notS (G.n + j0) (by omega), hφ_ej0, he']⟩
      · have hvV : v ∈ V := (hV_mem v).mpr ⟨hv, hva, hvb⟩
        rcases List.getElem_of_mem hvV with ⟨u, huV, hget_u⟩
        have hpos : findPosAux V 0 v = u := by rw [← hget_u]; simpa using findPosAux_get hV_nd 0 u huV
        rcases hG' u huV with hsw | ⟨k, hk, hinc_u, henv⟩
        · left
          have hm := hmem_S'_iff v hvV; rw [hpos] at hm
          rw [hφ_v v hvV, hpos]
          by_cases hvS : v ∈ S
          · simp [hm.mpr hvS] at hsw
          · have huNotS' : u ∉ S' := fun h => hvS (hm.mp h)
            simp [huNotS'] at hsw; simp [hvS, hsw]
        · rcases heb_spec k hk with ⟨hsp1, hsp21, hsp22⟩
          have hinc_v : edgeIncident (G.edges[eb k]'hsp1) v = true := by
            rw [edgeIncident_iff] at hinc_u ⊢
            rcases hsp22 with h' | h' <;> rw [h'] <;> rcases hinc_u with h1 | h2
            · left; rw [h1, getD_eq_getElem V u 0 huV, hget_u]
            · right; rw [h2, getD_eq_getElem V u 0 huV, hget_u]
            · right; rw [h1, getD_eq_getElem V u 0 huV, hget_u]
            · left; rw [h2, getD_eq_getElem V u 0 huV, hget_u]
          simp only [hge_notS' (G'.n + k) (by omega), ite_false] at henv
          right; refine ⟨eb k, hsp1, hinc_v, ?_⟩
          simp [hge_notS (G.n + eb k) (by omega), hφ_ei (eb k) hsp1 hsp21, hef_eb k hk, henv]

/-! ## Section 3: Theorem 7 — Pinned Forest Conjunction Theorem -/

/-- Helper: matching number drops by 1 when deleting an isolated `K_2` component `{a, b}` (`deg a = deg b = 1`). -/
theorem isolated_K2_phi {G : FinGraph} {j0 : Nat} (hj0 : j0 < G.edges.length) (hn3 : 3 ≤ G.n)
    (hd1 : G.deg (G.edges[j0]'hj0).1 = 1) (hd2 : G.deg (G.edges[j0]'hj0).2 = 1) :
    let a := (G.edges[j0]'hj0).1
    let b := (G.edges[j0]'hj0).2
    let V := (List.range G.n).filter (fun v => v != a && v != b)
    let G' := G.inducedSubgraph V (nodup_filter _ List.nodup_range)
                (fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1)
    G'.n + 2 = G.n ∧ G'.edges.length + 1 = G.edges.length ∧ G'.nu + 1 = G.nu ∧ G'.phi + 3 = G.phi := by
  intro a b V G'
  change G.deg a = 1 at hd1
  change G.deg b = 1 at hd2
  have hwf0 := G.wf_lt (G.edges[j0]'hj0) (List.getElem_mem hj0)
  have ha_lt : a < G.n := hwf0.1; have hb_lt : b < G.n := hwf0.2.1; have hab : a ≠ b := hwf0.2.2
  have hV_nd : V.Nodup := nodup_filter _ List.nodup_range
  have hV_mem : ∀ v, v ∈ V ↔ v < G.n ∧ v ≠ a ∧ v ≠ b := fun v => by simp [V]
  have honly_a : ∀ (i : Nat) (hi : i < G.edges.length), edgeIncident (G.edges[i]'hi) a = true → i = j0 := by
    rcases deg_eq_one_elim hd1 with ⟨k0, _, _, hall0⟩
    have hj0_k0 : j0 = k0 := hall0 j0 hj0 (by simp [edgeIncident, a])
    intro i hi hinc; exact (hall0 i hi hinc).trans hj0_k0.symm
  have honly_b : ∀ (i : Nat) (hi : i < G.edges.length), edgeIncident (G.edges[i]'hi) b = true → i = j0 := by
    rcases deg_eq_one_elim hd2 with ⟨k0, _, _, hall0⟩
    have hj0_k0 : j0 = k0 := hall0 j0 hj0 (by simp [edgeIncident, b])
    intro i hi hinc; exact (hall0 i hi hinc).trans hj0_k0.symm
  let G1 := G.deleteVertex a ha_lt
  have hb'_lt : shiftDownVert a b < G1.n := by
    simp only [G1, FinGraph.deleteVertex, shiftDownVert]; split <;> omega
  let G2 := G1.deleteVertex (shiftDownVert a b) hb'_lt
  have hG1_e : G1.edges.length + 1 = G.edges.length := by
    have h1 := deleteVertex_edges_length G a ha_lt
    change G1.edges.length + G.deg a = G.edges.length at h1; omega
  have hG1_deg_b : G1.deg (shiftDownVert a b) = 0 := by
    rw [deg_eq_zero_iff]
    intro idx hidx
    have hni_len : (nonIncidentIdxsAux G.edges 0 a).length = G1.edges.length := by
      simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
      exact nonIncidentIdxsAux_length G.edges 0 a
    have hidx_ni : idx < (nonIncidentIdxsAux G.edges 0 a).length := hni_len ▸ hidx
    have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e a)).length := by
      simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hidx
    rcases nonIncidentIdxsAux_get G.edges 0 a idx hidx_ni hidx_f with ⟨_, hj_lt, heq_f, hnot_a⟩
    let j := (nonIncidentIdxsAux G.edges 0 a)[idx]'hidx_ni
    have hj_lt' : j < G.edges.length := by simpa [j] using hj_lt
    have hnot_a' : edgeIncident (G.edges[j]'hj_lt') a = false := by simpa [j] using hnot_a
    have hne_j0 : j ≠ j0 := fun e => by
      have heq : G.edges[j]'hj_lt' = G.edges[j0]'hj0 := by congr 1
      rw [heq] at hnot_a'; simp [edgeIncident, a] at hnot_a'
    have hnot_b : edgeIncident (G.edges[j]'hj_lt') b = false := by
      cases hc : edgeIncident (G.edges[j]'hj_lt') b; rfl; exact (hne_j0 (honly_b j hj_lt' hc)).elim
    have he1 : G1.edges[idx]'hidx = (shiftDownVert a (G.edges[j]'hj_lt').1, shiftDownVert a (G.edges[j]'hj_lt').2) := by
      simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
      have hgf : (G.edges.filter (fun e => !edgeIncident e a))[idx]'hidx_f = G.edges[j]'hj_lt' := by
        simpa [j] using heq_f.symm
      rw [hgf]
    rw [he1]
    have h1a : (G.edges[j]'hj_lt').1 ≠ a := fun e => by simp [edgeIncident, e] at hnot_a'
    have h2a : (G.edges[j]'hj_lt').2 ≠ a := fun e => by simp [edgeIncident, e] at hnot_a'
    have h1b : (G.edges[j]'hj_lt').1 ≠ b := fun e => by simp [edgeIncident, e] at hnot_b
    have h2b : (G.edges[j]'hj_lt').2 ≠ b := fun e => by simp [edgeIncident, e] at hnot_b
    simp [edgeIncident, beq_false_of_ne (fun e => h1b (shiftDown_inj h1a (Ne.symm hab) e)),
          beq_false_of_ne (fun e => h2b (shiftDown_inj h2a (Ne.symm hab) e))]
  have hG2_e : G2.edges.length = G1.edges.length := by
    have h1 := deleteVertex_edges_length G1 (shiftDownVert a b) hb'_lt
    change G2.edges.length + G1.deg (shiftDownVert a b) = G1.edges.length at h1; omega
  have hG2_nu : G2.nu = G1.nu := deleteVertex_nu_of_deg_zero G1 hb'_lt hG1_deg_b
  -- `G.nu = G1.nu + 1`: `G ≅ attachLeaves G1 (shiftDownVert a b) hb'_lt 1`!
  -- Wait: even simpler! `G1.nu + 1 = G.nu` directly (same 15 lines: `j0` extends max matching of `G1`, and max matching of `G` has `j0` or ≤ `G1.nu + 1`)!
  have hG_nu : G1.nu + 1 = G.nu := by
    have hlb : G1.nu + 1 ≤ G.nu := by
      rcases exists_max_matching G1 with ⟨M1, hM1, hlen1⟩
      let nonInc := nonIncidentIdxsAux G.edges 0 a
      have hni_len : nonInc.length = G1.edges.length := by
        simp only [nonInc, G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
        exact nonIncidentIdxsAux_length G.edges 0 a
      have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 a
      let M' := j0 :: M1.map (fun idx => nonInc.getD idx 0)
      have hmap_spec : ∀ idx ∈ M1, nonInc.getD idx 0 < G.edges.length ∧ nonInc.getD idx 0 ≠ j0 := by
        intro idx hidxM
        have hi_del := hM1.2.1 idx hidxM
        have hi_ni : idx < nonInc.length := hni_len ▸ hi_del
        have hi_f : idx < (G.edges.filter (fun e => !edgeIncident e a)).length := by
          simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi_del
        rcases nonIncidentIdxsAux_get G.edges 0 a idx hi_ni hi_f with ⟨_, hj_lt, _, hnot_a⟩
        rw [getD_eq_getElem nonInc idx 0 hi_ni]
        have hlt' : nonInc[idx]'hi_ni < G.edges.length := by simpa [nonInc] using hj_lt
        have hna' : edgeIncident (G.edges[nonInc[idx]'hi_ni]'hlt') a = false := by simpa [nonInc] using hnot_a
        exact ⟨hlt', fun e => by
          have heq : G.edges[nonInc[idx]'hi_ni]'hlt' = G.edges[j0]'hj0 := by congr 1
          rw [heq] at hna'; simp [edgeIncident, a] at hna'⟩
      have hM' : G.IsMatching M' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, ?_⟩
          · rcases List.mem_map.mp hm with ⟨idx, hidxM, heq⟩
            exact (hmap_spec idx hidxM).2 heq
          · have haux : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < nonInc.length) → (L.map (fun i => nonInc.getD i 0)).Nodup := by
              intro L; induction L with
              | nil => intro _ _; exact List.nodup_nil
              | cons x r ih =>
                intro hL hltL; rw [List.nodup_cons] at hL
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ih hL.2 (fun i hi => hltL i (List.mem_cons_of_mem _ hi))⟩
                rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
                have hx := hltL x (List.mem_cons_self ..); have hy' := hltL y (List.mem_cons_of_mem _ hy)
                rw [getD_eq_getElem nonInc y 0 hy', getD_eq_getElem nonInc x 0 hx] at hyx
                have hpx := findPosAux_get hni_nd 0 x hx; have hpy := findPosAux_get hni_nd 0 y hy'
                rw [hyx] at hpy; have : y = x := by omega
                exact hL.1 (this ▸ hy)
            exact haux M1 hM1.1 (fun i hi => hni_len ▸ hM1.2.1 i hi)
        · intro k hk; rw [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact hj0
          · rcases List.mem_map.mp hk' with ⟨idx, hidxM, rfl⟩; exact (hmap_spec idx hidxM).1
        · intro k1 hk1 k2 hk2 hne h1 h2
          rw [List.mem_cons] at hk1 hk2
          have hdisj_j0 : ∀ k, (hk : k < G.edges.length) → k ≠ j0 →
              (G.edges[j0]'hj0).1 ≠ (G.edges[k]'hk).1 ∧ (G.edges[j0]'hj0).1 ≠ (G.edges[k]'hk).2 ∧
              (G.edges[j0]'hj0).2 ≠ (G.edges[k]'hk).1 ∧ (G.edges[j0]'hj0).2 ≠ (G.edges[k]'hk).2 := by
            intro k hk hkn
            exact ⟨fun e => hkn (honly_a k hk (by simp [edgeIncident, a, e])),
                   fun e => hkn (honly_a k hk (by simp [edgeIncident, a, e])),
                   fun e => hkn (honly_b k hk (by simp [edgeIncident, b, e])),
                   fun e => hkn (honly_b k hk (by simp [edgeIncident, b, e]))⟩
          rcases hk1 with rfl | hk1' <;> rcases hk2 with rfl | hk2'
          · exact (hne rfl).elim
          · rcases List.mem_map.mp hk2' with ⟨idx2, hi2, rfl⟩; exact hdisj_j0 _ h2 (hmap_spec idx2 hi2).2
          · rcases List.mem_map.mp hk1' with ⟨idx1, hi1, rfl⟩
            have hd := hdisj_j0 _ h1 (hmap_spec idx1 hi1).2
            exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
          · rcases List.mem_map.mp hk1' with ⟨i1, hi1, rfl⟩
            rcases List.mem_map.mp hk2' with ⟨i2, hi2, rfl⟩
            have hi1_del := hM1.2.1 i1 hi1; have hi2_del := hM1.2.1 i2 hi2
            have hi1_ni : i1 < nonInc.length := hni_len ▸ hi1_del
            have hi2_ni : i2 < nonInc.length := hni_len ▸ hi2_del
            have hi1_f : i1 < (G.edges.filter (fun e => !edgeIncident e a)).length := by simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1_del
            have hi2_f : i2 < (G.edges.filter (fun e => !edgeIncident e a)).length := by simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi2_del
            rcases nonIncidentIdxsAux_get G.edges 0 a i1 hi1_ni hi1_f with ⟨_, _, heq1, _⟩
            rcases nonIncidentIdxsAux_get G.edges 0 a i2 hi2_ni hi2_f with ⟨_, _, heq2, _⟩
            have hdis := hM1.2.2 i1 hi1 i2 hi2 (fun e => hne (by rw [e])) hi1_del hi2_del
            have hd1 : G1.edges[i1]'hi1_del = (shiftDownVert a (G.edges[nonInc.getD i1 0]'h1).1, shiftDownVert a (G.edges[nonInc.getD i1 0]'h1).2) := by
              simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
              have hge := getD_eq_getElem nonInc i1 0 hi1_ni
              have he1 : G.edges[nonInc.getD i1 0]'h1 = (G.edges.filter (fun e => !edgeIncident e a))[i1]'hi1_f := by rw [← heq1]; congr 1
              rw [he1]
            have hd2 : G1.edges[i2]'hi2_del = (shiftDownVert a (G.edges[nonInc.getD i2 0]'h2).1, shiftDownVert a (G.edges[nonInc.getD i2 0]'h2).2) := by
              simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
              have hge := getD_eq_getElem nonInc i2 0 hi2_ni
              have he2 : G.edges[nonInc.getD i2 0]'h2 = (G.edges.filter (fun e => !edgeIncident e a))[i2]'hi2_f := by rw [← heq2]; congr 1
              rw [he2]
            rw [hd1, hd2] at hdis
            exact ⟨fun e => hdis.1 (by rw [e]), fun e => hdis.2.1 (by rw [e]),
                   fun e => hdis.2.2.1 (by rw [e]), fun e => hdis.2.2.2 (by rw [e])⟩
      have hle := matching_le_nu hM'; simp only [M', List.length_cons, List.length_map] at hle; omega
    have hub : G.nu ≤ G1.nu + 1 := by
      rcases exists_max_matching G with ⟨M, hM, hlen⟩
      let M' := M.erase j0
      let nonInc := nonIncidentIdxsAux G.edges 0 a
      have hni_len : nonInc.length = G1.edges.length := by
        simp only [nonInc, G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
        exact nonIncidentIdxsAux_length G.edges 0 a
      have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 a
      have hM'_in_ni : ∀ j ∈ M', j ∈ nonInc := by
        intro j hj
        have ⟨hjM, hne⟩ := (mem_erase_iff_of_nodup M j0 j hM.1).mp hj
        have hj_lt := hM.2.1 j hjM
        have hna : edgeIncident (G.edges[j]'hj_lt) a = false := by
          cases hc : edgeIncident (G.edges[j]'hj_lt) a; rfl; exact (hne (honly_a j hj_lt hc)).elim
        exact (nonIncidentIdxsAux_mem_iff G.edges 0 a j).mpr ⟨Nat.zero_le j, by simpa using hj_lt, by simpa using hna⟩
      have hM'_nd : M'.Nodup := by
        have haux : ∀ (L : List Nat), L.Nodup → (L.erase j0).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons x r ih =>
            intro h; rw [List.nodup_cons] at h
            by_cases hx : x = j0
            · subst hx; simp [h.2]
            · simp only [List.erase, beq_false_of_ne hx, List.nodup_cons]
              exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩
        exact haux M hM.1
      let M1 := M'.map (fun j => findPosAux nonInc 0 j)
      have hM1 : G1.IsMatching M1 := by
        refine ⟨?_, ?_, ?_⟩
        · have haux : ∀ (L : List Nat), L.Nodup → (∀ j ∈ L, j ∈ nonInc) → (L.map (fun j => findPosAux nonInc 0 j)).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons x r ih =>
              intro hL hsub; rw [List.nodup_cons] at hL
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hL.2 (fun j hj => hsub j (List.mem_cons_of_mem _ hj))⟩
              rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
              rcases List.getElem_of_mem (hsub x (List.mem_cons_self ..)) with ⟨ix, hix, hgx⟩
              rcases List.getElem_of_mem (hsub y (List.mem_cons_of_mem _ hy)) with ⟨iy, hiy, hgy⟩
              have hpx := findPosAux_get hni_nd 0 ix hix; have hpy := findPosAux_get hni_nd 0 iy hiy
              rw [hgx] at hpx; rw [hgy] at hpy
              have hi_eq : iy = ix := by omega
              have hyx' : y = x := by rw [← hgy, ← hgx]; congr 1
              exact hL.1 (hyx' ▸ hy)
          exact haux M' hM'_nd hM'_in_ni
        · intro idx hidx; rcases List.mem_map.mp hidx with ⟨j, hj, rfl⟩
          rcases List.getElem_of_mem (hM'_in_ni j hj) with ⟨i, hi, hgi⟩
          have hp := findPosAux_get hni_nd 0 i hi; rw [hgi] at hp; omega
        · intro i1 hi1 i2 hi2 hne h1 h2
          rcases List.mem_map.mp hi1 with ⟨j1, hj1, rfl⟩
          rcases List.mem_map.mp hi2 with ⟨j2, hj2, rfl⟩
          rcases List.getElem_of_mem (hM'_in_ni j1 hj1) with ⟨p1, hp1, hg1⟩
          rcases List.getElem_of_mem (hM'_in_ni j2 hj2) with ⟨p2, hp2, hg2⟩
          have hf1 : findPosAux nonInc 0 j1 = p1 := by rw [← hg1]; simpa using findPosAux_get hni_nd 0 p1 hp1
          have hf2 : findPosAux nonInc 0 j2 = p2 := by rw [← hg2]; simpa using findPosAux_get hni_nd 0 p2 hp2
          have h1f : findPosAux nonInc 0 j1 < (G.edges.filter (fun e => !edgeIncident e a)).length := by
            simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using h1
          have h2f : findPosAux nonInc 0 j2 < (G.edges.filter (fun e => !edgeIncident e a)).length := by
            simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using h2
          rcases nonIncidentIdxsAux_get G.edges 0 a _ (hf1.symm ▸ hp1) h1f with ⟨_, hj1_lt0, heq1, hna1⟩
          rcases nonIncidentIdxsAux_get G.edges 0 a _ (hf2.symm ▸ hp2) h2f with ⟨_, hj2_lt0, heq2, hna2⟩
          have hj1M : j1 ∈ M := ((mem_erase_iff_of_nodup M j0 j1 hM.1).mp hj1).1
          have hj2M : j2 ∈ M := ((mem_erase_iff_of_nodup M j0 j2 hM.1).mp hj2).1
          have hj1G := hM.2.1 j1 hj1M; have hj2G := hM.2.1 j2 hj2M
          have hdis := hM.2.2 j1 hj1M j2 hj2M (fun e => hne (by rw [e])) hj1G hj2G
          have hget1 : nonInc[findPosAux nonInc 0 j1]'(hf1.symm ▸ hp1) = j1 := by simp [hf1, hg1]
          have hget2 : nonInc[findPosAux nonInc 0 j2]'(hf2.symm ▸ hp2) = j2 := by simp [hf2, hg2]
          have hd1 : G1.edges[findPosAux nonInc 0 j1]'h1 = (shiftDownVert a (G.edges[j1]'hj1G).1, shiftDownVert a (G.edges[j1]'hj1G).2) := by
            simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have : (G.edges.filter (fun e => !edgeIncident e a))[findPosAux nonInc 0 j1]'h1f = G.edges[j1]'hj1G := by
              simpa [nonInc, hget1] using heq1.symm
            rw [this]
          have hd2 : G1.edges[findPosAux nonInc 0 j2]'h2 = (shiftDownVert a (G.edges[j2]'hj2G).1, shiftDownVert a (G.edges[j2]'hj2G).2) := by
            simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have : (G.edges.filter (fun e => !edgeIncident e a))[findPosAux nonInc 0 j2]'h2f = G.edges[j2]'hj2G := by
              simpa [nonInc, hget2] using heq2.symm
            rw [this]
          have hn1 : edgeIncident (G.edges[j1]'hj1G) a = false := by simpa [nonInc, hget1] using hna1
          have hn2 : edgeIncident (G.edges[j2]'hj2G) a = false := by simpa [nonInc, hget2] using hna2
          have h11 : (G.edges[j1]'hj1G).1 ≠ a := fun e => by simp [edgeIncident, e] at hn1
          have h12 : (G.edges[j1]'hj1G).2 ≠ a := fun e => by simp [edgeIncident, e] at hn1
          have h21 : (G.edges[j2]'hj2G).1 ≠ a := fun e => by simp [edgeIncident, e] at hn2
          have h22 : (G.edges[j2]'hj2G).2 ≠ a := fun e => by simp [edgeIncident, e] at hn2
          rw [hd1, hd2]
          exact ⟨fun e => hdis.1 (shiftDown_inj h11 h21 e), fun e => hdis.2.1 (shiftDown_inj h11 h22 e),
                 fun e => hdis.2.2.1 (shiftDown_inj h12 h21 e), fun e => hdis.2.2.2 (shiftDown_inj h12 h22 e)⟩
      have hle := matching_le_nu hM1; simp only [M1, List.length_map] at hle
      by_cases hj0M : j0 ∈ M
      · have h := erase_length_of_mem M j0 hj0M; change M'.length + 1 = M.length at h; omega
      · have hM'_eq : M' = M := by
          have haux : ∀ (L : List Nat), j0 ∉ L → L.erase j0 = L := by
            intro L; induction L with | nil => intro _; rfl | cons x r ih =>
              intro h; rw [List.mem_cons] at h; simp only [List.erase, beq_false_of_ne (fun e => h (Or.inl e.symm)), ih (fun hm => h (Or.inr hm))]
          exact haux M hj0M
        rw [hM'_eq] at hle; omega
    omega
  -- Finally, `G' ≅ G2` via `vfwd i = shiftDownVert (shiftDownVert a b) (shiftDownVert a V[i])`!
  let b' := shiftDownVert a b
  let vfwd (i : Nat) : Nat := shiftDownVert b' (shiftDownVert a (V.getD i 0))
  let vbwd (u : Nat) : Nat := findPosAux V 0 (shiftUpVert a (shiftUpVert b' u))
  have hG'n : G'.n = G2.n := by
    have hnd : (a :: b :: V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons]
      refine ⟨fun h => ?_, fun h => ?_, hV_nd⟩
      · rcases h with h1 | h2; exact hab h1; exact ((hV_mem a).mp h2).2.1 rfl
      · exact ((hV_mem b).mp h).2.2 rfl
    have hiff : ∀ v, v ∈ a :: b :: V ↔ v ∈ List.range G.n := by
      intro v; simp only [List.mem_cons, List.mem_range, hV_mem]
      constructor
      · rintro (rfl | rfl | ⟨h, _, _⟩); exact ha_lt; exact hb_lt; exact h
      · intro hv
        by_cases hva : v = a; exact Or.inl hva
        · by_cases hvb : v = b; exact Or.inr (Or.inl hvb); exact Or.inr (Or.inr ⟨hv, hva, hvb⟩)
    have h := nodup_length_eq hnd List.nodup_range hiff
    simp only [List.length_cons, List.length_range] at h
    change V.length = G.n - 1 - 1; omega
  have hG1n : G1.n = G.n - 1 := rfl
  have hG2n : G2.n = G1.n - 1 := rfl
  have hG'2_iso : GraphIso G' G2 := by
    apply graphIso_of_vertBij hG'n vfwd vbwd
    · intro i hi
      dsimp only [vfwd]; rw [getD_eq_getElem V i 0 hi]
      have hm := (hV_mem (V[i]'hi)).mp (List.getElem_mem hi)
      have h1 : shiftDownVert a (V[i]'hi) < G1.n := shiftDownVert_lt ha_lt hm.1 hm.2.1
      have h2 : shiftDownVert a (V[i]'hi) ≠ b' := fun e => hm.2.2 (shiftDown_inj hm.2.1 (Ne.symm hab) e)
      exact shiftDownVert_lt hb'_lt h1 h2
    · intro u hu
      have hu1 : shiftUpVert b' u < G1.n := shiftUpVert_lt (by omega)
      have hu1_ne : shiftUpVert b' u ≠ b' := shiftUpVert_ne b' u
      have hu2 : shiftUpVert a (shiftUpVert b' u) < G.n := shiftUpVert_lt (by omega)
      have hu2_ne_a : shiftUpVert a (shiftUpVert b' u) ≠ a := shiftUpVert_ne a _
      have hu2_ne_b : shiftUpVert a (shiftUpVert b' u) ≠ b := fun e => hu1_ne (by rw [← shiftDownVert_shiftUpVert a (shiftUpVert b' u), e])
      have hmV : shiftUpVert a (shiftUpVert b' u) ∈ V := (hV_mem _).mpr ⟨hu2, hu2_ne_a, hu2_ne_b⟩
      rcases List.getElem_of_mem hmV with ⟨i, hi, hgi⟩
      have hp := findPosAux_get hV_nd 0 i hi; rw [hgi] at hp; change findPosAux V 0 _ < V.length; omega
    · intro i hi
      have hm := (hV_mem (V[i]'hi)).mp (List.getElem_mem hi)
      have h2 : shiftDownVert a (V[i]'hi) ≠ b' := fun e => hm.2.2 (shiftDown_inj hm.2.1 (Ne.symm hab) e)
      simp only [vbwd, vfwd, getD_eq_getElem V i 0 hi, shiftUpVert_shiftDownVert h2, shiftUpVert_shiftDownVert hm.2.1]
      simpa using findPosAux_get hV_nd 0 i hi
    · intro u hu
      have hu1 : shiftUpVert b' u < G1.n := shiftUpVert_lt (by omega)
      have hu1_ne : shiftUpVert b' u ≠ b' := shiftUpVert_ne b' u
      have hu2 : shiftUpVert a (shiftUpVert b' u) < G.n := shiftUpVert_lt (by omega)
      have hu2_ne_a : shiftUpVert a (shiftUpVert b' u) ≠ a := shiftUpVert_ne a _
      have hu2_ne_b : shiftUpVert a (shiftUpVert b' u) ≠ b := fun e => hu1_ne (by rw [← shiftDownVert_shiftUpVert a (shiftUpVert b' u), e])
      have hmV : shiftUpVert a (shiftUpVert b' u) ∈ V := (hV_mem _).mpr ⟨hu2, hu2_ne_a, hu2_ne_b⟩
      rcases List.getElem_of_mem hmV with ⟨i, hi, hgi⟩
      have hp : findPosAux V 0 (shiftUpVert a (shiftUpVert b' u)) = i := by rw [← hgi]; simpa using findPosAux_get hV_nd 0 i hi
      simp only [vfwd, vbwd, hp, getD_eq_getElem V i 0 hi, hgi, shiftDownVert_shiftUpVert]
    · intro i1 i2 hi1 hi2
      have hm1 := (hV_mem (V[i1]'hi1)).mp (List.getElem_mem hi1)
      have hm2 := (hV_mem (V[i2]'hi2)).mp (List.getElem_mem hi2)
      have h1_ne_b' : shiftDownVert a (V[i1]'hi1) ≠ b' := fun e => hm1.2.2 (shiftDown_inj hm1.2.1 (Ne.symm hab) e)
      have h2_ne_b' : shiftDownVert a (V[i2]'hi2) ≠ b' := fun e => hm2.2.2 (shiftDown_inj hm2.2.1 (Ne.symm hab) e)
      rw [inducedSubgraph_adj hi1 hi2]
      simp only [vfwd, getD_eq_getElem V i1 0 hi1, getD_eq_getElem V i2 0 hi2]
      -- `G.adj x y ↔ G2.adj (sd b' (sd a x)) (sd b' (sd a y))`!
      have hadj_del : ∀ (H : FinGraph) (w : Nat) (hw : w < H.n) (x y : Nat), x ≠ w → y ≠ w →
          (H.adj x y ↔ (H.deleteVertex w hw).adj (shiftDownVert w x) (shiftDownVert w y)) := by
        intro H w hw x y hxw hyw
        simp only [FinGraph.adj, FinGraph.deleteVertex, deleteVertexEdges, List.mem_map, List.mem_filter, Bool.not_eq_true']
        constructor
        · rintro (h | h)
          · left; refine ⟨(x, y), ⟨h, ?_⟩, rfl⟩; simp [edgeIncident, beq_false_of_ne hxw, beq_false_of_ne hyw]
          · right; refine ⟨(y, x), ⟨h, ?_⟩, rfl⟩; simp [edgeIncident, beq_false_of_ne hyw, beq_false_of_ne hxw]
        · rintro (⟨e, ⟨he, hne⟩, hpair⟩ | ⟨e, ⟨he, hne⟩, hpair⟩)
          · have he1 : e.1 ≠ w := fun h => by simp [edgeIncident, h] at hne
            have he2 : e.2 ≠ w := fun h => by simp [edgeIncident, h] at hne
            have h1 := shiftDown_inj he1 hxw (congrArg Prod.fst hpair)
            have h2 := shiftDown_inj he2 hyw (congrArg Prod.snd hpair)
            left; rw [← h1, ← h2]; exact he
          · have he1 : e.1 ≠ w := fun h => by simp [edgeIncident, h] at hne
            have he2 : e.2 ≠ w := fun h => by simp [edgeIncident, h] at hne
            have h1 := shiftDown_inj he1 hyw (congrArg Prod.fst hpair)
            have h2 := shiftDown_inj he2 hxw (congrArg Prod.snd hpair)
            right; rw [← h1, ← h2]; exact he
      rw [hadj_del G a ha_lt _ _ hm1.2.1 hm2.2.1, hadj_del G1 b' hb'_lt _ _ h1_ne_b' h2_ne_b']
  have hG'e : G'.edges.length + 1 = G.edges.length := by rw [hG'2_iso.en, hG2_e]; omega
  have hG'nu : G'.nu + 1 = G.nu := by rw [graphIso_nu hG'2_iso, hG2_nu]; omega
  have hG'n2 : G'.n + 2 = G.n := by rw [hG'n]; simp only [G2, G1, FinGraph.deleteVertex]; omega
  have hphi : G'.phi + 3 = G.phi := by
    unfold FinGraph.phi
    have hnu := two_mul_nu_le_n G'
    omega
  exact ⟨hG'n2, hG'e, hG'nu, hphi⟩

/-- **Theorem 7 (Pinned Forest Conjunction Theorem — Unified `β(h)` Form):**
    For every finite forest `T` (`1 ≤ T.n`), every valid leaf-adjacent hub set `S`,
    and every disjoint function `h` (`∀ x < M, ¬ DependsOn h x` with `T.n + T.edges.length ≤ M`),
    where either `(h = const true ∧ beta_h = 0)` or `(∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)`:
      `FcLB (conj h (pinSwitches (protectedFn T) S)) (beta_h + T.phi - S.length)`. -/
theorem theorem_7_pinned_forest_conj_beta {T : FinGraph} (hn : 1 ≤ T.n) (hf : IsForest T)
    {S : List Nat} (hS : ValidPinnedSet T S)
    {h : BoolFn Nat} {M beta_h : Nat}
    (hM : T.n + T.edges.length ≤ M)
    (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (pinSwitches (protectedFn T) S)) (beta_h + T.phi - S.length) := by
  have hh_sat : ∃ env_h, h env_h = true := by
    rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
    · exact ⟨fun _ => true, rfl⟩
    · exact exists_true_of_nonConst hnc
  -- Strong induction on `n = T.n`!
  suffices hmain : ∀ n, ∀ (T : FinGraph), T.n = n → 1 ≤ T.n → IsForest T →
      ∀ (S : List Nat), ValidPinnedSet T S → T.n + T.edges.length ≤ M →
      FcLB (conj h (pinSwitches (protectedFn T) S)) (beta_h + T.phi - S.length) from
    hmain T.n T rfl hn hf S hS hM
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro T hTn hnT hfT S hST hMT
    -- Case 1: Isolated vertex `∃ v < T.n, T.deg v = 0`!
    by_cases hdeg0 : ∃ v < T.n, T.deg v = 0
    · rcases hdeg0 with ⟨v, hv, hdv⟩
      by_cases hn1 : T.n = 1
      · -- Base `T = K_1`: `v = 0`, `S = []`, `T.edges = []`, `T.phi = 0`!
        have hv0 : v = 0 := by omega
        subst hv0
        have hS_nil : S = [] := by
          cases hSc : S with
          | nil => rfl
          | cons a _ =>
            have ha := hST.2 a (by rw [hSc]; exact List.mem_cons_self ..)
            have ha0 : a = 0 := by omega
            subst ha0; omega
        have hTe0 : T.edges.length = 0 := by
          cases he : T.edges with
          | nil => rfl
          | cons e _ =>
            have hwf := T.wf_lt e (by rw [he]; exact List.mem_cons_self ..)
            omega
        have hTnu0 : T.nu = 0 := by have := two_mul_nu_le_n T; omega
        have hTphi0 : T.phi = 0 := by unfold FinGraph.phi; omega
        rw [hS_nil, hTphi0, List.length_nil, Nat.add_zero, Nat.sub_zero]
        have heq_x0 : ∀ env, conj h (pinSwitches (protectedFn T) []) env = (h env && env 0) := by
          intro env; simp only [conj]; congr 1
          apply Bool.eq_iff_iff.mpr
          rw [pinSwitches_eval, protectedFn_iff]
          constructor
          · intro h0; rcases h0 0 (by omega) with h1 | ⟨j, hj, _, _⟩
            · simpa using h1
            · omega
          · intro h0 u hu
            have hu0 : u = 0 := by omega
            rw [hu0]; exact Or.inl (by simpa using h0)
        rcases h_spec with ⟨rfl, rfl⟩ | ⟨B_h, hnc_h, hlb_h, rfl⟩
        · intro C _ _; exact Nat.zero_le _
        · apply fcLB_of_eq (f := fun env => h env && env 0) _ (fun env => (heq_x0 env).symm)
          have hdep0 : DependsOn (fun env => h env && env 0) 0 := by
            rcases hh_sat with ⟨env_h, henv_h⟩
            refine ⟨env_h, ?_⟩
            dsimp only
            rw [eval_h_update_lt hdisj env_h (show (0 : Nat) < M by omega) false,
                eval_h_update_lt hdisj env_h (show (0 : Nat) < M by omega) true, henv_h]
            simp [update]
          have hres : restrictFn (fun env => h env && env 0) 0 true = h := by
            funext env; simp [restrictFn, eval_h_update_lt hdisj env (show (0 : Nat) < M by omega) true, update]
          exact pin1_add hdep0 (by rw [hres]; exact hnc_h) (by rw [hres]; exact hlb_h)
      · -- `2 ≤ T.n`: peel isolated vertex `v` via `isolated_vertex_conj_pin_step`!
        have hn2 : 2 ≤ T.n := by omega
        let T' := T.deleteVertex v hv
        let S' := S.map (shiftDownVert v)
        have hT'n : T'.n = T.n - 1 := rfl
        have hT'e : T'.edges.length = T.edges.length := by
          have h1 := deleteVertex_edges_length T v hv
          change T'.edges.length + T.deg v = T.edges.length at h1; omega
        have hT'nu : T'.nu = T.nu := deleteVertex_nu_of_deg_zero T hv hdv
        have hT'phi : T'.phi + 1 = T.phi := by
          unfold FinGraph.phi; have := two_mul_nu_le_n T'; omega
        have hfT' : IsForest T' := by
          apply isForest_of_inj_embed (shiftUpVert v) _ _ _ hfT
          · intro u hu; unfold shiftUpVert; split <;> omega
          · intro a b _ _ heq
            have := congrArg (shiftDownVert v) heq
            rwa [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert] at this
          · intro a b _ _ hadj
            simp only [FinGraph.adj, T', FinGraph.deleteVertex, deleteVertexEdges, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hadj
            rcases hadj with ⟨e, ⟨he, hnv⟩, hp⟩ | ⟨e, ⟨he, hnv⟩, hp⟩
            · have h1 : e.1 ≠ v := fun h => by simp [edgeIncident, h] at hnv
              have h2 : e.2 ≠ v := fun h => by simp [edgeIncident, h] at hnv
              rcases Prod.mk.inj hp with ⟨hpa, hpb⟩
              have h1' : shiftUpVert v a = e.1 := by rw [← hpa, shiftUpVert_shiftDownVert h1]
              have h2' : shiftUpVert v b = e.2 := by rw [← hpb, shiftUpVert_shiftDownVert h2]
              left; rw [h1', h2']; exact he
            · have h1 : e.1 ≠ v := fun h => by simp [edgeIncident, h] at hnv
              have h2 : e.2 ≠ v := fun h => by simp [edgeIncident, h] at hnv
              rcases Prod.mk.inj hp with ⟨hpb, hpa⟩
              have h1' : shiftUpVert v b = e.1 := by rw [← hpb, shiftUpVert_shiftDownVert h1]
              have h2' : shiftUpVert v a = e.2 := by rw [← hpa, shiftUpVert_shiftDownVert h2]
              right; rw [h1', h2']; exact he
        have hno_inc : ∀ (j : Nat) (hj : j < T.edges.length), edgeIncident (T.edges[j]'hj) v = false :=
          (deg_eq_zero_iff T v).mp hdv
        have hS_ne : ∀ u ∈ S, u ≠ v := fun u hu e => by have := (hST.2 u hu).2.1; subst e; omega
        have hS'_valid : ValidPinnedSet T' S' := by
          refine ⟨?_, ?_⟩
          · have haux : ∀ (L : List Nat), L.Nodup → (∀ u ∈ L, u ≠ v) → (L.map (shiftDownVert v)).Nodup := by
              intro L; induction L with
              | nil => intro _ _; exact List.nodup_nil
              | cons a r ihr =>
                intro hL hneL; rw [List.nodup_cons] at hL
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ihr hL.2 (fun u hu => hneL u (List.mem_cons_of_mem _ hu))⟩
                rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
                exact hL.1 ((shiftDown_inj (hneL b (List.mem_cons_of_mem _ hb)) (hneL a (List.mem_cons_self ..)) hba) ▸ hb)
            exact haux S hST.1 hS_ne
          · intro u hu; rcases List.mem_map.mp hu with ⟨a, haS, rfl⟩
            have ha_lt := (hST.2 a haS).1; have ha_ne := hS_ne a haS
            have hdeg_eq : ∀ z < T.n, z ≠ v → T'.deg (shiftDownVert v z) = T.deg z := by
              intro z hz hzv
              have hfilt : T.edges.filter (fun e => !edgeIncident e v) = T.edges :=
                List.filter_eq_self.mpr (fun e he => by
                  rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩; simp [hno_inc j hj])
              have haux_deg : ∀ (es : List (Nat × Nat)) (idx : Nat),
                  (∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) →
                  (incidentEdgeIdxsAux (es.map (fun e => (shiftDownVert v e.1, shiftDownVert v e.2))) idx (shiftDownVert v z)).length =
                  (incidentEdgeIdxsAux es idx z).length := by
                intro es; induction es with
                | nil => intro _ _; rfl
                | cons e r ihr =>
                  intro idx hne
                  have he := hne e (List.mem_cons_self ..)
                  have hinc_eq : edgeIncident (shiftDownVert v e.1, shiftDownVert v e.2) (shiftDownVert v z) = edgeIncident e z := by
                    apply Bool.eq_iff_iff.mpr; rw [edgeIncident_iff, edgeIncident_iff]
                    constructor
                    · rintro (h | h); exact Or.inl (shiftDown_inj he.1 hzv h); exact Or.inr (shiftDown_inj he.2 hzv h)
                    · rintro (h | h); exact Or.inl (by rw [h]); exact Or.inr (by rw [h])
                  simp only [List.map_cons, incidentEdgeIdxsAux, hinc_eq]
                  cases edgeIncident e z
                  · simp [ihr (idx + 1) (fun e' he' => hne e' (List.mem_cons_of_mem _ he'))]
                  · simp [ihr (idx + 1) (fun e' he' => hne e' (List.mem_cons_of_mem _ he'))]
              unfold FinGraph.deg incidentEdgeIdxs
              simp only [T', FinGraph.deleteVertex, deleteVertexEdges, hfilt]
              exact haux_deg T.edges 0 (fun e he => by
                rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
                have hnv := hno_inc j hj
                exact ⟨fun h => by simp [edgeIncident, h] at hnv, fun h => by simp [edgeIncident, h] at hnv⟩)
            rcases (hST.2 a haS).2.2 with ⟨w, hw_lt, haw, hw_deg⟩
            have hw_ne : w ≠ v := fun e => by subst e; omega
            refine ⟨by simp only [T', FinGraph.deleteVertex, shiftDownVert]; split <;> omega,
                    by rw [hdeg_eq a ha_lt ha_ne]; exact (hST.2 a haS).2.1,
                    shiftDownVert v w, by simp only [T', FinGraph.deleteVertex, shiftDownVert]; split <;> omega, ?_,
                    by rw [hdeg_eq w hw_lt hw_ne, hw_deg]⟩
            simp only [FinGraph.adj, T', FinGraph.deleteVertex, deleteVertexEdges, List.mem_map, List.mem_filter, Bool.not_eq_true']
            rcases haw with h | h
            · left; refine ⟨(a, w), ⟨h, ?_⟩, rfl⟩; simp [edgeIncident, beq_false_of_ne ha_ne, beq_false_of_ne hw_ne]
            · right; refine ⟨(w, a), ⟨h, ?_⟩, rfl⟩; simp [edgeIncident, beq_false_of_ne hw_ne, beq_false_of_ne ha_ne]
        have hS'_le_phi : S'.length ≤ T'.phi := validPinnedSet_le_phi hS'_valid
        have hlb' := ih T'.n (by omega) T' rfl (by omega) hfT' S' hS'_valid (by omega)
        have hstep := isolated_vertex_conj_pin_step hv hn2 hdv hST hMT hdisj hh_sat hlb'
        have hS'_len : S'.length = S.length := List.length_map _
        exact fcLB_mono hstep (by omega)
    · -- Every vertex has `1 ≤ T.deg v`!
      have hdeg1 : ∀ v < T.n, 1 ≤ T.deg v := fun v hv => by
        apply Classical.byContradiction; intro h0; exact hdeg0 ⟨v, hv, by omega⟩
      -- Case 2: Isolated `K_2` edge `∃ j, deg e.1 = 1 ∧ deg e.2 = 1`!
      by_cases hK2 : ∃ (j : Nat) (hj : j < T.edges.length),
          T.deg (T.edges[j]'hj).1 = 1 ∧ T.deg (T.edges[j]'hj).2 = 1
      · rcases hK2 with ⟨j0, hj0, hd1, hd2⟩
        by_cases hn2 : T.n = 2
        · -- Base `T = K_2`: `S = []`, `T.edges.length = 1`, `T.nu = 1`, `T.phi = 2`!
          have hwf0 := T.wf_lt (T.edges[j0]'hj0) (List.getElem_mem hj0)
          have ha_lt := hwf0.1; have hb_lt := hwf0.2.1; have hab := hwf0.2.2
          have hS_nil : S = [] := by
            cases hSc : S with
            | nil => rfl
            | cons x _ =>
              have hx := hST.2 x (by rw [hSc]; exact List.mem_cons_self ..)
              have : x = (T.edges[j0]'hj0).1 ∨ x = (T.edges[j0]'hj0).2 := by omega
              rcases this with rfl | rfl <;> omega
          have hTe1 : T.edges.length = 1 := by
            rcases deg_eq_one_elim hd1 with ⟨k0, _, _, hall0⟩
            have hj0k := hall0 j0 hj0 (by simp [edgeIncident])
            have hall : ∀ (i : Nat) (hi : i < T.edges.length), i = j0 := by
              intro i hi
              have hwfi := T.wf_lt (T.edges[i]'hi) (List.getElem_mem hi)
              have hinc : edgeIncident (T.edges[i]'hi) (T.edges[j0]'hj0).1 = true := by
                rw [edgeIncident_iff]; omega
              exact (hall0 i hi hinc).trans hj0k.symm
            cases he : T.edges with
            | nil => rw [he] at hj0; simp at hj0
            | cons e1 r =>
              cases r with
              | nil => rfl
              | cons e2 t =>
                have h0 := hall 0 (by rw [he]; simp)
                have h1 := hall 1 (by rw [he]; simp)
                omega
          have hTnu1 : T.nu = 1 := by
            have hM : T.IsMatching [j0] := ⟨by simp, fun j hj => by simp at hj; subst hj; exact hj0,
              fun j1 hj1 j2 hj2 hne => by simp at hj1 hj2; subst hj1; subst hj2; exact (hne rfl).elim⟩
            have h1 := matching_le_nu hM; have h2 := two_mul_nu_le_n T; simp at h1; omega
          have hTphi2 : T.phi = 2 := by unfold FinGraph.phi; omega
          rw [hS_nil, hTphi2, List.length_nil, Nat.sub_zero]
          let a := (T.edges[j0]'hj0).1; let b := (T.edges[j0]'hj0).2; let e := T.n + j0
          change a < T.n at ha_lt; change b < T.n at hb_lt; change a ≠ b at hab
          have heq_K2 : ∀ env, conj h (pinSwitches (protectedFn T) []) env =
              (h env && (env a || env e) && (env b || env e)) := by
            intro env
            rw [Bool.and_assoc]; simp only [conj]; congr 1
            apply Bool.eq_iff_iff.mpr
            rw [pinSwitches_eval, protectedFn_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
            have hsimp : ∀ y, (if y ∈ ([] : List Nat) then false else env y) = env y := fun _ => rfl
            constructor
            · intro hT'
              have h1 := hT' a ha_lt; have h2 := hT' b hb_lt
              constructor
              · rcases h1 with hs | ⟨i, hi, _, hev⟩
                · exact Or.inl hs
                · have hij : i = j0 := by omega
                  subst hij; exact Or.inr hev
              · rcases h2 with hs | ⟨i, hi, _, hev⟩
                · exact Or.inl hs
                · have hij : i = j0 := by omega
                  subst hij; exact Or.inr hev
            · rintro ⟨ha', hb'⟩ v hv
              have hveq : v = a ∨ v = b := by omega
              rcases hveq with rfl | rfl
              · rcases ha' with hs | hev
                · exact Or.inl hs
                · exact Or.inr ⟨j0, hj0, by simp [edgeIncident, a], hev⟩
              · rcases hb' with hs | hev
                · exact Or.inl hs
                · exact Or.inr ⟨j0, hj0, by simp [edgeIncident, b], hev⟩
          rcases h_spec with ⟨rfl, rfl⟩ | ⟨B_h, hnc_h, hlb_h, rfl⟩
          · -- `h = const true`, need `FcLB (protectedFn T) 2`: use `ess_rule` on `[a, b, e]`!
            apply fcLB_of_eq (f := fun env => (env a || env e) && (env b || env e)) _
              (fun env => by rw [heq_K2 env]; simp)
            intro C hwf hev
            have hnd3 : [a, b, e].Nodup := by simp [hab, show a ≠ e by dsimp only [e]; omega, show b ≠ e by dsimp only [e]; omega]
            have hess3 : ∀ x ∈ [a, b, e], DependsOn (fun env => (env a || env e) && (env b || env e)) x := by
              intro x hx; simp at hx
              rcases hx with rfl | rfl | rfl
              · refine ⟨fun y => y == b, ?_⟩; simp [update, show b ≠ a by omega, show e ≠ a by dsimp only [e]; omega, show e ≠ b by dsimp only [e]; omega]
              · refine ⟨fun y => y == a, ?_⟩; simp [update, show a ≠ b by omega, show e ≠ a by dsimp only [e]; omega, show e ≠ b by dsimp only [e]; omega]
              · refine ⟨fun _ => false, ?_⟩; simp [update, show a ≠ e by dsimp only [e]; omega, show b ≠ e by dsimp only [e]; omega]
            have := ess_rule hnd3 hess3 C hwf hev
            simp at this; exact this
          · apply fcLB_of_eq (f := fun env => h env && (env a || env e) && (env b || env e)) _ (fun env => (heq_K2 env).symm)
            have hres := lemma_P1_K2 hab (show a ≠ e by dsimp only [e]; omega) (show b ≠ e by dsimp only [e]; omega)
              hnc_h (hdisj a (by omega)) (hdisj b (by omega)) (hdisj e (by dsimp only [e]; omega)) hlb_h
            exact fcLB_mono hres (by omega)
        · -- `3 ≤ T.n`: peel isolated `K_2` via `isolated_K2_conj_pin_step`!
          have hn3 : 3 ≤ T.n := by
            have hwf0 := T.wf_lt (T.edges[j0]'hj0) (List.getElem_mem hj0); omega
          let a := (T.edges[j0]'hj0).1; let b := (T.edges[j0]'hj0).2
          change T.deg a = 1 at hd1; change T.deg b = 1 at hd2
          let V := (List.range T.n).filter (fun v => v != a && v != b)
          have hV_nd : V.Nodup := nodup_filter _ List.nodup_range
          have hV_lt : ∀ v ∈ V, v < T.n := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
          let T' := T.inducedSubgraph V hV_nd hV_lt
          let S' := S.map (fun v => findPosAux V 0 v)
          have ⟨hT'n, hT'e, _, hT'phi⟩ := isolated_K2_phi hj0 hn3 hd1 hd2
          change T'.n + 2 = T.n at hT'n
          change T'.edges.length + 1 = T.edges.length at hT'e
          change T'.phi + 3 = T.phi at hT'phi
          have hfT' : IsForest T' := isForest_inducedSubgraph hfT
          have hV_mem : ∀ v, v ∈ V ↔ v < T.n ∧ v ≠ a ∧ v ≠ b := fun v => by simp [V]
          have honly_a : ∀ (i : Nat) (hi : i < T.edges.length), edgeIncident (T.edges[i]'hi) a = true → i = j0 := by
            rcases deg_eq_one_elim hd1 with ⟨k0, _, _, hall0⟩
            have hj0k := hall0 j0 hj0 (by simp [edgeIncident, a])
            intro i hi hinc; exact (hall0 i hi hinc).trans hj0k.symm
          have honly_b : ∀ (i : Nat) (hi : i < T.edges.length), edgeIncident (T.edges[i]'hi) b = true → i = j0 := by
            rcases deg_eq_one_elim hd2 with ⟨k0, _, _, hall0⟩
            have hj0k := hall0 j0 hj0 (by simp [edgeIncident, b])
            intro i hi hinc; exact (hall0 i hi hinc).trans hj0k.symm
          have hclosed_V : ∀ v ∈ V, ∀ w, T.adj v w → w ∈ V := by
            intro v hv w hvw
            have hv' := (hV_mem v).mp hv
            have hw_lt := (adj_lt hvw).2
            rcases adj_iff_exists_edge.mp hvw with ⟨i, hi, hei⟩
            have hne_j0 : i ≠ j0 := by
              intro e; subst e
              rcases hei with h' | h'
              · exact hv'.2.1 (congrArg Prod.fst h').symm
              · exact hv'.2.2 (congrArg Prod.snd h').symm
            refine (hV_mem w).mpr ⟨hw_lt, ?_, ?_⟩
            · intro hwa; subst hwa; exact hne_j0 (honly_a i hi (by rcases hei with h' | h' <;> simp [edgeIncident, h']))
            · intro hwb; subst hwb; exact hne_j0 (honly_b i hi (by rcases hei with h' | h' <;> simp [edgeIncident, h']))
          have hS_in_V : ∀ v ∈ S, v ∈ V := fun v hvS =>
            (hV_mem v).mpr ⟨(hST.2 v hvS).1, fun e => by have := (hST.2 v hvS).2.1; subst e; omega,
                            fun e => by have := (hST.2 v hvS).2.1; subst e; omega⟩
          have hS'_valid : ValidPinnedSet T' S' := by
            refine ⟨?_, ?_⟩
            · have haux : ∀ (L : List Nat), L.Nodup → (∀ v ∈ L, v ∈ V) → (L.map (fun v => findPosAux V 0 v)).Nodup := by
                intro L; induction L with
                | nil => intro _ _; exact List.nodup_nil
                | cons x r ihr =>
                  intro hL hsub; rw [List.nodup_cons] at hL
                  simp only [List.map_cons, List.nodup_cons]
                  refine ⟨fun hm => ?_, ihr hL.2 (fun v hv => hsub v (List.mem_cons_of_mem _ hv))⟩
                  rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
                  rcases List.getElem_of_mem (hsub x (List.mem_cons_self ..)) with ⟨ix, hix, hgx⟩
                  rcases List.getElem_of_mem (hsub y (List.mem_cons_of_mem _ hy)) with ⟨iy, hiy, hgy⟩
                  have hpx := findPosAux_get hV_nd 0 ix hix; have hpy := findPosAux_get hV_nd 0 iy hiy
                  rw [hgx] at hpx; rw [hgy] at hpy
                  have hi_eq : iy = ix := by omega
                  have hyx' : y = x := by rw [← hgy, ← hgx]; congr 1
                  exact hL.1 (hyx' ▸ hy)
              exact haux S hST.1 hS_in_V
            · intro u hu; rcases List.mem_map.mp hu with ⟨v, hvS, rfl⟩
              rcases List.getElem_of_mem (hS_in_V v hvS) with ⟨iv, hiv, hgv⟩
              have hpv : findPosAux V 0 v = iv := by rw [← hgv]; simpa using findPosAux_get hV_nd 0 iv hiv
              rw [hpv]
              rcases (hST.2 v hvS).2.2 with ⟨w, hw_lt, hvw, hw_deg⟩
              have hwV : w ∈ V := hclosed_V v (hS_in_V v hvS) w hvw
              rcases List.getElem_of_mem hwV with ⟨iw, hiw, hgw⟩
              refine ⟨hiv, ?_, iw, hiw, (inducedSubgraph_adj hiv hiw).mpr (by rw [hgv, hgw]; exact hvw), ?_⟩
              · rw [inducedSubgraph_deg_eq_of_closed hiv (fun z hz => hclosed_V _ (List.getElem_mem hiv) z hz), hgv]
                exact (hST.2 v hvS).2.1
              · rw [inducedSubgraph_deg_eq_of_closed hiw (fun z hz => hclosed_V _ (List.getElem_mem hiw) z hz), hgw, hw_deg]
          have hS'_le_phi : S'.length ≤ T'.phi := validPinnedSet_le_phi hS'_valid
          have hS'_len : S'.length = S.length := List.length_map _
          have hlb' := ih T'.n (by omega) T' rfl (by omega) hfT' S' hS'_valid (by omega)
          have hstep := isolated_K2_conj_pin_step hj0 hn3 hd1 hd2 hST hMT hdisj hh_sat hlb'
          exact fcLB_mono hstep (by omega)
      · -- Case 3: No isolated vertices AND no isolated `K_2` → `forest_star_witness` + `star_peel_conj_pin_step`!
        have hn2 : 2 ≤ T.n := by
          rcases exists_neighbor_of_deg_pos (hdeg1 0 (by omega)) with ⟨a, h0a⟩
          have := (adj_lt h0a).2; have := adj_ne h0a; omega
        have hno_K2 : ∀ (j : Nat) (hj : j < T.edges.length),
            ¬ (T.deg (T.edges[j]'hj).1 = 1 ∧ T.deg (T.edges[j]'hj).2 = 1) :=
          fun j hj h' => hK2 ⟨j, hj, h'.1, h'.2⟩
        rcases forest_star_witness hfT hn2 hdeg1 hno_K2 with ⟨p, u, hp, hu, hpu, hadj_pu, hW_pos, hW_leaf⟩
        apply star_peel_conj_pin_step hp hu hpu hadj_pu hW_pos hW_leaf hST hMT hdisj hh_sat
        intro T0 S0 hT0_eq hS0_valid
        rcases star_peel_iso hp hu hpu hadj_pu hW_leaf with ⟨hp0, hT0_len, _, iso, _, _, _⟩
        have hT0_n : T0.n + 1 + ((T.neighbors u).erase p).length = T.n := hT0_eq.symm ▸ hT0_len
        have hT0_pos : 1 ≤ T0.n := by have := hT0_eq.symm ▸ hp0; omega
        have hT0_e : T0.edges.length ≤ T.edges.length := by
          have := iso.en; rw [starAttach_edges_length] at this; rw [hT0_eq]; omega
        have hfT0 : IsForest T0 := hT0_eq ▸ isForest_inducedSubgraph hfT
        exact ih T0.n (by omega) T0 rfl hT0_pos hfT0 S0 hS0_valid (by omega)

/-- **Theorem 7 (Pinned Forest Conjunction Theorem — Disjoint Non-Constant `h` Form):**
    For every finite forest `T` (`1 ≤ T.n`), valid leaf-adjacent hub set `S`, and disjoint non-constant
    Boolean function `h` (`∀ x < T.n + T.edges.length, ¬ DependsOn h x`) with `FcLB h B_h`:
      `FcLB (conj h (pinSwitches (protectedFn T) S)) (B_h + 1 + T.phi - S.length)`. -/
theorem theorem_7_pinned_forest_conj {T : FinGraph} (hn : 1 ≤ T.n) (hf : IsForest T)
    {S : List Nat} (hS : ValidPinnedSet T S)
    {h : BoolFn Nat} {B_h : Nat}
    (hdisj : ∀ x < T.n + T.edges.length, ¬ DependsOn h x)
    (hnc : NonConst h) (hlb_h : FcLB h B_h) :
    FcLB (conj h (pinSwitches (protectedFn T) S)) (B_h + 1 + T.phi - S.length) :=
  theorem_7_pinned_forest_conj_beta hn hf hS (Nat.le_refl _) hdisj (Or.inr ⟨B_h, hnc, hlb_h, rfl⟩)

/-- **Theorem 7 (Exact Complexity of Every Pinned Forest):**
    For every finite forest `T` (`1 ≤ T.n`) and every valid leaf-adjacent hub set `S`:
      `ExactComplexity (pinSwitches (protectedFn T) S) (T.phi - S.length)`. -/
theorem theorem_7_pinned_forest_exact {T : FinGraph} (hn : 1 ≤ T.n) (hf : IsForest T)
    {S : List Nat} (hS : ValidPinnedSet T S) :
    ExactComplexity (pinSwitches (protectedFn T) S) (T.phi - S.length) := by
  apply exactComplexity_of_bounds
  · have hlb := theorem_7_pinned_forest_conj_beta hn hf hS (M := T.n + T.edges.length) (beta_h := 0)
      (Nat.le_refl _) (fun _ _ ⟨_, hne⟩ => hne rfl) (Or.inl ⟨rfl, rfl⟩)
    exact fcLB_of_eq (by simpa using hlb) (fun env => by simp [conj])
  · exact pinSwitches_protectedFn_monUB hn hS

/-- **Theorem 7 Corollary (Exact Complexity of Every Unpinned Forest):**
    For every finite forest `T` (`1 ≤ T.n`), `ExactComplexity (protectedFn T) T.phi`. -/
theorem theorem_7_forest_exact {T : FinGraph} (hn : 1 ≤ T.n) (hf : IsForest T) :
    ExactComplexity (protectedFn T) T.phi := by
  have h := theorem_7_pinned_forest_exact hn hf (validPinnedSet_nil T)
  simpa [pinSwitches, restrictFalseList] using h

end FcKernel
