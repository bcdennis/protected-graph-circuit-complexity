/-
  FcKernel/T78910_HairyCycle2.lean
  Companion module to `T78910_HairyCycle.lean`:
    1. Universal matching helpers (`inducedSubgraph_nu_eq_of_bij`,
       `inducedSubgraph_nu_drop_isolated`, `deleteVertex_nu_of_twin_leaf`).
    2. Remaining 5 hairy-cycle `Δν` lemmas:
       - `hairy_del_leaf_nu` + `isHairyCycle_deleteLeaf` (Step 3.4 & Step 4 Type 2)
       - `hairy_del_gap_vertex_nu` (Step 4 Type 3)
       - `hairy_del_hub_leaf_nu` (Step 4 Type 4 `b_i = 1`)
       - `hairy_del_three_ell1_nu` (Step 4 Type 3 `x_u = 0, ℓ = 1`)
       - `hairy_del_leaf_and_adj_nu` (Step 4 Type 4a/4b)
    3. `hairy_ell1_pin_lb`: exact Step 4 Type 3 (`x_u = 0, ℓ = 1`) circuit reduction
       via `PIN_1(e_1 = 0)` + `PIN_1(e_2 = 1)` + `lemma_P1_clause` + `fcLB_restrict_switch_true_pin_unpin_of_leaf`.
    4. `pinSwitches_no_three_cof`: universal Lemma P2 theorem covering all reduced
       pseudoforests (Theorem 8), all roses (Theorem 9(1)), and all barbells (Theorem 9(2)).
    5. `hairy_all_edges_eq_n`: every pseudoforest whose components are all hairy cycles
       has `G.edges.length = G.n` (hence `5 ≤ G.phi - S.length`).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_HairyCycle

namespace FcKernel

open Classical

/-! ## Section 1: Universal Matching Helpers -/

theorem deg_pos_exists_edge {G : FinGraph} {v : Nat} (h : 0 < G.deg v) :
    ∃ (j : Nat) (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) v = true := by
  cases hl : incidentEdgeIdxs G.edges v with
  | nil => unfold FinGraph.deg at h; rw [hl] at h; simp at h
  | cons j _ =>
    have hm : j ∈ incidentEdgeIdxs G.edges v := by rw [hl]; exact List.mem_cons_self ..
    exact ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mp hm⟩

/-- Convert a list of pairwise vertex-disjoint adjacent pairs into a matching `M : List Nat` of the same length. -/
theorem exists_matching_of_pairs (G : FinGraph) (L : List (Nat × Nat))
    (hadj : ∀ e ∈ L, G.adj e.1 e.2)
    (hpw : L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)) :
    ∃ M : List Nat, G.IsMatching M ∧ M.length = L.length := by
  have hex : ∀ e : Nat × Nat, G.adj e.1 e.2 →
      ∃ (j : Nat) (hj : j < G.edges.length), G.edges[j]'hj = (e.1, e.2) ∨ G.edges[j]'hj = (e.2, e.1) :=
    fun _ h => adj_iff_exists_edge.mp h
  let toIdx (e : Nat × Nat) : Nat :=
    if h : G.adj e.1 e.2 then Classical.choose (hex e h) else 0
  have htoIdx_spec : ∀ e (h : G.adj e.1 e.2),
      ∃ (hj : toIdx e < G.edges.length),
        G.edges[toIdx e]'hj = (e.1, e.2) ∨ G.edges[toIdx e]'hj = (e.2, e.1) := fun e h => by
    have hsp := Classical.choose_spec (hex e h)
    refine ⟨by simp only [toIdx, h, dite_true]; exact hsp.1, ?_⟩
    simp only [toIdx, h, dite_true]; exact hsp.2
  have hpw_symm : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
    have haux : ∀ R : List (Nat × Nat),
        R.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
        ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
      intro R; induction R with
      | nil => intro _ _ ha; simp at ha
      | cons x r ih =>
        intro hp a ha b hb hab; rw [List.pairwise_cons] at hp; rw [List.mem_cons] at ha hb
        rcases ha with rfl | har <;> rcases hb with rfl | hbr
        · exact (hab rfl).elim
        · exact hp.1 b hbr
        · have h := hp.1 a har; exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
        · exact ih hp.2 a har b hbr hab
    exact haux L hpw
  let M := L.map toIdx
  have hnd : M.Nodup := by
    have haux : ∀ R : List (Nat × Nat), (∀ e ∈ R, e ∈ L) →
        R.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
        (R.map toIdx).Nodup := by
      intro R; induction R with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hsub hp; rw [List.pairwise_cons] at hp; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hp.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have hd := hp.1 b hb
        rcases htoIdx_spec a (hadj a (hsub a (List.mem_cons_self ..))) with ⟨ha_lt, ha_eq⟩
        rcases htoIdx_spec b (hadj b (hsub b (List.mem_cons_of_mem _ hb))) with ⟨hb_lt, hb_eq⟩
        have hget : G.edges[toIdx b]'hb_lt = G.edges[toIdx a]'ha_lt := by simp only [hba]
        rw [hget] at hb_eq
        rcases ha_eq with h1 | h1 <;> rcases hb_eq with h2 | h2 <;> rw [h1] at h2
        · exact hd.1 (congrArg Prod.fst h2)
        · exact hd.2.1 (congrArg Prod.fst h2)
        · exact hd.2.2.1 (congrArg Prod.fst h2)
        · exact hd.2.2.2 (congrArg Prod.fst h2)
    exact haux L (fun _ h => h) hpw
  refine ⟨M, ⟨hnd, ?_, ?_⟩, List.length_map _⟩
  · intro j hj; rcases List.mem_map.mp hj with ⟨e, he, rfl⟩
    exact (htoIdx_spec e (hadj e he)).1
  · intro j1 hj1 j2 hj2 hne h1 h2
    rcases List.mem_map.mp hj1 with ⟨e1, he1, rfl⟩
    rcases List.mem_map.mp hj2 with ⟨e2, he2, rfl⟩
    have hene : e1 ≠ e2 := fun e => hne (by rw [e])
    have hd := hpw_symm e1 he1 e2 he2 hene
    rcases htoIdx_spec e1 (hadj e1 he1) with ⟨_, h1eq⟩
    rcases htoIdx_spec e2 (hadj e2 he2) with ⟨_, h2eq⟩
    rcases h1eq with a | a <;> rcases h2eq with b | b <;> rw [a, b]
    · exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
    · exact ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
    · exact ⟨hd.2.2.1, hd.2.2.2, hd.1, hd.2.1⟩
    · exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩

/-- Convert a matching `M : List Nat` into a pairwise vertex-disjoint list of edges in `G.edges`. -/
theorem matching_to_pairs {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    ∃ L : List (Nat × Nat), L.length = M.length ∧ (∀ e ∈ L, e ∈ G.edges) ∧
      L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
  let L := M.map (fun j => G.edges.getD j (0, 0))
  refine ⟨L, List.length_map _, ?_, ?_⟩
  · intro e he; rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hlt := hM.2.1 j hj
    rw [getD_eq_getElem G.edges j (0, 0) hlt]; exact List.getElem_mem hlt
  · have haux : ∀ R : List Nat, R.Nodup → (∀ j ∈ R, j ∈ M) →
        (R.map (fun j => G.edges.getD j (0, 0))).Pairwise
          (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
      intro R; induction R with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons j r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun e he => ?_, ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
        have hjM := hsub j (List.mem_cons_self ..)
        have hkM := hsub k (List.mem_cons_of_mem _ hk)
        have hne : j ≠ k := fun e => hnd.1 (e ▸ hk)
        have h1 := hM.2.1 j hjM; have h2 := hM.2.1 k hkM
        rw [getD_eq_getElem G.edges j (0, 0) h1, getD_eq_getElem G.edges k (0, 0) h2]
        exact hM.2.2 j hjM k hkM hne h1 h2
    exact haux M hM.1 (fun _ h => h)

/-- General `GraphIso`-induced matching equality between two induced subgraphs via a vertex bijection `(f, g)`. -/
theorem inducedSubgraph_nu_eq_of_bij {G1 G2 : FinGraph}
    {V1 V2 : List Nat} {hnd1 : V1.Nodup} {hlt1 : ∀ v ∈ V1, v < G1.n}
    {hnd2 : V2.Nodup} {hlt2 : ∀ v ∈ V2, v < G2.n}
    (f g : Nat → Nat)
    (hfg : ∀ x ∈ V1, f x ∈ V2 ∧ g (f x) = x)
    (hgf : ∀ y ∈ V2, g y ∈ V1 ∧ f (g y) = y)
    (hadj : ∀ a ∈ V1, ∀ b ∈ V1, G1.adj a b ↔ G2.adj (f a) (f b)) :
    (G1.inducedSubgraph V1 hnd1 hlt1).nu = (G2.inducedSubgraph V2 hnd2 hlt2).nu := by
  have hlen : V1.length = V2.length := by
    have hnd_map : (V1.map f).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x ∈ V1) → (L.map f).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have heq : b = a := by
            have := congrArg g hba
            rw [(hfg b (hsub b (List.mem_cons_of_mem _ hb))).2, (hfg a (hsub a (List.mem_cons_self ..))).2] at this
            exact this
          exact hL.1 (heq ▸ hb)
      exact haux V1 hnd1 (fun _ h => h)
    have hiff : ∀ y, y ∈ V1.map f ↔ y ∈ V2 := by
      intro y; rw [List.mem_map]; constructor
      · rintro ⟨x, hx, rfl⟩; exact (hfg x hx).1
      · intro hy; exact ⟨g y, (hgf y hy).1, (hgf y hy).2⟩
    simpa [List.length_map] using nodup_length_eq hnd_map hnd2 hiff
  apply nu_eq_of_graphIso
  refine graphIso_of_vertBij ?_ (fun i => findPosAux V2 0 (f (V1.getD i 0)))
                                (fun j => findPosAux V1 0 (g (V2.getD j 0))) ?_ ?_ ?_ ?_ ?_
  · exact hlen
  · intro i hi
    have hi1 : i < V1.length := hi
    rcases List.getElem_of_mem (hfg _ (List.getElem_mem hi1)).1 with ⟨j, hj, hgj⟩
    rw [getD_eq_getElem V1 i 0 hi1, ← hgj]
    change findPosAux V2 0 (V2[j]'hj) < V2.length
    rw [findPosAux_get hnd2 0 j hj]; omega
  · intro j hj
    have hj2 : j < V2.length := hj
    rcases List.getElem_of_mem (hgf _ (List.getElem_mem hj2)).1 with ⟨i, hi, hgi⟩
    rw [getD_eq_getElem V2 j 0 hj2, ← hgi]
    change findPosAux V1 0 (V1[i]'hi) < V1.length
    rw [findPosAux_get hnd1 0 i hi]; omega
  · intro i hi
    have hi1 : i < V1.length := hi
    rcases List.getElem_of_mem (hfg _ (List.getElem_mem hi1)).1 with ⟨j, hj, hgj⟩
    rw [getD_eq_getElem V1 i 0 hi1, ← hgj]
    have hfp : findPosAux V2 0 (V2[j]'hj) = j := by simpa using findPosAux_get hnd2 0 j hj
    rw [hfp, getD_eq_getElem V2 j 0 hj, hgj, (hfg _ (List.getElem_mem hi1)).2]
    simpa using findPosAux_get hnd1 0 i hi1
  · intro j hj
    have hj2 : j < V2.length := hj
    rcases List.getElem_of_mem (hgf _ (List.getElem_mem hj2)).1 with ⟨i, hi, hgi⟩
    rw [getD_eq_getElem V2 j 0 hj2, ← hgi]
    have hfp : findPosAux V1 0 (V1[i]'hi) = i := by simpa using findPosAux_get hnd1 0 i hi
    rw [hfp, getD_eq_getElem V1 i 0 hi, hgi, (hgf _ (List.getElem_mem hj2)).2]
    simpa using findPosAux_get hnd2 0 j hj2
  · intro i1 i2 hi1 hi2
    have hi1' : i1 < V1.length := hi1; have hi2' : i2 < V1.length := hi2
    rcases List.getElem_of_mem (hfg _ (List.getElem_mem hi1')).1 with ⟨j1, hj1, hgj1⟩
    rcases List.getElem_of_mem (hfg _ (List.getElem_mem hi2')).1 with ⟨j2, hj2, hgj2⟩
    rw [getD_eq_getElem V1 i1 0 hi1', getD_eq_getElem V1 i2 0 hi2']
    have hf1 : findPosAux V2 0 (f (V1[i1]'hi1')) = j1 := by rw [← hgj1]; simpa using findPosAux_get hnd2 0 j1 hj1
    have hf2 : findPosAux V2 0 (f (V1[i2]'hi2')) = j2 := by rw [← hgj2]; simpa using findPosAux_get hnd2 0 j2 hj2
    rw [hf1, hf2]
    change (G1.inducedSubgraph V1 hnd1 hlt1).adj i1 i2 ↔ (G2.inducedSubgraph V2 hnd2 hlt2).adj j1 j2
    rw [inducedSubgraph_adj hi1' hi2', inducedSubgraph_adj hj1 hj2, hgj1, hgj2]
    exact hadj _ (List.getElem_mem hi1') _ (List.getElem_mem hi2')

/-- Dropping isolated vertices from an induced subgraph preserves `nu`! -/
theorem inducedSubgraph_nu_drop_isolated {G : FinGraph}
    {V1 V2 : List Nat} {hnd1 : V1.Nodup} {hlt1 : ∀ v ∈ V1, v < G.n}
    {hnd2 : V2.Nodup} {hlt2 : ∀ v ∈ V2, v < G.n}
    (hsub : ∀ v ∈ V2, v ∈ V1)
    (hiso : ∀ v ∈ V1, v ∉ V2 → ∀ w ∈ V1, ¬ G.adj v w) :
    (G.inducedSubgraph V1 hnd1 hlt1).nu = (G.inducedSubgraph V2 hnd2 hlt2).nu := by
  let H := G.inducedSubgraph V1 hnd1 hlt1
  let I2 := (List.range H.n).filter (fun i => V2.contains (V1.getD i 0))
  have hI2_nd : I2.Nodup := nodup_filter _ List.nodup_range
  have hI2_lt : ∀ i ∈ I2, i < H.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hI2_iff : ∀ i (hi : i < V1.length), i ∈ I2 ↔ V1[i]'hi ∈ V2 := fun i hi => by
    simp only [I2, List.mem_filter, List.mem_range, List.contains_iff_mem, getD_eq_getElem V1 i 0 hi]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  have hI2_closed : ∀ i ∈ I2, ∀ j, H.adj i j → j ∈ I2 := by
    intro i hi j hij
    have hi_lt : i < V1.length := hI2_lt i hi
    have hj_lt : j < V1.length := (adj_lt hij).2
    have hadjG := (inducedSubgraph_adj hi_lt hj_lt).mp hij
    apply (hI2_iff j hj_lt).mpr
    apply Classical.byContradiction; intro hnot
    exact hiso _ (List.getElem_mem hj_lt) hnot _ (List.getElem_mem hi_lt) (adj_symm hadjG)
  have hsplit := nu_induced_split_of_closed hI2_nd hI2_lt hI2_closed
  let Iiso := (List.range H.n).filter (fun i => !I2.contains i)
  have hIiso_nd : Iiso.Nodup := nodup_filter _ List.nodup_range
  have hIiso_lt : ∀ i ∈ Iiso, i < H.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hIiso_nu : (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).nu = 0 := by
    have hno_edges : (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).edges = [] := by
      cases he : (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).edges with
      | nil => rfl
      | cons e _ =>
        have hem : e ∈ (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).edges := by rw [he]; exact List.mem_cons_self ..
        have hlt := (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).wf_lt e hem
        have hadjI : (H.inducedSubgraph Iiso hIiso_nd hIiso_lt).adj e.1 e.2 := Or.inl hem
        have hadjH := (inducedSubgraph_adj hlt.1 hlt.2.1).mp hadjI
        have hi1 : Iiso[e.1]'hlt.1 < V1.length := hIiso_lt _ (List.getElem_mem hlt.1)
        have hi2 : Iiso[e.2]'hlt.2.1 < V1.length := hIiso_lt _ (List.getElem_mem hlt.2.1)
        have hadjG := (inducedSubgraph_adj hi1 hi2).mp hadjH
        have hnot2 : V1[Iiso[e.1]'hlt.1]'hi1 ∉ V2 := by
          intro hm
          have hmem_I2 : Iiso[e.1]'hlt.1 ∈ I2 := (hI2_iff _ hi1).mpr hm
          have hni := (List.mem_filter.mp (List.getElem_mem hlt.1)).2
          rw [Bool.not_eq_true'] at hni; rw [List.contains_iff_mem.mpr hmem_I2] at hni; cases hni
        exact (hiso _ (List.getElem_mem hi1) hnot2 _ (List.getElem_mem hi2) hadjG).elim
    apply Classical.byContradiction; intro hpos
    rcases exists_max_matching (H.inducedSubgraph Iiso hIiso_nd hIiso_lt) with ⟨M, hM, hMlen⟩
    cases M with
    | nil => simp at hMlen; omega
    | cons j _ =>
      have := hM.2.1 j (List.mem_cons_self ..)
      rw [hno_edges] at this; simp at this
  have hI2_nu : (H.inducedSubgraph I2 hI2_nd hI2_lt).nu = (G.inducedSubgraph V2 hnd2 hlt2).nu := by
    apply inducedSubgraph_nu_eq_of_bij (fun i => V1.getD i 0) (fun v => findPosAux V1 0 v)
    · intro i hi
      have hilt : i < V1.length := hI2_lt i hi
      rw [getD_eq_getElem V1 i 0 hilt]
      exact ⟨(hI2_iff i hilt).mp hi, by simpa using findPosAux_get hnd1 0 i hilt⟩
    · intro v hv
      rcases List.getElem_of_mem (hsub v hv) with ⟨i, hi, hgi⟩
      have hfp : findPosAux V1 0 v = i := by rw [← hgi]; simpa using findPosAux_get hnd1 0 i hi
      rw [hfp, getD_eq_getElem V1 i 0 hi, hgi]
      exact ⟨(hI2_iff i hi).mpr (hgi.symm ▸ hv), rfl⟩
    · intro i1 hi1 i2 hi2
      have h1 : i1 < V1.length := hI2_lt i1 hi1
      have h2 : i2 < V1.length := hI2_lt i2 hi2
      rw [getD_eq_getElem V1 i1 0 h1, getD_eq_getElem V1 i2 0 h2]
      exact inducedSubgraph_adj h1 h2
  dsimp only [H, Iiso, hIiso_nd, hIiso_lt] at hsplit hIiso_nu hI2_nu
  omega

/-- **Universal Twin-Leaf Matching Invariance (`deleteVertex_nu_of_twin_leaf`):**
    If vertex `v` has TWO distinct degree-1 leaf neighbors `u` and `w` in `H`,
    then deleting `u` preserves the maximum matching number: `(H.deleteVertex u hu).nu = H.nu`! -/
theorem deleteVertex_nu_of_twin_leaf {H : FinGraph} {v u w : Nat} (hu : u < H.n)
    (huw : u ≠ w) (hvu : H.adj v u) (hvw : H.adj v w) (hdu : H.deg u = 1) (hdw : H.deg w = 1) :
    (H.deleteVertex u hu).nu = H.nu := by
  have hle1 : (H.deleteVertex u hu).nu ≤ H.nu := by
    rcases exists_max_matching (H.deleteVertex u hu) with ⟨M0, hM0, hM0len⟩
    rcases matching_to_pairs hM0 with ⟨M, hMlen, hM_ed, hM_pw⟩
    let M' := M.map (fun e => (shiftUpVert u e.1, shiftUpVert u e.2))
    have hM'_adj : ∀ e ∈ M', H.adj e.1 e.2 := by
      intro e he; rcases List.mem_map.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      have hadj : (H.deleteVertex u hu).adj a b := Or.inl (hM_ed (a, b) hab)
      exact ((deleteVertex_adj_iff hu a b).mp hadj).2.2
    have hdisj_M' : M'.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
      have haux : ∀ L : List (Nat × Nat), L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
          (L.map (fun e => (shiftUpVert u e.1, shiftUpVert u e.2))).Pairwise
            (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
        intro L; induction L with
        | nil => intro _; exact List.Pairwise.nil
        | cons a r ih =>
          intro hp; rw [List.pairwise_cons] at hp; simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih hp.2⟩
          rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
          have h := hp.1 b0 hb0
          have hinj : ∀ x y, shiftUpVert u x = shiftUpVert u y → x = y := fun x y e => by
            have := congrArg (shiftDownVert u) e; rwa [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert] at this
          exact ⟨fun e => h.1 (hinj _ _ e), fun e => h.2.1 (hinj _ _ e),
                 fun e => h.2.2.1 (hinj _ _ e), fun e => h.2.2.2 (hinj _ _ e)⟩
      exact haux M hM_pw
    rcases exists_matching_of_pairs H M' hM'_adj hdisj_M' with ⟨M2, hM2, hM2len⟩
    have hle := matching_le_nu hM2
    simp only [M', List.length_map] at hM2len; omega
  have hle2 : H.nu ≤ (H.deleteVertex u hu).nu := by
    rcases exists_max_matching H with ⟨M0, hM0, hM0len⟩
    rcases matching_to_pairs hM0 with ⟨M, hMlen, hM_ed, hM_pw⟩
    let repl (e : Nat × Nat) : Nat × Nat :=
      if edgeIncident e u then (v, w) else e
    let M1 := M.map repl
    have hM_no_w_if_u : ∀ e1 ∈ M, edgeIncident e1 u = true → ∀ e2 ∈ M, e2 ≠ e1 → ¬ (edgeIncident e2 v = true ∨ edgeIncident e2 w = true) := by
      intro e1 he1 hu1 e2 he2 hne
      have he1_vu : e1 = (v, u) ∨ e1 = (u, v) := by
        have hadj1 : H.adj e1.1 e1.2 := Or.inl (hM_ed e1 he1)
        rw [edgeIncident_iff] at hu1
        rcases hu1 with h' | h'
        · right; have hv' := eq_of_adj_leaf hdu hvu (h' ▸ adj_symm hadj1); exact Prod.ext h' hv'
        · left; have hv' := eq_of_adj_leaf hdu hvu (h' ▸ hadj1); exact Prod.ext hv' h'
      have hdisj : e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
        have haux : ∀ L : List (Nat × Nat), L.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) →
            ∀ a ∈ L, ∀ b ∈ L, b ≠ a → a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
          intro L; induction L with
          | nil => intro _ _ ha; simp at ha
          | cons x r ih =>
            intro hp a ha b hb hba; rw [List.pairwise_cons] at hp; rw [List.mem_cons] at ha hb
            rcases ha with rfl | har <;> rcases hb with rfl | hbr
            · exact (hba rfl).elim
            · exact hp.1 b hbr
            · have h := hp.1 a har; exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
            · exact ih hp.2 a har b hbr hba
        exact haux M hM_pw e1 he1 e2 he2 hne
      rintro (hv2 | hw2)
      · rw [edgeIncident_iff] at hv2; rcases he1_vu with h' | h' <;> rw [h'] at hdisj <;> rcases hv2 with h2 | h2
        · exact hdisj.1 h2.symm
        · exact hdisj.2.1 h2.symm
        · exact hdisj.2.2.1 h2.symm
        · exact hdisj.2.2.2 h2.symm
      · have hadj2 : H.adj e2.1 e2.2 := Or.inl (hM_ed e2 he2)
        rw [edgeIncident_iff] at hw2
        have hv2 : e2.1 = v ∨ e2.2 = v := by
          rcases hw2 with h2 | h2
          · right; exact eq_of_adj_leaf hdw hvw (h2 ▸ adj_symm hadj2)
          · left; exact eq_of_adj_leaf hdw hvw (h2 ▸ hadj2)
        rcases he1_vu with h' | h' <;> rw [h'] at hdisj <;> rcases hv2 with h2 | h2
        · exact hdisj.1 h2.symm
        · exact hdisj.2.1 h2.symm
        · exact hdisj.2.2.1 h2.symm
        · exact hdisj.2.2.2 h2.symm
    let H' := H.deleteVertex u hu
    have hvu_ne : v ≠ u := adj_ne hvu
    have hM1_not_u : ∀ e ∈ M1, edgeIncident e u = false ∧ H.adj e.1 e.2 := by
      intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      by_cases h : edgeIncident e0 u = true
      · have hif : repl e0 = (v, w) := by simp [repl, h]
        rw [hif]; exact ⟨by simp [edgeIncident, hvu_ne, huw.symm], hvw⟩
      · have hf : edgeIncident e0 u = false := by cases hc : edgeIncident e0 u; rfl; exact (h hc).elim
        have hif : repl e0 = e0 := by simp [repl, hf]
        rw [hif]; exact ⟨hf, Or.inl (hM_ed e0 he0)⟩
    have hM1_pw : M1.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
      have haux : ∀ L : List (Nat × Nat), (∀ e ∈ L, e ∈ M) →
          L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
          (L.map repl).Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
        intro L; induction L with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons a r ih =>
          intro hsub hp; rw [List.pairwise_cons] at hp; simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) hp.2⟩
          rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
          have hdisj := hp.1 b0 hb0
          have hne_ab : b0 ≠ a := fun e => by subst e; exact hdisj.1 rfl
          have haM := hsub a (List.mem_cons_self ..); have hbM := hsub b0 (List.mem_cons_of_mem _ hb0)
          dsimp only [repl]
          by_cases ha_u : edgeIncident a u = true <;> by_cases hb_u : edgeIncident b0 u = true
          · exfalso
            rw [edgeIncident_iff] at ha_u hb_u
            rcases ha_u with h1 | h1 <;> rcases hb_u with h2 | h2
            · exact hdisj.1 (h1.trans h2.symm)
            · exact hdisj.2.1 (h1.trans h2.symm)
            · exact hdisj.2.2.1 (h1.trans h2.symm)
            · exact hdisj.2.2.2 (h1.trans h2.symm)
          · simp only [ha_u, hb_u, ↓reduceIte]
            have hno := hM_no_w_if_u a haM ha_u b0 hbM hne_ab
            have hnv : b0.1 ≠ v ∧ b0.2 ≠ v := ⟨fun e => hno (Or.inl (by simp [edgeIncident, e])), fun e => hno (Or.inl (by simp [edgeIncident, e]))⟩
            have hnw : b0.1 ≠ w ∧ b0.2 ≠ w := ⟨fun e => hno (Or.inr (by simp [edgeIncident, e])), fun e => hno (Or.inr (by simp [edgeIncident, e]))⟩
            exact ⟨hnv.1.symm, hnv.2.symm, hnw.1.symm, hnw.2.symm⟩
          · simp only [ha_u, hb_u, ↓reduceIte]
            have hno := hM_no_w_if_u b0 hbM hb_u a haM hne_ab.symm
            have hnv : a.1 ≠ v ∧ a.2 ≠ v := ⟨fun e => hno (Or.inl (by simp [edgeIncident, e])), fun e => hno (Or.inl (by simp [edgeIncident, e]))⟩
            have hnw : a.1 ≠ w ∧ a.2 ≠ w := ⟨fun e => hno (Or.inr (by simp [edgeIncident, e])), fun e => hno (Or.inr (by simp [edgeIncident, e]))⟩
            exact ⟨hnv.1, hnw.1, hnv.2, hnw.2⟩
          · simp only [ha_u, hb_u]; exact hdisj
      exact haux M (fun _ h => h) hM_pw
    let M2 := M1.map (fun e => (shiftDownVert u e.1, shiftDownVert u e.2))
    have hM2_adj : ∀ e ∈ M2, H'.adj e.1 e.2 := by
      intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      rcases hM1_not_u e0 he0 with ⟨hnu, hadj0⟩
      have h1ne : e0.1 ≠ u := fun e' => by simp [edgeIncident, e'] at hnu
      have h2ne : e0.2 ≠ u := fun e' => by simp [edgeIncident, e'] at hnu
      have hlt0 := adj_lt hadj0
      apply (deleteVertex_adj_iff hu _ _).mpr
      refine ⟨shiftDownVert_lt hu hlt0.1 h1ne, shiftDownVert_lt hu hlt0.2 h2ne, ?_⟩
      rw [shiftUpVert_shiftDownVert h1ne, shiftUpVert_shiftDownVert h2ne]; exact hadj0
    have hM2_pw : M2.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
      have haux : ∀ L : List (Nat × Nat), (∀ e ∈ L, edgeIncident e u = false) →
          L.Pairwise (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) →
          (L.map (fun e => (shiftDownVert u e.1, shiftDownVert u e.2))).Pairwise
            (fun e1 e2 => e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) := by
        intro L; induction L with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons a r ih =>
          intro hnu hp; rw [List.pairwise_cons] at hp; simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih (fun z hz => hnu z (List.mem_cons_of_mem _ hz)) hp.2⟩
          rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
          have h := hp.1 b0 hb0
          have ha := hnu a (List.mem_cons_self ..); have hb' := hnu b0 (List.mem_cons_of_mem _ hb0)
          have ha1 : a.1 ≠ u := fun e' => by simp [edgeIncident, e'] at ha
          have ha2 : a.2 ≠ u := fun e' => by simp [edgeIncident, e'] at ha
          have hb1 : b0.1 ≠ u := fun e' => by simp [edgeIncident, e'] at hb'
          have hb2 : b0.2 ≠ u := fun e' => by simp [edgeIncident, e'] at hb'
          exact ⟨fun e => h.1 (shiftDown_inj ha1 hb1 e), fun e => h.2.1 (shiftDown_inj ha1 hb2 e),
                 fun e => h.2.2.1 (shiftDown_inj ha2 hb1 e), fun e => h.2.2.2 (shiftDown_inj ha2 hb2 e)⟩
      exact haux M1 (fun e he => (hM1_not_u e he).1) hM1_pw
    rcases exists_matching_of_pairs H' M2 hM2_adj hM2_pw with ⟨M3, hM3, hM3len⟩
    have hle := matching_le_nu hM3
    dsimp only [H'] at hle
    simp only [M2, M1, List.length_map] at hM3len; omega
  omega

/-! ## Section 2: Remaining 5 Hairy-Cycle `Δν` Lemmas -/

/-- Deleting a degree-1 leaf `w` from a hairy-cycle component preserves `IsHairyCycle` on `cyc.map (shiftDownVert w)`! -/
theorem isHairyCycle_deleteLeaf {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {w : Nat} (hw : w < G.n)
    (hw_Vc : w ∈ compVerts G u0) (hw_not_cyc : w ∉ cyc) (hw_deg : G.deg w = 1) :
    let H := G.deleteVertex w hw
    let c0 := shiftDownVert w (cyc[0]'(by have := hh.1; omega))
    IsHairyCycle H (compVerts H c0) (cyc.map (shiftDownVert w)) := by
  intro H c0
  have hm := hh.1
  have hcyc_ne_w : ∀ v ∈ cyc, v ≠ w := fun v hv e => hw_not_cyc (e ▸ hv)
  rcases hh.2.2.2.2.2 w hw_Vc hw_not_cyc with ⟨_, h_hub, hh_cyc, h_adj_w⟩
  have hw_only_hub : ∀ z, G.adj w z → z = h_hub := fun z hz => eq_of_adj_leaf hw_deg h_adj_w (adj_symm hz)
  have hnd_map : (cyc.map (shiftDownVert w)).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ w) → (L.map (shiftDownVert w)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux cyc hh.2.1 hcyc_ne_w
  -- Every `v ∈ compVerts G u0 \ {w}` is reachable from `cyc[0]` in `H = G - w`!
  have hreach_cyc : ∀ i (hi : i < cyc.length), Reachable H c0 (shiftDownVert w (cyc[i]'hi)) := by
    intro i; induction i with
    | zero => intro _; exact reachable_refl (shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) (hcyc_ne_w _ (List.getElem_mem _)))
    | succ i' ih =>
      intro hi
      have hstep : H.adj (shiftDownVert w (cyc[i']'(by omega))) (shiftDownVert w (cyc[i' + 1]'hi)) := by
        apply (deleteVertex_adj_iff hw _ _).mpr
        refine ⟨shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) (hcyc_ne_w _ (List.getElem_mem _)),
                shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) (hcyc_ne_w _ (List.getElem_mem _)), ?_⟩
        rw [shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem _)), shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem _))]
        have h1 := hh.2.2.2.1 i' (by omega)
        simp only [Nat.mod_eq_of_lt hi] at h1; exact h1
      exact reachable_trans (ih (by omega)) (reachable_of_adj hstep)
  have hcomp_iff : ∀ x, x ∈ compVerts H c0 ↔ x < H.n ∧ shiftUpVert w x ∈ compVerts G u0 := by
    intro x; rw [compVerts_mem_iff]; constructor
    · intro hr
      have hx_lt : x < H.n := hr.2.1
      refine ⟨hx_lt, ?_⟩
      -- Lift walk in `H` to walk in `G`!
      rcases hr with ⟨_, _, p, hwalk, hltp, hhp, hlp⟩
      have hrG : Reachable G (cyc[0]'(by omega)) (shiftUpVert w x) := by
        refine ⟨hairy_cyc_lt hh _ (List.getElem_mem _), shiftUpVert_lt hx_lt, p.map (shiftUpVert w), ?_, ?_, ?_, ?_⟩
        · have haux : ∀ q, IsWalk H q → (∀ z ∈ q, z < H.n) → IsWalk G (q.map (shiftUpVert w)) := by
            intro q; induction q with | nil => intro _ _; trivial | cons a r ih =>
              intro hwq hltq; cases r with | nil => trivial | cons b t =>
                exact ⟨((deleteVertex_adj_iff hw a b).mp hwq.1).2.2, ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
          exact haux p hwalk hltp
        · intro z hz; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact shiftUpVert_lt (hltp a ha)
        · cases p with | nil => simp at hhp | cons a _ =>
          simp at hhp ⊢; subst hhp; exact shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem _))
        · rw [List.getLast?_map, hlp]; rfl
      exact (compVerts_mem_iff G u0 _).mpr (reachable_trans ((compVerts_mem_iff G u0 _).mp (hh.2.2.1 _ (List.getElem_mem _))) hrG)
    · rintro ⟨hx_lt, hVc⟩
      let v := shiftUpVert w x
      have hvw : v ≠ w := shiftUpVert_ne w x
      have hsd : shiftDownVert w v = x := shiftDownVert_shiftUpVert w x
      by_cases hvc : v ∈ cyc
      · rcases List.getElem_of_mem hvc with ⟨i, hi, hgi⟩
        rw [← hsd, ← hgi]; exact hreach_cyc i hi
      · rcases hh.2.2.2.2.2 v hVc hvc with ⟨_, c, hc, hcv⟩
        rcases List.getElem_of_mem hc with ⟨i, hi, hgi⟩
        have hadjH : H.adj (shiftDownVert w c) x := by
          apply (deleteVertex_adj_iff hw _ _).mpr
          refine ⟨shiftDownVert_lt hw (hairy_cyc_lt hh c hc) (hcyc_ne_w c hc), hx_lt, ?_⟩
          rw [shiftUpVert_shiftDownVert (hcyc_ne_w c hc)]; exact hcv
        exact reachable_trans (hgi ▸ hreach_cyc i hi) (reachable_of_adj hadjH)
  refine ⟨by simp; omega, hnd_map, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact (hcomp_iff _).mpr ⟨shiftDownVert_lt hw (hairy_cyc_lt hh v hv) (hcyc_ne_w v hv),
      by rw [shiftUpVert_shiftDownVert (hcyc_ne_w v hv)]; exact hh.2.2.1 v hv⟩
  · intro i hi
    have hi' : i < cyc.length := by simpa using hi
    have hi1 : (i + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    simp only [List.length_map, List.getElem_map]
    apply (deleteVertex_adj_iff hw _ _).mpr
    refine ⟨shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem hi')) (hcyc_ne_w _ (List.getElem_mem hi')),
            shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem hi1)) (hcyc_ne_w _ (List.getElem_mem hi1)), ?_⟩
    rw [shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem hi')),
        shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem hi1))]
    exact hh.2.2.2.1 i hi'
  · intro i hi j hj hadj
    have hi' : i < cyc.length := by simpa using hi
    have hj' : j < cyc.length := by simpa using hj
    simp only [List.getElem_map] at hadj
    have hG := ((deleteVertex_adj_iff hw _ _).mp hadj).2.2
    rw [shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem hi')),
        shiftUpVert_shiftDownVert (hcyc_ne_w _ (List.getElem_mem hj'))] at hG
    simpa [List.length_map] using hh.2.2.2.2.1 i hi' j hj' hG
  · intro x hx hnot
    rcases (hcomp_iff x).mp hx with ⟨hx_lt, hv_Vc⟩
    let v := shiftUpVert w x
    have hv_lt : v < G.n := shiftUpVert_lt hx_lt
    have hvw : v ≠ w := shiftUpVert_ne w x
    have hsd : shiftDownVert w v = x := shiftDownVert_shiftUpVert w x
    have hv_not_cyc : v ∉ cyc := fun hm => hnot (hsd ▸ List.mem_map.mpr ⟨v, hm, rfl⟩)
    rcases hh.2.2.2.2.2 v hv_Vc hv_not_cyc with ⟨hd1, c, hc, hcv⟩
    have hna : ¬ G.adj w v := fun hadj => hv_not_cyc ((hw_only_hub v hadj) ▸ hh_cyc)
    have hdeg_H : H.deg x = 1 := by
      have hd := deleteVertex_deg_eq hw hv_lt hvw
      rw [hsd, ite_eq_right_iff.mpr (fun h => (hna h).elim), Nat.add_zero] at hd
      exact hd.trans hd1
    have hadj_H : H.adj (shiftDownVert w c) x := by
      apply (deleteVertex_adj_iff hw _ _).mpr
      refine ⟨shiftDownVert_lt hw (hairy_cyc_lt hh c hc) (hcyc_ne_w c hc), hx_lt, ?_⟩
      rw [shiftUpVert_shiftDownVert (hcyc_ne_w c hc)]; exact hcv
    exact ⟨hdeg_H, shiftDownVert w c, List.mem_map.mpr ⟨c, hc, rfl⟩, hadj_H⟩

/-- **2. Leaf Deletion (`hairy_del_leaf_nu`):**
    Hub `h = cyc[ℓ_L + 1] ∈ S` (`G.deg h = 3`, unique leaf `w`), flanked by gaps `A_L` (length `ℓ_L`)
    and `A_R` (length `ℓ_R`) with hubs `h_L = cyc[0] ∈ S` and `h_R = cyc[(ℓ_L + ℓ_R + 2) % m] ∈ S`
    (`ℓ_L + ℓ_R + 2 ≤ m`, so `h_L ≠ h` and `h_R ≠ h`).
    Then deleting `w` gives `H := G.deleteVertex w hw` with valid `S_w := (S.filter (!G.adj w ·)).map sd`,
    `S_w.length + 1 = S.length`, and:
    **`H.nu + 1 + ℓ_L / 2 + ℓ_R / 2 = G.nu + (ℓ_L + 1 + ℓ_R) / 2`**!
    - Step 3.4 (`ℓ_L = 0 ∧ ℓ_R = 0`): `H.nu + 1 = G.nu` (`Δν = -1`).
    - Step 4 Type 2 (`ℓ_L % 2 = 1 ∨ ℓ_R % 2 = 1`): `H.nu = G.nu` (`Δν = 0`). -/
theorem hairy_del_leaf_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ cyc.length)
    (hL_S : cyc[0]'(by omega) ∈ S)
    (h_S : cyc[ℓL + 1]'(by omega) ∈ S)
    (hR_S : cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL_deg2 : ∀ t (ht : t < ℓL), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hAR_deg2 : ∀ t (ht : t < ℓR), G.deg (cyc[ℓL + 2 + t]'(by omega)) = 2)
    (hh_deg3 : G.deg (cyc[ℓL + 1]'(by omega)) = 3)
    {w : Nat} (hw : w < G.n) (h_adj_w : G.adj (cyc[ℓL + 1]'(by omega)) w) (hw_deg : G.deg w = 1) :
    let H := G.deleteVertex w hw
    let S_w := (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w)
    ValidPinnedSet H S_w ∧
    S_w.length + 1 = S.length ∧
    H.nu + 1 + ℓL / 2 + ℓR / 2 = G.nu + (ℓL + 1 + ℓR) / 2 := by
  intro H S_w
  have hm := hh.1
  let h := cyc[ℓL + 1]'(by omega)
  have hw_not_cyc : w ∉ cyc := fun hm' => by
    rcases List.getElem_of_mem hm' with ⟨k, hk, rfl⟩
    have := (hairy_cyc_neighbors hh hk).2.2.2.1; omega
  have hw_not_S : w ∉ S := fun hm' => by have := (hS.2 w hm').2.1; omega
  have hw_only_h : ∀ z, G.adj w z → z = h := fun z hz => eq_of_adj_leaf hw_deg h_adj_w (adj_symm hz)
  have hS_ne_w : ∀ s ∈ S, s ≠ w := fun s hs e => hw_not_S (e ▸ hs)
  have ⟨hS_w_valid, hS_w_len_eq, _⟩ := validPinnedSet_deleteVertex_unpin hw hS.1 (fun s hs => (hS.2 s hs).1)
    hw_not_S (fun s hs _ => ⟨(hS.2 s hs).2.1, (hS.2 s hs).2.2⟩)
  have hS_w_len : S_w.length + 1 = S.length := by
    have hiff : ∀ v, v ∈ S.filter (fun v => !decide (G.adj w v)) ↔ v ∈ S.erase h := by
      intro v; rw [List.mem_filter, mem_erase_iff_of_nodup S h v hS.1]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun ⟨hv, hna⟩ => ⟨hv, fun e => hna (e ▸ adj_symm h_adj_w)⟩,
             fun ⟨hv, hne⟩ => ⟨hv, fun hadj => hne (hw_only_h v hadj)⟩⟩
    have hlen := nodup_length_eq (nodup_filter _ hS.1) (by
      have haux : ∀ L : List Nat, L.Nodup → (L.erase h).Nodup := by
        intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
          intro hL; rw [List.nodup_cons] at hL; by_cases ha : a = h
          · subst ha; simp [hL.2]
          · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
            exact ⟨fun hm' => hL.1 ((mem_erase_iff_of_nodup r h a hL.2).mp hm').1, ih hL.2⟩
      exact haux S hS.1) hiff
    have her := erase_length_of_mem S h h_S
    have hmap : S_w.length = (S.filter (fun v => !decide (G.adj w v))).length := List.length_map _
    omega
  -- Define `AL`, `AR`, `P := AL ++ [h] ++ AR`, and `Vrest` (all other vertices of `V_rem(G, S)`)!
  let AL := (cyc.drop 1).take ℓL
  let AR := (cyc.drop (ℓL + 2)).take ℓR
  let P := (cyc.drop 1).take (ℓL + 1 + ℓR)
  have hAL_len : AL.length = ℓL := by simp [AL]; omega
  have hAR_len : AR.length = ℓR := by simp [AR]; omega
  have hP_len : P.length = ℓL + 1 + ℓR := by simp [P]; omega
  have hAL_get : ∀ t (ht : t < ℓL), AL[t]'(by omega) = cyc[t + 1]'(by omega) := fun t ht => by simp [AL]
  have hAR_get : ∀ t (ht : t < ℓR), AR[t]'(by omega) = cyc[ℓL + 2 + t]'(by omega) := fun t ht => by simp [AR]
  have hP_get : ∀ t (ht : t < ℓL + 1 + ℓR), P[t]'(by omega) = cyc[t + 1]'(by omega) := fun t ht => by simp [P]
  have hAL_iff : ∀ v, v ∈ AL ↔ ∃ (t : Nat) (ht : t < ℓL), v = cyc[t + 1]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩; exact ⟨t, by omega, hAL_get t (by omega)⟩
    · rintro ⟨t, ht, rfl⟩; rw [← hAL_get t ht]; exact List.getElem_mem (by omega)
  have hAR_iff : ∀ v, v ∈ AR ↔ ∃ (t : Nat) (ht : t < ℓR), v = cyc[ℓL + 2 + t]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩; exact ⟨t, by omega, hAR_get t (by omega)⟩
    · rintro ⟨t, ht, rfl⟩; rw [← hAR_get t ht]; exact List.getElem_mem (by omega)
  have hP_iff : ∀ v, v ∈ P ↔ ∃ (t : Nat) (ht : t < ℓL + 1 + ℓR), v = cyc[t + 1]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩; exact ⟨t, by omega, hP_get t (by omega)⟩
    · rintro ⟨t, ht, rfl⟩; rw [← hP_get t ht]; exact List.getElem_mem (by omega)
  have hndAL : AL.Nodup := by
    have h1 := List.take_append_drop 1 cyc; have h2 := List.take_append_drop ℓL (cyc.drop 1)
    have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd' := hnd.2.1
    rw [← h2, List.nodup_append] at hnd'; exact hnd'.1
  have hndAR : AR.Nodup := by
    have h1 := List.take_append_drop (ℓL + 2) cyc; have h2 := List.take_append_drop ℓR (cyc.drop (ℓL + 2))
    have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd' := hnd.2.1
    rw [← h2, List.nodup_append] at hnd'; exact hnd'.1
  have hndP : P.Nodup := by
    have h1 := List.take_append_drop 1 cyc; have h2 := List.take_append_drop (ℓL + 1 + ℓR) (cyc.drop 1)
    have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd' := hnd.2.1
    rw [← h2, List.nodup_append] at hnd'; exact hnd'.1
  have hltAL : ∀ v ∈ AL, v < G.n := fun v hv => by rcases (hAL_iff v).mp hv with ⟨t, ht, rfl⟩; exact hairy_cyc_lt hh _ (List.getElem_mem _)
  have hltAR : ∀ v ∈ AR, v < G.n := fun v hv => by rcases (hAR_iff v).mp hv with ⟨t, ht, rfl⟩; exact hairy_cyc_lt hh _ (List.getElem_mem _)
  have hltP : ∀ v ∈ P, v < G.n := fun v hv => by rcases (hP_iff v).mp hv with ⟨t, ht, rfl⟩; exact hairy_cyc_lt hh _ (List.getElem_mem _)
  let AB := AL ++ AR
  have hndAB : AB.Nodup := by
    rw [List.nodup_append]; refine ⟨hndAL, hndAR, fun a ha b hb hab => ?_⟩
    rcases (hAL_iff a).mp ha with ⟨t1, ht1, rfl⟩; rcases (hAR_iff b).mp hb with ⟨t2, ht2, rfl⟩
    have := nodup_getElem_inj hh.2.1 (by omega) (by omega) hab; omega
  have hltAB : ∀ v ∈ AB, v < G.n := fun v hv => by
    rw [List.mem_append] at hv; rcases hv with h1 | h2; exact hltAL v h1; exact hltAR v h2
  let Vrest := (List.range G.n).filter (fun v => !AB.contains v && !S.contains v &&
    !(decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s)))
  have hndR : Vrest.Nodup := nodup_filter _ List.nodup_range
  have hltR : ∀ v ∈ Vrest, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hR_iff : ∀ v, v ∈ Vrest ↔ v < G.n ∧ v ∉ AB ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v) := by
    intro v; simp only [Vrest, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, ⟨hnAB, hnS⟩, hnL⟩
      refine ⟨hv, (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hnAB; cases hnAB),
                  (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hnS; cases hnS), ?_⟩
      rintro ⟨hd1, s, hsS, hsv⟩
      have h1 : decide (G.deg v = 1) = true := decide_eq_true hd1
      have h2 : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff G v s).mpr (adj_symm hsv), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hv, hnAB, hnS, hnL⟩
      refine ⟨hv, ⟨(by cases hc : AB.contains v; rfl; exact (hnAB (List.contains_iff_mem.mp hc)).elim),
                   (by cases hc : S.contains v; rfl; exact (hnS (List.contains_iff_mem.mp hc)).elim)⟩, ?_⟩
      cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩
        exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff G v s).mp hsnb)⟩
  -- Step A: `G.nu = S.length + ℓL / 2 + ℓR / 2 + (G.inducedSubgraph Vrest).nu`!
  have hAB_notS : ∀ v ∈ AB, v ∉ S := fun v hv hmS => by
    rw [List.mem_append] at hv; rcases hv with h1 | h2
    · rcases (hAL_iff v).mp h1 with ⟨t, ht, rfl⟩
      have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr (hS.2 _ hmS).2.2
      have h2 := hAL_deg2 t ht; omega
    · rcases (hAR_iff v).mp h2 with ⟨t, ht, rfl⟩
      have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : ℓL + 2 + t < cyc.length))).mpr (hS.2 _ hmS).2.2
      have h2 := hAR_deg2 t ht; omega
  have hAB_deg2 : ∀ v ∈ AB, G.deg v = 2 := fun v hv => by
    rw [List.mem_append] at hv; rcases hv with h1 | h2
    · rcases (hAL_iff v).mp h1 with ⟨t, ht, rfl⟩; exact hAL_deg2 t ht
    · rcases (hAR_iff v).mp h2 with ⟨t, ht, rfl⟩; exact hAR_deg2 t ht
  have hG_split := nu_split_three hS hndAB hltAB hndR hltR
    (fun v hv hmR => ((hR_iff v).mp hmR).2.1 hv)
    (fun v => by
      constructor
      · rintro (h1 | h2)
        · exact ⟨hltAB v h1, hAB_notS v h1, fun ⟨hd1, _⟩ => by have := hAB_deg2 v h1; omega⟩
        · have hr := (hR_iff v).mp h2; exact ⟨hr.1, hr.2.2.1, hr.2.2.2⟩
      · rintro ⟨hv, hnS, hnL⟩
        by_cases h1 : v ∈ AB
        · exact Or.inl h1
        · exact Or.inr ((hR_iff v).mpr ⟨hv, h1, hnS, hnL⟩))
    (fun a ha b hb hab => by
      have hrb := (hR_iff b).mp hb
      rw [List.mem_append] at ha; rcases ha with haL | haR
      · rcases (hAL_iff a).mp haL with ⟨t, ht, rfl⟩
        rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 b hab with hN | hP | ⟨_, hd1⟩
        · by_cases hlt : t + 1 < ℓL
          · apply hrb.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]
            exact List.mem_append_left _ ((hAL_iff _).mpr ⟨t + 1, hlt, rfl⟩)
          · apply hrb.2.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]
            have heq : cyc[t + 1 + 1]'(by omega) = cyc[ℓL + 1]'(by omega) := by congr 1; omega
            rw [heq]; exact h_S
        · have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
            rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb_eq : b = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
          by_cases ht0 : t = 0
          · subst ht0; exact hrb.2.2.1 (hb_eq ▸ hL_S)
          · exact hrb.2.1 (List.mem_append_left _ (hb_eq ▸ (hAL_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩))
        · have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr ⟨b, (adj_lt hab).2, hab, hd1⟩
          have h2 := hAL_deg2 t ht; omega
      · rcases (hAR_iff a).mp haR with ⟨t, ht, rfl⟩
        rcases (hairy_cyc_neighbors hh (by omega : ℓL + 2 + t < cyc.length)).2.2.2.2 b hab with hN | hP | ⟨_, hd1⟩
        · by_cases hlt : t + 1 < ℓR
          · apply hrb.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : ℓL + 2 + t + 1 < cyc.length)]
            exact List.mem_append_right _ ((hAR_iff _).mpr ⟨t + 1, hlt, by congr 1⟩)
          · apply hrb.2.2.1; rw [hN]
            have hmod : (ℓL + 2 + t + 1) % cyc.length = (ℓL + ℓR + 2) % cyc.length := by congr 1; omega
            simp only [hmod]; exact hR_S
        · have hmod : (ℓL + 2 + t + cyc.length - 1) % cyc.length = ℓL + 1 + t := by
            rw [show ℓL + 2 + t + cyc.length - 1 = (ℓL + 1 + t) + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb_eq : b = cyc[ℓL + 1 + t]'(by omega) := by rw [hP]; simp only [hmod]
          by_cases ht0 : t = 0
          · subst ht0; exact hrb.2.2.1 (hb_eq ▸ h_S)
          · exact hrb.2.1 (List.mem_append_right _ (hb_eq ▸ (hAR_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩))
        · have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : ℓL + 2 + t < cyc.length))).mpr ⟨b, (adj_lt hab).2, hab, hd1⟩
          have h2 := hAR_deg2 t ht; omega)
  -- Compute `(G.inducedSubgraph AB).nu = ℓL / 2 + ℓR / 2` via `nu_induced_split_of_closed`!
  have hAB_nu : (G.inducedSubgraph AB hndAB hltAB).nu = ℓL / 2 + ℓR / 2 := by
    let GAB := G.inducedSubgraph AB hndAB hltAB
    let IL := List.range ℓL
    have hIL_nd : IL.Nodup := List.nodup_range
    have hIL_lt : ∀ i ∈ IL, i < GAB.n := fun i hi => by
      change i < (AL ++ AR).length; rw [List.length_append, hAL_len, hAR_len]; have := List.mem_range.mp hi; omega
    have hIL_closed : ∀ i ∈ IL, ∀ j, GAB.adj i j → j ∈ IL := by
      intro i hi j hij
      have hiL : i < ℓL := List.mem_range.mp hi
      have hj_lt : j < AB.length := (adj_lt hij).2
      have hgi : AB[i]'(by rw [List.length_append, hAL_len]; omega) = cyc[i + 1]'(by omega) := by
        simp only [AB]; rw [List.getElem_append_left (by omega : i < AL.length)]; exact hAL_get i hiL
      have hadjG := (inducedSubgraph_adj (by rw [List.length_append, hAL_len]; omega : i < AB.length) hj_lt).mp hij
      rw [hgi] at hadjG
      apply List.mem_range.mpr
      by_cases hjL : j < ℓL
      · exact hjL
      · exfalso
        have hgj : AB[j]'hj_lt = cyc[ℓL + 2 + (j - ℓL)]'(by rw [List.length_append, hAL_len, hAR_len] at hj_lt; omega) := by
          have : ¬ (j < AL.length) := by omega
          simp [AB, List.getElem_append_right (Nat.not_lt.mp this), hAL_len, AR]
        rw [hgj] at hadjG
        rcases hh.2.2.2.2.1 (i + 1) (by omega) (ℓL + 2 + (j - ℓL)) (by rw [List.length_append, hAL_len, hAR_len] at hj_lt; omega) hadjG with h1 | h2
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · by_cases hlt : ℓL + 2 + (j - ℓL) + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [show ℓL + 2 + (j - ℓL) + 1 = cyc.length by rw [List.length_append, hAL_len, hAR_len] at hj_lt; omega, Nat.mod_self] at h2; omega
    have hsp := nu_induced_split_of_closed hIL_nd hIL_lt hIL_closed
    let IR := (List.range GAB.n).filter (fun i => !IL.contains i)
    have hIR_nd : IR.Nodup := nodup_filter _ List.nodup_range
    have hIR_lt : ∀ i ∈ IR, i < GAB.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hIL_nu : (GAB.inducedSubgraph IL hIL_nd hIL_lt).nu = ℓL / 2 := by
      have h1 : (GAB.inducedSubgraph IL hIL_nd hIL_lt).nu = (G.inducedSubgraph AL hndAL hltAL).nu := by
        apply inducedSubgraph_nu_eq_of_bij (fun i => AL.getD i 0) (fun v => findPosAux AL 0 v)
        · intro i hi; have hiL : i < ℓL := List.mem_range.mp hi
          rw [getD_eq_getElem AL i 0 (by omega)]; exact ⟨List.getElem_mem _, by simpa using findPosAux_get hndAL 0 i (by omega)⟩
        · intro v hv; rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
          have hfp : findPosAux AL 0 (AL[i]'hi) = i := by simpa using findPosAux_get hndAL 0 i hi
          rw [hfp, getD_eq_getElem AL i 0 hi]; exact ⟨List.mem_range.mpr (by omega), rfl⟩
        · intro i1 hi1 i2 hi2
          have h1 : i1 < ℓL := List.mem_range.mp hi1; have h2 : i2 < ℓL := List.mem_range.mp hi2
          rw [getD_eq_getElem AL i1 0 (by omega), getD_eq_getElem AL i2 0 (by omega)]
          have hb1 : i1 < AB.length := by rw [List.length_append, hAL_len]; omega
          have hb2 : i2 < AB.length := by rw [List.length_append, hAL_len]; omega
          rw [inducedSubgraph_adj hb1 hb2]
          simp [AB, List.getElem_append_left (by omega : i1 < AL.length), List.getElem_append_left (by omega : i2 < AL.length)]
      rw [h1, inducedSubgraph_path_nu hndAL hltAL, hAL_len]
      intro k hk; rw [hAL_get k (by omega), hAL_get (k + 1) (by omega)]
      have h2 := hh.2.2.2.1 (k + 1) (by omega); simp only [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < cyc.length)] at h2; exact h2
    have hIR_nu : (GAB.inducedSubgraph IR hIR_nd hIR_lt).nu = ℓR / 2 := by
      have h1 : (GAB.inducedSubgraph IR hIR_nd hIR_lt).nu = (G.inducedSubgraph AR hndAR hltAR).nu := by
        apply inducedSubgraph_nu_eq_of_bij (fun i => AR.getD (i - ℓL) 0) (fun v => ℓL + findPosAux AR 0 v)
        · intro i hi
          rcases List.mem_filter.mp hi with ⟨hiR, hnotL⟩
          have hilt : i < ℓL + ℓR := by simpa [GAB, FinGraph.inducedSubgraph, AB, List.length_append, hAL_len, hAR_len] using List.mem_range.mp hiR
          have hge : ℓL ≤ i := by
            apply Classical.byContradiction; intro hlt
            have hm' : i ∈ IL := List.mem_range.mpr (by omega)
            rw [Bool.not_eq_true'] at hnotL; rw [List.contains_iff_mem.mpr hm'] at hnotL; cases hnotL
          rw [getD_eq_getElem AR (i - ℓL) 0 (by omega)]
          have hfp : findPosAux AR 0 (AR[i - ℓL]'(by omega)) = i - ℓL := by simpa using findPosAux_get hndAR 0 (i - ℓL) (by omega)
          exact ⟨List.getElem_mem _, by rw [hfp]; omega⟩
        · intro v hv; rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
          have hfp : findPosAux AR 0 (AR[k]'hk) = k := by simpa using findPosAux_get hndAR 0 k hk
          rw [hfp, Nat.add_sub_cancel_left, getD_eq_getElem AR k 0 hk]
          refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by change ℓL + k < (AL ++ AR).length; rw [List.length_append, hAL_len, hAR_len]; omega), ?_⟩, rfl⟩
          rw [Bool.not_eq_true']; cases hc : IL.contains (ℓL + k); rfl
          exfalso; have := List.mem_range.mp (List.contains_iff_mem.mp hc); omega
        · intro i1 hi1 i2 hi2
          rcases List.mem_filter.mp hi1 with ⟨hiR1, hnotL1⟩; rcases List.mem_filter.mp hi2 with ⟨hiR2, hnotL2⟩
          have h1lt : i1 < AB.length := List.mem_range.mp hiR1; have h2lt : i2 < AB.length := List.mem_range.mp hiR2
          have h1ge : ℓL ≤ i1 := by
            apply Classical.byContradiction; intro hlt
            rw [Bool.not_eq_true'] at hnotL1; rw [List.contains_iff_mem.mpr (List.mem_range.mpr (by omega : i1 < ℓL))] at hnotL1; cases hnotL1
          have h2ge : ℓL ≤ i2 := by
            apply Classical.byContradiction; intro hlt
            rw [Bool.not_eq_true'] at hnotL2; rw [List.contains_iff_mem.mpr (List.mem_range.mpr (by omega : i2 < ℓL))] at hnotL2; cases hnotL2
          have hk1 : i1 - ℓL < AR.length := by rw [List.length_append, hAL_len, hAR_len] at h1lt; omega
          have hk2 : i2 - ℓL < AR.length := by rw [List.length_append, hAL_len, hAR_len] at h2lt; omega
          rw [getD_eq_getElem AR _ 0 hk1, getD_eq_getElem AR _ 0 hk2, inducedSubgraph_adj h1lt h2lt]
          simp [AB, List.getElem_append_right (by omega : AL.length ≤ i1), List.getElem_append_right (by omega : AL.length ≤ i2), hAL_len]
      rw [h1, inducedSubgraph_path_nu hndAR hltAR, hAR_len]
      intro k hk; rw [hAR_get k (by omega), hAR_get (k + 1) (by omega)]
      have h2 := hh.2.2.2.1 (ℓL + 2 + k) (by omega)
      have hmod : (ℓL + 2 + k + 1) % cyc.length = ℓL + 2 + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have heq : cyc[(ℓL + 2 + k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[ℓL + 2 + (k + 1)]'(by omega) := by simp only [hmod]
      rw [heq] at h2; exact h2
    dsimp only [GAB, IR, hIR_nd, hIR_lt] at hsp hIL_nu hIR_nu; omega
  -- Step B: In `H = G - w` with `S_w`, `P' := P.map sd` and `Vrest' := Vrest.map sd` partition `V_rem(H, S_w)`!
  have hP_ne_w : ∀ v ∈ P, v ≠ w := fun v hv e => by rcases (hP_iff v).mp hv with ⟨t, ht, rfl⟩; exact hw_not_cyc (e ▸ List.getElem_mem _)
  have hR_ne_w : ∀ v ∈ Vrest, v ≠ w := fun v hv e => by
    rw [e] at hv; exact ((hR_iff w).mp hv).2.2.2 ⟨hw_deg, h, h_S, h_adj_w⟩
  have hmap_nd : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ w) → (L.map (shiftDownVert w)).Nodup := by
    intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
      intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
      rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
      exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
  let P' := P.map (shiftDownVert w)
  let Vrest' := Vrest.map (shiftDownVert w)
  have hndP' : P'.Nodup := hmap_nd P hndP hP_ne_w
  have hltP' : ∀ x ∈ P', x < H.n := fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact shiftDownVert_lt hw (hltP v hv) (hP_ne_w v hv)
  have hndR' : Vrest'.Nodup := hmap_nd Vrest hndR hR_ne_w
  have hltR' : ∀ x ∈ Vrest', x < H.n := fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact shiftDownVert_lt hw (hltR v hv) (hR_ne_w v hv)
  have hmem_Sw : ∀ v, v ≠ w → (shiftDownVert w v ∈ S_w ↔ v ∈ S ∧ v ≠ h) := fun v hvw => by
    simp only [S_w, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨a, ⟨haS, hna⟩, heq⟩
      have := shiftDown_inj (hS_ne_w a haS) hvw heq; subst this
      exact ⟨haS, fun e => hna (e ▸ adj_symm h_adj_w)⟩
    · rintro ⟨hvS, hvh⟩; exact ⟨v, ⟨hvS, fun hadj => hvh (hw_only_h v hadj)⟩, rfl⟩
  have hP_deg_H : ∀ v ∈ P, H.deg (shiftDownVert w v) = 2 := by
    intro v hv; rcases (hP_iff v).mp hv with ⟨t, ht, rfl⟩
    have hv_lt := hairy_cyc_lt hh _ (List.getElem_mem (by omega : t + 1 < cyc.length))
    have hd := deleteVertex_deg_eq hw hv_lt (hP_ne_w _ hv)
    by_cases hth : t = ℓL
    · subst hth
      have hadj : G.adj w (cyc[t + 1]'(by omega)) := adj_symm h_adj_w
      simp only [hadj, ite_true] at hd; change H.deg (shiftDownVert w (cyc[t + 1]'(by omega))) + 1 = G.deg (cyc[t + 1]'(by omega)) at hd; omega
    · have hna : ¬ G.adj w (cyc[t + 1]'(by omega)) := fun hadj =>
        hth (by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) (hw_only_h _ hadj); omega)
      rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd
      change H.deg (shiftDownVert w (cyc[t + 1]'(by omega))) = G.deg (cyc[t + 1]'(by omega)) at hd
      by_cases hlt : t < ℓL
      · rw [hd]; exact hAL_deg2 t hlt
      · rw [hd]; have heq : cyc[t + 1]'(by omega) = cyc[ℓL + 2 + (t - ℓL - 1)]'(by omega) := by congr 1; omega
        rw [heq]; exact hAR_deg2 (t - ℓL - 1) (by omega)
  have hR_deg_H : ∀ v ∈ Vrest, H.deg (shiftDownVert w v) = G.deg v := fun v hv => by
    have hv_ne_h : v ≠ h := fun e => ((hR_iff v).mp hv).2.2.1 (e ▸ h_S)
    have hna : ¬ G.adj w v := fun hadj => hv_ne_h (hw_only_h v hadj)
    have hd := deleteVertex_deg_eq hw (hltR v hv) (hR_ne_w v hv)
    rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd; exact hd
  have hP_iff_ABh : ∀ v, v ∈ P ↔ v ∈ AB ∨ v = h := by
    intro v; rw [hP_iff, List.mem_append, hAL_iff, hAR_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h1 : t < ℓL
      · exact Or.inl (Or.inl ⟨t, h1, rfl⟩)
      · by_cases h2 : t = ℓL
        · right; subst h2; rfl
        · exact Or.inl (Or.inr ⟨t - ℓL - 1, by omega, by congr 1; omega⟩)
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨ℓL + 1 + t, by omega, by congr 1; omega⟩
      · exact ⟨ℓL, by omega, rfl⟩
  have hH_split := nu_split_three hS_w_valid hndP' hltP' hndR' hltR'
    (fun x hxP hxR => by
      rcases List.mem_map.mp hxP with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hxR with ⟨b, hb, hba⟩
      have hab := shiftDown_inj (hR_ne_w b hb) (hP_ne_w a ha) hba; subst hab
      rcases (hP_iff_ABh b).mp ha with hAB | rfl
      · exact ((hR_iff b).mp hb).2.1 hAB
      · exact ((hR_iff h).mp hb).2.2.1 h_S)
    (fun x => by
      constructor
      · rintro (hxP | hxR)
        · rcases List.mem_map.mp hxP with ⟨v, hv, rfl⟩
          refine ⟨shiftDownVert_lt hw (hltP v hv) (hP_ne_w v hv), ?_, ?_⟩
          · rw [hmem_Sw v (hP_ne_w v hv)]; rintro ⟨hvS, hvh⟩
            rcases (hP_iff_ABh v).mp hv with hAB | rfl
            · exact hAB_notS v hAB hvS
            · exact hvh rfl
          · rintro ⟨hd1, _⟩; have h2 := hP_deg_H v hv; change H.deg (shiftDownVert w v) = 1 at hd1; omega
        · rcases List.mem_map.mp hxR with ⟨v, hv, rfl⟩
          have hr := (hR_iff v).mp hv
          refine ⟨shiftDownVert_lt hw hr.1 (hR_ne_w v hv), ?_, ?_⟩
          · rw [hmem_Sw v (hR_ne_w v hv)]; rintro ⟨hvS, _⟩; exact hr.2.2.1 hvS
          · rintro ⟨hd1, s', hs', hsv⟩
            have hsd_s := shiftUpVert_ne w s'
            have hs_spec := (hmem_Sw (shiftUpVert w s') hsd_s).mp (by rw [shiftDownVert_shiftUpVert]; exact hs')
            have hadjG := ((deleteVertex_adj_iff hw _ _).mp hsv).2.2
            rw [shiftUpVert_shiftDownVert (hR_ne_w v hv)] at hadjG
            exact hr.2.2.2 ⟨by rw [← hR_deg_H v hv]; exact hd1, shiftUpVert w s', hs_spec.1, hadjG⟩
      · rintro ⟨hx_lt, hnSw, hnL⟩
        let v := shiftUpVert w x
        have hv_lt : v < G.n := shiftUpVert_lt hx_lt
        have hvw : v ≠ w := shiftUpVert_ne w x
        have hsd : shiftDownVert w v = x := shiftDownVert_shiftUpVert w x
        by_cases hvP : v ∈ P
        · exact Or.inl (hsd ▸ List.mem_map.mpr ⟨v, hvP, rfl⟩)
        · right; rw [← hsd]; refine List.mem_map.mpr ⟨v, (hR_iff v).mpr ⟨hv_lt, ?_, ?_, ?_⟩, rfl⟩
          · intro hAB; exact hvP ((hP_iff_ABh v).mpr (Or.inl hAB))
          · intro hvS; by_cases hvh : v = h
            · exact hvP ((hP_iff_ABh v).mpr (Or.inr hvh))
            · exact hnSw (hsd ▸ (hmem_Sw v hvw).mpr ⟨hvS, hvh⟩)
          · rintro ⟨hd1, s, hsS, hsv⟩
            have hsh : s ≠ h := by
              intro e; subst e
              -- `v` has `G.deg v = 1` and `G.adj h v`, `v ≠ w`: contradicts `G.deg h = 3` (2 cycle neighbors + `w`)!
              rcases hairy_cyc_neighbors hh (by omega : ℓL + 1 < cyc.length) with ⟨hneNP, hadjN, hadjP, _, _⟩
              let vN := cyc[(ℓL + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
              let vP := cyc[(ℓL + 1 + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
              have hv_not_cyc : v ∉ cyc := fun hm' => by
                rcases List.getElem_of_mem hm' with ⟨k, hk, hvk⟩; have h2 := (hairy_cyc_neighbors hh hk).2.2.2.1; rw [hvk] at h2; omega
              have hvN : v ≠ vN := fun e => hv_not_cyc (e ▸ List.getElem_mem _)
              have hvP : v ≠ vP := fun e => hv_not_cyc (e ▸ List.getElem_mem _)
              have hwN : w ≠ vN := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
              have hwP : w ≠ vP := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
              have hneNP' : vN ≠ vP := hneNP
              have hsub : ∀ z ∈ [v, w, vN, vP], z ∈ G.neighbors h := fun z hz => by
                simp at hz; rcases hz with rfl | rfl | rfl | rfl
                exact (mem_neighbors_iff G _ _).mpr hsv
                exact (mem_neighbors_iff G _ _).mpr h_adj_w
                exact (mem_neighbors_iff G _ _).mpr hadjN
                exact (mem_neighbors_iff G _ _).mpr hadjP
              have hle := nodup_length_le_of_subset (by simp [hvw, hvN, hvP, hwN, hwP, hneNP']) hsub
              rw [← deg_eq_neighbors_length] at hle; simp at hle; have hh3 : G.deg h = 3 := hh_deg3; omega
            have hna_wv : ¬ G.adj w v := fun hadj => by have heq := hw_only_h v hadj; rw [heq] at hd1; have hh3 : G.deg h = 3 := hh_deg3; omega
            have hdH : H.deg x = 1 := by
              have hd := deleteVertex_deg_eq hw hv_lt hvw
              rw [hsd, ite_eq_right_iff.mpr (fun h' => (hna_wv h').elim), Nat.add_zero] at hd; exact hd.trans hd1
            apply hnL; refine ⟨hdH, shiftDownVert w s, (hmem_Sw s (hS_ne_w s hsS)).mpr ⟨hsS, hsh⟩, ?_⟩
            apply (deleteVertex_adj_iff hw _ _).mpr
            refine ⟨shiftDownVert_lt hw (hS.2 s hsS).1 (hS_ne_w s hsS), hx_lt, ?_⟩
            rw [shiftUpVert_shiftDownVert (hS_ne_w s hsS)]; exact hsv)
    (fun a' ha' b' hb' hab => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      have hadjG := ((deleteVertex_adj_iff hw _ _).mp hab).2.2
      rw [shiftUpVert_shiftDownVert (hP_ne_w a ha), shiftUpVert_shiftDownVert (hR_ne_w b hb)] at hadjG
      have hrb := (hR_iff b).mp hb
      rcases (hP_iff a).mp ha with ⟨t, ht, rfl⟩
      rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 b hadjG with hN | hP | ⟨_, hd1⟩
      · by_cases hlt : t + 1 < ℓL + 1 + ℓR
        · have hbP : b ∈ P := by
            rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]
            exact (hP_iff _).mpr ⟨t + 1, hlt, rfl⟩
          rcases (hP_iff_ABh b).mp hbP with hAB | rfl; exact hrb.2.1 hAB; exact hrb.2.2.1 h_S
        · apply hrb.2.2.1; rw [hN]
          have hmod : (t + 1 + 1) % cyc.length = (ℓL + ℓR + 2) % cyc.length := by congr 1; omega
          simp only [hmod]; exact hR_S
      · have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
          rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb_eq : b = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
        by_cases ht0 : t = 0
        · subst ht0; exact hrb.2.2.1 (hb_eq ▸ hL_S)
        · have hbP : b ∈ P := hb_eq ▸ (hP_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩
          rcases (hP_iff_ABh b).mp hbP with hAB | rfl; exact hrb.2.1 hAB; exact hrb.2.2.1 h_S
      · -- `b` is a degree-1 leaf of `cyc[t + 1]`: since `b ∈ Vrest`, `cyc[t + 1] ∉ S`, so `t ≠ ℓL`, contradicting `deg = 2`!
        by_cases hth : t = ℓL
        · subst hth; exact hrb.2.2.2 ⟨hd1, h, h_S, hadjG⟩
        · have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr ⟨b, (adj_lt hadjG).2, hadjG, hd1⟩
          by_cases hlt : t < ℓL
          · have := hAL_deg2 t hlt; omega
          · have heq : cyc[t + 1]'(by omega) = cyc[ℓL + 2 + (t - ℓL - 1)]'(by omega) := by congr 1; omega
            have := hAR_deg2 (t - ℓL - 1) (by omega); rw [← heq] at this; omega)
  have hP'_nu : (H.inducedSubgraph P' hndP' hltP').nu = (ℓL + 1 + ℓR) / 2 := by
    have hlen : P'.length = ℓL + 1 + ℓR := by simp [P', hP_len]
    rw [inducedSubgraph_path_nu hndP' hltP', hlen]
    intro k hk
    have hkP : k + 1 < P.length := by simp [P'] at hk; exact hk
    have hg1 : P'[k]'(by omega) = shiftDownVert w (cyc[k + 1]'(by omega)) := by simp [P', P]
    have hg2 : P'[k + 1]'hk = shiftDownVert w (cyc[k + 2]'(by omega)) := by
      simp only [P', List.getElem_map, P, List.getElem_take, List.getElem_drop]; congr 2; omega
    rw [hg1, hg2]
    apply (deleteVertex_adj_iff hw _ _).mpr
    refine ⟨shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) (fun e => hw_not_cyc (e ▸ List.getElem_mem _)),
            shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) (fun e => hw_not_cyc (e ▸ List.getElem_mem _)), ?_⟩
    have h1ne : cyc[k + 1]'(by omega) ≠ w := fun e => hw_not_cyc (e ▸ List.getElem_mem (by omega : k + 1 < cyc.length))
    have h2ne : cyc[k + 2]'(by omega) ≠ w := fun e => hw_not_cyc (e ▸ List.getElem_mem (by omega : k + 2 < cyc.length))
    rw [shiftUpVert_shiftDownVert h1ne, shiftUpVert_shiftDownVert h2ne]
    have h1 := hh.2.2.2.1 (k + 1) (by omega); simp only [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < cyc.length)] at h1; exact h1
  have hR_nu : (G.inducedSubgraph Vrest hndR hltR).nu = (H.inducedSubgraph Vrest' hndR' hltR').nu := by
    apply inducedSubgraph_nu_eq_of_map (shiftDownVert w) rfl
    intro a ha b hb
    rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert (hR_ne_w a ha), shiftUpVert_shiftDownVert (hR_ne_w b hb)]
    exact ⟨fun h' => ⟨shiftDownVert_lt hw (hltR a ha) (hR_ne_w a ha), shiftDownVert_lt hw (hltR b hb) (hR_ne_w b hb), h'⟩, fun h' => h'.2.2⟩
  have h1 : G.nu = S.length + (ℓL / 2 + ℓR / 2) + (G.inducedSubgraph Vrest hndR hltR).nu := by
    rw [← hAB_nu]; exact hG_split
  have h2 : H.nu = S_w.length + (ℓL + 1 + ℓR) / 2 + (H.inducedSubgraph Vrest' hndR' hltR').nu := by
    rw [← hP'_nu]; exact hH_split
  exact ⟨hS_w_valid, hS_w_len, by change H.nu + 1 + ℓL / 2 + ℓR / 2 = G.nu + (ℓL + 1 + ℓR) / 2; rw [h1, h2, ← hR_nu]; omega⟩

/-- **3. Gap Vertex Deletion (`hairy_del_gap_vertex_nu`):**
    Deleting `u = cyc[s]` (`1 ≤ s ≤ ℓ`) from a gap `A` of length `ℓ` (`ℓ + 1 ≤ m`, `cyc[0] ∈ S`,
    `cyc[(ℓ + 1) % m] ∈ S`, every `v ∈ A` has `G.deg v = 2`) gives:
    **`(G.deleteVertex u hu).nu + ℓ / 2 = G.nu + (s - 1) / 2 + (ℓ - s) / 2`**!
    (For odd `ℓ`: `s` odd → `Δν = 0`, `s` even → `Δν = -1`!) -/
theorem hairy_del_gap_vertex_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓ s : Nat} (hℓ_lt : ℓ + 1 ≤ cyc.length) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ)
    (h0_S : cyc[0]'(by omega) ∈ S)
    (hR_S : cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hgap_deg2 : ∀ t (ht : t < ℓ), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hu : cyc[s]'(by omega) < G.n) :
    (G.deleteVertex (cyc[s]'(by omega)) hu).nu + ℓ / 2 = G.nu + (s - 1) / 2 + (ℓ - s) / 2 := by
  have hm := hh.1
  let u := cyc[s]'(by omega)
  let H := G.deleteVertex u hu
  have hu_deg2 : G.deg u = 2 := by
    have := hgap_deg2 (s - 1) (by omega)
    have heq : cyc[s - 1 + 1]'(by omega) = u := by dsimp only [u]; congr 1; omega
    rwa [heq] at this
  have hsp := hairy_gap_split_nu hh hS hℓ_lt h0_S hR_S hgap_deg2
  let A := (cyc.drop 1).take ℓ
  let Vrest := (List.range G.n).filter (fun v => !A.contains v && !S.contains v &&
    !(decide (G.deg v = 1) && (G.neighbors v).any (fun s' => S.contains s')))
  have hndR : Vrest.Nodup := nodup_filter _ List.nodup_range
  have hltR : ∀ v ∈ Vrest, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hG_nu : G.nu = S.length + ℓ / 2 + (G.inducedSubgraph Vrest hndR hltR).nu := hsp.1
  have hA_iff := hsp.2.1
  have hR_iff := hsp.2.2
  have hu_not_S : u ∉ S := fun hmS => by
    have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : s < cyc.length))).mpr (hS.2 u hmS).2.2
    have hd2 : G.deg u = 2 := hu_deg2; dsimp only [u] at hd2; omega
  have hS_ne_u : ∀ x ∈ S, x ≠ u := fun x hx e => hu_not_S (e ▸ hx)
  -- `S_map := S.map (shiftDownVert u)` is STILL a `ValidPinnedSet H S_map`!
  let S_map := S.map (shiftDownVert u)
  have hmap_nd : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ u) → (L.map (shiftDownVert u)).Nodup := by
    intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
      intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
      rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
      exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
  have hu_not_adj_leaf : ∀ w, G.deg w = 1 → ¬ G.adj u w := fun w hd1 hadj => by
    have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : s < cyc.length))).mpr ⟨w, (adj_lt hadj).2, hadj, hd1⟩
    have hd2 : G.deg u = 2 := hu_deg2; dsimp only [u] at hd2; omega
  have hS_map_valid : ValidPinnedSet H S_map := by
    refine ⟨hmap_nd S hS.1 hS_ne_u, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨v, hvS, rfl⟩
    rcases hS.2 v hvS with ⟨hv_lt, hv_deg, w, hw_lt, hvw, hw_deg⟩
    have hwu : w ≠ u := fun e => by subst e; omega
    have hna_w : ¬ G.adj u w := hu_not_adj_leaf w hw_deg
    have hdw_H : H.deg (shiftDownVert u w) = 1 := by
      have hd := deleteVertex_deg_eq hu hw_lt hwu
      rw [ite_eq_right_iff.mpr (fun h' => (hna_w h').elim), Nat.add_zero] at hd; exact hd.trans hw_deg
    have hdv_H : 2 ≤ H.deg (shiftDownVert u v) := by
      have hd := deleteVertex_deg_eq hu hv_lt (hS_ne_u v hvS)
      by_cases hadj : G.adj u v
      · have hadj' : G.adj (cyc[s]'(by omega)) v := hadj
        simp only [hadj', ite_true] at hd
        rcases (hairy_cyc_neighbors hh (by omega : s < cyc.length)).2.2.2.2 v hadj with hN | hP | ⟨_, hd1⟩
        · have hv_cyc : v ∈ cyc := by rw [hN]; exact List.getElem_mem _
          have h3 := (hairy_isHub_iff hh hv_cyc).mpr ⟨w, hw_lt, hvw, hw_deg⟩
          change H.deg (shiftDownVert u v) + 1 = G.deg v at hd; omega
        · have hv_cyc : v ∈ cyc := by rw [hP]; exact List.getElem_mem _
          have h3 := (hairy_isHub_iff hh hv_cyc).mpr ⟨w, hw_lt, hvw, hw_deg⟩
          change H.deg (shiftDownVert u v) + 1 = G.deg v at hd; omega
        · omega
      · rw [ite_eq_right_iff.mpr (fun h' => (hadj h').elim), Nat.add_zero] at hd
        change H.deg (shiftDownVert u v) = G.deg v at hd; omega
    have hadj_H : H.adj (shiftDownVert u v) (shiftDownVert u w) := by
      apply (deleteVertex_adj_iff hu _ _).mpr
      refine ⟨shiftDownVert_lt hu hv_lt (hS_ne_u v hvS), shiftDownVert_lt hu hw_lt hwu, ?_⟩
      rw [shiftUpVert_shiftDownVert (hS_ne_u v hvS), shiftUpVert_shiftDownVert hwu]; exact hvw
    exact ⟨shiftDownVert_lt hu hv_lt (hS_ne_u v hvS), hdv_H, shiftDownVert u w, shiftDownVert_lt hu hw_lt hwu, hadj_H, hdw_H⟩
  -- Define left subgap `AL := if 2 ≤ s - 1 then (cyc.drop 1).take (s - 1) else []`
  -- and right subgap `AR := if 2 ≤ ℓ - s then (cyc.drop (s + 1)).take (ℓ - s) else []`!
  let AL0 := (cyc.drop 1).take (s - 1)
  let AR0 := (cyc.drop (s + 1)).take (ℓ - s)
  let AL := if 2 ≤ s - 1 then AL0 else []
  let AR := if 2 ≤ ℓ - s then AR0 else []
  let AB := AL ++ AR
  have hAL0_iff : ∀ v, v ∈ AL0 ↔ ∃ (t : Nat) (ht : t < s - 1), v = cyc[t + 1]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩
      have ht' : t < s - 1 := by simp [AL0] at ht; omega
      exact ⟨t, ht', by simp [AL0]⟩
    · rintro ⟨t, ht, rfl⟩
      have hget : AL0[t]'(by simp [AL0]; omega) = cyc[t + 1]'(by omega) := by simp [AL0]
      rw [← hget]; exact List.getElem_mem _
  have hAR0_iff : ∀ v, v ∈ AR0 ↔ ∃ (t : Nat) (ht : t < ℓ - s), v = cyc[s + 1 + t]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩
      have ht' : t < ℓ - s := by simp [AR0] at ht; omega
      exact ⟨t, ht', by simp [AR0]⟩
    · rintro ⟨t, ht, rfl⟩
      have hget : AR0[t]'(by simp [AR0]; omega) = cyc[s + 1 + t]'(by omega) := by simp [AR0]
      rw [← hget]; exact List.getElem_mem _
  have hAB_sub_A : ∀ v ∈ AB, v ∈ A ∧ v ≠ u := by
    intro v hv; rw [List.mem_append] at hv; rcases hv with h1 | h2
    · dsimp only [AL] at h1; split at h1
      · rcases (hAL0_iff v).mp h1 with ⟨t, ht, rfl⟩
        exact ⟨(hA_iff _).mpr ⟨t, by omega, rfl⟩, fun e => by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) e; omega⟩
      · simp at h1
    · dsimp only [AR] at h2; split at h2
      · rcases (hAR0_iff v).mp h2 with ⟨t, ht, rfl⟩
        exact ⟨(hA_iff _).mpr ⟨s + t, by omega, by congr 1; omega⟩, fun e => by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) e; omega⟩
      · simp at h2
  have hndAL : AL.Nodup := by
    dsimp only [AL]; split
    · have h1 := List.take_append_drop 1 cyc; have h2 := List.take_append_drop (s - 1) (cyc.drop 1)
      have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd' := hnd.2.1
      rw [← h2, List.nodup_append] at hnd'; exact hnd'.1
    · exact List.nodup_nil
  have hndAR : AR.Nodup := by
    dsimp only [AR]; split
    · have h1 := List.take_append_drop (s + 1) cyc; have h2 := List.take_append_drop (ℓ - s) (cyc.drop (s + 1))
      have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd' := hnd.2.1
      rw [← h2, List.nodup_append] at hnd'; exact hnd'.1
    · exact List.nodup_nil
  have hndAB : AB.Nodup := by
    rw [List.nodup_append]; refine ⟨hndAL, hndAR, fun a ha b hb hab => ?_⟩
    dsimp only [AL] at ha; dsimp only [AR] at hb
    split at ha
    · split at hb
      · rcases (hAL0_iff a).mp ha with ⟨t1, ht1, rfl⟩; rcases (hAR0_iff b).mp hb with ⟨t2, ht2, rfl⟩
        have := nodup_getElem_inj hh.2.1 (by omega) (by omega) hab; omega
      · simp at hb
    · simp at ha
  have hR_ne_u : ∀ v ∈ Vrest, v ≠ u := fun v hv e =>
    ((hR_iff v).mp hv).2.1 (e ▸ (hA_iff u).mpr ⟨s - 1, by omega, by dsimp only [u]; congr 1; omega⟩)
  have hR_not_adj_u : ∀ v ∈ Vrest, ¬ G.adj u v := fun v hv hadj => by
    have hrv := (hR_iff v).mp hv
    rcases (hairy_cyc_neighbors hh (by omega : s < cyc.length)).2.2.2.2 v hadj with hN | hP | ⟨_, hd1⟩
    · by_cases hlt : s < ℓ
      · apply hrv.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : s + 1 < cyc.length)]
        exact (hA_iff _).mpr ⟨s, hlt, rfl⟩
      · apply hrv.2.2.1; rw [hN]
        have hmod : (s + 1) % cyc.length = (ℓ + 1) % cyc.length := by congr 1; omega
        simp only [hmod]; exact hR_S
    · have hmod : (s + cyc.length - 1) % cyc.length = s - 1 := by
        rw [show s + cyc.length - 1 = (s - 1) + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hv_eq : v = cyc[s - 1]'(by omega) := by rw [hP]; simp only [hmod]
      by_cases hs' : s = 1
      · subst hs'; exact hrv.2.2.1 (hv_eq ▸ h0_S)
      · exact hrv.2.1 (hv_eq ▸ (hA_iff _).mpr ⟨s - 2, by omega, by congr 1; omega⟩)
    · exact hu_not_adj_leaf v hd1 hadj
  have hR_deg_H : ∀ v ∈ Vrest, H.deg (shiftDownVert u v) = G.deg v := fun v hv => by
    have hd := deleteVertex_deg_eq hu (hltR v hv) (hR_ne_u v hv)
    rw [ite_eq_right_iff.mpr (fun h' => (hR_not_adj_u v hv h').elim), Nat.add_zero] at hd; exact hd
  let AB' := AB.map (shiftDownVert u)
  let Vrest' := Vrest.map (shiftDownVert u)
  have hndAB' : AB'.Nodup := hmap_nd AB hndAB (fun v hv => (hAB_sub_A v hv).2)
  have hltAB' : ∀ x ∈ AB', x < H.n := fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    rcases (hA_iff v).mp (hAB_sub_A v hv).1 with ⟨t, ht, rfl⟩
    exact shiftDownVert_lt hu (hairy_cyc_lt hh _ (List.getElem_mem _)) (hAB_sub_A _ hv).2
  have hndR' : Vrest'.Nodup := hmap_nd Vrest hndR hR_ne_u
  have hltR' : ∀ x ∈ Vrest', x < H.n := fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact shiftDownVert_lt hu (hltR v hv) (hR_ne_u v hv)
  have hmem_Smap : ∀ v, v ≠ u → (shiftDownVert u v ∈ S_map ↔ v ∈ S) := fun v hvu => by
    simp only [S_map, List.mem_map]; constructor
    · rintro ⟨a, ha, heq⟩; rw [← shiftDown_inj (hS_ne_u a ha) hvu heq]; exact ha
    · intro hv; exact ⟨v, hv, rfl⟩
  -- Characterize which `v ∈ A \ {u}` are NOT degree-1 leaves of `S_map` in `H`!
  have hA_leaf_H : ∀ t (ht : t < ℓ), t + 1 ≠ s →
      ((H.deg (shiftDownVert u (cyc[t + 1]'(by omega))) = 1 ∧ ∃ s' ∈ S_map, H.adj s' (shiftDownVert u (cyc[t + 1]'(by omega)))) ↔
       (t = 0 ∧ s = 2) ∨ (t + 1 = ℓ ∧ s + 1 = ℓ)) := by
    intro t ht hts
    let v := cyc[t + 1]'(by omega)
    have hv_lt : v < G.n := hairy_cyc_lt hh _ (List.getElem_mem _)
    have hvu : v ≠ u := fun e => hts (nodup_getElem_inj hh.2.1 (by omega) (by omega) e)
    have hv_deg2 : G.deg v = 2 := hgap_deg2 t ht
    have huv_iff : G.adj u v ↔ t + 2 = s ∨ t = s := by
      constructor
      · intro hadj
        rcases hh.2.2.2.2.1 s (by omega) (t + 1) (by omega) hadj with h1 | h2
        · by_cases hs_lt : s + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hs_lt] at h1; omega
          · rw [show s + 1 = cyc.length by omega, Nat.mod_self] at h1; omega
        · by_cases hlt : t + 2 < cyc.length
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [show t + 1 + 1 = cyc.length by omega, Nat.mod_self] at h2; omega
      · rintro (h1 | h2)
        · have h := hh.2.2.2.1 (t + 1) (by omega)
          have hmod : (t + 1 + 1) % cyc.length = s := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heq : cyc[(t + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = u := by dsimp only [u]; simp only [hmod]
          rw [heq] at h; exact adj_symm h
        · have h := hh.2.2.2.1 s (by omega)
          have hmod : (s + 1) % cyc.length = t + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heq : cyc[(s + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = v := by dsimp only [v]; simp only [hmod]
          rw [heq] at h; exact h
    constructor
    · rintro ⟨hd1, s', hs', hsv⟩
      have hsu : shiftUpVert u s' ≠ u := shiftUpVert_ne u s'
      have hsS : shiftUpVert u s' ∈ S := (hmem_Smap _ hsu).mp (by rw [shiftDownVert_shiftUpVert]; exact hs')
      have hadjG := ((deleteVertex_adj_iff hu _ _).mp hsv).2.2
      rw [shiftUpVert_shiftDownVert hvu] at hadjG
      have huv : G.adj u v := by
        apply Classical.byContradiction; intro hna
        have hna' : ¬ G.adj (cyc[s]'(by omega)) (cyc[t + 1]'(by omega)) := hna
        have hd := deleteVertex_deg_eq hu hv_lt hvu
        rw [ite_eq_right_iff.mpr (fun h' => (hna' h').elim), Nat.add_zero] at hd
        change H.deg (shiftDownVert u (cyc[t + 1]'(by omega))) = G.deg (cyc[t + 1]'(by omega)) at hd
        rw [hd] at hd1; exact by have := hgap_deg2 t ht; omega
      have hts_adj := huv_iff.mp huv
      rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 (shiftUpVert u s') (adj_symm hadjG) with hN | hP | ⟨_, hsd1⟩
      · have htl : t + 1 = ℓ := by
          apply Classical.byContradiction; intro hne
          have hmod : (t + 1 + 1) % cyc.length = t + 1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hseq : shiftUpVert u s' = cyc[t + 1 + 1]'(by omega) := by rw [hN]; simp only [hmod]
          have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 + 1 < cyc.length))).mpr (hseq ▸ (hS.2 _ hsS).2.2)
          have h2 := hgap_deg2 (t + 1) (by omega); omega
        exact Or.inr ⟨htl, by omega⟩
      · have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
          rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hseq : shiftUpVert u s' = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
        have ht0 : t = 0 := by
          apply Classical.byContradiction; intro hne
          have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t < cyc.length))).mpr (hseq ▸ (hS.2 _ hsS).2.2)
          have h2 := hgap_deg2 (t - 1) (by omega)
          have heq : cyc[t - 1 + 1]'(by omega) = cyc[t]'(by omega) := by congr 1; omega
          rw [heq] at h2; omega
        exact Or.inl ⟨ht0, by omega⟩
      · have := (hS.2 _ hsS).2.1; omega
    · rintro (⟨ht0, hs2⟩ | ⟨htl, hsl⟩)
      · have huv : G.adj (cyc[s]'(by omega)) v := huv_iff.mpr (Or.inl (by omega))
        have hd1 : H.deg (shiftDownVert u v) = 1 := by
          have hd := deleteVertex_deg_eq hu hv_lt hvu; simp only [huv, ite_true] at hd
          change H.deg (shiftDownVert u v) + 1 = G.deg v at hd; omega
        refine ⟨hd1, shiftDownVert u (cyc[0]'(by omega)), (hmem_Smap _ (hS_ne_u _ h0_S)).mpr h0_S, ?_⟩
        apply (deleteVertex_adj_iff hu _ _).mpr
        refine ⟨shiftDownVert_lt hu (hairy_cyc_lt hh _ (List.getElem_mem _)) (hS_ne_u _ h0_S), shiftDownVert_lt hu hv_lt hvu, ?_⟩
        rw [shiftUpVert_shiftDownVert (hS_ne_u _ h0_S), shiftUpVert_shiftDownVert hvu]
        have h1 := hh.2.2.2.1 0 (by omega); simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < cyc.length)] at h1
        have hv_eq : cyc[0 + 1]'(by omega) = cyc[t + 1]'(by omega) := by congr 1; omega
        rwa [hv_eq] at h1
      · have huv : G.adj (cyc[s]'(by omega)) v := huv_iff.mpr (Or.inr (by omega))
        have hd1 : H.deg (shiftDownVert u v) = 1 := by
          have hd := deleteVertex_deg_eq hu hv_lt hvu; simp only [huv, ite_true] at hd
          change H.deg (shiftDownVert u v) + 1 = G.deg v at hd; omega
        refine ⟨hd1, shiftDownVert u (cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega))), (hmem_Smap _ (hS_ne_u _ hR_S)).mpr hR_S, ?_⟩
        apply (deleteVertex_adj_iff hu _ _).mpr
        refine ⟨shiftDownVert_lt hu (hairy_cyc_lt hh _ (List.getElem_mem _)) (hS_ne_u _ hR_S), shiftDownVert_lt hu hv_lt hvu, ?_⟩
        rw [shiftUpVert_shiftDownVert (hS_ne_u _ hR_S), shiftUpVert_shiftDownVert hvu]
        have h1 := hh.2.2.2.1 (t + 1) (by omega)
        have hmod : (t + 1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by congr 1; omega
        have heq : cyc[(t + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by simp only [hmod]
        rw [heq] at h1; exact adj_symm h1
  have hH_split := nu_split_three hS_map_valid hndAB' hltAB' hndR' hltR'
    (fun x hx1 hx2 => by
      rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hx2 with ⟨b, hb, hba⟩
      have hab := shiftDown_inj (hR_ne_u b hb) (hAB_sub_A a ha).2 hba; subst hab
      exact ((hR_iff b).mp hb).2.1 (hAB_sub_A b ha).1)
    (fun x => by
      constructor
      · rintro (h1 | h2)
        · rcases List.mem_map.mp h1 with ⟨v, hv, rfl⟩
          have hvA := hAB_sub_A v hv
          rcases (hA_iff v).mp hvA.1 with ⟨t, ht, rfl⟩
          have hts : t + 1 ≠ s := fun e => hvA.2 (by dsimp only [u]; congr 1)
          refine ⟨shiftDownVert_lt hu (hairy_cyc_lt hh _ (List.getElem_mem _)) hvA.2, ?_, ?_⟩
          · rw [hmem_Smap _ hvA.2]; intro hmS
            have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr (hS.2 _ hmS).2.2
            have h2 := hgap_deg2 t ht; omega
          · rw [hA_leaf_H t ht hts]
            rw [List.mem_append] at hv; rcases hv with hL | hR
            · dsimp only [AL] at hL; split at hL
              · rcases (hAL0_iff _).mp hL with ⟨t', ht', heq⟩
                have := nodup_getElem_inj hh.2.1 (by omega) (by omega) heq; omega
              · simp at hL
            · dsimp only [AR] at hR; split at hR
              · rcases (hAR0_iff _).mp hR with ⟨t', ht', heq⟩
                have := nodup_getElem_inj hh.2.1 (by omega) (by omega) heq; omega
              · simp at hR
        · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
          have hrv := (hR_iff v).mp hv
          refine ⟨shiftDownVert_lt hu hrv.1 (hR_ne_u v hv), by rw [hmem_Smap v (hR_ne_u v hv)]; exact hrv.2.2.1, ?_⟩
          rintro ⟨hd1, s', hs', hsv⟩
          have hsu := shiftUpVert_ne u s'
          have hsS := (hmem_Smap _ hsu).mp (by rw [shiftDownVert_shiftUpVert]; exact hs')
          have hadjG := ((deleteVertex_adj_iff hu _ _).mp hsv).2.2
          rw [shiftUpVert_shiftDownVert (hR_ne_u v hv)] at hadjG
          exact hrv.2.2.2 ⟨by rw [← hR_deg_H v hv]; exact hd1, shiftUpVert u s', hsS, hadjG⟩
      · rintro ⟨hx_lt, hnS, hnL⟩
        let v := shiftUpVert u x
        have hv_lt : v < G.n := shiftUpVert_lt hx_lt
        have hvu : v ≠ u := shiftUpVert_ne u x
        have hsd : shiftDownVert u v = x := shiftDownVert_shiftUpVert u x
        by_cases hvA : v ∈ A
        · left; rw [← hsd]; refine List.mem_map.mpr ⟨v, ?_, rfl⟩
          rcases (hA_iff v).mp hvA with ⟨t, ht, hv_eq⟩
          have hts : t + 1 ≠ s := fun e => hvu (by rw [hv_eq]; dsimp only [u]; congr 1)
          have hnot_case : ¬ ((t = 0 ∧ s = 2) ∨ (t + 1 = ℓ ∧ s + 1 = ℓ)) := by
            rw [← hA_leaf_H t ht hts, ← hv_eq, hsd]; exact hnL
          rw [hv_eq]
          by_cases hlt : t + 1 < s
          · apply List.mem_append_left; dsimp only [AL]; rw [ite_eq_left_iff.mpr (fun h' => by omega)]
            exact (hAL0_iff _).mpr ⟨t, by omega, rfl⟩
          · apply List.mem_append_right; dsimp only [AR]; rw [ite_eq_left_iff.mpr (fun h' => by omega)]
            exact (hAR0_iff _).mpr ⟨t - s, by omega, by congr 1; omega⟩
        · right; rw [← hsd]; refine List.mem_map.mpr ⟨v, (hR_iff v).mpr ⟨hv_lt, hvA, ?_, ?_⟩, rfl⟩
          · intro hvS; exact hnS (hsd ▸ (hmem_Smap v hvu).mpr hvS)
          · rintro ⟨hd1, s0, hs0, hsv⟩
            have hna := hu_not_adj_leaf v hd1
            have hdH : H.deg x = 1 := by
              have hd := deleteVertex_deg_eq hu hv_lt hvu
              rw [hsd, ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd; exact hd.trans hd1
            apply hnL; refine ⟨hdH, shiftDownVert u s0, (hmem_Smap s0 (hS_ne_u s0 hs0)).mpr hs0, ?_⟩
            apply (deleteVertex_adj_iff hu _ _).mpr
            refine ⟨shiftDownVert_lt hu (hS.2 s0 hs0).1 (hS_ne_u s0 hs0), hx_lt, ?_⟩
            rw [shiftUpVert_shiftDownVert (hS_ne_u s0 hs0)]; exact hsv)
    (fun a' ha' b' hb' hab => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      have hadjG := ((deleteVertex_adj_iff hu _ _).mp hab).2.2
      rw [shiftUpVert_shiftDownVert (hAB_sub_A a ha).2, shiftUpVert_shiftDownVert (hR_ne_u b hb)] at hadjG
      have hrb := (hR_iff b).mp hb
      rcases (hA_iff a).mp (hAB_sub_A a ha).1 with ⟨t, ht, rfl⟩
      rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 b hadjG with hN | hP | ⟨_, hd1⟩
      · by_cases hlast : t + 1 < ℓ
        · apply hrb.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]
          exact (hA_iff _).mpr ⟨t + 1, hlast, rfl⟩
        · apply hrb.2.2.1; rw [hN]
          have hmod : (t + 1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by congr 1; omega
          simp only [hmod]; exact hR_S
      · have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
          rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb_eq : b = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
        by_cases ht0 : t = 0
        · subst ht0; exact hrb.2.2.1 (hb_eq ▸ h0_S)
        · exact hrb.2.1 (hb_eq ▸ (hA_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩)
      · have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr ⟨b, (adj_lt hadjG).2, hadjG, hd1⟩
        have h2 := hgap_deg2 t ht; omega)
  -- Compute `(H.inducedSubgraph AB').nu = (s - 1) / 2 + (ℓ - s) / 2`!
  have hAB'_nu : (H.inducedSubgraph AB' hndAB' hltAB').nu = (s - 1) / 2 + (ℓ - s) / 2 := by
    -- First show `(H.inducedSubgraph AB').nu = (G.inducedSubgraph AB).nu`!
    have hltAB : ∀ v ∈ AB, v < G.n := fun v hv => by
      rcases (hA_iff v).mp (hAB_sub_A v hv).1 with ⟨t, ht, rfl⟩; exact hairy_cyc_lt hh _ (List.getElem_mem _)
    have hAB_eq : (G.inducedSubgraph AB hndAB hltAB).nu = (H.inducedSubgraph AB' hndAB' hltAB').nu := by
      apply inducedSubgraph_nu_eq_of_map (shiftDownVert u) rfl
      intro a ha b hb
      rw [deleteVertex_adj_iff hu, shiftUpVert_shiftDownVert (hAB_sub_A a ha).2, shiftUpVert_shiftDownVert (hAB_sub_A b hb).2]
      exact ⟨fun h' => ⟨shiftDownVert_lt hu (hltAB a ha) (hAB_sub_A a ha).2,
                        shiftDownVert_lt hu (hltAB b hb) (hAB_sub_A b hb).2, h'⟩, fun h' => h'.2.2⟩
    rw [← hAB_eq]
    let GAB := G.inducedSubgraph AB hndAB hltAB
    let IL := List.range AL.length
    have hIL_nd : IL.Nodup := List.nodup_range
    have hIL_lt : ∀ i ∈ IL, i < GAB.n := fun i hi => by
      change i < (AL ++ AR).length; rw [List.length_append]; have := List.mem_range.mp hi; omega
    have hIL_closed : ∀ i ∈ IL, ∀ j, GAB.adj i j → j ∈ IL := by
      intro i hi j hij
      have hiL : i < AL.length := List.mem_range.mp hi
      have hj_lt : j < AB.length := (adj_lt hij).2
      apply List.mem_range.mpr
      by_cases hjL : j < AL.length
      · exact hjL
      · exfalso
        have hAL_pos : 2 ≤ s - 1 := by
          apply Classical.byContradiction; intro h'; dsimp only [AL] at hiL; rw [ite_eq_right_iff.mpr (fun h => (h' h).elim)] at hiL; simp at hiL
        have hAR_pos : 2 ≤ ℓ - s := by
          apply Classical.byContradiction; intro h'; dsimp only [AB] at hj_lt; rw [List.length_append] at hj_lt
          dsimp only [AR] at hj_lt; rw [ite_eq_right_iff.mpr (fun h => (h' h).elim)] at hj_lt; simp at hj_lt; omega
        have hi_lt : i < s - 1 := by dsimp only [AL] at hiL; rw [ite_eq_left_iff.mpr (fun h => (h hAL_pos).elim)] at hiL; simp [AL0] at hiL; omega
        have hj_sub : j - AL.length < ℓ - s := by
          dsimp only [AB] at hj_lt; rw [List.length_append] at hj_lt; dsimp only [AR] at hj_lt; rw [ite_eq_left_iff.mpr (fun h => (h hAR_pos).elim)] at hj_lt
          simp [AR0] at hj_lt; omega
        have hadjG := (inducedSubgraph_adj (by rw [List.length_append]; omega : i < AB.length) hj_lt).mp hij
        have hgi : AB[i]'(by rw [List.length_append]; omega) = cyc[i + 1]'(by omega) := by
          simp only [AB]; rw [List.getElem_append_left hiL]; simp [AL, hAL_pos, AL0]
        have hgj : AB[j]'hj_lt = cyc[s + 1 + (j - AL.length)]'(by omega) := by
          simp only [AB]; rw [List.getElem_append_right (Nat.not_lt.mp hjL)]; simp [AR, hAR_pos, AR0]
        rw [hgi, hgj] at hadjG
        rcases hh.2.2.2.2.1 (i + 1) (by omega) (s + 1 + (j - AL.length)) (by omega) hadjG with h1 | h2
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · by_cases hlt : s + 1 + (j - AL.length) + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [show s + 1 + (j - AL.length) + 1 = cyc.length by omega, Nat.mod_self] at h2; omega
    have hsp2 := nu_induced_split_of_closed hIL_nd hIL_lt hIL_closed
    let IR := (List.range GAB.n).filter (fun i => !IL.contains i)
    have hIR_nd : IR.Nodup := nodup_filter _ List.nodup_range
    have hIR_lt : ∀ i ∈ IR, i < GAB.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hltAL : ∀ v ∈ AL, v < G.n := fun v hv => hltAB v (List.mem_append_left _ hv)
    have hltAR : ∀ v ∈ AR, v < G.n := fun v hv => hltAB v (List.mem_append_right _ hv)
    have hIL_nu : (GAB.inducedSubgraph IL hIL_nd hIL_lt).nu = (s - 1) / 2 := by
      have h1 : (GAB.inducedSubgraph IL hIL_nd hIL_lt).nu = (G.inducedSubgraph AL hndAL hltAL).nu := by
        apply inducedSubgraph_nu_eq_of_bij (fun i => AL.getD i 0) (fun v => findPosAux AL 0 v)
        · intro i hi; have hilt := List.mem_range.mp hi; rw [getD_eq_getElem AL i 0 hilt]
          exact ⟨List.getElem_mem hilt, by simpa using findPosAux_get hndAL 0 i hilt⟩
        · intro v hv; rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
          have hfp : findPosAux AL 0 (AL[i]'hi) = i := by simpa using findPosAux_get hndAL 0 i hi
          rw [hfp, getD_eq_getElem AL i 0 hi]; exact ⟨List.mem_range.mpr hi, rfl⟩
        · intro i1 hi1 i2 hi2
          have h1 := List.mem_range.mp hi1; have h2 := List.mem_range.mp hi2
          rw [getD_eq_getElem AL i1 0 h1, getD_eq_getElem AL i2 0 h2,
              inducedSubgraph_adj (by rw [List.length_append]; omega : i1 < AB.length) (by rw [List.length_append]; omega : i2 < AB.length)]
          simp [AB, List.getElem_append_left h1, List.getElem_append_left h2]
      rw [h1]
      by_cases h2 : 2 ≤ s - 1
      · have hlen : AL.length = s - 1 := by simp [AL, h2, AL0]; omega
        rw [inducedSubgraph_path_nu hndAL hltAL, hlen]
        intro k hk
        have hg1 : AL[k]'(by omega) = cyc[k + 1]'(by omega) := by simp [AL, h2, AL0]
        have hg2 : AL[k + 1]'hk = cyc[k + 2]'(by omega) := by
          simp only [AL, h2, ite_true, AL0, List.getElem_take, List.getElem_drop]; congr 1; omega
        rw [hg1, hg2]; have h3 := hh.2.2.2.1 (k + 1) (by omega); simp only [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < cyc.length)] at h3; exact h3
      · have hnil : AL.length = 0 := by simp [AL, h2]
        rw [nu_eq_zero_of_n_zero hnil]; omega
    have hIR_nu : (GAB.inducedSubgraph IR hIR_nd hIR_lt).nu = (ℓ - s) / 2 := by
      have h1 : (GAB.inducedSubgraph IR hIR_nd hIR_lt).nu = (G.inducedSubgraph AR hndAR hltAR).nu := by
        apply inducedSubgraph_nu_eq_of_bij (fun i => AR.getD (i - AL.length) 0) (fun v => AL.length + findPosAux AR 0 v)
        · intro i hi; rcases List.mem_filter.mp hi with ⟨hiR, hnotL⟩
          have hilt : i < AB.length := List.mem_range.mp hiR
          have hge : AL.length ≤ i := by
            apply Classical.byContradiction; intro hlt
            rw [Bool.not_eq_true'] at hnotL; rw [List.contains_iff_mem.mpr (List.mem_range.mpr (by omega : i < AL.length))] at hnotL; cases hnotL
          have hk : i - AL.length < AR.length := by rw [List.length_append] at hilt; omega
          rw [getD_eq_getElem AR (i - AL.length) 0 hk]
          have hfp : findPosAux AR 0 (AR[i - AL.length]'hk) = i - AL.length := by simpa using findPosAux_get hndAR 0 (i - AL.length) hk
          exact ⟨List.getElem_mem hk, by rw [hfp]; omega⟩
        · intro v hv; rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
          have hfp : findPosAux AR 0 (AR[k]'hk) = k := by simpa using findPosAux_get hndAR 0 k hk
          rw [hfp, Nat.add_sub_cancel_left, getD_eq_getElem AR k 0 hk]
          refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by change AL.length + k < (AL ++ AR).length; rw [List.length_append]; omega), ?_⟩, rfl⟩
          rw [Bool.not_eq_true']; cases hc : IL.contains (AL.length + k); rfl
          exfalso; have := List.mem_range.mp (List.contains_iff_mem.mp hc); omega
        · intro i1 hi1 i2 hi2
          rcases List.mem_filter.mp hi1 with ⟨hiR1, hnotL1⟩; rcases List.mem_filter.mp hi2 with ⟨hiR2, hnotL2⟩
          have h1lt : i1 < AB.length := List.mem_range.mp hiR1; have h2lt : i2 < AB.length := List.mem_range.mp hiR2
          have h1ge : AL.length ≤ i1 := by
            apply Classical.byContradiction; intro hlt
            rw [Bool.not_eq_true'] at hnotL1; rw [List.contains_iff_mem.mpr (List.mem_range.mpr (by omega : i1 < AL.length))] at hnotL1; cases hnotL1
          have h2ge : AL.length ≤ i2 := by
            apply Classical.byContradiction; intro hlt
            rw [Bool.not_eq_true'] at hnotL2; rw [List.contains_iff_mem.mpr (List.mem_range.mpr (by omega : i2 < AL.length))] at hnotL2; cases hnotL2
          have hk1 : i1 - AL.length < AR.length := by rw [List.length_append] at h1lt; omega
          have hk2 : i2 - AL.length < AR.length := by rw [List.length_append] at h2lt; omega
          rw [getD_eq_getElem AR _ 0 hk1, getD_eq_getElem AR _ 0 hk2, inducedSubgraph_adj h1lt h2lt]
          simp [AB, List.getElem_append_right h1ge, List.getElem_append_right h2ge]
      rw [h1]
      by_cases h2 : 2 ≤ ℓ - s
      · have hlen : AR.length = ℓ - s := by simp [AR, h2, AR0]; omega
        rw [inducedSubgraph_path_nu hndAR hltAR, hlen]
        intro k hk
        have hg1 : AR[k]'(by omega) = cyc[s + 1 + k]'(by omega) := by simp [AR, h2, AR0]
        have hg2 : AR[k + 1]'hk = cyc[s + 1 + (k + 1)]'(by omega) := by
          simp only [AR, h2, ite_true, AR0, List.getElem_take, List.getElem_drop]
        rw [hg1, hg2]; have h3 := hh.2.2.2.1 (s + 1 + k) (by omega)
        have hmod : (s + 1 + k + 1) % cyc.length = s + 1 + (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have heq : cyc[(s + 1 + k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[s + 1 + (k + 1)]'(by omega) := by simp only [hmod]
        rw [heq] at h3; exact h3
      · have hnil : AR.length = 0 := by simp [AR, h2]
        rw [nu_eq_zero_of_n_zero hnil]; omega
    dsimp only [GAB, IR, hIR_nd, hIR_lt] at hsp2 hIL_nu hIR_nu; omega
  have hR_nu : (G.inducedSubgraph Vrest hndR hltR).nu = (H.inducedSubgraph Vrest' hndR' hltR').nu := by
    apply inducedSubgraph_nu_eq_of_map (shiftDownVert u) rfl
    intro a ha b hb
    rw [deleteVertex_adj_iff hu, shiftUpVert_shiftDownVert (hR_ne_u a ha), shiftUpVert_shiftDownVert (hR_ne_u b hb)]
    exact ⟨fun h' => ⟨shiftDownVert_lt hu (hltR a ha) (hR_ne_u a ha), shiftDownVert_lt hu (hltR b hb) (hR_ne_u b hb), h'⟩, fun h' => h'.2.2⟩
  have hSlen : S_map.length = S.length := List.length_map _
  rw [hAB'_nu, hSlen] at hH_split
  change H.nu + ℓ / 2 = G.nu + (s - 1) / 2 + (ℓ - s) / 2
  omega

/-- **4. Hub + Leaf Deletion (`hairy_del_hub_leaf_nu`):**
    For ANY hub `h = cyc[i] ∈ S` with `G.deg h = 3` (`r_h = 1`) and leaf `w` (`G.adj h w, G.deg w = 1`),
    deleting `w` then `h` drops the matching number by EXACTLY 1:
    **`((G.deleteVertex w hw).deleteVertex h1 hh1).nu + 1 = G.nu`**!
    Proof uses `inducedSubgraph_nu_drop_isolated` — zero gap case splits! -/
theorem hairy_del_hub_leaf_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {i : Nat} (hi : i < cyc.length)
    (hh_S : cyc[i]'hi ∈ S) (hh_deg3 : G.deg (cyc[i]'hi) = 3)
    {w : Nat} (hw : w < G.n) (h_adj_w : G.adj (cyc[i]'hi) w) (hw_deg : G.deg w = 1)
    (hh1 : shiftDownVert w (cyc[i]'hi) < (G.deleteVertex w hw).n) :
    ((G.deleteVertex w hw).deleteVertex (shiftDownVert w (cyc[i]'hi)) hh1).nu + 1 = G.nu := by
  let h := cyc[i]'hi
  let H1 := G.deleteVertex w hw
  let h1 := shiftDownVert w h
  let H2 := H1.deleteVertex h1 hh1
  let f (x : Nat) : Nat := shiftDownVert h1 (shiftDownVert w x)
  let g (y : Nat) : Nat := shiftUpVert w (shiftUpVert h1 y)
  have hw_not_cyc : w ∉ cyc := fun hm' => by
    rcases List.getElem_of_mem hm' with ⟨k, hk, rfl⟩; have := (hairy_cyc_neighbors hh hk).2.2.2.1; omega
  have hw_not_S : w ∉ S := fun hm' => by have := (hS.2 w hm').2.1; omega
  have hw_only_h : ∀ z, G.adj w z → z = h := fun z hz => eq_of_adj_leaf hw_deg h_adj_w (adj_symm hz)
  have hwh : h ≠ w := adj_ne h_adj_w
  have hgf : ∀ x, x ≠ w → x ≠ h → g (f x) = x := fun x hxw hxh => by
    dsimp only [f, g]
    have h1ne : shiftDownVert w x ≠ h1 := fun e => hxh (shiftDown_inj hxw hwh e)
    rw [shiftUpVert_shiftDownVert h1ne, shiftUpVert_shiftDownVert hxw]
  have hfg : ∀ y, f (g y) = y := fun y => by
    dsimp only [f, g]; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert]
  have hg_ne : ∀ y, g y ≠ w ∧ g y ≠ h := fun y =>
    ⟨shiftUpVert_ne w _, fun e => shiftUpVert_ne h1 y (by
      have := congrArg (shiftDownVert w) e; rwa [shiftDownVert_shiftUpVert] at this)⟩
  have hf_lt : ∀ x, x < G.n → x ≠ w → x ≠ h → f x < H2.n := fun x hx hxw hxh =>
    shiftDownVert_lt hh1 (shiftDownVert_lt hw hx hxw) (fun e => hxh (shiftDown_inj hxw hwh e))
  have hg_lt : ∀ y, y < H2.n → g y < G.n := fun y hy => shiftUpVert_lt (shiftUpVert_lt hy)
  have hadj_H2 : ∀ a b, H2.adj a b ↔ a < H2.n ∧ b < H2.n ∧ G.adj (g a) (g b) := fun a b => by
    rw [deleteVertex_adj_iff hh1, deleteVertex_adj_iff hw]
    constructor
    · rintro ⟨ha, hb, _, _, hadj⟩; exact ⟨ha, hb, hadj⟩
    · rintro ⟨ha, hb, hadj⟩; exact ⟨ha, hb, shiftUpVert_lt ha, shiftUpVert_lt hb, hadj⟩
  have hdeg_H2 : ∀ v (hv : v < G.n), v ≠ w → v ≠ h →
      H2.deg (f v) + (if G.adj h v then 1 else 0) = G.deg v := by
    intro v hv hvw hvh
    have hna_w : ¬ G.adj w v := fun hadj => hvh (hw_only_h v hadj)
    have hd1 : H1.deg (shiftDownVert w v) = G.deg v := by
      have hd := deleteVertex_deg_eq hw hv hvw
      rw [ite_eq_right_iff.mpr (fun h' => (hna_w h').elim), Nat.add_zero] at hd; exact hd
    have h1ne : shiftDownVert w v ≠ h1 := fun e => hvh (shiftDown_inj hvw hwh e)
    have hd2 : H2.deg (f v) + (if H1.adj h1 (shiftDownVert w v) then 1 else 0) = H1.deg (shiftDownVert w v) :=
      deleteVertex_deg_eq hh1 (shiftDownVert_lt hw hv hvw) h1ne
    have hadj_iff : H1.adj h1 (shiftDownVert w v) ↔ G.adj h v := by
      rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert hwh, shiftUpVert_shiftDownVert hvw]
      exact ⟨fun h' => h'.2.2, fun h' => ⟨hh1, shiftDownVert_lt hw hv hvw, h'⟩⟩
    rw [hd1] at hd2
    by_cases hadj : G.adj h v
    · have hadj1 : H1.adj h1 (shiftDownVert w v) := hadj_iff.mpr hadj
      simp only [hadj, ite_true]; simp only [hadj1, ite_true] at hd2; exact hd2
    · have hna1 : ¬ H1.adj h1 (shiftDownVert w v) := fun h' => hadj (hadj_iff.mp h')
      rw [ite_eq_right_iff.mpr (fun h' => (hna1 h').elim)] at hd2
      rw [ite_eq_right_iff.mpr (fun h' => (hadj h').elim)]; exact hd2
  -- Define `S2 := (S.erase h).map f` and verify `ValidPinnedSet H2 S2`!
  let S2 := (S.erase h).map f
  have her_nd : (S.erase h).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.erase h).Nodup := by
      intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
        intro hL; rw [List.nodup_cons] at hL; by_cases ha : a = h
        · subst ha; simp [hL.2]
        · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
          exact ⟨fun hm' => hL.1 ((mem_erase_iff_of_nodup r h a hL.2).mp hm').1, ih hL.2⟩
    exact haux S hS.1
  have hS2_nd : S2.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ w ∧ v ≠ h) → (L.map f).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        have ha := hne a (List.mem_cons_self ..); have hb' := hne b (List.mem_cons_of_mem _ hb)
        have heq : b = a := by have := congrArg g hba; rw [hgf b hb'.1 hb'.2, hgf a ha.1 ha.2] at this; exact this
        exact hL.1 (heq ▸ hb)
    exact haux (S.erase h) her_nd (fun v hv => by
      rcases (mem_erase_iff_of_nodup S h v hS.1).mp hv with ⟨hvS, hvh⟩
      exact ⟨fun e => hw_not_S (e ▸ hvS), hvh⟩)
  have hS2_len : S2.length + 1 = S.length := by
    simp only [S2, List.length_map]; exact erase_length_of_mem S h hh_S
  have hmem_S2 : ∀ y, y < H2.n → (y ∈ S2 ↔ g y ∈ S) := fun y hy => by
    simp only [S2, List.mem_map, mem_erase_iff_of_nodup S h _ hS.1]
    constructor
    · rintro ⟨a, ⟨haS, hah⟩, rfl⟩
      rw [hgf a (fun e => hw_not_S (e ▸ haS)) hah]; exact haS
    · intro hgy; exact ⟨g y, ⟨hgy, (hg_ne y).2⟩, hfg y⟩
  have hS2_valid : ValidPinnedSet H2 S2 := by
    refine ⟨hS2_nd, fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨v, hve, rfl⟩
    rcases (mem_erase_iff_of_nodup S h v hS.1).mp hve with ⟨hvS, hvh⟩
    have hvw : v ≠ w := fun e => hw_not_S (e ▸ hvS)
    rcases hS.2 v hvS with ⟨hv_lt, hv_deg, wv, hwv_lt, hvwv, hwv_deg⟩
    have hwv_ne_w : wv ≠ w := fun e => hvh (hw_only_h v (adj_symm (e ▸ hvwv)))
    have hwv_ne_h : wv ≠ h := fun e => by subst e; have hd3 : G.deg h = 3 := hh_deg3; omega
    have hwv_not_adj_h : ¬ G.adj h wv := fun hadj => hvh (eq_of_adj_leaf hwv_deg hvwv hadj).symm
    have hdwv_H2 : H2.deg (f wv) = 1 := by
      have hd := hdeg_H2 wv hwv_lt hwv_ne_w hwv_ne_h
      rw [ite_eq_right_iff.mpr (fun h' => (hwv_not_adj_h h').elim), Nat.add_zero] at hd; omega
    have hdv_H2 : 2 ≤ H2.deg (f v) := by
      have hd := hdeg_H2 v hv_lt hvw hvh
      by_cases hadj : G.adj h v
      · simp only [hadj, ite_true] at hd
        rcases (hairy_cyc_neighbors hh hi).2.2.2.2 v hadj with hN | hP | ⟨_, hd1⟩
        · have hv_cyc : v ∈ cyc := by rw [hN]; exact List.getElem_mem _
          have h3 := (hairy_isHub_iff hh hv_cyc).mpr ⟨wv, hwv_lt, hvwv, hwv_deg⟩; omega
        · have hv_cyc : v ∈ cyc := by rw [hP]; exact List.getElem_mem _
          have h3 := (hairy_isHub_iff hh hv_cyc).mpr ⟨wv, hwv_lt, hvwv, hwv_deg⟩; omega
        · omega
      · rw [ite_eq_right_iff.mpr (fun h' => (hadj h').elim), Nat.add_zero] at hd; omega
    have hadj_vwv : H2.adj (f v) (f wv) := (hadj_H2 _ _).mpr
      ⟨hf_lt v hv_lt hvw hvh, hf_lt wv hwv_lt hwv_ne_w hwv_ne_h, by rw [hgf v hvw hvh, hgf wv hwv_ne_w hwv_ne_h]; exact hvwv⟩
    exact ⟨hf_lt v hv_lt hvw hvh, hdv_H2, f wv, hf_lt wv hwv_lt hwv_ne_w hwv_ne_h, hadj_vwv, hdwv_H2⟩
  -- Compare `G_rem(G, S)` vs `H2_rem(H2, S2)` using `inducedSubgraph_nu_drop_isolated`!
  have hnuG := nu_eq_hubs_add_rem hS
  have hnuH2 := nu_eq_hubs_add_rem hS2_valid
  let VG := (List.range G.n).filter (fun v => !S.contains v && !(decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s)))
  let VH := (List.range H2.n).filter (fun y => !S2.contains y && !(decide (H2.deg y = 1) && (H2.neighbors y).any (fun s => S2.contains s)))
  have hndVG : VG.Nodup := nodup_filter _ List.nodup_range
  have hltVG : ∀ v ∈ VG, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hndVH : VH.Nodup := nodup_filter _ List.nodup_range
  have hltVH : ∀ y ∈ VH, y < H2.n := fun _ hy => List.mem_range.mp (List.mem_filter.mp hy).1
  have hVG_iff : ∀ v, v ∈ VG ↔ v < G.n ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v) := by
    intro v; simp only [VG, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, hnS, hnL⟩; refine ⟨hv, (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hnS; cases hnS), ?_⟩
      rintro ⟨hd1, s, hsS, hsv⟩
      have h1 : decide (G.deg v = 1) = true := decide_eq_true hd1
      have h2 : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff G v s).mpr (adj_symm hsv), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hv, hnS, hnL⟩
      refine ⟨hv, by cases hc : S.contains v; rfl; exact (hnS (List.contains_iff_mem.mp hc)).elim, ?_⟩
      cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩; exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff G v s).mp hsnb)⟩
  have hVH_iff : ∀ y, y ∈ VH ↔ y < H2.n ∧ y ∉ S2 ∧ ¬ (H2.deg y = 1 ∧ ∃ s ∈ S2, H2.adj s y) := by
    intro y; simp only [VH, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hy, hnS, hnL⟩; refine ⟨hy, (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hnS; cases hnS), ?_⟩
      rintro ⟨hd1, s, hsS, hsy⟩
      have h1 : decide (H2.deg y = 1) = true := decide_eq_true hd1
      have h2 : (H2.neighbors y).any (fun x => S2.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff H2 y s).mpr (adj_symm hsy), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hy, hnS, hnL⟩
      refine ⟨hy, by cases hc : S2.contains y; rfl; exact (hnS (List.contains_iff_mem.mp hc)).elim, ?_⟩
      cases hc : (decide (H2.deg y = 1) && (H2.neighbors y).any (fun s => S2.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩; exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff H2 y s).mp hsnb)⟩
  -- Pull `VH` back to `VG_sub := VH.map g ⊆ VG`!
  let VG_sub := VH.map g
  have hndSub : VG_sub.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.map g).Nodup := by
      intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
        intro hL; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        have heq : b = a := by have := congrArg f hba; rwa [hfg b, hfg a] at this
        exact hL.1 (heq ▸ hb)
    exact haux VH hndVH
  have hsub_VG : ∀ v ∈ VG_sub, v ∈ VG := by
    intro v hv; rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    rcases (hVH_iff y).mp hy with ⟨hy_lt, hnS2, hnL2⟩
    refine (hVG_iff (g y)).mpr ⟨hg_lt y hy_lt, fun hm' => hnS2 ((hmem_S2 y hy_lt).mpr hm'), ?_⟩
    rintro ⟨hd1, s, hsS, hsgy⟩
    have hsh : s ≠ h := by
      intro e; subst e
      -- `g y` is a leaf of `h`, and `g y ≠ w`: contradicts `G.deg h = 3`!
      rcases hairy_cyc_neighbors hh hi with ⟨hneNP, hadjN, hadjP, _, _⟩
      let vN := cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
      let vP := cyc[(i + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
      have hgy_not_cyc : g y ∉ cyc := fun hm' => by
        rcases List.getElem_of_mem hm' with ⟨k, hk, hgy_eq⟩; have h2 := (hairy_cyc_neighbors hh hk).2.2.2.1; rw [hgy_eq] at h2; omega
      have hne1 : g y ≠ w := (hg_ne y).1
      have hne2 : g y ≠ vN := fun e => hgy_not_cyc (e ▸ List.getElem_mem _)
      have hne3 : g y ≠ vP := fun e => hgy_not_cyc (e ▸ List.getElem_mem _)
      have hwN : w ≠ vN := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
      have hwP : w ≠ vP := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
      have hneNP' : vN ≠ vP := hneNP
      have hsub : ∀ z ∈ [g y, w, vN, vP], z ∈ G.neighbors h := fun z hz => by
        simp at hz; rcases hz with rfl | rfl | rfl | rfl
        exact (mem_neighbors_iff G _ _).mpr hsgy
        exact (mem_neighbors_iff G _ _).mpr h_adj_w
        exact (mem_neighbors_iff G _ _).mpr hadjN
        exact (mem_neighbors_iff G _ _).mpr hadjP
      have hle := nodup_length_le_of_subset (by simp [hne1, hne2, hne3, hwN, hwP, hneNP']) hsub
      rw [← deg_eq_neighbors_length] at hle; simp at hle; have hh3 : G.deg h = 3 := hh_deg3; omega
    have hna_h : ¬ G.adj h (g y) := fun hadj => hsh (eq_of_adj_leaf hd1 hsgy hadj).symm
    have hd_y : H2.deg y = 1 := by
      have hd := hdeg_H2 (g y) (hg_lt y hy_lt) (hg_ne y).1 (hg_ne y).2
      rw [hfg y, ite_eq_right_iff.mpr (fun h' => (hna_h h').elim), Nat.add_zero] at hd; omega
    have hsw : s ≠ w := fun e => hw_not_S (e ▸ hsS)
    apply hnL2; refine ⟨hd_y, f s, (hmem_S2 (f s) (hf_lt s (hS.2 s hsS).1 hsw hsh)).mpr (by rw [hgf s hsw hsh]; exact hsS), ?_⟩
    exact (hadj_H2 _ _).mpr ⟨hf_lt s (hS.2 s hsS).1 hsw hsh, hy_lt, by rw [hgf s hsw hsh]; exact hsgy⟩
  have hltSub : ∀ v ∈ VG_sub, v < G.n := fun v hv => hltVG v (hsub_VG v hv)
  -- Every `v ∈ VG \ VG_sub` is ISOLATED in `G.inducedSubgraph VG`!
  have hiso_VG : ∀ v ∈ VG, v ∉ VG_sub → ∀ z ∈ VG, ¬ G.adj v z := by
    intro v hv hnotSub z hz hvz
    have hvg := (hVG_iff v).mp hv
    have hvw : v ≠ w := fun e => hvg.2.2 ⟨e ▸ hw_deg, h, hh_S, e ▸ h_adj_w⟩
    have hvh : v ≠ h := fun e => hvg.2.1 (e ▸ hh_S)
    have hfv_lt := hf_lt v hvg.1 hvw hvh
    have hfv_not_VH : f v ∉ VH := fun hm => hnotSub (hgf v hvw hvh ▸ List.mem_map.mpr ⟨f v, hm, rfl⟩)
    have hfv_not_S2 : f v ∉ S2 := fun hm => hvg.2.1 (by have := (hmem_S2 (f v) hfv_lt).mp hm; rwa [hgf v hvw hvh] at this)
    -- Therefore `f v` MUST be a degree-1 leaf of some `s' ∈ S2` in `H2`!
    have hleaf2 : H2.deg (f v) = 1 ∧ ∃ s' ∈ S2, H2.adj s' (f v) := by
      apply Classical.byContradiction; intro hnot
      exact hfv_not_VH ((hVH_iff (f v)).mpr ⟨hfv_lt, hfv_not_S2, hnot⟩)
    rcases hleaf2 with ⟨hd1, s', hs', hs'v⟩
    have hs'_lt := (hS2_valid.2 s' hs').1
    have hs_in_S : g s' ∈ S := (hmem_S2 s' hs'_lt).mp hs'
    have hgs_adj_v : G.adj (g s') v := by
      have h1 := ((hadj_H2 s' (f v)).mp hs'v).2.2; rwa [hgf v hvw hvh] at h1
    have hv_adj_h : G.adj h v := by
      apply Classical.byContradiction; intro hna
      have hd := hdeg_H2 v hvg.1 hvw hvh
      rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd
      exact hvg.2.2 ⟨by omega, g s', hs_in_S, hgs_adj_v⟩
    have hv_deg2 : G.deg v = 2 := by
      have hd := hdeg_H2 v hvg.1 hvw hvh; simp only [hv_adj_h, ite_true] at hd; omega
    -- `v` has degree 2 in `G`, and its two DISTINCT neighbors are `h ∈ S` and `g s' ∈ S` (`g s' ≠ h`)!
    have hne_hs : h ≠ g s' := (hg_ne s').2.symm
    have hzg := (hVG_iff z).mp hz
    have hzh : z ≠ h := fun e => hzg.2.1 (e ▸ hh_S)
    have hzs : z ≠ g s' := fun e => hzg.2.1 (e ▸ hs_in_S)
    have hsub3 : ∀ x ∈ [z, h, g s'], x ∈ G.neighbors v := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      exact (mem_neighbors_iff G _ _).mpr hvz
      exact (mem_neighbors_iff G _ _).mpr (adj_symm hv_adj_h)
      exact (mem_neighbors_iff G _ _).mpr (adj_symm hgs_adj_v)
    have hle := nodup_length_le_of_subset (by simp [hzh, hzs, hne_hs]) hsub3
    rw [← deg_eq_neighbors_length] at hle; simp at hle; omega
  have hnu_drop := inducedSubgraph_nu_drop_isolated (hnd1 := hndVG) (hlt1 := hltVG) (hnd2 := hndSub) (hlt2 := hltSub) hsub_VG hiso_VG
  have hnu_bij : (G.inducedSubgraph VG_sub hndSub hltSub).nu = (H2.inducedSubgraph VH hndVH hltVH).nu := by
    apply inducedSubgraph_nu_eq_of_bij f g
    · intro v hv; rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact ⟨by rw [hfg y]; exact hy, by rw [hfg y]⟩
    · intro y hy; exact ⟨List.mem_map.mpr ⟨y, hy, rfl⟩, hfg y⟩
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨ya, hya, rfl⟩; rcases List.mem_map.mp hb with ⟨yb, hyb, rfl⟩
      rw [hfg ya, hfg yb, hadj_H2]
      exact ⟨fun h' => ⟨hltVH ya hya, hltVH yb hyb, h'⟩, fun h' => h'.2.2⟩
  change G.nu = S.length + (G.inducedSubgraph VG hndVG hltVG).nu at hnuG
  change H2.nu = S2.length + (H2.inducedSubgraph VH hndVH hltVH).nu at hnuH2
  change H2.nu + 1 = G.nu
  omega

/-- **5. Three-Vertex Deletion in `ℓ = 1` Gap (`hairy_del_three_ell1_nu`):**
    If `u` (`G.deg u = 2`) lies between two distinct hubs `h_L ∈ S` and `h_R = cyc[i] ∈ S` (`G.deg h_R = 3`,
    leaf `w_R`), then deleting `u`, `w_R`, `h_R` (in order `u → w_R → h_R` as in `hairy_ell1_pin_lb`)
    drops the matching number by EXACTLY 1:
    **`H3.nu + 1 = G.nu`** (works uniformly for BOTH `m ≥ 4` and `C_3 + w_0 + w_1`)! -/
theorem hairy_del_three_ell1_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {i : Nat} (hi : i < cyc.length)
    (hhR_S : cyc[i]'hi ∈ S) (hhR_deg3 : G.deg (cyc[i]'hi) = 3)
    {wR : Nat} (hwR : wR < G.n) (h_adj_wR : G.adj (cyc[i]'hi) wR) (hwR_deg : G.deg wR = 1)
    {u hL : Nat} (hu : u < G.n) (hu_deg2 : G.deg u = 2) (hhL_S : hL ∈ S) (hhL_ne : hL ≠ cyc[i]'hi)
    (hu_adj_L : G.adj u hL) (hu_adj_R : G.adj u (cyc[i]'hi))
    (hw1 : shiftDownVert u wR < (G.deleteVertex u hu).n)
    (hhR2 : shiftDownVert (shiftDownVert u wR) (shiftDownVert u (cyc[i]'hi)) <
            ((G.deleteVertex u hu).deleteVertex (shiftDownVert u wR) hw1).n) :
    (((G.deleteVertex u hu).deleteVertex (shiftDownVert u wR) hw1).deleteVertex
      (shiftDownVert (shiftDownVert u wR) (shiftDownVert u (cyc[i]'hi))) hhR2).nu + 1 = G.nu := by
  let hR := cyc[i]'hi
  have hu_ne_wR : u ≠ wR := fun e => by subst e; omega
  have hu_ne_hR : u ≠ hR := adj_ne hu_adj_R
  have hhR_ne_wR : hR ≠ wR := adj_ne h_adj_wR
  have hhL_ne_u : hL ≠ u := (adj_ne hu_adj_L).symm
  have hhL_ne_wR : hL ≠ wR := fun e => by have := (hS.2 hL hhL_S).2.1; subst e; omega
  -- Order B: `wR → hR → u`!
  let B1 := G.deleteVertex wR hwR
  have hhR_B1 : shiftDownVert wR hR < B1.n := shiftDownVert_lt hwR (hairy_cyc_lt hh hR (List.getElem_mem hi)) hhR_ne_wR
  let B2 := B1.deleteVertex (shiftDownVert wR hR) hhR_B1
  have hu_B2 : shiftDownVert (shiftDownVert wR hR) (shiftDownVert wR u) < B2.n :=
    shiftDownVert_lt hhR_B1 (shiftDownVert_lt hwR hu hu_ne_wR) (fun e => hu_ne_hR (shiftDown_inj hu_ne_wR hhR_ne_wR e))
  let B3 := B2.deleteVertex (shiftDownVert (shiftDownVert wR hR) (shiftDownVert wR u)) hu_B2
  have hB2_nu : B2.nu + 1 = G.nu := hairy_del_hub_leaf_nu hh hS hi hhR_S hhR_deg3 hwR h_adj_wR hwR_deg hhR_B1
  -- In `B2`, `u` and `w_L` are TWIN degree-1 leaves of `hL`, so `B3.nu = B2.nu`!
  rcases (hS.2 hL hhL_S).2.2 with ⟨wL, hwL_lt, hhL_wL, hwL_deg⟩
  have hwL_ne_wR : wL ≠ wR := fun e => hhL_ne (eq_of_adj_leaf hwR_deg h_adj_wR (e ▸ hhL_wL))
  have hwL_ne_hR : wL ≠ hR := fun e => by subst e; have h3 : G.deg hR = 3 := hhR_deg3; omega
  have hwL_ne_u : wL ≠ u := fun e => by subst e; omega
  let fB (x : Nat) : Nat := shiftDownVert (shiftDownVert wR hR) (shiftDownVert wR x)
  let gB (y : Nat) : Nat := shiftUpVert wR (shiftUpVert (shiftDownVert wR hR) y)
  have hgfB : ∀ x, x ≠ wR → x ≠ hR → gB (fB x) = x := fun x h1 h2 => by
    dsimp only [fB, gB]; rw [shiftUpVert_shiftDownVert (fun e => h2 (shiftDown_inj h1 hhR_ne_wR e)), shiftUpVert_shiftDownVert h1]
  have hfB_lt : ∀ x, x < G.n → x ≠ wR → x ≠ hR → fB x < B2.n := fun x hx h1 h2 =>
    shiftDownVert_lt hhR_B1 (shiftDownVert_lt hwR hx h1) (fun e => h2 (shiftDown_inj h1 hhR_ne_wR e))
  have hadj_B2 : ∀ a b, B2.adj a b ↔ a < B2.n ∧ b < B2.n ∧ G.adj (gB a) (gB b) := fun a b => by
    rw [deleteVertex_adj_iff hhR_B1, deleteVertex_adj_iff hwR]
    exact ⟨fun ⟨ha, hb, _, _, h⟩ => ⟨ha, hb, h⟩, fun ⟨ha, hb, h⟩ => ⟨ha, hb, shiftUpVert_lt ha, shiftUpVert_lt hb, h⟩⟩
  have hdeg_B2 : ∀ v (hv : v < G.n), v ≠ wR → v ≠ hR → B2.deg (fB v) + (if G.adj hR v then 1 else 0) = G.deg v := by
    intro v hv h1 h2
    have hna : ¬ G.adj wR v := fun hadj => h2 (eq_of_adj_leaf hwR_deg h_adj_wR (adj_symm hadj))
    have hd1 : B1.deg (shiftDownVert wR v) = G.deg v := by
      have hd := deleteVertex_deg_eq hwR hv h1; rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd; exact hd
    have h1ne : shiftDownVert wR v ≠ shiftDownVert wR hR := fun e => h2 (shiftDown_inj h1 hhR_ne_wR e)
    have hd2 := deleteVertex_deg_eq hhR_B1 (shiftDownVert_lt hwR hv h1) h1ne
    have hadj_iff : B1.adj (shiftDownVert wR hR) (shiftDownVert wR v) ↔ G.adj hR v := by
      rw [deleteVertex_adj_iff hwR, shiftUpVert_shiftDownVert hhR_ne_wR, shiftUpVert_shiftDownVert h1]
      exact ⟨fun h' => h'.2.2, fun h' => ⟨hhR_B1, shiftDownVert_lt hwR hv h1, h'⟩⟩
    rw [hd1] at hd2
    by_cases hadj : G.adj hR v
    · simp only [hadj, hadj_iff.mpr hadj, ite_true] at hd2 ⊢; exact hd2
    · have hna1 : ¬ B1.adj (shiftDownVert wR hR) (shiftDownVert wR v) := fun h' => hadj (hadj_iff.mp h')
      rw [ite_eq_right_iff.mpr (fun h' => (hna1 h').elim)] at hd2
      rw [ite_eq_right_iff.mpr (fun h' => (hadj h').elim)]; exact hd2
  have hB3_nu : B3.nu = B2.nu := by
    apply deleteVertex_nu_of_twin_leaf (v := fB hL) (w := fB wL) hu_B2
    · intro e; exact hwL_ne_u (by have := congrArg gB e; rw [hgfB u hu_ne_wR hu_ne_hR, hgfB wL hwL_ne_wR hwL_ne_hR] at this; exact this.symm)
    · exact (hadj_B2 _ _).mpr ⟨hfB_lt hL (hS.2 hL hhL_S).1 hhL_ne_wR hhL_ne, hu_B2,
        by rw [hgfB hL hhL_ne_wR hhL_ne, hgfB u hu_ne_wR hu_ne_hR]; exact adj_symm hu_adj_L⟩
    · exact (hadj_B2 _ _).mpr ⟨hfB_lt hL (hS.2 hL hhL_S).1 hhL_ne_wR hhL_ne, hfB_lt wL hwL_lt hwL_ne_wR hwL_ne_hR,
        by rw [hgfB hL hhL_ne_wR hhL_ne, hgfB wL hwL_ne_wR hwL_ne_hR]; exact hhL_wL⟩
    · have hd := hdeg_B2 u hu hu_ne_wR hu_ne_hR
      have hadj_hRu : G.adj hR u := adj_symm hu_adj_R
      simp only [hadj_hRu, ite_true] at hd; change B2.deg (fB u) = 1; omega
    · have hna : ¬ G.adj hR wL := fun hadj => hhL_ne (eq_of_adj_leaf hwL_deg hhL_wL hadj).symm
      have hd := hdeg_B2 wL hwL_lt hwL_ne_wR hwL_ne_hR
      rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd; omega
  -- Finally `A3 ≅ B3` (both are `G` minus `{u, wR, hR}`)!
  let A1 := G.deleteVertex u hu
  let A2 := A1.deleteVertex (shiftDownVert u wR) hw1
  let A3 := A2.deleteVertex (shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR)) hhR2
  let fA (x : Nat) : Nat := shiftDownVert (shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR))
                              (shiftDownVert (shiftDownVert u wR) (shiftDownVert u x))
  let gA (y : Nat) : Nat := shiftUpVert u (shiftUpVert (shiftDownVert u wR)
                              (shiftUpVert (shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR)) y))
  let fB3 (x : Nat) : Nat := shiftDownVert (fB u) (fB x)
  let gB3 (y : Nat) : Nat := gB (shiftUpVert (fB u) y)
  have hfgA : ∀ y, fA (gA y) = y := fun y => by simp [fA, gA, shiftDownVert_shiftUpVert]
  have hfgB3 : ∀ y, fB3 (gB3 y) = y := fun y => by simp [fB3, gB3, fB, gB, shiftDownVert_shiftUpVert]
  have hgA_ne : ∀ y, gA y ≠ u ∧ gA y ≠ wR ∧ gA y ≠ hR := fun y => by
    refine ⟨shiftUpVert_ne u _, ?_, ?_⟩
    · intro e; exact shiftUpVert_ne (shiftDownVert u wR) _ (by have := congrArg (shiftDownVert u) e; rwa [shiftDownVert_shiftUpVert] at this)
    · intro e; exact shiftUpVert_ne (shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR)) y (by
        have h1 := congrArg (shiftDownVert u) e; rw [shiftDownVert_shiftUpVert] at h1
        have h2 := congrArg (shiftDownVert (shiftDownVert u wR)) h1; rwa [shiftDownVert_shiftUpVert] at h2)
  have hgB3_ne : ∀ y, gB3 y ≠ u ∧ gB3 y ≠ wR ∧ gB3 y ≠ hR := fun y => by
    refine ⟨?_, shiftUpVert_ne wR _, ?_⟩
    · intro e; exact shiftUpVert_ne (fB u) y (by
        have h1 := congrArg (shiftDownVert wR) e; dsimp only [gB3, gB] at h1; rw [shiftDownVert_shiftUpVert] at h1
        have h2 := congrArg (shiftDownVert (shiftDownVert wR hR)) h1; rwa [shiftDownVert_shiftUpVert] at h2)
    · intro e; exact shiftUpVert_ne (shiftDownVert wR hR) _ (by
        have h1 := congrArg (shiftDownVert wR) e; dsimp only [gB3, gB] at h1; rwa [shiftDownVert_shiftUpVert] at h1)
  have hgfA : ∀ x, x ≠ u → x ≠ wR → x ≠ hR → gA (fA x) = x := fun x h1 h2 h3 => by
    dsimp only [fA, gA]
    have h2' : shiftDownVert u x ≠ shiftDownVert u wR := fun e => h2 (shiftDown_inj h1 hu_ne_wR.symm e)
    have h3' : shiftDownVert (shiftDownVert u wR) (shiftDownVert u x) ≠ shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR) := fun e =>
      h3 (shiftDown_inj h1 hu_ne_hR.symm (shiftDown_inj h2' (fun e' => hhR_ne_wR (shiftDown_inj hu_ne_hR.symm hu_ne_wR.symm e')) e))
    rw [shiftUpVert_shiftDownVert h3', shiftUpVert_shiftDownVert h2', shiftUpVert_shiftDownVert h1]
  have hgfB3 : ∀ x, x ≠ u → x ≠ wR → x ≠ hR → gB3 (fB3 x) = x := fun x h1 h2 h3 => by
    dsimp only [fB3, gB3]
    have h1' : fB x ≠ fB u := fun e => h1 (by have := congrArg gB e; rwa [hgfB x h2 h3, hgfB u hu_ne_wR hu_ne_hR] at this)
    rw [shiftUpVert_shiftDownVert h1', hgfB x h2 h3]
  have hfA_lt : ∀ x, x < G.n → x ≠ u → x ≠ wR → x ≠ hR → fA x < A3.n := fun x hx h1 h2 h3 => by
    have h2' : shiftDownVert u x ≠ shiftDownVert u wR := fun e => h2 (shiftDown_inj h1 hu_ne_wR.symm e)
    have h3' : shiftDownVert (shiftDownVert u wR) (shiftDownVert u x) ≠ shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR) := fun e =>
      h3 (shiftDown_inj h1 hu_ne_hR.symm (shiftDown_inj h2' (fun e' => hhR_ne_wR (shiftDown_inj hu_ne_hR.symm hu_ne_wR.symm e')) e))
    exact shiftDownVert_lt hhR2 (shiftDownVert_lt hw1 (shiftDownVert_lt hu hx h1) h2') h3'
  have hfB3_lt : ∀ x, x < G.n → x ≠ u → x ≠ wR → x ≠ hR → fB3 x < B3.n := fun x hx h1 h2 h3 => by
    have h1' : fB x ≠ fB u := fun e => h1 (by have := congrArg gB e; rwa [hgfB x h2 h3, hgfB u hu_ne_wR hu_ne_hR] at this)
    exact shiftDownVert_lt hu_B2 (hfB_lt x hx h2 h3) h1'
  have hgA_lt : ∀ y, y < A3.n → gA y < G.n := fun y hy => shiftUpVert_lt (shiftUpVert_lt (shiftUpVert_lt hy))
  have hgB3_lt : ∀ y, y < B3.n → gB3 y < G.n := fun y hy => shiftUpVert_lt (shiftUpVert_lt (shiftUpVert_lt hy))
  have hiso : GraphIso A3 B3 := by
    refine graphIso_of_vertBij ?_ (fun y => fB3 (gA y)) (fun z => fA (gB3 z)) ?_ ?_ ?_ ?_ ?_
    · change G.n - 1 - 1 - 1 = G.n - 1 - 1 - 1; rfl
    · intro y hy; exact hfB3_lt (gA y) (hgA_lt y hy) (hgA_ne y).1 (hgA_ne y).2.1 (hgA_ne y).2.2
    · intro z hz; exact hfA_lt (gB3 z) (hgB3_lt z hz) (hgB3_ne z).1 (hgB3_ne z).2.1 (hgB3_ne z).2.2
    · intro y hy; rw [hgfB3 (gA y) (hgA_ne y).1 (hgA_ne y).2.1 (hgA_ne y).2.2, hfgA y]
    · intro z hz; rw [hgfA (gB3 z) (hgB3_ne z).1 (hgB3_ne z).2.1 (hgB3_ne z).2.2, hfgB3 z]
    · intro a b ha hb
      have hA_iff : A3.adj a b ↔ G.adj (gA a) (gA b) := by
        rw [deleteVertex_adj_iff hhR2, deleteVertex_adj_iff hw1, deleteVertex_adj_iff hu]
        exact ⟨fun h => h.2.2.2.2.2.2, fun h => ⟨ha, hb, shiftUpVert_lt ha, shiftUpVert_lt hb,
          shiftUpVert_lt (shiftUpVert_lt ha), shiftUpVert_lt (shiftUpVert_lt hb), h⟩⟩
      have hB_iff : B3.adj (fB3 (gA a)) (fB3 (gA b)) ↔ G.adj (gA a) (gA b) := by
        rw [deleteVertex_adj_iff hu_B2, hadj_B2]
        have ha' := hfB3_lt (gA a) (hgA_lt a ha) (hgA_ne a).1 (hgA_ne a).2.1 (hgA_ne a).2.2
        have hb' := hfB3_lt (gA b) (hgA_lt b hb) (hgA_ne b).1 (hgA_ne b).2.1 (hgA_ne b).2.2
        have hga : gB (shiftUpVert (fB u) (fB3 (gA a))) = gA a := hgfB3 (gA a) (hgA_ne a).1 (hgA_ne a).2.1 (hgA_ne a).2.2
        have hgb : gB (shiftUpVert (fB u) (fB3 (gA b))) = gA b := hgfB3 (gA b) (hgA_ne b).1 (hgA_ne b).2.1 (hgA_ne b).2.2
        rw [hga, hgb]
        exact ⟨fun h => h.2.2.2.2, fun h => ⟨ha', hb', shiftUpVert_lt ha', shiftUpVert_lt hb', h⟩⟩
      rw [hA_iff, hB_iff]
  have hnu_eq := nu_eq_of_graphIso hiso
  change A3.nu + 1 = G.nu; omega

/-- **6. Leaf + Adjacent Gap Vertex Deletion (`hairy_del_leaf_and_adj_nu`):**
    Immediate corollary of `hairy_del_leaf_nu` + `isHairyCycle_deleteLeaf` + `hairy_del_gap_vertex_nu`!
    Hub `h = cyc[ℓL + 1] ∈ S` (`G.deg h = 3`, leaf `w`), left gap `ℓL`, odd right gap `ℓR ≥ 1`,
    deleting `w` then `a_1 = cyc[ℓL + 2]`:
    - If `ℓL = 0` (Subcase 4a): `H2.nu + 1 = G.nu` (`Δν = -1`).
    - If `ℓL % 2 = 1` (Subcase 4b): `H2.nu = G.nu` (`Δν = 0`). -/
theorem hairy_del_leaf_and_adj_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ cyc.length) (hℓR_odd : ℓR % 2 = 1)
    (hL_S : cyc[0]'(by omega) ∈ S)
    (h_S : cyc[ℓL + 1]'(by omega) ∈ S)
    (hR_S : cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL_deg2 : ∀ t (ht : t < ℓL), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hAR_deg2 : ∀ t (ht : t < ℓR), G.deg (cyc[ℓL + 2 + t]'(by omega)) = 2)
    (hh_deg3 : G.deg (cyc[ℓL + 1]'(by omega)) = 3)
    {w : Nat} (hw : w < G.n) (h_adj_w : G.adj (cyc[ℓL + 1]'(by omega)) w) (hw_deg : G.deg w = 1)
    (ha1 : shiftDownVert w (cyc[ℓL + 2]'(by omega)) < (G.deleteVertex w hw).n) :
    let H2 := (G.deleteVertex w hw).deleteVertex (shiftDownVert w (cyc[ℓL + 2]'(by omega))) ha1
    (ℓL = 0 → H2.nu + 1 = G.nu) ∧ (ℓL % 2 = 1 → H2.nu = G.nu) := by
  intro H2
  have hm := hh.1
  let H1 := G.deleteVertex w hw
  have hw_not_cyc : w ∉ cyc := fun hm' => by
    rcases List.getElem_of_mem hm' with ⟨k, hk, rfl⟩; have := (hairy_cyc_neighbors hh hk).2.2.2.1; omega
  have hw_Vc : w ∈ compVerts G u0 := compVerts_closed G u0 _ (hh.2.2.1 _ (List.getElem_mem _)) w h_adj_w
  have hw_only_h : ∀ z, G.adj w z → z = cyc[ℓL + 1]'(by omega) := fun z hz => eq_of_adj_leaf hw_deg h_adj_w (adj_symm hz)
  have ⟨hSw_valid, _, hH1_nu⟩ := hairy_del_leaf_nu hh hS hsum hL_S h_S hR_S hAL_deg2 hAR_deg2 hh_deg3 hw h_adj_w hw_deg
  have hh1 := isHairyCycle_deleteLeaf hh hw hw_Vc hw_not_cyc hw_deg
  let cyc1 := cyc.map (shiftDownVert w)
  have hcyc1_len : cyc1.length = cyc.length := List.length_map _
  have hcyc1_get : ∀ k (hk : k < cyc.length), cyc1[k]'(by rw [hcyc1_len]; exact hk) = shiftDownVert w (cyc[k]'hk) := fun k hk => by
    simp [cyc1]
  have hH1_S0 : cyc1[0]'(by rw [hcyc1_len]; omega) ∈ (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w) := by
    rw [hcyc1_get 0 (by omega)]
    refine List.mem_map.mpr ⟨cyc[0]'(by omega), List.mem_filter.mpr ⟨hL_S, ?_⟩, rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hadj; have := nodup_getElem_inj hh.2.1 (by omega) (by omega) (hw_only_h _ hadj); omega
  have hH1_SR : cyc1[(ℓL + 1 + ℓR + 1) % cyc1.length]'(Nat.mod_lt _ (by rw [hcyc1_len]; omega)) ∈
      (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w) := by
    have hidx : (ℓL + 1 + ℓR + 1) % cyc1.length = (ℓL + ℓR + 2) % cyc.length := by rw [hcyc1_len]; congr 1; omega
    have hget : cyc1[(ℓL + 1 + ℓR + 1) % cyc1.length]'(Nat.mod_lt _ (by rw [hcyc1_len]; omega)) =
        shiftDownVert w (cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
      simp only [hidx]; exact hcyc1_get _ (Nat.mod_lt _ (by omega))
    rw [hget]
    refine List.mem_map.mpr ⟨cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)), List.mem_filter.mpr ⟨hR_S, ?_⟩, rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hadj; have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (hw_only_h _ hadj)
    by_cases hlt : ℓL + ℓR + 2 < cyc.length
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [show ℓL + ℓR + 2 = cyc.length by omega, Nat.mod_self] at h1; omega
  have hH1_gap : ∀ t (ht : t < ℓL + 1 + ℓR), H1.deg (cyc1[t + 1]'(by rw [hcyc1_len]; omega)) = 2 := by
    intro t ht; rw [hcyc1_get (t + 1) (by omega)]
    have hlt := hairy_cyc_lt hh _ (List.getElem_mem (by omega : t + 1 < cyc.length))
    have hne : cyc[t + 1]'(by omega) ≠ w := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
    have hd := deleteVertex_deg_eq hw hlt hne
    by_cases hth : t = ℓL
    · subst hth; have hadj : G.adj w (cyc[t + 1]'(by omega)) := adj_symm h_adj_w
      simp only [hadj, ite_true] at hd; change H1.deg (shiftDownVert w (cyc[t + 1]'(by omega))) + 1 = G.deg (cyc[t + 1]'(by omega)) at hd; omega
    · have hna : ¬ G.adj w (cyc[t + 1]'(by omega)) := fun hadj =>
        hth (by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) (hw_only_h _ hadj); omega)
      rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim), Nat.add_zero] at hd
      change H1.deg (shiftDownVert w (cyc[t + 1]'(by omega))) = G.deg (cyc[t + 1]'(by omega)) at hd
      by_cases h1 : t < ℓL
      · rw [hd]; exact hAL_deg2 t h1
      · rw [hd]; have heq : cyc[t + 1]'(by omega) = cyc[ℓL + 2 + (t - ℓL - 1)]'(by omega) := by congr 1; omega
        rw [heq]; exact hAR_deg2 (t - ℓL - 1) (by omega)
  have hget_a1 : cyc1[ℓL + 2]'(by rw [hcyc1_len]; omega) = shiftDownVert w (cyc[ℓL + 2]'(by omega)) := hcyc1_get (ℓL + 2) (by omega)
  have hdel2 := hairy_del_gap_vertex_nu (ℓ := ℓL + 1 + ℓR) (s := ℓL + 2) hh1 hSw_valid (by rw [hcyc1_len]; omega)
    (by omega) (by omega) hH1_S0 hH1_SR hH1_gap (hget_a1.symm ▸ ha1)
  have hH2_eq : (H1.deleteVertex (cyc1[ℓL + 2]'(by rw [hcyc1_len]; omega)) (hget_a1.symm ▸ ha1)).nu = H2.nu := by
    have hEq : ∀ (x y : Nat) (hx : x < H1.n) (hy : y < H1.n), x = y → H1.deleteVertex x hx = H1.deleteVertex y hy := by
      intro x y hx hy heq; subst heq; rfl
    exact congrArg FinGraph.nu (hEq _ _ _ _ hget_a1)
  rw [hH2_eq] at hdel2
  constructor <;> intro hpar <;> omega

/-! ## Section 3: Step 4 Type 3 (`x_u = 0, ℓ = 1`) Circuit Reduction (`hairy_ell1_pin_lb`) -/

/-- **Step 4 Type 3 (`x_u = 0, ℓ = 1`) Circuit Lower Bound (`hairy_ell1_pin_lb`):**
    When `u` (`G.deg u = 2, u ∉ S`) lies between distinct hubs `hL, hR ∈ S` (`G.deg hR = 3`, leaf `wR`):
    applying `PIN_1(e_1 = 0)` (`+1`), `PIN_1(e_2 = 1)` (`+1`), `lemma_P1_clause` on `(p_{hR} ∨ b_{hR})` (`+2`),
    and `fcLB_restrict_switch_true_pin_unpin_of_leaf` at `hR` in `H_uw := G - {u, wR}` reduces
    `restrictFn (pinSwitches (protectedFn G) S) u false` to `H3 := G - {u, wR, hR}` with valid pinned set
    `S3` (automatically unpinning `hR`'s third neighbor `v` if `v ∈ S`, INCLUDING `v = hL` in `C_3 + w_0 + w_1`!):
    if `FcLB (pinSwitches (protectedFn H3) S3) B3`, then
    **`FcLB (restrictFn (pinSwitches (protectedFn G) S) u false) (B3 + 4 + (1 - (S_uw.length - S_uw_unpin.length)))`**
    (which equals `N - 4` uniformly whether `v ∈ S` or `v ∉ S`!) -/
theorem hairy_ell1_pin_lb {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    {u hL hR wR : Nat} (hu : u < G.n) (hu_deg2 : G.deg u = 2)
    (hhL_S : hL ∈ S) (hhR_S : hR ∈ S) (hhL_ne : hL ≠ hR) (hhR_deg3 : G.deg hR = 3)
    (hwR : wR < G.n) (h_adj_wR : G.adj hR wR) (hwR_deg : G.deg wR = 1)
    (hu_adj_L : G.adj u hL) (hu_adj_R : G.adj u hR)
    (hS_deg3 : ∀ s ∈ S, 3 ≤ G.deg s)
    (hno_other_leaf_hR : ∀ z, G.adj hR z → G.deg z = 1 → z = wR)
    (hw1 : shiftDownVert u wR < (G.deleteVertex u hu).n)
    (hhR2 : shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR) <
            ((G.deleteVertex u hu).deleteVertex (shiftDownVert u wR) hw1).n)
    (hH3_n : 1 ≤ (((G.deleteVertex u hu).deleteVertex (shiftDownVert u wR) hw1).deleteVertex
              (shiftDownVert (shiftDownVert u wR) (shiftDownVert u hR)) hhR2).n)
    {B3 : Nat}
    (hB3 :
      let H_u := G.deleteVertex u hu
      let w1 := shiftDownVert u wR
      let H_uw := H_u.deleteVertex w1 hw1
      let hR2 := shiftDownVert w1 (shiftDownVert u hR)
      let S_uw := (S.erase hR).map (fun x => shiftDownVert w1 (shiftDownVert u x))
      let S3 := (S_uw.filter (fun v => !decide (H_uw.adj hR2 v))).map (shiftDownVert hR2)
      FcLB (pinSwitches (protectedFn (H_uw.deleteVertex hR2 hhR2)) S3) B3) :
    let H_u := G.deleteVertex u hu
    let w1 := shiftDownVert u wR
    let H_uw := H_u.deleteVertex w1 hw1
    let hR2 := shiftDownVert w1 (shiftDownVert u hR)
    let S_uw := (S.erase hR).map (fun x => shiftDownVert w1 (shiftDownVert u x))
    FcLB (restrictFn (pinSwitches (protectedFn G) S) u false)
      (B3 + (1 - (S_uw.length - (S_uw.filter (fun v => !decide (H_uw.adj hR2 v))).length)) + 4) := by
  intro H_u w1 H_uw hR2 S_uw
  have hu_not_S : u ∉ S := fun hm => by have := hS_deg3 u hm; omega
  have hwR_not_S : wR ∉ S := fun hm => by have := (hS.2 wR hm).2.1; omega
  have hu_ne_wR : u ≠ wR := fun e => by subst e; omega
  have hu_ne_hR : u ≠ hR := adj_ne hu_adj_R
  have hu_ne_hL : u ≠ hL := adj_ne hu_adj_L
  have hhR_ne_wR : hR ≠ wR := adj_ne h_adj_wR
  have hS_ne_u : ∀ s ∈ S, s ≠ u := fun s hs e => hu_not_S (e ▸ hs)
  have hS_ne_wR : ∀ s ∈ S, s ≠ wR := fun s hs e => hwR_not_S (e ▸ hs)
  have hwR_only_hR : ∀ z, G.adj wR z → z = hR := fun z hz => eq_of_adj_leaf hwR_deg h_adj_wR (adj_symm hz)
  rcases adj_iff_exists_edge.mp hu_adj_L with ⟨j1, hj1, he1⟩
  rcases adj_iff_exists_edge.mp hu_adj_R with ⟨j2, hj2, he2⟩
  rcases adj_iff_exists_edge.mp h_adj_wR with ⟨jw, hjw, hew⟩
  have hj12 : j1 ≠ j2 := fun e => by
    subst e; rcases he1 with a | a <;> rcases he2 with b | b <;> rw [a] at b
    · exact hhL_ne (congrArg Prod.snd b)
    · exact hu_ne_hR (congrArg Prod.fst b)
    · exact hu_ne_hL (congrArg Prod.fst b).symm
    · exact hhL_ne (congrArg Prod.fst b)
  have hj1w : j1 ≠ jw := fun e => by
    subst e; rcases he1 with a | a <;> rcases hew with b | b <;> rw [a] at b
    · exact hu_ne_hR (congrArg Prod.fst b)
    · exact hu_ne_wR (congrArg Prod.fst b)
    · exact hu_ne_wR (congrArg Prod.snd b)
    · exact hu_ne_hR (congrArg Prod.snd b)
  have hj2w : j2 ≠ jw := fun e => by
    subst e; rcases he2 with a | a <;> rcases hew with b | b <;> rw [a] at b
    · exact hu_ne_hR (congrArg Prod.fst b)
    · exact hu_ne_wR (congrArg Prod.fst b)
    · exact hu_ne_wR (congrArg Prod.snd b)
    · exact hu_ne_hR (congrArg Prod.snd b)
  -- `u` has ONLY incident edges `j1` and `j2`!
  have honly_u : ∀ j (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) u = true → j = j1 ∨ j = j2 := by
    intro j hj hinc
    have hsub : ∀ k ∈ [j1, j2], k ∈ incidentEdgeIdxs G.edges u := fun k hk => by
      simp at hk; rcases hk with h | h <;> rw [h]
      · exact (mem_incidentEdgeIdxs_iff G.edges u j1).mpr ⟨hj1, by rcases he1 with h' | h' <;> simp [edgeIncident, h']⟩
      · exact (mem_incidentEdgeIdxs_iff G.edges u j2).mpr ⟨hj2, by rcases he2 with h' | h' <;> simp [edgeIncident, h']⟩
    apply Classical.byContradiction; intro hnot
    simp only [not_or] at hnot
    have hsub3 : ∀ k ∈ [j, j1, j2], k ∈ incidentEdgeIdxs G.edges u := fun k hk => by
      simp at hk; rcases hk with h | h | h <;> rw [h]
      · exact (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, hinc⟩
      · exact hsub j1 (by simp)
      · exact hsub j2 (by simp)
    have hle := nodup_length_le_of_subset (by simp [hnot.1, hnot.2, hj12]) hsub3
    change _ ≤ G.deg u at hle; simp at hle; omega
  have honly_wR : ∀ j (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) wR = true → j = jw := by
    rcases deg_eq_one_elim hwR_deg with ⟨k0, _, _, hall0⟩
    have hi0 : edgeIncident (G.edges[jw]'hjw) wR = true := by rcases hew with h' | h' <;> simp [edgeIncident, h']
    have hjk := hall0 jw hjw hi0
    intro j hj hinc; exact (hall0 j hj hinc).trans hjk.symm
  -- Step 1: Lower bound on `restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true` via `fcLB_restrict_switch_true_pin_unpin_of_leaf`!
  let f2 (x : Nat) : Nat := shiftDownVert w1 (shiftDownVert u x)
  let g2 (y : Nat) : Nat := shiftUpVert u (shiftUpVert w1 y)
  have hgf2 : ∀ x, x ≠ u → x ≠ wR → g2 (f2 x) = x := fun x h1 h2 => by
    dsimp only [f2, g2]; rw [shiftUpVert_shiftDownVert (fun e => h2 (shiftDown_inj h1 hu_ne_wR.symm e)), shiftUpVert_shiftDownVert h1]
  have hfg2 : ∀ y, f2 (g2 y) = y := fun y => by dsimp only [f2, g2]; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert]
  have hg2_ne : ∀ y, g2 y ≠ u ∧ g2 y ≠ wR := fun y =>
    ⟨shiftUpVert_ne u _, fun e => shiftUpVert_ne w1 y (by have := congrArg (shiftDownVert u) e; rwa [shiftDownVert_shiftUpVert] at this)⟩
  have hf2_lt : ∀ x, x < G.n → x ≠ u → x ≠ wR → f2 x < H_uw.n := fun x hx h1 h2 =>
    shiftDownVert_lt hw1 (shiftDownVert_lt hu hx h1) (fun e => h2 (shiftDown_inj h1 hu_ne_wR.symm e))
  have hg2_lt : ∀ y, y < H_uw.n → g2 y < G.n := fun y hy => shiftUpVert_lt (shiftUpVert_lt hy)
  have hadj_Huw : ∀ a b, H_uw.adj a b ↔ a < H_uw.n ∧ b < H_uw.n ∧ G.adj (g2 a) (g2 b) := fun a b => by
    rw [deleteVertex_adj_iff hw1, deleteVertex_adj_iff hu]
    exact ⟨fun ⟨ha, hb, _, _, h⟩ => ⟨ha, hb, h⟩, fun ⟨ha, hb, h⟩ => ⟨ha, hb, shiftUpVert_lt ha, shiftUpVert_lt hb, h⟩⟩
  have hdeg_Huw : ∀ v (hv : v < G.n), v ≠ u → v ≠ wR →
      H_uw.deg (f2 v) + (if G.adj u v then 1 else 0) + (if G.adj wR v then 1 else 0) = G.deg v := by
    intro v hv h1 h2
    have hd1 : H_u.deg (shiftDownVert u v) + (if G.adj u v then 1 else 0) = G.deg v :=
      deleteVertex_deg_eq hu hv h1
    have h1ne : shiftDownVert u v ≠ w1 := fun e => h2 (shiftDown_inj h1 hu_ne_wR.symm e)
    have hd2 : H_uw.deg (f2 v) + (if H_u.adj w1 (shiftDownVert u v) then 1 else 0) = H_u.deg (shiftDownVert u v) :=
      deleteVertex_deg_eq hw1 (shiftDownVert_lt hu hv h1) h1ne
    have hadj_w1 : H_u.adj w1 (shiftDownVert u v) ↔ G.adj wR v := by
      rw [deleteVertex_adj_iff hu, shiftUpVert_shiftDownVert hu_ne_wR.symm, shiftUpVert_shiftDownVert h1]
      exact ⟨fun h' => h'.2.2, fun h' => ⟨hw1, shiftDownVert_lt hu hv h1, h'⟩⟩
    by_cases h_wv : G.adj wR v
    · have h_w1 : H_u.adj w1 (shiftDownVert u v) := hadj_w1.mpr h_wv
      simp only [h_wv, ite_true]; simp only [h_w1, ite_true] at hd2; omega
    · have hna : ¬ H_u.adj w1 (shiftDownVert u v) := fun h' => h_wv (hadj_w1.mp h')
      rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim)] at hd2
      rw [ite_eq_right_iff.mpr (fun h' => (h_wv h').elim)]; omega
  have hdeg_hR2 : H_uw.deg hR2 = 1 := by
    have hd := hdeg_Huw hR (hS.2 hR hhR_S).1 hu_ne_hR.symm hhR_ne_wR
    have h_wR_hR : G.adj wR hR := adj_symm h_adj_wR
    simp only [hu_adj_R, h_wR_hR, ite_true] at hd
    change H_uw.deg hR2 + 1 + 1 = G.deg hR at hd; omega
  have her_nd : (S.erase hR).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.erase hR).Nodup := by
      intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r ih =>
        intro hL; rw [List.nodup_cons] at hL; by_cases ha : a = hR
        · subst ha; simp [hL.2]
        · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
          exact ⟨fun hm' => hL.1 ((mem_erase_iff_of_nodup r hR a hL.2).mp hm').1, ih hL.2⟩
    exact haux S hS.1
  have hSuw_nd : S_uw.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ u ∧ v ≠ wR) → (L.map f2).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        have ha := hne a (List.mem_cons_self ..); have hb' := hne b (List.mem_cons_of_mem _ hb)
        have heq : b = a := by have := congrArg g2 hba; rw [hgf2 b hb'.1 hb'.2, hgf2 a ha.1 ha.2] at this; exact this
        exact hL.1 (heq ▸ hb)
    exact haux (S.erase hR) her_nd (fun v hv => by
      have hvS := ((mem_erase_iff_of_nodup S hR v hS.1).mp hv).1; exact ⟨hS_ne_u v hvS, hS_ne_wR v hvS⟩)
  have hSuw_lt : ∀ y ∈ S_uw, y < H_uw.n := fun y hy => by
    rcases List.mem_map.mp hy with ⟨v, hve, rfl⟩
    have hvS := ((mem_erase_iff_of_nodup S hR v hS.1).mp hve).1
    exact hf2_lt v (hS.2 v hvS).1 (hS_ne_u v hvS) (hS_ne_wR v hvS)
  have hhR2_not_Suw : hR2 ∉ S_uw := fun hm => by
    rcases List.mem_map.mp hm with ⟨v, hve, hv_eq⟩
    rcases (mem_erase_iff_of_nodup S hR v hS.1).mp hve with ⟨hvS, hvhR⟩
    have := congrArg g2 hv_eq
    rw [hgf2 v (hS_ne_u v hvS) (hS_ne_wR v hvS), hgf2 hR hu_ne_hR.symm hhR_ne_wR] at this
    exact hvhR this
  have hSuw_leaf : ∀ y ∈ S_uw, ¬ H_uw.adj hR2 y → 2 ≤ H_uw.deg y ∧ ∃ z < H_uw.n, H_uw.adj y z ∧ H_uw.deg z = 1 := by
    intro y hy _
    rcases List.mem_map.mp hy with ⟨v, hve, rfl⟩
    rcases (mem_erase_iff_of_nodup S hR v hS.1).mp hve with ⟨hvS, hvhR⟩
    rcases hS.2 v hvS with ⟨hv_lt, _, wv, hwv_lt, hvwv, hwv_deg⟩
    have hvw_na : ¬ G.adj wR v := fun hadj => hvhR (hwR_only_hR v hadj)
    have hdv : 2 ≤ H_uw.deg (f2 v) := by
      have hd := hdeg_Huw v hv_lt (hS_ne_u v hvS) (hS_ne_wR v hvS)
      rw [ite_eq_right_iff.mpr (fun h' => (hvw_na h').elim), Nat.add_zero] at hd
      have h3 := hS_deg3 v hvS
      by_cases h_uv : G.adj u v <;> simp [h_uv] at hd <;> omega
    have hwv_ne_u : wv ≠ u := fun e => by subst e; omega
    have hwv_ne_wR : wv ≠ wR := fun e => hvhR (eq_of_adj_leaf hwR_deg h_adj_wR (e ▸ hvwv))
    have hwv_na_u : ¬ G.adj u wv := fun hadj => by
      -- `u` only has neighbors `hL` and `hR` (`deg ≥ 3`), never `wv` (`deg = 1`)!
      rcases adj_iff_exists_edge.mp hadj with ⟨k, hk, hek⟩
      have hinc : edgeIncident (G.edges[k]'hk) u = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
      rcases honly_u k hk hinc with rfl | rfl
      · rcases he1 with a | a <;> rcases hek with b | b <;> rw [a] at b
        · have : wv = hL := (congrArg Prod.snd b).symm; subst this; have := hS_deg3 wv hhL_S; omega
        · exact hwv_ne_u (congrArg Prod.fst b).symm
        · exact hu_ne_hL (congrArg Prod.fst b).symm
        · have : wv = hL := (congrArg Prod.fst b).symm; subst this; have := hS_deg3 wv hhL_S; omega
      · rcases he2 with a | a <;> rcases hek with b | b <;> rw [a] at b
        · have : wv = hR := (congrArg Prod.snd b).symm; subst this; have := hS_deg3 wv hhR_S; omega
        · exact hwv_ne_u (congrArg Prod.fst b).symm
        · exact hu_ne_hR (congrArg Prod.fst b).symm
        · have : wv = hR := (congrArg Prod.fst b).symm; subst this; have := hS_deg3 wv hhR_S; omega
    have hwv_na_wR : ¬ G.adj wR wv := fun hadj => by
      have := hwR_only_hR wv hadj; subst this; have := hS_deg3 wv hhR_S; omega
    have hdwv : H_uw.deg (f2 wv) = 1 := by
      have hd := hdeg_Huw wv hwv_lt hwv_ne_u hwv_ne_wR
      rw [ite_eq_right_iff.mpr (fun h' => (hwv_na_u h').elim), ite_eq_right_iff.mpr (fun h' => (hwv_na_wR h').elim)] at hd
      omega
    exact ⟨hdv, f2 wv, hf2_lt wv hwv_lt hwv_ne_u hwv_ne_wR,
           (hadj_Huw _ _).mpr ⟨hf2_lt v hv_lt (hS_ne_u v hvS) (hS_ne_wR v hvS), hf2_lt wv hwv_lt hwv_ne_u hwv_ne_wR,
             by rw [hgf2 v (hS_ne_u v hvS) (hS_ne_wR v hvS), hgf2 wv hwv_ne_u hwv_ne_wR]; exact hvwv⟩, hdwv⟩
  have hlb_hR2 := fcLB_restrict_switch_true_pin_unpin_of_leaf hhR2 hH3_n hSuw_nd hSuw_lt hhR2_not_Suw hSuw_leaf hB3
  rw [hdeg_hR2] at hlb_hR2
  -- Also `NonConst (restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true)`!
  have hnc_hR2 : NonConst (restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true) := by
    -- `H_uw` has at least `hL` (`≠ hR, u, wR`) and `w_L`, and `H3` is valid with `1 ≤ H3.n`!
    -- Even easier: `hL2 := f2 hL` is in `S_uw` (`hL ≠ hR`) and has leaf `wL2 := f2 wL` (neither `= hR2`)!
    rcases (hS.2 hL hhL_S).2.2 with ⟨wL, hwL_lt, hhL_wL, hwL_deg⟩
    have hwL_ne_u : wL ≠ u := fun e => by subst e; omega
    have hwL_ne_wR : wL ≠ wR := fun e => hhL_ne (eq_of_adj_leaf hwR_deg h_adj_wR (e ▸ hhL_wL))
    have hwL_ne_hR : wL ≠ hR := fun e => by subst e; omega
    -- At `all true` → `true`; at `all false` → clause `f2 wL` (`≠ hR2`!) is `false` → `false`!
    refine ⟨fun _ => true, fun _ => false, ?_⟩
    have ht : restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true (fun _ => true) = true := by
      simp only [restrictFn, pinSwitches_eval]; apply (protectedFn_iff H_uw _).mpr
      intro v hv
      by_cases hvS : v ∈ S_uw
      · right
        have hvv : H_uw.deg v ≥ 1 := by
          rcases List.mem_map.mp hvS with ⟨s, hse, rfl⟩
          rcases (mem_erase_iff_of_nodup S hR s hS.1).mp hse with ⟨hsS, hshR⟩
          have hd := hdeg_Huw s (hS.2 s hsS).1 (hS_ne_u s hsS) (hS_ne_wR s hsS)
          have hna : ¬ G.adj wR s := fun hadj => hshR (hwR_only_hR s hadj)
          rw [ite_eq_right_iff.mpr (fun h' => (hna h').elim)] at hd
          have h3 := hS_deg3 s hsS
          change H_uw.deg (f2 s) ≥ 1
          by_cases h' : G.adj u s <;> simp [h'] at hd <;> omega
        rcases deg_pos_exists_edge (by omega : 0 < H_uw.deg v) with ⟨k, hk, hinc⟩
        have hnotS : H_uw.n + k ∉ S_uw := fun hm => by have := hSuw_lt _ hm; omega
        have hne_hr2 : H_uw.n + k ≠ hR2 := by have : hR2 < H_uw.n := hhR2; omega
        exact ⟨k, hk, hinc, by simp [hnotS, update, hne_hr2]⟩
      · left; by_cases hve : v = hR2
        · subst hve; simp [hvS, update]
        · simp [hvS, update, hve]
    have hf : restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true (fun _ => false) = false := by
      cases hc : restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true (fun _ => false)
      · rfl
      · exfalso; simp only [restrictFn, pinSwitches_eval] at hc
        have hwL2_lt := hf2_lt wL hwL_lt hwL_ne_u hwL_ne_wR
        have hwL2_ne : f2 wL ≠ hR2 := fun e => hwL_ne_hR (by
          have := congrArg g2 e; rwa [hgf2 wL hwL_ne_u hwL_ne_wR, hgf2 hR hu_ne_hR.symm hhR_ne_wR] at this)
        rcases (protectedFn_iff H_uw _).mp hc (f2 wL) hwL2_lt with h1 | ⟨k, hk, _, h2⟩
        · by_cases hm : f2 wL ∈ S_uw <;> simp [hm, update, hwL2_ne] at h1
        · have hnotS : H_uw.n + k ∉ S_uw := fun hm => by have := hSuw_lt _ hm; omega
          have hne_hr2 : H_uw.n + k ≠ hR2 := by have : hR2 < H_uw.n := hhR2; omega
          simp [hnotS, update, hne_hr2] at h2
    rw [ht, hf]; simp
  -- Step 2: `lemma_P1_clause` on `(env 0 || env 1) && shiftFn 2 (F_hR2)` gives `+2`!
  let F_hR2 := restrictFn (pinSwitches (protectedFn H_uw) S_uw) hR2 true
  let F_fact : BoolFn Nat := fun env => shiftFn 2 F_hR2 env && (env 0 || env 1)
  have hlb_fact : FcLB F_fact (B3 + (1 - (S_uw.length - (S_uw.filter (fun v => !decide (H_uw.adj hR2 v))).length)) + 2) :=
    lemma_P1_clause (by omega : (0 : Nat) ≠ 1) (shiftFn_nonConst hnc_hR2)
      (shiftFn_not_dependsOn_lt 2 F_hR2 (by omega)) (shiftFn_not_dependsOn_lt 2 F_hR2 (by omega))
      (shiftFn_fcLB hlb_hR2)
  -- Step 3: Var-equiv between `F2 := (((F|_{u=0})|_{j1=0})|_{j2=1})` and `F_fact`!
  let F0 := restrictFn (pinSwitches (protectedFn G) S) u false
  let F1 := restrictFn F0 (G.n + j1) false
  let F2 := restrictFn F1 (G.n + j2) true
  -- Edge bijection between `G.edges \ {j1, j2, jw}` and `H_uw.edges`!
  have hedge_G_to_Huw : ∀ k (hk : k < G.edges.length), k ≠ j1 → k ≠ j2 → k ≠ jw →
      ∃ (idx : Nat) (hidx : idx < H_uw.edges.length),
        H_uw.edges[idx]'hidx = (f2 (G.edges[k]'hk).1, f2 (G.edges[k]'hk).2) := by
    intro k hk h1 h2 hw'
    have hnu : edgeIncident (G.edges[k]'hk) u = false := by
      cases hc : edgeIncident (G.edges[k]'hk) u; rfl; rcases honly_u k hk hc with rfl | rfl <;> contradiction
    have hnw : edgeIncident (G.edges[k]'hk) wR = false := by
      cases hc : edgeIncident (G.edges[k]'hk) wR; rfl; exact (hw' (honly_wR k hk hc)).elim
    have hmem1 : (shiftDownVert u (G.edges[k]'hk).1, shiftDownVert u (G.edges[k]'hk).2) ∈ H_u.edges :=
      List.mem_map.mpr ⟨G.edges[k]'hk, List.mem_filter.mpr ⟨List.getElem_mem hk, by simp [hnu]⟩, rfl⟩
    have hnw1 : edgeIncident (shiftDownVert u (G.edges[k]'hk).1, shiftDownVert u (G.edges[k]'hk).2) w1 = false := by
      have h1_ne_u : (G.edges[k]'hk).1 ≠ u := fun e => by simp [edgeIncident, e] at hnu
      have h2_ne_u : (G.edges[k]'hk).2 ≠ u := fun e => by simp [edgeIncident, e] at hnu
      have h1_ne_w : (G.edges[k]'hk).1 ≠ wR := fun e => by simp [edgeIncident, e] at hnw
      have h2_ne_w : (G.edges[k]'hk).2 ≠ wR := fun e => by simp [edgeIncident, e] at hnw
      simp only [edgeIncident, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun e => h1_ne_w (shiftDown_inj h1_ne_u hu_ne_wR.symm e),
             fun e => h2_ne_w (shiftDown_inj h2_ne_u hu_ne_wR.symm e)⟩
    have hmem2 : (f2 (G.edges[k]'hk).1, f2 (G.edges[k]'hk).2) ∈ H_uw.edges :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem1, by simp [hnw1]⟩, rfl⟩
    rcases List.getElem_of_mem hmem2 with ⟨idx, hidx, hget⟩
    exact ⟨idx, hidx, hget⟩
  have hedge_Huw_to_G : ∀ idx (hidx : idx < H_uw.edges.length),
      ∃ (k : Nat) (hk : k < G.edges.length), k ≠ j1 ∧ k ≠ j2 ∧ k ≠ jw ∧
        H_uw.edges[idx]'hidx = (f2 (G.edges[k]'hk).1, f2 (G.edges[k]'hk).2) := by
    intro idx hidx
    have hm2 : H_uw.edges[idx]'hidx ∈ H_uw.edges := List.getElem_mem hidx
    rcases List.mem_map.mp hm2 with ⟨e1, he1f, he1_eq⟩
    rcases List.mem_filter.mp he1f with ⟨he1m, he1nw1⟩
    rcases List.mem_map.mp he1m with ⟨e0, he0f, rfl⟩
    rcases List.mem_filter.mp he0f with ⟨he0m, he0nu⟩
    rcases List.getElem_of_mem he0m with ⟨k, hk, hgk⟩
    have hnu : edgeIncident (G.edges[k]'hk) u = false := by rw [hgk]; simpa using he0nu
    have h1_ne_u : (G.edges[k]'hk).1 ≠ u := fun e => by simp [edgeIncident, e] at hnu
    have h2_ne_u : (G.edges[k]'hk).2 ≠ u := fun e => by simp [edgeIncident, e] at hnu
    have hnw1 : edgeIncident (shiftDownVert u (G.edges[k]'hk).1, shiftDownVert u (G.edges[k]'hk).2) w1 = false := by
      rw [hgk]; simpa using he1nw1
    have hnw : edgeIncident (G.edges[k]'hk) wR = false := by
      have h1ne : (G.edges[k]'hk).1 ≠ wR := fun e => by simp [edgeIncident, e, w1] at hnw1
      have h2ne : (G.edges[k]'hk).2 ≠ wR := fun e => by simp [edgeIncident, e, w1] at hnw1
      simp [edgeIncident, h1ne, h2ne]
    refine ⟨k, hk, ?_, ?_, ?_, by rw [← he1_eq, hgk]⟩
    · intro e; subst e; rcases he1 with h' | h' <;> simp [edgeIncident, h'] at hnu
    · intro e; subst e; rcases he2 with h' | h' <;> simp [edgeIncident, h'] at hnu
    · intro e; subst e; rcases hew with h' | h' <;> simp [edgeIncident, h'] at hnw
  -- Build var-equiv `φ` so `F2 (fun y => env (φ y)) = F_fact env`!
  let mapEdge (k : Nat) : Nat :=
    if hk : k < G.edges.length then
      if hne : k ≠ j1 ∧ k ≠ j2 ∧ k ≠ jw then
        2 + H_uw.n + Classical.choose (hedge_G_to_Huw k hk hne.1 hne.2.1 hne.2.2)
      else 1
    else 1
  let φ (y : Nat) : Nat :=
    if y = wR then 0
    else if y = G.n + jw then 1
    else if y < G.n then 2 + f2 y
    else mapEdge (y - G.n)
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
  have hge_notSuw : ∀ y, H_uw.n ≤ y → y ∉ S_uw := fun y hy hm => by have := hSuw_lt y hm; omega
  have hinc_jw_wR : edgeIncident (G.edges[jw]'hjw) wR = true := by rcases hew with h' | h' <;> simp [edgeIncident, h']
  have hinc_j2_u : edgeIncident (G.edges[j2]'hj2) u = true := by rcases he2 with h' | h' <;> simp [edgeIncident, h']
  have hinc_j2_hR : edgeIncident (G.edges[j2]'hj2) hR = true := by rcases he2 with h' | h' <;> simp [edgeIncident, h']
  have hmem_Suw : ∀ v, v ≠ u → v ≠ wR → (f2 v ∈ S_uw ↔ v ∈ S ∧ v ≠ hR) := fun v h1 h2 => by
    simp only [S_uw, List.mem_map, mem_erase_iff_of_nodup S hR _ hS.1]
    constructor
    · rintro ⟨a, ⟨haS, hahR⟩, heq⟩
      have ha_eq : a = v := by have := congrArg g2 heq; rwa [hgf2 a (hS_ne_u a haS) (hS_ne_wR a haS), hgf2 v h1 h2] at this
      subst ha_eq; exact ⟨haS, hahR⟩
    · rintro ⟨hvS, hvhR⟩; exact ⟨v, ⟨hvS, hvhR⟩, rfl⟩
  have hvar_eq : ∀ env : Nat → Bool, F2 (fun y => env (φ y)) = F_fact env := by
    intro env
    apply Bool.eq_iff_iff.mpr
    simp only [F2, F1, F0, F_fact, F_hR2, shiftFn, restrictFn, pinSwitches_eval, Bool.and_eq_true, Bool.or_eq_true]
    rw [protectedFn_iff, protectedFn_iff]
    let E1 : Nat → Bool := fun y =>
      if y ∈ S then false
      else update (update (update (fun z => env (φ z)) (G.n + j2) true) (G.n + j1) false) u false y
    let E2 : Nat → Bool := fun y =>
      if y ∈ S_uw then false
      else update (fun z => env (z + 2)) hR2 true y
    change (∀ v < G.n, E1 v = true ∨ ∃ (k : Nat) (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) v = true ∧ E1 (G.n + k) = true) ↔
           ((∀ y < H_uw.n, E2 y = true ∨ ∃ (idx : Nat) (hidx : idx < H_uw.edges.length), edgeIncident (H_uw.edges[idx]'hidx) y = true ∧ E2 (H_uw.n + idx) = true) ∧
            (env 0 = true ∨ env 1 = true))
    constructor
    · intro hG
      constructor
      · intro y hy
        let v := g2 y
        have hv_lt : v < G.n := hg2_lt y hy
        have hvu : v ≠ u := (hg2_ne y).1
        have hvw : v ≠ wR := (hg2_ne y).2
        have hfv : f2 v = y := hfg2 y
        by_cases hvhR : v = hR
        · left; have hy_eq : y = hR2 := by rw [← hfv, hvhR]
          rw [hy_eq]; simp [E2, hhR2_not_Suw, update]
        · rcases hG v hv_lt with hsw | ⟨k, hk, hinc_kv, hEk⟩
          · left
            by_cases hvS : v ∈ S
            · simp [E1, hvS] at hsw
            · have hyNot : y ∉ S_uw := by rw [← hfv, hmem_Suw v hvu hvw]; simp [hvS]
              have hyNe : y ≠ hR2 := fun e => hvhR (by rw [← hfv] at e; have := congrArg g2 e; rwa [hgf2 v hvu hvw, hgf2 hR hu_ne_hR.symm hhR_ne_wR] at this)
              simp only [E1, hvS, ite_false, update, hvu, show v ≠ G.n + j1 by omega, show v ≠ G.n + j2 by omega,
                         φ, hvw, show v ≠ G.n + jw by omega, hv_lt, hfv] at hsw
              simp only [E2, hyNot, ite_false, update, hyNe]
              rwa [Nat.add_comm]
          · have hkj1 : k ≠ j1 := fun e => by
              subst e; simp [E1, hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega] at hEk
            have hkj2 : k ≠ j2 := fun e => by
              subst e; rcases he2 with h' | h' <;> rw [h', edgeIncident_iff] at hinc_kv <;> dsimp only at hinc_kv <;>
              rcases hinc_kv with a | a <;> (first | exact hvu a.symm | exact hvhR a.symm)
            have hkjw : k ≠ jw := fun e => by
              subst e; rcases hew with h' | h' <;> rw [h', edgeIncident_iff] at hinc_kv <;> dsimp only at hinc_kv <;>
              rcases hinc_kv with a | a <;> (first | exact hvhR a.symm | exact hvw a.symm)
            have hsp := Classical.choose_spec (hedge_G_to_Huw k hk hkj1 hkj2 hkjw)
            let idx := Classical.choose (hedge_G_to_Huw k hk hkj1 hkj2 hkjw)
            have hidx : idx < H_uw.edges.length := hsp.1
            have hget : H_uw.edges[idx]'hidx = (f2 (G.edges[k]'hk).1, f2 (G.edges[k]'hk).2) := hsp.2
            have hinc_y : edgeIncident (H_uw.edges[idx]'hidx) y = true := by
              rw [hget, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_kv
              rcases hinc_kv with a | a; left; rw [a, hfv]; right; rw [a, hfv]
            have hne3 : k ≠ j1 ∧ k ≠ j2 ∧ k ≠ jw := ⟨hkj1, hkj2, hkjw⟩
            have hme : mapEdge k = 2 + H_uw.n + idx := by
              dsimp only [mapEdge, idx]; rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hne3)]
            simp only [E1, hge_notS (G.n + k) (by omega), ite_false, update, show G.n + k ≠ u by omega,
                       show G.n + k ≠ G.n + j1 by omega, show G.n + k ≠ G.n + j2 by omega,
                       φ, show G.n + k ≠ wR by omega, show G.n + k ≠ G.n + jw by omega,
                       show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hme] at hEk
            have hne_hr2 : H_uw.n + idx ≠ hR2 := by have : hR2 < H_uw.n := hhR2; omega
            right; refine ⟨idx, hidx, hinc_y, ?_⟩
            simp only [E2, hge_notSuw (H_uw.n + idx) (by omega), ite_false, update, hne_hr2]
            have hadd : H_uw.n + idx + 2 = 2 + H_uw.n + idx := by omega
            rw [hadd]; exact hEk
      · -- Clause `wR`: either `env 0 = true` or `env 1 = true`!
        rcases hG wR hwR with hsw | ⟨k, hk, hinc_kw, hEk⟩
        · left
          simp only [E1, hwR_not_S, ite_false, update, hu_ne_wR.symm, show wR ≠ G.n + j1 by omega,
                     show wR ≠ G.n + j2 by omega, φ, ite_true] at hsw
          exact hsw
        · right
          have hkw : k = jw := honly_wR k hk hinc_kw
          subst hkw
          simp only [E1, hge_notS (G.n + k) (by omega), ite_false, update, show G.n + k ≠ u by omega,
                     show G.n + k ≠ G.n + j1 by omega, show G.n + k ≠ G.n + j2 by omega,
                     φ, show G.n + k ≠ wR by omega, ite_true] at hEk
          exact hEk
    · rintro ⟨hH, hw01⟩ v hv
      by_cases hvu : v = u
      · rw [hvu]; right; refine ⟨j2, hj2, hinc_j2_u, ?_⟩
        simp [E1, hge_notS (G.n + j2) (by omega), update, show G.n + j2 ≠ u by omega, hj12.symm]
      · by_cases hvhR : v = hR
        · rw [hvhR]; right; refine ⟨j2, hj2, hinc_j2_hR, ?_⟩
          simp [E1, hge_notS (G.n + j2) (by omega), update, show G.n + j2 ≠ u by omega, hj12.symm]
        · by_cases hvw : v = wR
          · rw [hvw]; rcases hw01 with h0 | h1
            · left; simp [E1, hwR_not_S, update, hu_ne_wR.symm, show wR ≠ G.n + j1 by omega, show wR ≠ G.n + j2 by omega, φ, h0]
            · right; refine ⟨jw, hjw, hinc_jw_wR, ?_⟩
              simp [E1, hge_notS (G.n + jw) (by omega), update, show G.n + jw ≠ u by omega,
                    hj1w.symm, hj2w.symm, φ, show G.n + jw ≠ wR by omega, h1]
          · let y := f2 v
            have hy_lt : y < H_uw.n := hf2_lt v hv hvu hvw
            have hy_ne : y ≠ hR2 := fun e => hvhR (by have := congrArg g2 e; rwa [hgf2 v hvu hvw, hgf2 hR hu_ne_hR.symm hhR_ne_wR] at this)
            rcases hH y hy_lt with hsw | ⟨idx, hidx, hinc_y, hEi⟩
            · left
              by_cases hvS : v ∈ S
              · have hyS : y ∈ S_uw := (hmem_Suw v hvu hvw).mpr ⟨hvS, hvhR⟩
                simp [E2, hyS] at hsw
              · have hyNot : y ∉ S_uw := by rw [hmem_Suw v hvu hvw]; simp [hvS]
                simp only [E2, hyNot, ite_false, update, hy_ne] at hsw
                simp only [E1, hvS, ite_false, update, hvu, show v ≠ G.n + j1 by omega, show v ≠ G.n + j2 by omega,
                           φ, hvw, show v ≠ G.n + jw by omega, hv]
                simpa [y, Nat.add_comm] using hsw
            · rcases hedge_Huw_to_G idx hidx with ⟨k, hk, hkj1, hkj2, hkjw, hget⟩
              have hsp := Classical.choose_spec (hedge_G_to_Huw k hk hkj1 hkj2 hkjw)
              have hidx_eq : Classical.choose (hedge_G_to_Huw k hk hkj1 hkj2 hkjw) = idx :=
                nodup_getElem_inj H_uw.wf_nodup hsp.1 hidx (hsp.2.trans hget.symm)
              have hinc_kv : edgeIncident (G.edges[k]'hk) v = true := by
                rw [hget, edgeIncident_iff] at hinc_y
                have hnu : edgeIncident (G.edges[k]'hk) u = false := by
                  cases hc : edgeIncident (G.edges[k]'hk) u; rfl; rcases honly_u k hk hc with rfl | rfl <;> contradiction
                have hnw : edgeIncident (G.edges[k]'hk) wR = false := by
                  cases hc : edgeIncident (G.edges[k]'hk) wR; rfl; exact (hkjw (honly_wR k hk hc)).elim
                have h1u : (G.edges[k]'hk).1 ≠ u := fun e => by simp [edgeIncident, e] at hnu
                have h2u : (G.edges[k]'hk).2 ≠ u := fun e => by simp [edgeIncident, e] at hnu
                have h1w : (G.edges[k]'hk).1 ≠ wR := fun e => by simp [edgeIncident, e] at hnw
                have h2w : (G.edges[k]'hk).2 ≠ wR := fun e => by simp [edgeIncident, e] at hnw
                rw [edgeIncident_iff]; rcases hinc_y with a | a
                · left; have := congrArg g2 a; rwa [hgf2 _ h1u h1w, hgf2 v hvu hvw] at this
                · right; have := congrArg g2 a; rwa [hgf2 _ h2u h2w, hgf2 v hvu hvw] at this
              have hne_hr2 : H_uw.n + idx ≠ hR2 := by have : hR2 < H_uw.n := hhR2; omega
              simp only [E2, hge_notSuw (H_uw.n + idx) (by omega), ite_false, update, hne_hr2] at hEi
              have hne3 : k ≠ j1 ∧ k ≠ j2 ∧ k ≠ jw := ⟨hkj1, hkj2, hkjw⟩
              have hme : mapEdge k = 2 + H_uw.n + idx := by
                dsimp only [mapEdge]; rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hne3), hidx_eq]
              right; refine ⟨k, hk, hinc_kv, ?_⟩
              simp only [E1, hge_notS (G.n + k) (by omega), ite_false, update, show G.n + k ≠ u by omega,
                         show G.n + k ≠ G.n + j1 by omega, show G.n + k ≠ G.n + j2 by omega,
                         φ, show G.n + k ≠ wR by omega, show G.n + k ≠ G.n + jw by omega,
                         show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hme]
              have hadd : 2 + H_uw.n + idx = H_uw.n + idx + 2 := by omega
              rw [hadd]; exact hEi
  have hlb_F2 : FcLB F2 (B3 + (1 - (S_uw.length - (S_uw.filter (fun v => !decide (H_uw.adj hR2 v))).length)) + 2) :=
    fcLB_of_var_equiv φ hlb_fact hvar_eq
  have hnc_F2 : NonConst F2 :=
    nonConst_of_var_equiv φ (by
      rcases exists_true_of_nonConst hnc_hR2 with ⟨e1, he1⟩
      refine ⟨fun z => if z < 2 then true else e1 (z - 2), fun _ => false, ?_⟩
      have h1 : F_fact (fun z => if z < 2 then true else e1 (z - 2)) = true := by
        simp only [F_fact, shiftFn, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨?_, Or.inl rfl⟩
        have heq : (fun y => if y + 2 < 2 then true else e1 (y + 2 - 2)) = e1 := by
          funext y; simp only [show ¬ (y + 2 < 2) by omega, ite_false, Nat.add_sub_cancel]
        rw [heq]; exact he1
      have h2 : F_fact (fun _ => false) = false := by simp [F_fact]
      rw [h1, h2]; simp) hvar_eq
  -- Step 4: `PIN_1(e_2 = true)` on `F1` (`+1`), then `PIN_1(e_1 = false)` on `F0` (`+1`)!
  have hdep_j2 : DependsOn F1 (G.n + j2) := by
    refine ⟨fun _ => true, ?_⟩
    have hf : F1 (update (fun _ => true) (G.n + j2) false) = false := by
      cases hc : F1 (update (fun _ => true) (G.n + j2) false)
      · rfl
      · exfalso; simp only [F1, F0, restrictFn, pinSwitches_eval] at hc
        rcases (protectedFn_iff G _).mp hc u hu with hsw | ⟨k, hk, hinc_ku, hEk⟩
        · by_cases huS : u ∈ S <;> simp [huS, update] at hsw
        · rcases honly_u k hk hinc_ku with rfl | rfl
          · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega] at hEk
          · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hj12.symm] at hEk
    have ht : F1 (update (fun _ => true) (G.n + j2) true) = true := by
      simp only [F1, F0, restrictFn, pinSwitches_eval]; apply (protectedFn_iff G _).mpr
      intro v hv
      by_cases hvu : v = u
      · rw [hvu]; right; refine ⟨j2, hj2, hinc_j2_u, ?_⟩
        simp [hge_notS (G.n + j2) (by omega), update, show G.n + j2 ≠ u by omega, hj12.symm]
      · by_cases hvS : v ∈ S
        · rcases (hS.2 v hvS).2.2 with ⟨wv, _, hvwv, hwv_deg⟩
          rcases adj_iff_exists_edge.mp hvwv with ⟨kw, hkw, hekw⟩
          have hkw_ne_j1 : kw ≠ j1 := fun e => by
            subst e; rcases he1 with a | a <;> rcases hekw with b | b <;> rw [a] at b
            · have : wv = hL := (congrArg Prod.snd b).symm; subst this; have := hS_deg3 wv hhL_S; omega
            · have : wv = u := (congrArg Prod.fst b).symm; subst this; omega
            · have : wv = u := (congrArg Prod.snd b).symm; subst this; omega
            · have : wv = hL := (congrArg Prod.fst b).symm; subst this; have := hS_deg3 wv hhL_S; omega
          have hinc_kwv : edgeIncident (G.edges[kw]'hkw) v = true := by rcases hekw with h' | h' <;> simp [edgeIncident, h']
          right; refine ⟨kw, hkw, hinc_kwv, ?_⟩
          by_cases hkj2 : kw = j2
          · subst hkj2; simp [hge_notS (G.n + kw) (by omega), update, show G.n + kw ≠ u by omega, hkw_ne_j1]
          · simp [hge_notS (G.n + kw) (by omega), update, show G.n + kw ≠ u by omega, hkw_ne_j1, hkj2]
        · left; simp [hvS, update, hvu, show v ≠ G.n + j1 by omega, show v ≠ G.n + j2 by omega]
    rw [hf, ht]; simp
  have hlb_F1 : FcLB F1 (B3 + (1 - (S_uw.length - (S_uw.filter (fun v => !decide (H_uw.adj hR2 v))).length)) + 3) :=
    pin1_add (a := true) hdep_j2 hnc_F2 hlb_F2
  have hdep_j1 : DependsOn F0 (G.n + j1) := by
    refine ⟨update (fun _ => true) (G.n + j2) false, ?_⟩
    have hf : F0 (update (update (fun _ => true) (G.n + j2) false) (G.n + j1) false) = false := by
      cases hc : F0 (update (update (fun _ => true) (G.n + j2) false) (G.n + j1) false)
      · rfl
      · exfalso; simp only [F0, restrictFn, pinSwitches_eval] at hc
        rcases (protectedFn_iff G _).mp hc u hu with hsw | ⟨k, hk, hinc_ku, hEk⟩
        · by_cases huS : u ∈ S <;> simp [huS, update] at hsw
        · rcases honly_u k hk hinc_ku with rfl | rfl
          · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega] at hEk
          · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hj12.symm] at hEk
    have ht : F0 (update (update (fun _ => true) (G.n + j2) false) (G.n + j1) true) = true := by
      simp only [F0, restrictFn, pinSwitches_eval]; apply (protectedFn_iff G _).mpr
      intro v hv
      by_cases hvu : v = u
      · rw [hvu]; right; refine ⟨j1, hj1, by rcases he1 with h' | h' <;> simp [edgeIncident, h'], ?_⟩
        simp [hge_notS (G.n + j1) (by omega), update, show G.n + j1 ≠ u by omega]
      · by_cases hvS : v ∈ S
        · rcases (hS.2 v hvS).2.2 with ⟨wv, _, hvwv, hwv_deg⟩
          rcases adj_iff_exists_edge.mp hvwv with ⟨kw, hkw, hekw⟩
          have hkw_ne_j2 : kw ≠ j2 := fun e => by
            subst e; rcases he2 with a | a <;> rcases hekw with b | b <;> rw [a] at b
            · have : wv = hR := (congrArg Prod.snd b).symm; subst this; have := hS_deg3 wv hhR_S; omega
            · have : wv = u := (congrArg Prod.fst b).symm; subst this; omega
            · have : wv = u := (congrArg Prod.snd b).symm; subst this; omega
            · have : wv = hR := (congrArg Prod.fst b).symm; subst this; have := hS_deg3 wv hhR_S; omega
          have hinc_kwv : edgeIncident (G.edges[kw]'hkw) v = true := by rcases hekw with h' | h' <;> simp [edgeIncident, h']
          right; refine ⟨kw, hkw, hinc_kwv, ?_⟩
          by_cases hkj1 : kw = j1
          · subst hkj1; simp [hge_notS (G.n + kw) (by omega), update, show G.n + kw ≠ u by omega]
          · simp [hge_notS (G.n + kw) (by omega), update, show G.n + kw ≠ u by omega, hkw_ne_j2, hkj1]
        · left; simp [hvS, update, hvu, show v ≠ G.n + j1 by omega, show v ≠ G.n + j2 by omega]
    rw [hf, ht]; simp
  exact pin1_add (a := false) hdep_j1 (dependsOn_nonConst hdep_j2) hlb_F1

/-! ## Section 4: Universal Lemma P2 for Pinned Protected Graphs (`pinSwitches_no_three_cof`) -/

/-- **Universal Lemma P2 (`pinSwitches_no_three_cof`):**
    Applies uniformly to ALL reduced pseudoforests (Theorem 8 Step 4), ALL roses (`k ≥ 2`, Theorem 9(1)),
    and ALL barbells (Theorem 9(2))!
    Whenever:
    1. `S ⊆ [0, G.n)`,
    2. every vertex `v < G.n` has `1 ≤ G.deg v`,
    3. every pinned vertex `v ∈ S` has `3 ≤ G.deg v`, and
    4. every degree-1 leaf's neighbor is in `S`,
    NO two distinct essential variables `(p, q)` of `pinSwitches (protectedFn G) S` have 3 equal cofactors! -/
theorem pinSwitches_no_three_cof {G : FinGraph} {S : List Nat}
    (hS_lt : ∀ v ∈ S, v < G.n)
    (hdeg1 : ∀ v < G.n, 1 ≤ G.deg v)
    (hS_deg3 : ∀ v ∈ S, 3 ≤ G.deg v)
    (hleaf_hub : ∀ v < G.n, G.deg v = 1 → ∀ u, G.adj u v → u ∈ S) :
    ∀ p q : Nat, p ≠ q →
      DependsOn (pinSwitches (protectedFn G) S) p →
      DependsOn (pinSwitches (protectedFn G) S) q →
      ∀ a b : Bool,
        ¬ (restrictFn (restrictFn (pinSwitches (protectedFn G) S) p a) q false =
           restrictFn (restrictFn (pinSwitches (protectedFn G) S) p a) q true ∧
           restrictFn (restrictFn (pinSwitches (protectedFn G) S) p a) q b =
           restrictFn (restrictFn (pinSwitches (protectedFn G) S) p (!a)) q b) := by
  let F := pinSwitches (protectedFn G) S
  -- Clause literal membership predicate `inClause c y`:
  let inClause (c y : Nat) : Prop :=
    (y = c ∧ c ∉ S) ∨ ∃ (j : Nat) (hj : j < G.edges.length), y = G.n + j ∧ edgeIncident (G.edges[j]'hj) c = true
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  have hF_iff : ∀ env, F env = true ↔ ∀ c < G.n, ∃ y, inClause c y ∧ env y = true := by
    intro env; simp only [F, pinSwitches_eval, protectedFn_iff]
    constructor
    · intro h c hc; rcases h c hc with h1 | ⟨j, hj, hinc, h2⟩
      · by_cases hcS : c ∈ S
        · simp [hcS] at h1
        · simp [hcS] at h1; exact ⟨c, Or.inl ⟨rfl, hcS⟩, h1⟩
      · simp [hge_notS (G.n + j) (by omega)] at h2
        exact ⟨G.n + j, Or.inr ⟨j, hj, rfl, hinc⟩, h2⟩
    · intro h c hc; rcases h c hc with ⟨y, (⟨rfl, hcS⟩ | ⟨j, hj, rfl, hinc⟩), hy⟩
      · left; simp [hcS, hy]
      · right; exact ⟨j, hj, hinc, by simp [hge_notS (G.n + j) (by omega), hy]⟩
  -- Every essential variable `x` of `F` appears in at least one clause (`x < G.n ∧ x ∉ S`, or `x = G.n + j`)!
  have hdep_class : ∀ x, DependsOn F x → (x < G.n ∧ x ∉ S) ∨ ∃ (j : Nat) (hj : j < G.edges.length), x = G.n + j := by
    intro x ⟨env, hne⟩
    by_cases hx : x < G.n
    · by_cases hxS : x ∈ S
      · exfalso; apply hne; simp only [F, pinSwitches_eval]
        congr 1; funext y; by_cases hyx : y = x
        · subst hyx; simp [hxS]
        · by_cases hyS : y ∈ S <;> simp [hyS, update, hyx]
      · exact Or.inl ⟨hx, hxS⟩
    · by_cases hxe : x < G.n + G.edges.length
      · exact Or.inr ⟨x - G.n, by omega, by omega⟩
      · exfalso; apply hne
        have hev : ∀ b, F (update env x b) = F env := fun b => by
          apply Bool.eq_iff_iff.mpr; rw [hF_iff, hF_iff]
          have hin_ne : ∀ c < G.n, ∀ y, inClause c y → y ≠ x := fun c hc y hy => by
            rcases hy with ⟨rfl, _⟩ | ⟨j, hj, rfl, _⟩ <;> omega
          constructor <;> (intro h c hc; rcases h c hc with ⟨y, hy, he⟩; exact ⟨y, hy, by simpa [update, hin_ne c hc y hy] using he⟩)
        rw [hev false, hev true]
  -- Fact 1: No two distinct clauses `c' ≠ c` satisfy `inClause c' ⊆ inClause c`!
  have hno_sub : ∀ c < G.n, ∀ c' < G.n, c' ≠ c → ∃ z, inClause c' z ∧ ¬ inClause c z := by
    intro c hc c' hc' hne
    by_cases hc'S : c' ∈ S
    · -- `c' ∈ S` has `G.deg c' ≥ 3`; at most 1 edge of `c'` is incident to `c`!
      have hd3 := hS_deg3 c' hc'S
      -- Filter incident edges of `c'` that are NOT incident to `c` (at most 1 is incident to `c`)!
      have hex : ∃ j ∈ incidentEdgeIdxs G.edges c', ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) c = false := by
        apply Classical.byContradiction; intro hnone
        have hall : ∀ j ∈ incidentEdgeIdxs G.edges c', ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) c = true := by
          intro j hj; rcases (mem_incidentEdgeIdxs_iff G.edges c' j).mp hj with ⟨hj_lt, _⟩
          refine ⟨hj_lt, ?_⟩; cases hc_e : edgeIncident (G.edges[j]'hj_lt) c
          · exact (hnone ⟨j, hj, hj_lt, hc_e⟩).elim
          · rfl
        have hlen : (incidentEdgeIdxs G.edges c').length ≤ 1 := by
          cases hL : incidentEdgeIdxs G.edges c' with
          | nil => simp
          | cons j1 r =>
            cases r with
            | nil => simp
            | cons j2 t =>
              exfalso
              have hnd := incidentEdgeIdxs_nodup G.edges c'; rw [hL] at hnd
              have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
              have hm1 : j1 ∈ incidentEdgeIdxs G.edges c' := by rw [hL]; exact List.mem_cons_self ..
              have hm2 : j2 ∈ incidentEdgeIdxs G.edges c' := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              rcases (mem_incidentEdgeIdxs_iff G.edges c' j1).mp hm1 with ⟨hj1, h1c'⟩
              rcases (mem_incidentEdgeIdxs_iff G.edges c' j2).mp hm2 with ⟨hj2, h2c'⟩
              rcases hall j1 hm1 with ⟨_, h1c⟩; rcases hall j2 hm2 with ⟨_, h2c⟩
              have he1 : G.edges[j1]'hj1 = (c', c) ∨ G.edges[j1]'hj1 = (c, c') := by
                rw [edgeIncident_iff] at h1c' h1c
                rcases h1c' with a | a <;> rcases h1c with b | b
                · exact (hne (a.symm.trans b)).elim
                · exact Or.inl (Prod.ext a b)
                · exact Or.inr (Prod.ext b a)
                · exact (hne (a.symm.trans b)).elim
              have he2 : G.edges[j2]'hj2 = (c', c) ∨ G.edges[j2]'hj2 = (c, c') := by
                rw [edgeIncident_iff] at h2c' h2c
                rcases h2c' with a | a <;> rcases h2c with b | b
                · exact (hne (a.symm.trans b)).elim
                · exact Or.inl (Prod.ext a b)
                · exact Or.inr (Prod.ext b a)
                · exact (hne (a.symm.trans b)).elim
              exact hj12 (unique_edge_of_endpoints hj1 hj2 he1 he2)
        change G.deg c' ≤ 1 at hlen; omega
      rcases hex with ⟨j, hjm, hj, hnot_c⟩
      have hinc_c' := ((mem_incidentEdgeIdxs_iff G.edges c' j).mp hjm).2
      refine ⟨G.n + j, Or.inr ⟨j, hj, rfl, hinc_c'⟩, ?_⟩
      rintro (⟨heq, _⟩ | ⟨k, hk, heq, hinc_kc⟩)
      · omega
      · have hkj : k = j := by omega
        subst hkj; rw [hnot_c] at hinc_kc; cases hinc_kc
    · refine ⟨c', Or.inl ⟨rfl, hc'S⟩, ?_⟩
      rintro (⟨heq, _⟩ | ⟨j, _, heq, _⟩); exact hne heq; omega
  -- Fact 2: `∀ c' ≠ c`, if `∀ z, inClause c' z → inClause c z ∨ z = p`, then `p = c' ∧ G.deg c' = 1 ∧ G.adj c c'`!
  have hsub_plus1 : ∀ c < G.n, ∀ c' < G.n, c' ≠ c → ∀ p,
      (∀ z, inClause c' z → inClause c z ∨ z = p) → p = c' ∧ G.deg c' = 1 ∧ G.adj c c' := by
    intro c hc c' hc' hne p hcov
    by_cases hc'S : c' ∈ S
    · exfalso
      have hd3 := hS_deg3 c' hc'S
      -- Every incident edge `j` of `c'` is EITHER incident to `c` (at most 1!) OR has `G.n + j = p` (at most 1!): contradicts `G.deg c' ≥ 3`!
      have hle2 : (incidentEdgeIdxs G.edges c').length ≤ 2 := by
        let filt := (incidentEdgeIdxs G.edges c').filter (fun j => G.n + j != p)
        have hfilt_le1 : filt.length ≤ 1 := by
          cases hF_l : filt with
          | nil => simp
          | cons j1 r =>
            cases r with
            | nil => simp
            | cons j2 t =>
              exfalso
              have hnd : filt.Nodup := nodup_filter (fun j => G.n + j != p) (incidentEdgeIdxs_nodup G.edges c')
              rw [hF_l] at hnd
              have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
              have hm1 : j1 ∈ filt := by rw [hF_l]; exact List.mem_cons_self ..
              have hm2 : j2 ∈ filt := by rw [hF_l]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              rcases List.mem_filter.mp hm1 with ⟨ha1, hne1⟩; rcases List.mem_filter.mp hm2 with ⟨ha2, hne2⟩
              rcases (mem_incidentEdgeIdxs_iff G.edges c' j1).mp ha1 with ⟨hj1, h1c'⟩
              rcases (mem_incidentEdgeIdxs_iff G.edges c' j2).mp ha2 with ⟨hj2, h2c'⟩
              have h1p : G.n + j1 ≠ p := by simpa using hne1
              have h2p : G.n + j2 ≠ p := by simpa using hne2
              have h1c : edgeIncident (G.edges[j1]'hj1) c = true := by
                rcases hcov (G.n + j1) (Or.inr ⟨j1, hj1, rfl, h1c'⟩) with (⟨e, _⟩ | ⟨k, hk, e, hi⟩) | e
                · omega
                · have : k = j1 := by omega
                  subst this; exact hi
                · exact (h1p e).elim
              have h2c : edgeIncident (G.edges[j2]'hj2) c = true := by
                rcases hcov (G.n + j2) (Or.inr ⟨j2, hj2, rfl, h2c'⟩) with (⟨e, _⟩ | ⟨k, hk, e, hi⟩) | e
                · omega
                · have : k = j2 := by omega
                  subst this; exact hi
                · exact (h2p e).elim
              have he1 : G.edges[j1]'hj1 = (c', c) ∨ G.edges[j1]'hj1 = (c, c') := by
                rw [edgeIncident_iff] at h1c' h1c
                rcases h1c' with a | a <;> rcases h1c with b | b
                · exact (hne (a.symm.trans b)).elim
                · exact Or.inl (Prod.ext a b)
                · exact Or.inr (Prod.ext b a)
                · exact (hne (a.symm.trans b)).elim
              have he2 : G.edges[j2]'hj2 = (c', c) ∨ G.edges[j2]'hj2 = (c, c') := by
                rw [edgeIncident_iff] at h2c' h2c
                rcases h2c' with a | a <;> rcases h2c with b | b
                · exact (hne (a.symm.trans b)).elim
                · exact Or.inl (Prod.ext a b)
                · exact Or.inr (Prod.ext b a)
                · exact (hne (a.symm.trans b)).elim
              exact hj12 (unique_edge_of_endpoints hj1 hj2 he1 he2)
        have hkeep_le1 : ((incidentEdgeIdxs G.edges c').filter (fun j => G.n + j == p)).length ≤ 1 := by
          cases hK : (incidentEdgeIdxs G.edges c').filter (fun j => G.n + j == p) with
          | nil => simp
          | cons j1 r =>
            cases r with
            | nil => simp
            | cons j2 t =>
              exfalso
              have hnd := nodup_filter (fun j => G.n + j == p) (incidentEdgeIdxs_nodup G.edges c'); rw [hK] at hnd
              have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
              have hm1 : j1 ∈ (incidentEdgeIdxs G.edges c').filter (fun j => G.n + j == p) := by rw [hK]; exact List.mem_cons_self ..
              have hm2 : j2 ∈ (incidentEdgeIdxs G.edges c').filter (fun j => G.n + j == p) := by rw [hK]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              have e1 : G.n + j1 = p := by simpa using (List.mem_filter.mp hm1).2
              have e2 : G.n + j2 = p := by simpa using (List.mem_filter.mp hm2).2
              omega
        have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter (fun x => !q x)).length + (L.filter q).length = L.length := by
          intro L q; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
        have hsp := haux (incidentEdgeIdxs G.edges c') (fun j => G.n + j == p)
        have hfeq : (incidentEdgeIdxs G.edges c').filter (fun j => !(G.n + j == p)) = filt := rfl
        rw [hfeq] at hsp; omega
      change G.deg c' ≤ 2 at hle2; omega
    · -- `c' ∉ S`: `c' ∈ inClause c'`, `c' ∉ inClause c`, so `p = c'`!
      have hpc' : p = c' := by
        rcases hcov c' (Or.inl ⟨rfl, hc'S⟩) with (⟨e, _⟩ | ⟨j, _, e, _⟩) | e
        · exact (hne e).elim
        · omega
        · exact e.symm
      subst hpc'
      -- Every incident edge `j` of `c'` has `G.n + j ≠ p` (`p = c' < G.n`), so `j` MUST be incident to `c`!
      have hall_c : ∀ j ∈ incidentEdgeIdxs G.edges p, ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) c = true := by
        intro j hj; rcases (mem_incidentEdgeIdxs_iff G.edges p j).mp hj with ⟨hj_lt, hinc_p⟩
        rcases hcov (G.n + j) (Or.inr ⟨j, hj_lt, rfl, hinc_p⟩) with (⟨e, _⟩ | ⟨k, hk, e, hinc_c⟩) | e
        · omega
        · have : k = j := by omega
          subst this; exact ⟨hj_lt, hinc_c⟩
        · omega
      have hle1 : (incidentEdgeIdxs G.edges p).length ≤ 1 := by
        cases hL : incidentEdgeIdxs G.edges p with
        | nil => simp
        | cons j1 r =>
          cases r with
          | nil => simp
          | cons j2 t =>
            exfalso
            have hnd := incidentEdgeIdxs_nodup G.edges p; rw [hL] at hnd
            have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
            have hm1 : j1 ∈ incidentEdgeIdxs G.edges p := by rw [hL]; exact List.mem_cons_self ..
            have hm2 : j2 ∈ incidentEdgeIdxs G.edges p := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            rcases (mem_incidentEdgeIdxs_iff G.edges p j1).mp hm1 with ⟨hj1, h1p⟩
            rcases (mem_incidentEdgeIdxs_iff G.edges p j2).mp hm2 with ⟨hj2, h2p⟩
            rcases hall_c j1 hm1 with ⟨_, h1c⟩; rcases hall_c j2 hm2 with ⟨_, h2c⟩
            have he1 : G.edges[j1]'hj1 = (p, c) ∨ G.edges[j1]'hj1 = (c, p) := by
              rw [edgeIncident_iff] at h1p h1c; rcases h1p with a | a <;> rcases h1c with b | b
              · exact (hne (a.symm.trans b)).elim
              · exact Or.inl (Prod.ext a b)
              · exact Or.inr (Prod.ext b a)
              · exact (hne (a.symm.trans b)).elim
            have he2 : G.edges[j2]'hj2 = (p, c) ∨ G.edges[j2]'hj2 = (c, p) := by
              rw [edgeIncident_iff] at h2p h2c; rcases h2p with a | a <;> rcases h2c with b | b
              · exact (hne (a.symm.trans b)).elim
              · exact Or.inl (Prod.ext a b)
              · exact Or.inr (Prod.ext b a)
              · exact (hne (a.symm.trans b)).elim
            exact hj12 (unique_edge_of_endpoints hj1 hj2 he1 he2)
      have hge1 := hdeg1 p hc'
      have hdeg_eq1 : G.deg p = 1 := by change (incidentEdgeIdxs G.edges p).length = 1; change 1 ≤ (incidentEdgeIdxs G.edges p).length at hge1; omega
      rcases deg_pos_exists_edge (by omega : 0 < G.deg p) with ⟨j, hj, hinc_p⟩
      rcases hall_c j ((mem_incidentEdgeIdxs_iff G.edges p j).mpr ⟨hj, hinc_p⟩) with ⟨_, hinc_c⟩
      have hadj : G.adj c p := by
        apply adj_iff_exists_edge.mpr; refine ⟨j, hj, ?_⟩
        rw [edgeIncident_iff] at hinc_p hinc_c
        rcases hinc_c with a | a <;> rcases hinc_p with b | b
        · exact (hne (b.symm.trans a)).elim
        · exact Or.inl (Prod.ext a b)
        · exact Or.inr (Prod.ext b a)
        · exact (hne (b.symm.trans a)).elim
      exact ⟨rfl, hdeg_eq1, hadj⟩
  -- Helper A: `DependsOn (restrictFn F p false) q` for EVERY pair `p ≠ q` of essential variables!
  have hdep_false : ∀ p q, p ≠ q → DependsOn F p → DependsOn F q → DependsOn (restrictFn F p false) q := by
    intro p q hpq hdp hdq
    -- Find a clause `c < G.n` with `inClause c q` AND `∀ c' < G.n, c' ≠ c → ∃ z, inClause c' z ∧ ¬ inClause c z ∧ z ≠ p`!
    have hex_c : ∃ c < G.n, inClause c q ∧ ∀ c' < G.n, c' ≠ c → ∃ z, inClause c' z ∧ ¬ inClause c z ∧ z ≠ p := by
      have hfrom_c : ∀ c < G.n, inClause c q →
          (¬ (p < G.n ∧ G.deg p = 1 ∧ G.adj c p)) →
          ∃ c' < G.n, inClause c' q ∧ ∀ c'' < G.n, c'' ≠ c' → ∃ z, inClause c'' z ∧ ¬ inClause c' z ∧ z ≠ p := by
        intro c hc hcq hnot_leaf
        refine ⟨c, hc, hcq, fun c'' hc'' hne => ?_⟩
        apply Classical.byContradiction; intro hnone
        have hcov : ∀ z, inClause c'' z → inClause c z ∨ z = p := fun z hz => by
          apply Classical.byContradiction; intro hnot; simp only [not_or] at hnot
          exact hnone ⟨z, hz, hnot.1, hnot.2⟩
        rcases hsub_plus1 c hc c'' hc'' hne p hcov with ⟨rfl, hd1, hadj⟩
        exact hnot_leaf ⟨hc'', hd1, hadj⟩
      rcases hdep_class q hdq with ⟨hq_lt, hq_notS⟩ | ⟨jq, hjq, rfl⟩
      · apply hfrom_c q hq_lt (Or.inl ⟨rfl, hq_notS⟩)
        rintro ⟨hp_lt, hp_deg1, hqp⟩
        exact hq_notS (hleaf_hub p hp_lt hp_deg1 q hqp)
      · -- `q = G.n + jq`: edge `jq` has endpoints `a ≠ b`; if `p` is a leaf of `a` (so `a ∈ S`), check `b`!
        let a := (G.edges[jq]'hjq).1; let b := (G.edges[jq]'hjq).2
        have hwf := G.wf_lt (G.edges[jq]'hjq) (List.getElem_mem hjq)
        have ha_in : inClause a (G.n + jq) := Or.inr ⟨jq, hjq, rfl, by simp [edgeIncident, a]⟩
        have hb_in : inClause b (G.n + jq) := Or.inr ⟨jq, hjq, rfl, by simp [edgeIncident, b]⟩
        by_cases hpa : p < G.n ∧ G.deg p = 1 ∧ G.adj a p
        · by_cases hpb : p = b
          · -- `q` IS the leaf edge `(a, p)` of `p`! Choose `c = p` (`inClause p p` and `inClause p q`)!
            refine ⟨p, hpa.1, hpb ▸ hb_in, fun c'' hc'' hne => ?_⟩
            rcases hno_sub p hpa.1 c'' hc'' hne with ⟨z, hz1, hz2⟩
            have hzp : z ≠ p := fun e => by
              rw [e] at hz2; apply hz2; exact Or.inl ⟨rfl, fun hm => by have := hS_deg3 p hm; omega⟩
            exact ⟨z, hz1, hz2, hzp⟩
          · -- `b ≠ p`, and `p` has unique neighbor `a ≠ b`, so `¬ G.adj b p`!
            apply hfrom_c b hwf.2.1 hb_in
            rintro ⟨_, _, hbp⟩; exact hwf.2.2 (eq_of_adj_leaf hpa.2.1 hpa.2.2 hbp).symm
        · exact hfrom_c a hwf.1 ha_in hpa
    rcases hex_c with ⟨c, hc, hcq, hsep⟩
    let env : Nat → Bool := fun y => !decide (inClause c y ∨ y = p)
    refine ⟨env, ?_⟩
    have hf : restrictFn F p false (update env q false) = false := by
      cases hval : restrictFn F p false (update env q false)
      · rfl
      · exfalso; rw [restrictFn, hF_iff] at hval
        rcases hval c hc with ⟨y, hyc, hye⟩
        by_cases hyp : y = p
        · subst hyp; simp [update] at hye
        · by_cases hyq : y = q
          · subst hyq; simp [update, hyp] at hye
          · simp [update, hyp, hyq, env, hyc] at hye
    have ht : restrictFn F p false (update env q true) = true := by
      rw [restrictFn, hF_iff]; intro c' hc'
      by_cases hc'c : c' = c
      · subst hc'c; exact ⟨q, hcq, by simp [update, hpq.symm]⟩
      · rcases hsep c' hc' hc'c with ⟨z, hzc', hnotc, hzp⟩
        refine ⟨z, hzc', ?_⟩
        by_cases hzq : z = q
        · subst hzq; simp [update, hzp]
        · simp [update, hzp, hzq, env, hnotc]
    rw [hf, ht]; simp
  -- Helper B: `DependsOn (restrictFn F p true) q ∨ DependsOn (restrictFn F q true) p` for EVERY `p ≠ q`!
  have hdep_true : ∀ p q, p ≠ q → DependsOn F p → DependsOn F q →
      DependsOn (restrictFn F p true) q ∨ DependsOn (restrictFn F q true) p := by
    intro p q hpq hdp hdq
    have hfrom_sep : ∀ x y, x ≠ y → (∃ c < G.n, inClause c y ∧ ¬ inClause c x) → DependsOn (restrictFn F x true) y := by
      intro x y hxy ⟨c, hc, hcy, hnotx⟩
      let env : Nat → Bool := fun z => !decide (inClause c z)
      refine ⟨env, ?_⟩
      have hf : restrictFn F x true (update env y false) = false := by
        cases hval : restrictFn F x true (update env y false)
        · rfl
        · exfalso; rw [restrictFn, hF_iff] at hval
          rcases hval c hc with ⟨z, hzc, hze⟩
          have hzx : z ≠ x := fun e => hnotx (e ▸ hzc)
          by_cases hzy : z = y
          · subst hzy; simp [update, hzx] at hze
          · simp [update, hzx, hzy, env, hzc] at hze
      have ht : restrictFn F x true (update env y true) = true := by
        rw [restrictFn, hF_iff]; intro c' hc'
        by_cases hc'c : c' = c
        · subst hc'c; exact ⟨y, hcy, by simp [update, hxy.symm]⟩
        · rcases hno_sub c hc c' hc' hc'c with ⟨z, hzc', hnotc⟩
          refine ⟨z, hzc', ?_⟩
          by_cases hzx : z = x
          · subst hzx; simp [update]
          · by_cases hzy : z = y
            · subst hzy; simp [update, hzx]
            · simp [update, hzx, hzy, env, hnotc]
      rw [hf, ht]; simp
    rcases hdep_class p hdp with ⟨hp_lt, hp_notS⟩ | ⟨jp, hjp, rfl⟩
    · rcases hdep_class q hdq with ⟨hq_lt, hq_notS⟩ | ⟨jq, hjq, rfl⟩
      · left; apply hfrom_sep p q hpq ⟨q, hq_lt, Or.inl ⟨rfl, hq_notS⟩, fun h => by
          rcases h with ⟨e, _⟩ | ⟨j, _, e, _⟩; exact hpq e; omega⟩
      · -- `p < G.n`, `q = G.n + jq`: `jq` has endpoints `a ≠ b`, pick one `≠ p`!
        have hwf := G.wf_lt (G.edges[jq]'hjq) (List.getElem_mem hjq)
        left; apply hfrom_sep p (G.n + jq) hpq
        by_cases h1 : (G.edges[jq]'hjq).1 = p
        · refine ⟨(G.edges[jq]'hjq).2, hwf.2.1, Or.inr ⟨jq, hjq, rfl, by simp [edgeIncident]⟩, ?_⟩
          rintro (⟨e, _⟩ | ⟨j, _, e, _⟩); exact hwf.2.2 (h1.trans e); omega
        · refine ⟨(G.edges[jq]'hjq).1, hwf.1, Or.inr ⟨jq, hjq, rfl, by simp [edgeIncident]⟩, ?_⟩
          rintro (⟨e, _⟩ | ⟨j, _, e, _⟩); exact h1 e.symm; omega
    · rcases hdep_class q hdq with ⟨hq_lt, hq_notS⟩ | ⟨jq, hjq, rfl⟩
      · have hwf := G.wf_lt (G.edges[jp]'hjp) (List.getElem_mem hjp)
        right; apply hfrom_sep q (G.n + jp) hpq.symm
        by_cases h1 : (G.edges[jp]'hjp).1 = q
        · refine ⟨(G.edges[jp]'hjp).2, hwf.2.1, Or.inr ⟨jp, hjp, rfl, by simp [edgeIncident]⟩, ?_⟩
          rintro (⟨e, _⟩ | ⟨j, _, e, _⟩); exact hwf.2.2 (h1.trans e); omega
        · refine ⟨(G.edges[jp]'hjp).1, hwf.1, Or.inr ⟨jp, hjp, rfl, by simp [edgeIncident]⟩, ?_⟩
          rintro (⟨e, _⟩ | ⟨j, _, e, _⟩); exact h1 e.symm; omega
      · -- Both `p = G.n + jp` and `q = G.n + jq` (`jp ≠ jq`): distinct simple edges have distinct endpoint sets!
        have hjpq : jp ≠ jq := fun e => hpq (by rw [e])
        have hwfq := G.wf_lt (G.edges[jq]'hjq) (List.getElem_mem hjq)
        have hex_not : ∃ c < G.n, edgeIncident (G.edges[jq]'hjq) c = true ∧ edgeIncident (G.edges[jp]'hjp) c = false := by
          apply Classical.byContradiction; intro hnone
          have h1 : edgeIncident (G.edges[jp]'hjp) (G.edges[jq]'hjq).1 = true := by
            cases hc : edgeIncident (G.edges[jp]'hjp) (G.edges[jq]'hjq).1
            · exact (hnone ⟨(G.edges[jq]'hjq).1, hwfq.1, by simp [edgeIncident], hc⟩).elim
            · rfl
          have h2 : edgeIncident (G.edges[jp]'hjp) (G.edges[jq]'hjq).2 = true := by
            cases hc : edgeIncident (G.edges[jp]'hjp) (G.edges[jq]'hjq).2
            · exact (hnone ⟨(G.edges[jq]'hjq).2, hwfq.2.1, by simp [edgeIncident], hc⟩).elim
            · rfl
          rw [edgeIncident_iff] at h1 h2
          have heq : G.edges[jp]'hjp = ((G.edges[jq]'hjq).1, (G.edges[jq]'hjq).2) ∨
                     G.edges[jp]'hjp = ((G.edges[jq]'hjq).2, (G.edges[jq]'hjq).1) := by
            rcases h1 with a | a <;> rcases h2 with b | b
            · exact (hwfq.2.2 (a.symm.trans b)).elim
            · exact Or.inl (Prod.ext a b)
            · exact Or.inr (Prod.ext b a)
            · exact (hwfq.2.2 (a.symm.trans b)).elim
          exact hjpq (unique_edge_of_endpoints hjp hjq heq (Or.inl rfl))
        rcases hex_not with ⟨c, hc, hinc_q, hnot_p⟩
        left; apply hfrom_sep (G.n + jp) (G.n + jq) hpq
        refine ⟨c, hc, Or.inr ⟨jq, hjq, rfl, hinc_q⟩, ?_⟩
        rintro (⟨e, _⟩ | ⟨k, hk, e, hinc_k⟩)
        · omega
        · have : k = jp := by omega
          subst this; rw [hnot_p] at hinc_k; cases hinc_k
  -- Combine Helpers A & B via `no_three_cof_of_either_dep`!
  intro p q hpq hdp hdq
  apply no_three_cof_of_either_dep hpq
  intro a b
  cases a
  · exact Or.inl (hdep_false p q hpq hdp hdq)
  · cases b
    · exact Or.inr (hdep_false q p hpq.symm hdq hdp)
    · exact hdep_true p q hpq hdp hdq

/-! ## Section 5: Edge Count = Vertex Count for All-Hairy-Cycle Pseudoforests -/

/-- If every component of `G` satisfies `IsHairyCycle`, then `G.edges.length = G.n`
    (hence for `1 ≤ cycleCount G`, `G.n ≥ 3` and `5 ≤ G.phi - S.length`)! -/
theorem hairy_all_edges_eq_n {G : FinGraph}
    (hall : ∀ u < G.n, ∃ cyc, IsHairyCycle G (compVerts G u) cyc) :
    G.edges.length = G.n := by
  -- Use `handshaking`: `∑_{v < G.n} G.deg v = 2 * G.edges.length`!
  -- Every vertex `v < G.n` is EITHER a degree-1 leaf (adj to unique non-leaf) OR a cycle vertex (`deg v = 2 + #leaf neighbors`)!
  have hclass : ∀ v < G.n, G.deg v = 1 ∨
      G.deg v = 2 + ((G.neighbors v).filter (fun w => decide (G.deg w = 1))).length := by
    intro v hv
    rcases hall v hv with ⟨cyc, hh⟩
    by_cases hvc : v ∈ cyc
    · right
      rcases List.getElem_of_mem hvc with ⟨i, hi, rfl⟩
      rcases hairy_cyc_neighbors hh hi with ⟨hneNP, hadjN, hadjP, _, hnb⟩
      let vN := cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
      let vP := cyc[(i + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
      let W := (G.neighbors (cyc[i]'hi)).filter (fun w => decide (G.deg w = 1))
      have hW_nd : W.Nodup := nodup_filter _ (neighbors_nodup G _)
      have hvN_notW : vN ∉ W := fun hm => by
        have hd1 : G.deg vN = 1 := by simpa [W] using (List.mem_filter.mp hm).2
        have h2 := (hairy_cyc_neighbors hh (Nat.mod_lt (i + 1) (by omega))).2.2.2.1
        dsimp only [vN] at hd1; omega
      have hvP_notW : vP ∉ W := fun hm => by
        have hd1 : G.deg vP = 1 := by simpa [W] using (List.mem_filter.mp hm).2
        have h2 := (hairy_cyc_neighbors hh (Nat.mod_lt (i + cyc.length - 1) (by omega))).2.2.2.1
        dsimp only [vP] at hd1; omega
      have hneNP' : vN ≠ vP := hneNP
      have hiff : ∀ w, w ∈ G.neighbors (cyc[i]'hi) ↔ w ∈ vN :: vP :: W := by
        intro w; simp only [List.mem_cons, mem_neighbors_iff, W, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro h; rcases hnb w h with rfl | rfl | ⟨_, hd1⟩
          exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨h, hd1⟩)
        · rintro (rfl | rfl | ⟨h, _⟩); exact hadjN; exact hadjP; exact h
      have hlen := nodup_length_eq (neighbors_nodup G _)
        (List.nodup_cons.mpr ⟨by simp [hneNP', hvN_notW], List.nodup_cons.mpr ⟨hvP_notW, hW_nd⟩⟩) hiff
      rw [← deg_eq_neighbors_length] at hlen; dsimp only [W] at hlen; simp at hlen; omega
    · left
      have hv_Vc : v ∈ compVerts G v := (compVerts_mem_iff G v v).mpr (reachable_refl hv)
      exact (hh.2.2.2.2.2 v hv_Vc hvc).1
  -- Sum over `L := List.range G.n`:
  -- `∑_{v < n} G.deg v = ∑_{v < n, deg v = 1} 1 + ∑_{v < n, deg v ≠ 1} (2 + #leaves(v))`
  -- `= 2 * |non-leaves| + |leaves| + ∑_{v < n, deg v ≠ 1} #leaves(v)`.
  -- And every leaf `w` (`deg w = 1`) has a UNIQUE neighbor `u`, which has `deg u ≥ 2` (since `u ∈ cyc`),
  -- so `∑_{v < n, deg v ≠ 1} #leaves(v) = |leaves|`!
  have hleaf_uniq : ∀ w < G.n, G.deg w = 1 → ∃ u, (u < G.n ∧ G.deg u ≠ 1 ∧ G.adj u w) ∧ ∀ u', u' < G.n ∧ G.deg u' ≠ 1 ∧ G.adj u' w → u' = u := by
    intro w hw hd1
    rcases hall w hw with ⟨cyc, hh⟩
    have hw_not_cyc : w ∉ cyc := fun hm => by
      rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩; have := (hairy_cyc_neighbors hh hi).2.2.2.1; omega
    have hw_Vc : w ∈ compVerts G w := (compVerts_mem_iff G w w).mpr (reachable_refl hw)
    rcases hh.2.2.2.2.2 w hw_Vc hw_not_cyc with ⟨_, u, hu_cyc, huw⟩
    rcases List.getElem_of_mem hu_cyc with ⟨i, hi, rfl⟩
    have hdu2 := (hairy_cyc_neighbors hh hi).2.2.2.1
    refine ⟨cyc[i]'hi, ⟨hairy_cyc_lt hh _ hu_cyc, by omega, huw⟩, fun u' ⟨_, _, hu'w⟩ => ?_⟩
    exact eq_of_adj_leaf hd1 huw hu'w
  have hsum_deg : ((List.range G.n).map (fun v => G.deg v)).sum = 2 * G.n := by
    let nonLeaves := (List.range G.n).filter (fun v => decide (G.deg v ≠ 1))
    let leaves := (List.range G.n).filter (fun v => decide (G.deg v = 1))
    -- First: `∑_{v ∈ L} f v = ∑_{v ∈ L.filter p} f v + ∑_{v ∈ L.filter (!p)} f v`!
    have hsplit_sum : ∀ (L : List Nat) (f : Nat → Nat) (p : Nat → Bool),
        (L.map f).sum = ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum := by
      intro L f p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.map_cons, List.sum_cons, List.filter_cons]; cases p a <;> simp <;> omega
    have h1 := hsplit_sum (List.range G.n) (fun v => G.deg v) (fun v => decide (G.deg v = 1))
    have hfilt_ne : (List.range G.n).filter (fun v => !decide (G.deg v = 1)) = nonLeaves := by
      apply List.filter_congr; intro v _; by_cases h : G.deg v = 1 <;> simp [h]
    rw [hfilt_ne] at h1
    change ((List.range G.n).map (fun v => G.deg v)).sum =
      (leaves.map (fun v => G.deg v)).sum + (nonLeaves.map (fun v => G.deg v)).sum at h1
    have hleaves_sum : (leaves.map (fun v => G.deg v)).sum = leaves.length := by
      have haux : ∀ L : List Nat, (∀ v ∈ L, G.deg v = 1) → (L.map (fun v => G.deg v)).sum = L.length := by
        intro L; induction L with | nil => intro _; rfl | cons a r ih =>
          intro h; simp [h a (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]; omega
      exact haux leaves (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
    have hnl_sum : (nonLeaves.map (fun v => G.deg v)).sum =
        2 * nonLeaves.length + (nonLeaves.map (fun v => ((G.neighbors v).filter (fun w => decide (G.deg w = 1))).length)).sum := by
      have haux : ∀ L : List Nat, (∀ v ∈ L, G.deg v = 2 + ((G.neighbors v).filter (fun w => decide (G.deg w = 1))).length) →
          (L.map (fun v => G.deg v)).sum = 2 * L.length + (L.map (fun v => ((G.neighbors v).filter (fun w => decide (G.deg w = 1))).length)).sum := by
        intro L; induction L with | nil => intro _; simp | cons a r ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := h a (List.mem_cons_self ..)
          have hr := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)); omega
      apply haux nonLeaves; intro v hv
      rcases List.mem_filter.mp hv with ⟨hvR, hne⟩
      have hdne : G.deg v ≠ 1 := decide_eq_true_eq.mp hne
      exact (hclass v (List.mem_range.mp hvR)).resolve_left hdne
    -- Double-count pairs `(u, w)` with `u ∈ nonLeaves`, `w ∈ leaves`, `G.adj u w`:
    have hdouble : ∀ (L : List Nat), L.Nodup → (∀ u ∈ L, u ∈ nonLeaves) →
        (L.map (fun u => ((G.neighbors u).filter (fun w => decide (G.deg w = 1))).length)).sum =
        (leaves.filter (fun w => L.any (fun u => decide (G.adj u w)))).length := by
      intro L; induction L with
      | nil =>
        intro _ _
        have h0 : ∀ M : List Nat, (M.filter (fun _ => false)).length = 0 := fun M => by
          induction M with | nil => rfl | cons _ _ ih => exact ih
        simpa using (h0 leaves).symm
      | cons a r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        have hr := ih hnd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
        rw [hr]
        -- Partition `leaves.filter (any (a :: r))` into those adj to `a` and those adj to `r` (DISJOINT by `hleaf_uniq`!)!
        have hdisj : ∀ w ∈ leaves, ¬ (G.adj a w ∧ r.any (fun u => decide (G.adj u w)) = true) := by
          intro w hw ⟨haw, hru⟩
          rcases List.any_eq_true.mp hru with ⟨u, hur, huw⟩
          have huw' : G.adj u w := decide_eq_true_eq.mp huw
          rcases List.mem_filter.mp hw with ⟨hwR, hwd1⟩
          rcases hleaf_uniq w (List.mem_range.mp hwR) (decide_eq_true_eq.mp hwd1) with ⟨u0, _, huniq⟩
          rcases List.mem_filter.mp (hsub a (List.mem_cons_self ..)) with ⟨haR, ha_ne⟩
          rcases List.mem_filter.mp (hsub u (List.mem_cons_of_mem _ hur)) with ⟨huR, hu_ne⟩
          have ea := huniq a ⟨List.mem_range.mp haR, decide_eq_true_eq.mp ha_ne, haw⟩
          have eu := huniq u ⟨List.mem_range.mp huR, decide_eq_true_eq.mp hu_ne, huw'⟩
          exact hnd.1 ((eu.trans ea.symm) ▸ hur)
        have ha_len : ((G.neighbors a).filter (fun w => decide (G.deg w = 1))).length =
            (leaves.filter (fun w => decide (G.adj a w))).length := by
          apply nodup_length_eq (nodup_filter _ (neighbors_nodup G a)) (nodup_filter _ (nodup_filter _ List.nodup_range))
          intro w; simp only [List.mem_filter, mem_neighbors_iff, List.mem_range, decide_eq_true_eq]
          exact ⟨fun ⟨haw, hd1⟩ => ⟨⟨(adj_lt haw).2, hd1⟩, haw⟩, fun ⟨⟨_, hd1⟩, haw⟩ => ⟨haw, hd1⟩⟩
        rw [ha_len]
        have haux2 : ∀ (M : List Nat), (∀ w ∈ M, ¬ (G.adj a w ∧ r.any (fun u => decide (G.adj u w)) = true)) →
            (M.filter (fun w => decide (G.adj a w))).length + (M.filter (fun w => r.any (fun u => decide (G.adj u w)))).length =
            (M.filter (fun w => (a :: r).any (fun u => decide (G.adj u w)))).length := by
          intro M; induction M with | nil => intro _; rfl | cons x xs ihM =>
            intro hd; simp only [List.filter_cons]
            have hx := hd x (List.mem_cons_self ..)
            have hxs := ihM (fun z hz => hd z (List.mem_cons_of_mem _ hz))
            have hor : (a :: r).any (fun u => decide (G.adj u x)) = (decide (G.adj a x) || r.any (fun u => decide (G.adj u x))) := rfl
            rw [hor]
            cases h1 : decide (G.adj a x) <;> cases h2 : r.any (fun u => decide (G.adj u x))
            · simp only [Bool.false_or, Bool.false_eq_true, ite_false]; exact hxs
            · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
            · simp only [Bool.true_or, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
            · exfalso; exact hx ⟨decide_eq_true_eq.mp h1, h2⟩
        exact haux2 leaves hdisj
    have hdbl := hdouble nonLeaves (nodup_filter _ List.nodup_range) (fun _ h => h)
    have hall_hit : leaves.filter (fun w => nonLeaves.any (fun u => decide (G.adj u w))) = leaves := by
      apply List.filter_eq_self.mpr; intro w hw
      rcases List.mem_filter.mp hw with ⟨hwR, hwd1⟩
      rcases hleaf_uniq w (List.mem_range.mp hwR) (decide_eq_true_eq.mp hwd1) with ⟨u, ⟨hu_lt, hu_ne, huw⟩, _⟩
      exact List.any_eq_true.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, decide_eq_true hu_ne⟩, decide_eq_true huw⟩
    rw [hall_hit] at hdbl
    have hlen_split : leaves.length + nonLeaves.length = G.n := by
      have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
      have hsp := haux (List.range G.n) (fun v => decide (G.deg v = 1))
      rw [hfilt_ne, List.length_range] at hsp; exact hsp
    omega
  -- Finally connect `((List.range G.n).map (fun v => G.deg v)).sum` to `2 * G.edges.length`!
  have hhandshake : ((List.range G.n).map (fun v => G.deg v)).sum = 2 * G.edges.length := by
    have hdeg_filt : ∀ v, G.deg v = (G.edges.filter (fun e => edgeIncident e v)).length := fun v => by
      unfold FinGraph.deg
      have haux : ∀ (l : List (Nat × Nat)) (idx : Nat), (incidentEdgeIdxsAux l idx v).length = (l.filter (fun e => edgeIncident e v)).length := by
        intro l; induction l with | nil => intro _; rfl | cons a r ih => intro idx; simp only [incidentEdgeIdxsAux, List.filter_cons]; cases edgeIncident a v <;> simp [ih]
      exact haux G.edges 0
    have haux_e : ∀ (es : List (Nat × Nat)), (∀ e ∈ es, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2) →
        ((List.range G.n).map (fun v => (es.filter (fun e => edgeIncident e v)).length)).sum = 2 * es.length := by
      intro es; induction es with
      | nil =>
        intro _
        have h0 : ∀ L : List Nat, (L.map (fun _ => 0)).sum = 0 := fun L => by
          induction L with | nil => rfl | cons _ _ ih => simp [ih]
        simpa using h0 (List.range G.n)
      | cons e r ih =>
        intro hwf; simp only [List.filter_cons, List.length_cons]
        have he := hwf e (List.mem_cons_self ..)
        have hstep : ((List.range G.n).map (fun v => ((if edgeIncident e v then e :: r.filter (fun e' => edgeIncident e' v) else r.filter (fun e' => edgeIncident e' v)).length))).sum =
            ((List.range G.n).map (fun v => (if edgeIncident e v then 1 else 0))).sum +
            ((List.range G.n).map (fun v => (r.filter (fun e' => edgeIncident e' v)).length)).sum := by
          have hadd : ∀ (L : List Nat) (f g : Nat → Nat), (L.map (fun v => f v + g v)).sum = (L.map f).sum + (L.map g).sum := by
            intro L f g; induction L with | nil => rfl | cons a r' ih' => simp only [List.map_cons, List.sum_cons]; omega
          have heq : (List.range G.n).map (fun v => (if edgeIncident e v then e :: r.filter (fun e' => edgeIncident e' v) else r.filter (fun e' => edgeIncident e' v)).length) =
              (List.range G.n).map (fun v => (if edgeIncident e v then 1 else 0) + (r.filter (fun e' => edgeIncident e' v)).length) := by
            congr 1; funext v; cases edgeIncident e v <;> simp; omega
          rw [heq, hadd]
        have hinc2 : ((List.range G.n).map (fun v => (if edgeIncident e v then 1 else 0))).sum = 2 := by
          have hfilt2 : ((List.range G.n).filter (fun v => edgeIncident e v)).length = 2 := by
            have hiff : ∀ v, v ∈ (List.range G.n).filter (fun v => edgeIncident e v) ↔ v ∈ [e.1, e.2] := by
              intro v; simp only [List.mem_filter, List.mem_range, edgeIncident_iff, List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm, fun h => by rcases h with rfl | rfl; exact ⟨he.1, Or.inl rfl⟩; exact ⟨he.2.1, Or.inr rfl⟩⟩
            have := nodup_length_eq (nodup_filter _ List.nodup_range) (by simp [he.2.2]) hiff
            simpa using this
          have hsum_filt : ∀ (L : List Nat) (p : Nat → Bool), (L.map (fun v => if p v then 1 else 0)).sum = (L.filter p).length := by
            intro L p; induction L with | nil => rfl | cons a r' ih' => simp only [List.map_cons, List.sum_cons, List.filter_cons]; cases p a <;> simp <;> omega
          rw [hsum_filt, hfilt2]
        have hr := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
        rw [hstep, hinc2, hr]; omega
    have hmap_eq : (List.range G.n).map (fun v => G.deg v) = (List.range G.n).map (fun v => (G.edges.filter (fun e => edgeIncident e v)).length) := by
      congr 1; funext v; exact hdeg_filt v
    rw [hmap_eq]; exact haux_e G.edges G.wf_lt
  omega

end FcKernel
