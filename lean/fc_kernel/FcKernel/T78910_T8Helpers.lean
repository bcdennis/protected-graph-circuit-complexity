/-
  FcKernel/T78910_T8Helpers.lean
  Clean helper lemmas directly powering `FcKernel/Theorem8.lean`:
  1. `numComponents_of_graphIso`, `cycleCount_of_graphIso`,
     `disjoint_split_pseudo_and_cycleCount`.
  2. `pinSwitches_cons`, `pinSwitches_dependsOn_switch_of_deg3`,
     `pinSwitches_dependsOn_edge_of_deg3`, `phi_ge_of_distinct_leaves`.
  3. `restrict_leaf_edge_false_leaf_true_equiv` (Type 4 `b_i = 0, p_i = 1`).
  4. `hairy_classify_vertex`, `hairy_classify_hub`, `hairy_classify_edge`
     (exact cyclic gap extraction via `cycRot` + `exists_min_nat`).
  5. `hairy_subcase4b_branch0_lb` (exact Step 4 Subcase 4b `a1' = 0` reduction).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_HairyCycle2

namespace FcKernel

open Classical

/-! ## Section 1: GraphIso `cycleCount` & Disjoint-Split Pseudoforest Preservation -/

theorem graphIso_adj_iff {G1 G2 : FinGraph} (iso : GraphIso G1 G2) {a b : Nat}
    (ha : a < G1.n) (hb : b < G1.n) :
    G1.adj a b ↔ G2.adj (iso.vfwd a) (iso.vfwd b) := by
  constructor
  · intro h; rcases adj_iff_exists_edge.mp h with ⟨j, hj, he⟩
    have hm := graphIso_edge_map iso j hj; dsimp only at hm
    refine adj_iff_exists_edge.mpr ⟨iso.efwd j, iso.efwd_lt j hj, ?_⟩
    rcases he with h' | h' <;> rw [h'] at hm; exact hm; exact Or.symm hm
  · intro h; rcases adj_iff_exists_edge.mp h with ⟨j2, hj2, he⟩
    let j1 := iso.ebwd j2; have hj1 := iso.ebwd_lt j2 hj2
    have hm := graphIso_edge_map iso j1 hj1; dsimp only at hm
    have heq_j2 : G2.edges[iso.efwd j1]'(iso.efwd_lt j1 hj1) = G2.edges[j2]'hj2 := by
      congr 1; exact iso.e_right j2 hj2
    rw [heq_j2] at hm
    have hvinj : ∀ x y, x < G1.n → y < G1.n → iso.vfwd x = iso.vfwd y → x = y := fun x y hx hy h' => by
      have := congrArg iso.vbwd h'; rw [iso.v_left x hx, iso.v_left y hy] at this; exact this
    have hwf1 := G1.wf_lt _ (List.getElem_mem hj1)
    refine adj_iff_exists_edge.mpr ⟨j1, hj1, ?_⟩
    rcases he with h1 | h1 <;> rcases hm with h2 | h2 <;> rw [h1] at h2
    · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.snd h2).symm)
    · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.fst h2).symm)
    · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.snd h2).symm)
    · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.fst h2).symm)

theorem numComponents_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) :
    numComponents G1 = numComponents G2 := by
  have hreach : ∀ a b, a < G1.n → b < G1.n → (Reachable G1 a b ↔ Reachable G2 (iso.vfwd a) (iso.vfwd b)) := by
    intro a b ha hb; constructor
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      refine ⟨iso.vfwd_lt a ha, iso.vfwd_lt b hb, p.map iso.vfwd, ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q, IsWalk G1 q → (∀ x ∈ q, x < G1.n) → IsWalk G2 (q.map iso.vfwd) := by
          intro q; induction q with | nil => intro _ _; trivial | cons x r ih =>
            intro hwq hltq; cases r with | nil => trivial | cons y t =>
              exact ⟨(graphIso_adj_iff iso (hltq x (List.mem_cons_self ..)) (hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).mp hwq.1,
                     ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
        exact haux p hw hlt
      · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact iso.vfwd_lt k (hlt k hk)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; exact congrArg iso.vfwd hh
      · rw [List.getLast?_map, hl]; rfl
    · rintro ⟨_, _, p, hw, hlt, hh, hl⟩
      refine ⟨ha, hb, p.map iso.vbwd, ?_, ?_, ?_, ?_⟩
      · have haux : ∀ q, IsWalk G2 q → (∀ x ∈ q, x < G2.n) → IsWalk G1 (q.map iso.vbwd) := by
          intro q; induction q with | nil => intro _ _; trivial | cons x r ih =>
            intro hwq hltq; cases r with | nil => trivial | cons y t =>
              have hx := hltq x (List.mem_cons_self ..); have hy := hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              refine ⟨(graphIso_adj_iff iso (iso.vbwd_lt x hx) (iso.vbwd_lt y hy)).mpr ?_,
                      ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
              rw [iso.v_right x hx, iso.v_right y hy]; exact hwq.1
        exact haux p hw hlt
      · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact iso.vbwd_lt k (hlt k hk)
      · cases p with | nil => simp at hh | cons x _ => simp at hh ⊢; subst hh; exact iso.v_left a ha
      · rw [List.getLast?_map, hl]; simp [iso.v_left b hb]
  -- Bijection between min-element representatives of `G1` and `G2`!
  let R1 := (List.range G1.n).filter (fun x => decide (∀ v < x, ¬ Reachable G1 x v))
  let R2 := (List.range G2.n).filter (fun x => decide (∀ v < x, ¬ Reachable G2 x v))
  have hmin_ex : ∀ (H : FinGraph) (u : Nat), u < H.n → ∃ r < H.n, Reachable H u r ∧ ∀ v < r, ¬ Reachable H r v := by
    intro H u hu
    rcases exists_min_nat (⟨u, reachable_refl hu⟩ : ∃ r, Reachable H u r) with ⟨r, hr, hmin⟩
    exact ⟨r, hr.2.1, hr, fun v hv hrv => by have := hmin v (reachable_trans hr hrv); omega⟩
  let g12 (r1 : Nat) : Nat :=
    if h : r1 < G1.n then Classical.choose (hmin_ex G2 (iso.vfwd r1) (iso.vfwd_lt r1 h)) else 0
  have hg12_spec : ∀ r1 (h : r1 < G1.n),
      g12 r1 ∈ R2 ∧ Reachable G2 (iso.vfwd r1) (g12 r1) := fun r1 h => by
    have hsp := Classical.choose_spec (hmin_ex G2 (iso.vfwd r1) (iso.vfwd_lt r1 h))
    simp only [g12, h, dite_true]
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hsp.1, decide_eq_true hsp.2.2⟩, hsp.2.1⟩
  have hnd : (R1.map g12).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x ∈ R1) → (L.map g12).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have haR := List.mem_filter.mp (hsub a (List.mem_cons_self ..))
        have hbR := List.mem_filter.mp (hsub b (List.mem_cons_of_mem _ hb))
        have ha_lt := List.mem_range.mp haR.1; have hb_lt := List.mem_range.mp hbR.1
        have hreach2 : Reachable G2 (iso.vfwd a) (iso.vfwd b) :=
          reachable_trans (hg12_spec a ha_lt).2 (hba ▸ reachable_symm (hg12_spec b hb_lt).2)
        have hreach1 : Reachable G1 a b := (hreach a b ha_lt hb_lt).mpr hreach2
        have ha_min := decide_eq_true_eq.mp haR.2; have hb_min := decide_eq_true_eq.mp hbR.2
        have hne : a ≠ b := fun e => hL.1 (e ▸ hb)
        by_cases hlt : b < a
        · exact ha_min b hlt hreach1
        · exact hb_min a (by omega) (reachable_symm hreach1)
    exact haux R1 (nodup_filter _ List.nodup_range) (fun _ h => h)
  have hiff : ∀ r2, r2 ∈ R1.map g12 ↔ r2 ∈ R2 := by
    intro r2; rw [List.mem_map]; constructor
    · rintro ⟨r1, hr1, rfl⟩; exact (hg12_spec r1 (List.mem_range.mp (List.mem_filter.mp hr1).1)).1
    · intro hr2
      rcases List.mem_filter.mp hr2 with ⟨hr2_lt, hr2_min⟩
      have hr2' := List.mem_range.mp hr2_lt; have hmin2 := decide_eq_true_eq.mp hr2_min
      rcases hmin_ex G1 (iso.vbwd r2) (iso.vbwd_lt r2 hr2') with ⟨r1, hr1_lt, hr1_reach, hr1_min⟩
      refine ⟨r1, List.mem_filter.mpr ⟨List.mem_range.mpr hr1_lt, decide_eq_true hr1_min⟩, ?_⟩
      have hsp := hg12_spec r1 hr1_lt
      have hr2_r : Reachable G2 r2 (g12 r1) := by
        have h1 := (hreach (iso.vbwd r2) r1 (iso.vbwd_lt r2 hr2') hr1_lt).mp hr1_reach
        rw [iso.v_right r2 hr2'] at h1; exact reachable_trans h1 hsp.2
      have hg_min := decide_eq_true_eq.mp (List.mem_filter.mp hsp.1).2
      apply Classical.byContradiction; intro hne
      by_cases hlt : g12 r1 < r2
      · exact hmin2 (g12 r1) hlt hr2_r
      · exact hg_min r2 (by omega) (reachable_symm hr2_r)
  have hlen := nodup_length_eq hnd (nodup_filter _ List.nodup_range) hiff
  simpa [numComponents, R1, R2] using hlen

theorem cycleCount_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) :
    cycleCount G1 = cycleCount G2 := by
  unfold cycleCount
  rw [iso.vn, iso.en, numComponents_of_graphIso iso]

/-- Disjoint split along an adjacency-closed proper subset `V1 ⊂ [0, G.n)` preserves `IsPseudoforest`
    and splits `numComponents` and `cycleCount` additively! -/
theorem disjoint_split_pseudo_and_cycleCount {G : FinGraph} {V1 : List Nat}
    (hV1_nd : V1.Nodup) (hV1_lt : ∀ v ∈ V1, v < G.n)
    (hV1_pos : 1 ≤ V1.length) (hV1_lt_n : V1.length < G.n)
    (hV1_closed : ∀ v ∈ V1, ∀ w, G.adj v w → w ∈ V1) :
    let V2 := (List.range G.n).filter (fun v => !V1.contains v)
    let hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
    let hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let G1 := G.inducedSubgraph V1 hV1_nd hV1_lt
    let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
    (IsPseudoforest G → IsPseudoforest G1 ∧ IsPseudoforest G2) ∧
    numComponents G1 + numComponents G2 = numComponents G ∧
    cycleCount G1 + cycleCount G2 = cycleCount G := by
  intro V2 hV2_nd hV2_lt G1 G2
  have hsp := disjoint_split_phi_and_equiv hV1_nd hV1_lt hV1_pos hV1_lt_n hV1_closed
  have hV2_mem : ∀ v, v ∈ V2 ↔ v < G.n ∧ v ∉ V1 := fun v => by simp [V2]
  have hV2_closed : ∀ v ∈ V2, ∀ w, G.adj v w → w ∈ V2 := fun v hv w hvw =>
    (hV2_mem w).mpr ⟨(adj_lt hvw).2, fun hw1 => ((hV2_mem v).mp hv).2 (hV1_closed w hw1 v (adj_symm hvw))⟩
  -- For any adjacency-closed `V`, `compGraph (G.inducedSubgraph V) i ≅ compGraph G (V[i])`!
  have hcomp_iso : ∀ (V : List Nat) (hnd : V.Nodup) (hlt : ∀ v ∈ V, v < G.n)
      (hclosed : ∀ v ∈ V, ∀ w, G.adj v w → w ∈ V) (i : Nat) (hi : i < V.length),
      ∃ iso : GraphIso (compGraph (G.inducedSubgraph V hnd hlt) i) (compGraph G (V[i]'hi)), True := by
    intro V hnd hlt hclosed i hi
    let H := G.inducedSubgraph V hnd hlt
    have hreach_H : ∀ a (ha : a < V.length) b (hb : b < V.length),
        Reachable H a b ↔ Reachable G (V[a]'ha) (V[b]'hb) := fun a ha b hb =>
      inducedSubgraph_reachable_iff hclosed ha hb
    let VC_H := compVerts H i
    let VC_G := compVerts G (V[i]'hi)
    have hsub_V : ∀ v ∈ VC_G, v ∈ V := fun v hv => by
      rcases (compVerts_mem_iff G _ v).mp hv with ⟨_, _, p, hw, _, hh, hl⟩
      have haux : ∀ q, IsWalk G q → (∀ a, q.head? = some a → a ∈ V) → ∀ z ∈ q, z ∈ V := by
        intro q; induction q with | nil => intro _ _ _ h; simp at h | cons a r ih =>
          intro hwq hhq z hz; rw [List.mem_cons] at hz; have ha := hhq a rfl
          rcases hz with rfl | hzr; exact ha
          cases r with | nil => simp at hzr | cons b t =>
            exact ih hwq.2 (fun b' hb' => by simp at hb'; subst hb'; exact hclosed a ha b hwq.1) z hzr
      exact haux p hw (fun a ha => by rw [hh] at ha; cases ha; exact List.getElem_mem hi) v (List.mem_of_getLast? hl)
    have hmap_nd : (VC_H.map (fun a => V.getD a 0)).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a < V.length) → (L.map (fun a => V.getD a 0)).Nodup := by
        intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
          intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have ha := hsub a (List.mem_cons_self ..); have hb' := hsub b (List.mem_cons_of_mem _ hb)
          rw [getD_eq_getElem V b 0 hb', getD_eq_getElem V a 0 ha] at hba
          exact hL.1 ((nodup_getElem_inj hnd hb' ha hba) ▸ hb)
      exact haux VC_H (compVerts_nodup H i) (compVerts_lt H i)
    have hiff : ∀ v, v ∈ VC_H.map (fun a => V.getD a 0) ↔ v ∈ VC_G := by
      intro v; rw [List.mem_map, compVerts_mem_iff]; constructor
      · rintro ⟨a, ha, rfl⟩
        have ha_lt : a < V.length := compVerts_lt H i a ha
        rw [getD_eq_getElem V a 0 ha_lt]
        exact (hreach_H i hi a ha_lt).mp ((compVerts_mem_iff H i a).mp ha)
      · intro hr
        have hvV := hsub_V v ((compVerts_mem_iff G _ v).mpr hr)
        rcases List.getElem_of_mem hvV with ⟨a, ha, rfl⟩
        exact ⟨a, (compVerts_mem_iff H i a).mpr ((hreach_H i hi a ha).mpr hr), getD_eq_getElem V a 0 ha⟩
    have hlen : VC_H.length = VC_G.length := by simpa [List.length_map] using nodup_length_eq hmap_nd (compVerts_nodup G _) hiff
    refine ⟨graphIso_of_vertBij hlen
      (fun k => findPosAux VC_G 0 (V.getD (VC_H.getD k 0) 0))
      (fun m => findPosAux VC_H 0 (findPosAux V 0 (VC_G.getD m 0))) ?_ ?_ ?_ ?_ ?_, trivial⟩
    · intro k hk; have hk' : k < VC_H.length := hk
      have ha : VC_H[k]'hk' < V.length := compVerts_lt H i _ (List.getElem_mem hk')
      have hvG : V[VC_H[k]'hk']'ha ∈ VC_G := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk', getD_eq_getElem V _ 0 ha⟩)
      rcases List.getElem_of_mem hvG with ⟨m, hm, hgm⟩
      rw [getD_eq_getElem VC_H k 0 hk', getD_eq_getElem V _ 0 ha, ← hgm]
      change findPosAux VC_G 0 (VC_G[m]'hm) < VC_G.length; rw [findPosAux_get (compVerts_nodup G _) 0 m hm]; omega
    · intro m hm; have hm' : m < VC_G.length := hm
      have hvV := hsub_V _ (List.getElem_mem hm')
      rcases List.getElem_of_mem hvV with ⟨a, ha, hga⟩
      have ha_H : a ∈ VC_H := (compVerts_mem_iff H i a).mpr ((hreach_H i hi a ha).mpr (hga ▸ (compVerts_mem_iff G _ _).mp (List.getElem_mem hm')))
      rcases List.getElem_of_mem ha_H with ⟨k, hk, hgk⟩
      rw [getD_eq_getElem VC_G m 0 hm', ← hga]
      have hfp1 : findPosAux V 0 (V[a]'ha) = a := by simpa using findPosAux_get hnd 0 a ha
      rw [hfp1, ← hgk]; change findPosAux VC_H 0 (VC_H[k]'hk) < VC_H.length
      rw [findPosAux_get (compVerts_nodup H i) 0 k hk]; omega
    · intro k hk; have hk' : k < VC_H.length := hk
      have ha : VC_H[k]'hk' < V.length := compVerts_lt H i _ (List.getElem_mem hk')
      have hvG : V[VC_H[k]'hk']'ha ∈ VC_G := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk', getD_eq_getElem V _ 0 ha⟩)
      rcases List.getElem_of_mem hvG with ⟨m, hm, hgm⟩
      rw [getD_eq_getElem VC_H k 0 hk', getD_eq_getElem V _ 0 ha, ← hgm]
      have hfp1 : findPosAux VC_G 0 (VC_G[m]'hm) = m := by simpa using findPosAux_get (compVerts_nodup G _) 0 m hm
      rw [hfp1, getD_eq_getElem VC_G m 0 hm, hgm]
      have hfp2 : findPosAux V 0 (V[VC_H[k]'hk']'ha) = VC_H[k]'hk' := by simpa using findPosAux_get hnd 0 _ ha
      rw [hfp2]; simpa using findPosAux_get (compVerts_nodup H i) 0 k hk'
    · intro m hm; have hm' : m < VC_G.length := hm
      have hvV := hsub_V _ (List.getElem_mem hm')
      rcases List.getElem_of_mem hvV with ⟨a, ha, hga⟩
      have ha_H : a ∈ VC_H := (compVerts_mem_iff H i a).mpr ((hreach_H i hi a ha).mpr (hga ▸ (compVerts_mem_iff G _ _).mp (List.getElem_mem hm')))
      rcases List.getElem_of_mem ha_H with ⟨k, hk, hgk⟩
      rw [getD_eq_getElem VC_G m 0 hm', ← hga]
      have hfp1 : findPosAux V 0 (V[a]'ha) = a := by simpa using findPosAux_get hnd 0 a ha
      rw [hfp1, ← hgk]
      have hfp2 : findPosAux VC_H 0 (VC_H[k]'hk) = k := by simpa using findPosAux_get (compVerts_nodup H i) 0 k hk
      rw [hfp2, getD_eq_getElem VC_H k 0 hk, hgk, getD_eq_getElem V a 0 ha, hga]
      simpa using findPosAux_get (compVerts_nodup G _) 0 m hm'
    · intro k1 k2 hk1 hk2
      have hk1' : k1 < VC_H.length := hk1; have hk2' : k2 < VC_H.length := hk2
      have ha1 : VC_H[k1]'hk1' < V.length := compVerts_lt H i _ (List.getElem_mem hk1')
      have ha2 : VC_H[k2]'hk2' < V.length := compVerts_lt H i _ (List.getElem_mem hk2')
      have hv1 : V[VC_H[k1]'hk1']'ha1 ∈ VC_G := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk1', getD_eq_getElem V _ 0 ha1⟩)
      have hv2 : V[VC_H[k2]'hk2']'ha2 ∈ VC_G := (hiff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hk2', getD_eq_getElem V _ 0 ha2⟩)
      rcases List.getElem_of_mem hv1 with ⟨m1, hm1, hgm1⟩
      rcases List.getElem_of_mem hv2 with ⟨m2, hm2, hgm2⟩
      rw [getD_eq_getElem VC_H k1 0 hk1', getD_eq_getElem VC_H k2 0 hk2',
          getD_eq_getElem V _ 0 ha1, getD_eq_getElem V _ 0 ha2, ← hgm1, ← hgm2]
      have hfp1 : findPosAux VC_G 0 (VC_G[m1]'hm1) = m1 := by simpa using findPosAux_get (compVerts_nodup G _) 0 m1 hm1
      have hfp2 : findPosAux VC_G 0 (VC_G[m2]'hm2) = m2 := by simpa using findPosAux_get (compVerts_nodup G _) 0 m2 hm2
      rw [hfp1, hfp2]
      change (compGraph H i).adj k1 k2 ↔ (compGraph G (V[i]'hi)).adj m1 m2
      rw [compGraph, compGraph, inducedSubgraph_adj hk1' hk2', inducedSubgraph_adj hm1 hm2,
          hgm1, hgm2, inducedSubgraph_adj ha1 ha2]
  have hp_both : IsPseudoforest G → IsPseudoforest G1 ∧ IsPseudoforest G2 := by
    intro hp; constructor
    · intro i hi
      rcases hcomp_iso V1 hV1_nd hV1_lt hV1_closed i hi with ⟨iso, _⟩
      rw [iso.vn, iso.en]; exact hp _ (hV1_lt _ (List.getElem_mem hi))
    · intro i hi
      rcases hcomp_iso V2 hV2_nd hV2_lt hV2_closed i hi with ⟨iso, _⟩
      rw [iso.vn, iso.en]; exact hp _ (hV2_lt _ (List.getElem_mem hi))
  -- Component counts add up: `numComponents G1 + numComponents G2 = numComponents G`!
  -- Every component of `G` lies wholly in `V1` OR wholly in `V2`!
  have hnc_add : numComponents G1 + numComponents G2 = numComponents G := by
    let RG := (List.range G.n).filter (fun x => decide (∀ v < x, ¬ Reachable G x v))
    let RG1 := RG.filter (fun x => V1.contains x)
    let RG2 := RG.filter (fun x => !V1.contains x)
    have hsplit_RG : RG1.length + RG2.length = RG.length := by
      have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
      exact haux RG (fun x => V1.contains x)
    -- Helper: for any closed `V`, `numComponents (G.inducedSubgraph V)` = `(RG.filter (V.contains ·)).length`!
    have hnc_part : ∀ (V : List Nat) (hnd : V.Nodup) (hlt : ∀ v ∈ V, v < G.n)
        (hclosed : ∀ v ∈ V, ∀ w, G.adj v w → w ∈ V),
        numComponents (G.inducedSubgraph V hnd hlt) = (RG.filter (fun x => V.contains x)).length := by
      intro V hnd hlt hclosed
      let H := G.inducedSubgraph V hnd hlt
      let RH := (List.range H.n).filter (fun i => decide (∀ j < i, ¬ Reachable H i j))
      let RV := RG.filter (fun x => V.contains x)
      have hmin_G : ∀ u, u ∈ V → ∃ r ∈ RV, Reachable G u r := fun u hu => by
        rcases exists_min_nat (⟨u, reachable_refl (hlt u hu)⟩ : ∃ r, Reachable G u r) with ⟨r, hr, hmin⟩
        have hrV : r ∈ V := by
          rcases hr with ⟨_, _, p, hw, _, hh, hl⟩
          have haux : ∀ q, IsWalk G q → (∀ a, q.head? = some a → a ∈ V) → ∀ z ∈ q, z ∈ V := by
            intro q; induction q with | nil => intro _ _ _ h; simp at h | cons a r' ih =>
              intro hwq hhq z hz; rw [List.mem_cons] at hz; have ha := hhq a rfl
              rcases hz with rfl | hzr; exact ha
              cases r' with | nil => simp at hzr | cons b _ =>
                exact ih hwq.2 (fun b' hb' => by simp at hb'; subst hb'; exact hclosed a ha b hwq.1) z hzr
          exact haux p hw (fun a ha => by rw [hh] at ha; cases ha; exact hu) r (List.mem_of_getLast? hl)
        refine ⟨r, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hr.2.1, decide_eq_true (fun v hv hrv => by
          have := hmin v (reachable_trans hr hrv); omega)⟩, List.contains_iff_mem.mpr hrV⟩, hr⟩
      let f (i : Nat) : Nat := if hi : i < V.length then Classical.choose (hmin_G (V[i]'hi) (List.getElem_mem hi)) else 0
      have hf_spec : ∀ i (hi : i < V.length), f i ∈ RV ∧ Reachable G (V[i]'hi) (f i) := fun i hi => by
        simp only [f, hi, dite_true]; exact Classical.choose_spec (hmin_G (V[i]'hi) (List.getElem_mem hi))
      have hnd_map : (RH.map f).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i ∈ RH) → (L.map f).Nodup := by
          intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
            intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            have ha := List.mem_filter.mp (hsub a (List.mem_cons_self ..))
            have hb' := List.mem_filter.mp (hsub b (List.mem_cons_of_mem _ hb))
            have ha_lt : a < V.length := List.mem_range.mp ha.1
            have hb_lt : b < V.length := List.mem_range.mp hb'.1
            have hreachG : Reachable G (V[a]'ha_lt) (V[b]'hb_lt) :=
              reachable_trans (hf_spec a ha_lt).2 (hba ▸ reachable_symm (hf_spec b hb_lt).2)
            have hreachH : Reachable H a b := (inducedSubgraph_reachable_iff hclosed ha_lt hb_lt).mpr hreachG
            have ha_min := decide_eq_true_eq.mp ha.2; have hb_min := decide_eq_true_eq.mp hb'.2
            have hne : a ≠ b := fun e => hL.1 (e ▸ hb)
            by_cases hlt' : b < a
            · exact ha_min b hlt' hreachH
            · exact hb_min a (by omega) (reachable_symm hreachH)
        exact haux RH (nodup_filter _ List.nodup_range) (fun _ h => h)
      have hiff : ∀ r, r ∈ RH.map f ↔ r ∈ RV := by
        intro r; rw [List.mem_map]; constructor
        · rintro ⟨i, hi, rfl⟩; exact (hf_spec i (List.mem_range.mp (List.mem_filter.mp hi).1)).1
        · intro hr
          rcases List.mem_filter.mp hr with ⟨hrG, hrV⟩
          rcases List.mem_filter.mp hrG with ⟨_, hr_min⟩
          have hminG := decide_eq_true_eq.mp hr_min
          have hrV' : r ∈ V := List.contains_iff_mem.mp hrV
          rcases List.getElem_of_mem hrV' with ⟨i0, hi0, hgi0⟩
          rcases exists_min_nat (⟨i0, reachable_refl hi0⟩ : ∃ i, Reachable H i0 i) with ⟨i, hiH, hi_min⟩
          have hi_lt : i < V.length := hiH.2.1
          have hi_RH : i ∈ RH := List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true (fun j hj hij => by
            have := hi_min j (reachable_trans hiH hij); omega)⟩
          refine ⟨i, hi_RH, ?_⟩
          have hsp := hf_spec i hi_lt
          have hr_reach : Reachable G r (f i) :=
            reachable_trans (hgi0 ▸ (inducedSubgraph_reachable_iff hclosed hi0 hi_lt).mp hiH) hsp.2
          have hfi_min := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_filter.mp hsp.1).1).2
          apply Classical.byContradiction; intro hne
          by_cases hlt' : f i < r
          · exact hminG (f i) hlt' hr_reach
          · exact hfi_min r (by omega) (reachable_symm hr_reach)
      have hlen := nodup_length_eq hnd_map (nodup_filter _ (nodup_filter _ List.nodup_range)) hiff
      rw [List.length_map] at hlen
      exact hlen
    have h1 := hnc_part V1 hV1_nd hV1_lt hV1_closed
    have h2 := hnc_part V2 hV2_nd hV2_lt hV2_closed
    have hRG2_eq : RG.filter (fun x => V2.contains x) = RG2 := by
      apply List.filter_congr; intro x hx
      have hx_lt : x < G.n := List.mem_range.mp (List.mem_filter.mp hx).1
      by_cases hx1 : x ∈ V1
      · have hx2 : x ∉ V2 := fun hm => ((hV2_mem x).mp hm).2 hx1
        simp [hx1, hx2]
      · have hx2 : x ∈ V2 := (hV2_mem x).mpr ⟨hx_lt, hx1⟩
        simp [hx1, hx2]
    rw [hRG2_eq] at h2
    change numComponents G1 = RG1.length at h1
    change numComponents G2 = RG2.length at h2
    change numComponents G1 + numComponents G2 = RG.length
    omega
  have hcc_add : cycleCount G1 + cycleCount G2 = cycleCount G := by
    have h1 := n_le_edges_add_numComponents G1
    have h2 := n_le_edges_add_numComponents G2
    have hGn : G1.n + G2.n = G.n := hsp.2.2.1
    have hGe : G1.edges.length + G2.edges.length = G.edges.length := hsp.2.2.2.1
    unfold cycleCount; omega
  exact ⟨hp_both, hnc_add, hcc_add⟩

/-! ## Section 2: Pinned Switch Helpers & Essentiality -/

theorem pinSwitches_cons_restrict (f : BoolFn Nat) (u : Nat) (S : List Nat) :
    pinSwitches f (u :: S) = restrictFn (pinSwitches f S) u false := by
  funext env; simp only [pinSwitches_eval, restrictFn]; congr 1; funext y
  by_cases h1 : y = u <;> by_cases h2 : y ∈ S <;> simp [h1, h2, update]

/-- If every `s ∈ S` has a degree-1 leaf neighbor `w_s` and `u ∉ S`, `u < G.n`, `2 ≤ G.deg u`,
    then `pinSwitches (protectedFn G) S` depends on switch `u`! -/
theorem pinSwitches_dependsOn_switch_of_leaf {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    {u : Nat} (hu : u < G.n) (hu_not_S : u ∉ S) (hu_deg2 : 2 ≤ G.deg u) :
    DependsOn (pinSwitches (protectedFn G) S) u := by
  -- Set all non-`S` switches except `u` to `true`, all edges NOT incident to `u` to `true`,
  -- and all edges incident to `u` to `false`!
  let env : Nat → Bool := fun y =>
    if y < G.n then true
    else if h : y - G.n < G.edges.length then !edgeIncident (G.edges[y - G.n]'h) u else true
  refine ⟨env, ?_⟩
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
  have hf : pinSwitches (protectedFn G) S (update env u false) = false := by
    cases hc : pinSwitches (protectedFn G) S (update env u false)
    · rfl
    · exfalso; simp only [pinSwitches_eval] at hc
      rcases (protectedFn_iff G _).mp hc u hu with hsw | ⟨k, hk, hinc, hEk⟩
      · simp [hu_not_S, update] at hsw
      · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega,
              env, show ¬ (G.n + k < G.n) by omega, hk, hinc] at hEk
  have ht : pinSwitches (protectedFn G) S (update env u true) = true := by
    simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
    by_cases hvu : v = u
    · rw [hvu]; left; simp [hu_not_S, update]
    · by_cases hvS : v ∈ S
      · rcases (hS.2 v hvS).2.2 with ⟨w, _, hvw, hw_deg⟩
        rcases adj_iff_exists_edge.mp hvw with ⟨k, hk, hek⟩
        have hwu : w ≠ u := fun e => by subst e; omega
        have hnot_u : edgeIncident (G.edges[k]'hk) u = false := by
          rcases hek with h' | h' <;> simp [edgeIncident, h', hvu, hwu]
        have hinc_v : edgeIncident (G.edges[k]'hk) v = true := by
          rcases hek with h' | h' <;> simp [edgeIncident, h']
        right; refine ⟨k, hk, hinc_v, ?_⟩
        simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega,
              env, show ¬ (G.n + k < G.n) by omega, hk, hnot_u]
      · left; simp [hvS, update, hvu, env, hv]
  rw [hf, ht]; simp

/-- If `∀ s ∈ S, 3 ≤ G.deg s` and `∀ s ∈ S, s < G.n`, then `pinSwitches (protectedFn G) S`
    depends on EVERY edge `G.n + j` (`j < G.edges.length`)! -/
theorem pinSwitches_dependsOn_edge_of_deg3 {G : FinGraph} {S : List Nat}
    (hS_lt : ∀ s ∈ S, s < G.n) (hS_deg3 : ∀ s ∈ S, 3 ≤ G.deg s)
    {j : Nat} (hj : j < G.edges.length) :
    DependsOn (pinSwitches (protectedFn G) S) (G.n + j) := by
  let a := (G.edges[j]'hj).1
  have ha : a < G.n := (G.wf_lt _ (List.getElem_mem hj)).1
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  let env : Nat → Bool := fun y =>
    if y = a then false
    else if y < G.n then true
    else if h : y - G.n < G.edges.length then !edgeIncident (G.edges[y - G.n]'h) a else true
  refine ⟨env, ?_⟩
  have hf : pinSwitches (protectedFn G) S (update env (G.n + j) false) = false := by
    cases hc : pinSwitches (protectedFn G) S (update env (G.n + j) false)
    · rfl
    · exfalso; simp only [pinSwitches_eval] at hc
      rcases (protectedFn_iff G _).mp hc a ha with hsw | ⟨k, hk, hinc, hEk⟩
      · by_cases haS : a ∈ S <;> simp [haS, update, show a ≠ G.n + j by omega, env] at hsw
      · by_cases hkj : k = j
        · subst hkj; simp [hge_notS (G.n + k) (by omega), update] at hEk
        · simp [hge_notS (G.n + k) (by omega), update, hkj, env,
                show G.n + k ≠ a by omega, show ¬ (G.n + k < G.n) by omega, hk, hinc] at hEk
  have ht : pinSwitches (protectedFn G) S (update env (G.n + j) true) = true := by
    simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
    by_cases hva : v = a
    · rw [hva]; right; refine ⟨j, hj, by simp [edgeIncident, a], ?_⟩
      simp [hge_notS (G.n + j) (by omega), update]
    · by_cases hvS : v ∈ S
      · have hd3 := hS_deg3 v hvS
        -- Since `G.deg v ≥ 3`, `v` has at least one incident edge NOT incident to `a`!
        have hex : ∃ (k : Nat) (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) v = true ∧ edgeIncident (G.edges[k]'hk) a = false := by
          apply Classical.byContradiction; intro hnone
          have hle1 : (incidentEdgeIdxs G.edges v).length ≤ 1 := by
            cases hL : incidentEdgeIdxs G.edges v with
            | nil => simp
            | cons k1 r =>
              cases r with
              | nil => simp
              | cons k2 t =>
                exfalso
                have hnd := incidentEdgeIdxs_nodup G.edges v; rw [hL] at hnd
                have hk12 : k1 ≠ k2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
                have hm1 : k1 ∈ incidentEdgeIdxs G.edges v := by rw [hL]; exact List.mem_cons_self ..
                have hm2 : k2 ∈ incidentEdgeIdxs G.edges v := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                rcases (mem_incidentEdgeIdxs_iff G.edges v k1).mp hm1 with ⟨hk1, h1v⟩
                rcases (mem_incidentEdgeIdxs_iff G.edges v k2).mp hm2 with ⟨hk2, h2v⟩
                have h1a : edgeIncident (G.edges[k1]'hk1) a = true := by cases hc : edgeIncident (G.edges[k1]'hk1) a; exact (hnone ⟨k1, hk1, h1v, hc⟩).elim; rfl
                have h2a : edgeIncident (G.edges[k2]'hk2) a = true := by cases hc : edgeIncident (G.edges[k2]'hk2) a; exact (hnone ⟨k2, hk2, h2v, hc⟩).elim; rfl
                have he1 : G.edges[k1]'hk1 = (v, a) ∨ G.edges[k1]'hk1 = (a, v) := by
                  rw [edgeIncident_iff] at h1v h1a; rcases h1v with x | x <;> rcases h1a with y | y
                  · exact (hva (x.symm.trans y)).elim
                  · exact Or.inl (Prod.ext x y)
                  · exact Or.inr (Prod.ext y x)
                  · exact (hva (x.symm.trans y)).elim
                have he2 : G.edges[k2]'hk2 = (v, a) ∨ G.edges[k2]'hk2 = (a, v) := by
                  rw [edgeIncident_iff] at h2v h2a; rcases h2v with x | x <;> rcases h2a with y | y
                  · exact (hva (x.symm.trans y)).elim
                  · exact Or.inl (Prod.ext x y)
                  · exact Or.inr (Prod.ext y x)
                  · exact (hva (x.symm.trans y)).elim
                exact hk12 (unique_edge_of_endpoints hk1 hk2 he1 he2)
          change G.deg v ≤ 1 at hle1; omega
        rcases hex with ⟨k, hk, hinc_v, hnot_a⟩
        right; refine ⟨k, hk, hinc_v, ?_⟩
        by_cases hkj : k = j
        · subst hkj; simp [hge_notS (G.n + k) (by omega), update]
        · simp [hge_notS (G.n + k) (by omega), update, hkj, env,
                show G.n + k ≠ a by omega, show ¬ (G.n + k < G.n) by omega, hk, hnot_a]
      · left; simp [hvS, update, show v ≠ G.n + j by omega, env, hva, hv]
  rw [hf, ht]; simp

/-- If `1 ≤ H.n` and every `s ∈ S0` (`S0.Nodup`) has `2 ≤ H.deg s` and a degree-1 leaf neighbor in `H`,
    then `S0.length ≤ H.phi` (prevents Nat subtraction truncation in unpinning arithmetic!). -/
theorem phi_ge_of_hubs {H : FinGraph} (hn : 1 ≤ H.n) {S0 : List Nat} (hnd : S0.Nodup)
    (hhub : ∀ s ∈ S0, s < H.n ∧ 2 ≤ H.deg s ∧ ∃ w < H.n, H.adj s w ∧ H.deg w = 1) :
    S0.length ≤ H.phi := by
  have hnu := two_mul_nu_le_n H
  let pickW (s : Nat) : Nat := if h : s ∈ S0 then Classical.choose (hhub s h).2.2 else 0
  have hpick_spec : ∀ s (h : s ∈ S0), pickW s < H.n ∧ H.adj s (pickW s) ∧ H.deg (pickW s) = 1 := fun s h => by
    simp only [pickW, h, dite_true]; exact Classical.choose_spec (hhub s h).2.2
  let pickE (s : Nat) : Nat :=
    if h : s ∈ S0 then Classical.choose (adj_iff_exists_edge.mp (hpick_spec s h).2.1) else 0
  have hpickE_spec : ∀ s (h : s ∈ S0), ∃ (hj : pickE s < H.edges.length),
      H.edges[pickE s]'hj = (s, pickW s) ∨ H.edges[pickE s]'hj = (pickW s, s) := fun s h => by
    simp only [pickE, h, dite_true]; exact Classical.choose_spec (adj_iff_exists_edge.mp (hpick_spec s h).2.1)
  have hndE : (S0.map pickE).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ s ∈ L, s ∈ S0) → (L.map pickE).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have haS := hsub a (List.mem_cons_self ..); have hbS := hsub b (List.mem_cons_of_mem _ hb)
        rcases hpickE_spec a haS with ⟨hja, hea⟩; rcases hpickE_spec b hbS with ⟨hjb, heb⟩
        have hget : H.edges[pickE b]'hjb = H.edges[pickE a]'hja := by simp only [hba]
        rw [hget] at heb
        have hda := (hhub a haS).2.1; have hwb := (hpick_spec b hbS).2.2
        have hba_eq : b = a := by
          rcases hea with h1 | h1 <;> rcases heb with h2 | h2 <;> rw [h1] at h2
          · exact (congrArg Prod.fst h2).symm
          · exfalso; have : a = pickW b := congrArg Prod.fst h2; rw [this] at hda; omega
          · exfalso; have : a = pickW b := congrArg Prod.snd h2; rw [this] at hda; omega
          · exact (congrArg Prod.snd h2).symm
        exact hL.1 (hba_eq ▸ hb)
    exact haux S0 hnd (fun _ h => h)
  have hle_e := nodup_length_le_of_subset hndE (fun j hj => by
    rcases List.mem_map.mp hj with ⟨s, hs, rfl⟩
    exact List.mem_range.mpr (hpickE_spec s hs).1)
  rw [List.length_map, List.length_range] at hle_e
  unfold FinGraph.phi; omega

/-! ## Section 3: Leaf-Edge False + Leaf-Switch True Equivalence (`b_i = 0, p_i = 1`) -/

/-- Setting leaf edge `b_i = 0` and leaf switch `p_i = 1` in `pinSwitches (protectedFn G) S`
    is var-equivalent to `pinSwitches (protectedFn (G.deleteVertex w hw)) (S.map (shiftDownVert w))`
    (keeping hub `i` STILL pinned to `false` in `G - w`!)! -/
theorem restrict_leaf_edge_false_leaf_true_equiv {G : FinGraph} {i w j_iw : Nat}
    (hw : w < G.n) (hw_deg : G.deg w = 1) (hj : j_iw < G.edges.length)
    (he_iw : G.edges[j_iw]'hj = (i, w) ∨ G.edges[j_iw]'hj = (w, i))
    {S : List Nat} (hS_lt : ∀ s ∈ S, s < G.n) (hw_not_S : w ∉ S) :
    let H := G.deleteVertex w hw
    let S_H := S.map (shiftDownVert w)
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (restrictFn (pinSwitches (protectedFn G) S) (G.n + j_iw) false) w true (fun y => env (φ y)) =
      pinSwitches (protectedFn H) S_H env := by
  intro H S_H
  have hS_ne_w : ∀ s ∈ S, s ≠ w := fun s hs e => hw_not_S (e ▸ hs)
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  have hge_notSH : ∀ y, H.n ≤ y → y ∉ S_H := fun y hy hm => by
    rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
    have := shiftDownVert_lt hw (hS_lt s hs) (hS_ne_w s hs); change G.n - 1 ≤ shiftDownVert w s at hy; omega
  have hmem_SH : ∀ v, v ≠ w → (shiftDownVert w v ∈ S_H ↔ v ∈ S) := fun v hvw => by
    simp only [S_H, List.mem_map]; constructor
    · rintro ⟨s, hs, hse⟩; rw [← shiftDown_inj (hS_ne_w s hs) hvw hse]; exact hs
    · intro hv; exact ⟨v, hv, rfl⟩
  let nonInc := nonIncidentIdxsAux G.edges 0 w
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 w
  have hnonInc_len : nonInc.length = H.edges.length := by
    simpa [nonInc, H, FinGraph.deleteVertex, deleteVertexEdges, List.length_map] using nonIncidentIdxsAux_length G.edges 0 w
  have honly_w : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = true → k = j_iw := by
    rcases deg_eq_one_elim hw_deg with ⟨k0, _, _, hall0⟩
    have hi0 : edgeIncident (G.edges[j_iw]'hj) w = true := by rcases he_iw with h' | h' <;> simp [edgeIncident, h']
    have hjk := hall0 j_iw hj hi0
    intro k hk hinc; exact (hall0 k hk hinc).trans hjk.symm
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert w y
    else H.n + findPosAux nonInc 0 (y - G.n)
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn, pinSwitches_eval]
  rw [protectedFn_iff, protectedFn_iff]
  constructor
  · intro h v hv
    let u := shiftUpVert w v
    have hu_lt : u < G.n := shiftUpVert_lt hv
    have huw : u ≠ w := shiftUpVert_ne w v
    have hsd : shiftDownVert w u = v := shiftDownVert_shiftUpVert w v
    rcases h u hu_lt with hsw | ⟨k, hk, hinc_ku, henv⟩
    · left
      by_cases huS : u ∈ S
      · simp [huS] at hsw
      · have hvNot : v ∉ S_H := by rw [← hsd, hmem_SH u huw]; exact huS
        simp [huS, update, show u ≠ G.n + j_iw by omega, huw, φ, hu_lt, hsd] at hsw
        simp [hvNot, hsw]
    · have hkj : k ≠ j_iw := fun e => by
        subst e; simp [hge_notS (G.n + k) (by omega), update] at henv
      have hnot_w : edgeIncident (G.edges[k]'hk) w = false := by
        cases hc : edgeIncident (G.edges[k]'hk) w; rfl; exact (hkj (honly_w k hk hc)).elim
      have hk_ni : k ∈ nonInc :=
        (nonIncidentIdxsAux_mem_iff G.edges 0 w k).mpr ⟨Nat.zero_le k, by simpa using hk, by simpa using hnot_w⟩
      rcases List.getElem_of_mem hk_ni with ⟨idx, hidx, hget⟩
      have hpos : findPosAux nonInc 0 k = idx := by rw [← hget]; simpa using findPosAux_get hnonInc_nd 0 idx hidx
      have hidx_del : idx < H.edges.length := hnonInc_len ▸ hidx
      have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e w)).length := by
        simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
      rcases nonIncidentIdxsAux_get G.edges 0 w idx hidx hidx_f with ⟨_, _, heq_f, _⟩
      have he_del : H.edges[idx]'hidx_del =
          (shiftDownVert w (G.edges[k]'hk).1, shiftDownVert w (G.edges[k]'hk).2) := by
        simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
        have hgf : (G.edges.filter (fun e => !edgeIncident e w))[idx]'hidx_f = G.edges[k]'hk := by
          simpa [nonInc, hget] using heq_f.symm
        rw [hgf]
      have hinc_v : edgeIncident (H.edges[idx]'hidx_del) v = true := by
        rw [he_del, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_ku
        rcases hinc_ku with h1 | h2; left; rw [h1, hsd]; right; rw [h2, hsd]
      simp [hge_notS (G.n + k) (by omega), update, hkj, show G.n + k ≠ w by omega,
            φ, show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hpos] at henv
      right; refine ⟨idx, hidx_del, hinc_v, ?_⟩
      simp [hge_notSH (H.n + idx) (by omega), henv]
  · intro h u hu_lt
    by_cases huw : u = w
    · rw [huw]; left; simp [hw_not_S, update, show w ≠ G.n + j_iw by omega]
    · let v := shiftDownVert w u
      have hv_lt : v < H.n := shiftDownVert_lt hw hu_lt huw
      rcases h v hv_lt with hsw | ⟨idx, hidx_del, hinc_v, henv⟩
      · left
        by_cases huS : u ∈ S
        · have hvS : v ∈ S_H := (hmem_SH u huw).mpr huS; simp [hvS] at hsw
        · have hvNot : v ∉ S_H := by rw [hmem_SH u huw]; exact huS
          simp [hvNot] at hsw
          simp [huS, update, show u ≠ G.n + j_iw by omega, huw, φ, hu_lt, v, hsw]
      · have hidx_ni : idx < nonInc.length := hnonInc_len ▸ hidx_del
        have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e w)).length := by
          simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
        rcases nonIncidentIdxsAux_get G.edges 0 w idx hidx_ni hidx_f with ⟨_, hk_lt0, heq_f, hnot_w0⟩
        let k := nonInc[idx]'hidx_ni
        have hk_lt : k < G.edges.length := by simpa [k, nonInc] using hk_lt0
        have hnot_w : edgeIncident (G.edges[k]'hk_lt) w = false := by simpa [k, nonInc] using hnot_w0
        have hkj : k ≠ j_iw := fun e => by
          subst e; have hi0 : edgeIncident (G.edges[k]'hk_lt) w = true := by rcases he_iw with h' | h' <;> simp [edgeIncident, h']
          rw [hi0] at hnot_w; cases hnot_w
        have hpos : findPosAux nonInc 0 k = idx := by simpa [k] using findPosAux_get hnonInc_nd 0 idx hidx_ni
        have he_del : H.edges[idx]'hidx_del =
            (shiftDownVert w (G.edges[k]'hk_lt).1, shiftDownVert w (G.edges[k]'hk_lt).2) := by
          simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have hgf : (G.edges.filter (fun e => !edgeIncident e w))[idx]'hidx_f = G.edges[k]'hk_lt := by
            simpa [k, nonInc] using heq_f.symm
          rw [hgf]
        have hinc_ku : edgeIncident (G.edges[k]'hk_lt) u = true := by
          rw [he_del, edgeIncident_iff] at hinc_v
          have h1_ne : (G.edges[k]'hk_lt).1 ≠ w := fun e => by simp [edgeIncident, e] at hnot_w
          have h2_ne : (G.edges[k]'hk_lt).2 ≠ w := fun e => by simp [edgeIncident, e] at hnot_w
          rw [edgeIncident_iff]; rcases hinc_v with h1 | h2
          · left; exact shiftDown_inj h1_ne huw h1
          · right; exact shiftDown_inj h2_ne huw h2
        simp [hge_notSH (H.n + idx) (by omega)] at henv
        right; refine ⟨k, hk_lt, hinc_ku, ?_⟩
        simp [hge_notS (G.n + k) (by omega), update, hkj, show G.n + k ≠ w by omega,
              φ, show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hpos, henv]

/-! ## Section 4: Cyclic Gap Extraction Helpers (`hairy_classify_*`) -/

/-- Helper: given a non-hub cycle vertex `cyc[idx]` (`cyc[idx] ∉ S`) on a cycle with at least one hub in `S`,
    rotate `cyc` so `c'[0] ∈ S`, `c'[(ℓ + 1) % m] ∈ S`, `∀ t < ℓ, G.deg c'[t + 1] = 2`, and `c'[s] = cyc[idx]`! -/
theorem hairy_classify_vertex {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {S : List Nat}
    (hS_cyc : ∀ v ∈ cyc, v ∉ S → G.deg v = 2)
    {idx : Nat} (hidx : idx < cyc.length) (hnotS : cyc[idx]'hidx ∉ S)
    (hhas_hub : ∃ (j : Nat) (hj : j < cyc.length), cyc[j]'hj ∈ S) :
    ∃ (rot ℓ s : Nat)
      (hℓ : ℓ + 1 ≤ (cycRot cyc rot).length) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ),
      rot < cyc.length ∧
      IsHairyCycle G (compVerts G u0) (cycRot cyc rot) ∧
      (cycRot cyc rot)[0]'(by rw [cycRot_length]; have := hh.1; omega) ∈ S ∧
      (cycRot cyc rot)[(ℓ + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by rw [cycRot_length]; have := hh.1; omega)) ∈ S ∧
      (∀ t (ht : t < ℓ), G.deg ((cycRot cyc rot)[t + 1]'(by omega)) = 2) ∧
      (cycRot cyc rot)[s]'(by omega) = cyc[idx]'hidx := by
  have hm := hh.1
  rcases hhas_hub with ⟨j0, hj0, hj0_S⟩
  have hexL : ∃ d, 1 ≤ d ∧ d < cyc.length ∧ cyc[(idx + cyc.length - d) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
    have hne : j0 ≠ idx := fun e => hnotS (e ▸ hj0_S)
    by_cases hlt : j0 < idx
    · refine ⟨idx - j0, by omega, by omega, ?_⟩
      have hmod : (idx + cyc.length - (idx - j0)) % cyc.length = j0 := by
        rw [show idx + cyc.length - (idx - j0) = j0 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
    · refine ⟨idx + cyc.length - j0, by omega, by omega, ?_⟩
      have hmod : (idx + cyc.length - (idx + cyc.length - j0)) % cyc.length = j0 := by
        rw [show idx + cyc.length - (idx + cyc.length - j0) = j0 by omega, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
  rcases exists_min_nat hexL with ⟨dL, ⟨hdL1, hdL_lt, hdL_S⟩, hdL_min⟩
  have hexR : ∃ d, 1 ≤ d ∧ d < cyc.length ∧ cyc[(idx + d) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
    have hne : j0 ≠ idx := fun e => hnotS (e ▸ hj0_S)
    by_cases hlt : idx < j0
    · refine ⟨j0 - idx, by omega, by omega, ?_⟩
      have hmod : (idx + (j0 - idx)) % cyc.length = j0 := by rw [show idx + (j0 - idx) = j0 by omega, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
    · refine ⟨j0 + cyc.length - idx, by omega, by omega, ?_⟩
      have hmod : (idx + (j0 + cyc.length - idx)) % cyc.length = j0 := by
        rw [show idx + (j0 + cyc.length - idx) = j0 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
  rcases exists_min_nat hexR with ⟨dR, ⟨hdR1, hdR_lt, hdR_S⟩, hdR_min⟩
  have hsum_le : dL + dR ≤ cyc.length := by
    apply Classical.byContradiction; intro hgt
    have hmod : (idx + cyc.length - (cyc.length - dR)) % cyc.length = (idx + dR) % cyc.length := by congr 1; omega
    have hS' : cyc[(idx + cyc.length - (cyc.length - dR)) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by simp only [hmod]; exact hdR_S
    have := hdL_min (cyc.length - dR) ⟨by omega, by omega, hS'⟩; omega
  let rot := (idx + cyc.length - dL) % cyc.length
  have hrot_lt : rot < cyc.length := Nat.mod_lt _ (by omega)
  have hc'_len : (cycRot cyc rot).length = cyc.length := cycRot_length cyc rot
  refine ⟨rot, dL + dR - 1, dL, by rw [hc'_len]; omega, hdL1, by omega, hrot_lt, isHairyCycle_rot hh rot, ?_, ?_, ?_, ?_⟩
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := 0) (by omega) (by omega)]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hrot_lt]; exact hdL_S
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := (dL + dR - 1 + 1) % (cycRot cyc rot).length) (by omega) (by rw [hc'_len]; exact Nat.mod_lt _ (by omega))]
    have hmod : (rot + (dL + dR - 1 + 1) % (cycRot cyc rot).length) % cyc.length = (idx + dR) % cyc.length := by
      rw [hc'_len, mod_add_mod_right]; dsimp only [rot]; rw [mod_add_mod_left]
      rw [show idx + cyc.length - dL + (dL + dR - 1 + 1) = (idx + dR) + cyc.length by omega, Nat.add_mod_right]
    simp only [hmod]; exact hdR_S
  · intro t ht
    rw [cycRot_getElem (cyc := cyc) (start := rot) (t := t + 1) (by omega) (by omega)]
    apply hS_cyc _ (List.getElem_mem _)
    intro hmS
    by_cases h1 : t + 1 < dL
    · have hmod : (rot + (t + 1)) % cyc.length = (idx + cyc.length - (dL - (t + 1))) % cyc.length := by
        dsimp only [rot]; rw [mod_add_mod_left]; congr 1; omega
      simp only [hmod] at hmS
      have := hdL_min (dL - (t + 1)) ⟨by omega, by omega, hmS⟩; omega
    · by_cases h2 : t + 1 = dL
      · have hmod : (rot + (t + 1)) % cyc.length = idx := by
          dsimp only [rot]; rw [mod_add_mod_left, show idx + cyc.length - dL + (t + 1) = idx + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
        simp only [hmod] at hmS; exact hnotS hmS
      · have hmod : (rot + (t + 1)) % cyc.length = (idx + (t + 1 - dL)) % cyc.length := by
          dsimp only [rot]; rw [mod_add_mod_left, show idx + cyc.length - dL + (t + 1) = idx + (t + 1 - dL) + cyc.length by omega, Nat.add_mod_right]
        simp only [hmod] at hmS
        have := hdR_min (t + 1 - dL) ⟨by omega, by omega, hmS⟩; omega
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := dL) (by omega) (by omega)]
    have hmod : (rot + dL) % cyc.length = idx := by
      dsimp only [rot]; rw [mod_add_mod_left, show idx + cyc.length - dL + dL = idx + cyc.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    simp only [hmod]

/-- Helper: given a hub `cyc[idx] ∈ S` on a cycle with ANOTHER hub `cyc[j] ∈ S` (`j ≠ idx`),
    rotate `cyc` so `c'[0] ∈ S`, `c'[ℓL + 1] = cyc[idx]`, `c'[(ℓL + ℓR + 2) % m] ∈ S`,
    and both flanking gaps of lengths `ℓL, ℓR` have all vertices degree 2! -/
theorem hairy_classify_hub {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {S : List Nat}
    (hS_cyc : ∀ v ∈ cyc, v ∉ S → G.deg v = 2)
    {idx : Nat} (hidx : idx < cyc.length) (_hS_idx : cyc[idx]'hidx ∈ S)
    (hother_hub : ∃ (j : Nat) (hj : j < cyc.length), j ≠ idx ∧ cyc[j]'hj ∈ S) :
    ∃ (rot ℓL ℓR : Nat) (hsum : ℓL + ℓR + 2 ≤ (cycRot cyc rot).length),
      rot < cyc.length ∧
      IsHairyCycle G (compVerts G u0) (cycRot cyc rot) ∧
      (cycRot cyc rot)[0]'(by rw [cycRot_length]; have := hh.1; omega) ∈ S ∧
      (cycRot cyc rot)[ℓL + 1]'(by omega) = cyc[idx]'hidx ∧
      (cycRot cyc rot)[(ℓL + ℓR + 2) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by rw [cycRot_length]; have := hh.1; omega)) ∈ S ∧
      (∀ t (ht : t < ℓL), G.deg ((cycRot cyc rot)[t + 1]'(by omega)) = 2) ∧
      (∀ t (ht : t < ℓR), G.deg ((cycRot cyc rot)[ℓL + 2 + t]'(by omega)) = 2) := by
  have hm := hh.1
  rcases hother_hub with ⟨j0, hj0, hj0_ne, hj0_S⟩
  have hexL : ∃ d, 1 ≤ d ∧ d < cyc.length ∧ cyc[(idx + cyc.length - d) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
    by_cases hlt : j0 < idx
    · refine ⟨idx - j0, by omega, by omega, ?_⟩
      have hmod : (idx + cyc.length - (idx - j0)) % cyc.length = j0 := by
        rw [show idx + cyc.length - (idx - j0) = j0 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
    · refine ⟨idx + cyc.length - j0, by omega, by omega, ?_⟩
      have hmod : (idx + cyc.length - (idx + cyc.length - j0)) % cyc.length = j0 := by
        rw [show idx + cyc.length - (idx + cyc.length - j0) = j0 by omega, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
  rcases exists_min_nat hexL with ⟨dL, ⟨hdL1, hdL_lt, hdL_S⟩, hdL_min⟩
  have hexR : ∃ d, 1 ≤ d ∧ d < cyc.length ∧ cyc[(idx + d) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
    by_cases hlt : idx < j0
    · refine ⟨j0 - idx, by omega, by omega, ?_⟩
      have hmod : (idx + (j0 - idx)) % cyc.length = j0 := by rw [show idx + (j0 - idx) = j0 by omega, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
    · refine ⟨j0 + cyc.length - idx, by omega, by omega, ?_⟩
      have hmod : (idx + (j0 + cyc.length - idx)) % cyc.length = j0 := by
        rw [show idx + (j0 + cyc.length - idx) = j0 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      simp only [hmod]; exact hj0_S
  rcases exists_min_nat hexR with ⟨dR, ⟨hdR1, hdR_lt, hdR_S⟩, hdR_min⟩
  have hsum_le : dL + dR ≤ cyc.length := by
    apply Classical.byContradiction; intro hgt
    have hmod : (idx + cyc.length - (cyc.length - dR)) % cyc.length = (idx + dR) % cyc.length := by congr 1; omega
    have hS' : cyc[(idx + cyc.length - (cyc.length - dR)) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by simp only [hmod]; exact hdR_S
    have := hdL_min (cyc.length - dR) ⟨by omega, by omega, hS'⟩; omega
  let rot := (idx + cyc.length - dL) % cyc.length
  have hrot_lt : rot < cyc.length := Nat.mod_lt _ (by omega)
  have hc'_len : (cycRot cyc rot).length = cyc.length := cycRot_length cyc rot
  refine ⟨rot, dL - 1, dR - 1, by rw [hc'_len]; omega, hrot_lt, isHairyCycle_rot hh rot, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := 0) (by omega) (by omega)]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hrot_lt]; exact hdL_S
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := dL - 1 + 1) (by omega) (by omega)]
    have hmod : (rot + (dL - 1 + 1)) % cyc.length = idx := by
      dsimp only [rot]; rw [mod_add_mod_left, show idx + cyc.length - dL + (dL - 1 + 1) = idx + cyc.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    simp only [hmod]
  · rw [cycRot_getElem (cyc := cyc) (start := rot) (t := (dL - 1 + (dR - 1) + 2) % (cycRot cyc rot).length) (by omega) (by rw [hc'_len]; exact Nat.mod_lt _ (by omega))]
    have hmod : (rot + (dL - 1 + (dR - 1) + 2) % (cycRot cyc rot).length) % cyc.length = (idx + dR) % cyc.length := by
      rw [hc'_len, mod_add_mod_right]; dsimp only [rot]; rw [mod_add_mod_left]
      rw [show idx + cyc.length - dL + (dL - 1 + (dR - 1) + 2) = (idx + dR) + cyc.length by omega, Nat.add_mod_right]
    simp only [hmod]; exact hdR_S
  · intro t ht
    rw [cycRot_getElem (cyc := cyc) (start := rot) (t := t + 1) (by omega) (by omega)]
    apply hS_cyc _ (List.getElem_mem _); intro hmS
    have hmod : (rot + (t + 1)) % cyc.length = (idx + cyc.length - (dL - (t + 1))) % cyc.length := by
      dsimp only [rot]; rw [mod_add_mod_left]; congr 1; omega
    simp only [hmod] at hmS
    have := hdL_min (dL - (t + 1)) ⟨by omega, by omega, hmS⟩; omega
  · intro t ht
    rw [cycRot_getElem (cyc := cyc) (start := rot) (t := dL - 1 + 2 + t) (by omega) (by omega)]
    apply hS_cyc _ (List.getElem_mem _); intro hmS
    have hmod : (rot + (dL - 1 + 2 + t)) % cyc.length = (idx + (t + 1)) % cyc.length := by
      dsimp only [rot]; rw [mod_add_mod_left, show idx + cyc.length - dL + (dL - 1 + 2 + t) = idx + (t + 1) + cyc.length by omega, Nat.add_mod_right]
    simp only [hmod] at hmS
    have := hdR_min (t + 1) ⟨by omega, by omega, hmS⟩; omega

/-- Helper: given any cycle edge `(cyc[i], cyc[(i + 1) % m])` in a hairy cycle with at least one hub in `S`,
    rotate `cyc` so the edge lies inside a gap `A` of length `ℓ` (`0 ≤ k ≤ ℓ`) between `c'[0] ∈ S` and `c'[(ℓ + 1) % m] ∈ S`! -/
theorem hairy_classify_edge {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {S : List Nat}
    (hS_cyc : ∀ v ∈ cyc, v ∉ S → G.deg v = 2)
    (hS_deg3 : ∀ v ∈ cyc, v ∈ S → 3 ≤ G.deg v)
    (hhas_hub : ∃ (j : Nat) (hj : j < cyc.length), cyc[j]'hj ∈ S)
    {i : Nat} (hi : i < cyc.length) :
    ∃ (rot ℓ k : Nat) (hℓ : ℓ + 1 ≤ (cycRot cyc rot).length) (hk : k ≤ ℓ),
      rot < cyc.length ∧
      IsHairyCycle G (compVerts G u0) (cycRot cyc rot) ∧
      (cycRot cyc rot)[0]'(by rw [cycRot_length]; have := hh.1; omega) ∈ S ∧
      (cycRot cyc rot)[(ℓ + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by rw [cycRot_length]; have := hh.1; omega)) ∈ S ∧
      (∀ t (ht : t < ℓ), G.deg ((cycRot cyc rot)[t + 1]'(by omega)) = 2) ∧
      (cycRot cyc rot)[k]'(by omega) = cyc[i]'hi ∧
      (cycRot cyc rot)[(k + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by rw [cycRot_length]; have := hh.1; omega)) =
        cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by have := hh.1; omega)) := by
  have hm := hh.1
  have hi1 : (i + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
  by_cases hi_S : cyc[i]'hi ∈ S
  · by_cases hi1_S : cyc[(i + 1) % cyc.length]'hi1 ∈ S
    · -- Both endpoints in `S`: `0`-gap (`rot = i, ℓ = 0, k = 0`)!
      refine ⟨i, 0, 0, by rw [cycRot_length]; omega, Nat.le_refl _, hi, isHairyCycle_rot hh i, ?_, ?_, fun _ ht => by omega, ?_, ?_⟩
      · rw [cycRot_getElem (cyc := cyc) (start := i) (t := 0) (by omega) (by omega)]
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact hi_S
      · rw [cycRot_getElem (cyc := cyc) (start := i) (t := (0 + 1) % (cycRot cyc i).length) (by omega) (by rw [cycRot_length]; exact Nat.mod_lt _ (by omega))]
        have hmod : (i + (0 + 1) % (cycRot cyc i).length) % cyc.length = (i + 1) % cyc.length := by
          rw [cycRot_length, Nat.mod_eq_of_lt (by omega : 1 < cyc.length)]
        simp only [hmod]; exact hi1_S
      · rw [cycRot_getElem (cyc := cyc) (start := i) (t := 0) (by omega) (by omega)]
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]
      · rw [cycRot_getElem (cyc := cyc) (start := i) (t := (0 + 1) % (cycRot cyc i).length) (by omega) (by rw [cycRot_length]; exact Nat.mod_lt _ (by omega))]
        have hmod : (i + (0 + 1) % (cycRot cyc i).length) % cyc.length = (i + 1) % cyc.length := by
          rw [cycRot_length, Nat.mod_eq_of_lt (by omega : 1 < cyc.length)]
        simp only [hmod]
    · -- `cyc[i] ∈ S`, `cyc[(i + 1) % m] ∉ S`: classify `cyc[(i + 1) % m]` (gives `s = 1`, so `k = 0`!)
      rcases hairy_classify_vertex hh hS_cyc hi1 hi1_S hhas_hub with ⟨rot, ℓ, s, hℓ_le, hs1, hsℓ, hrot_lt, hh', h0S, hRS, hgap, hcs⟩
      have hc'_len : (cycRot cyc rot).length = cyc.length := cycRot_length cyc rot
      have hprev : (cycRot cyc rot)[s - 1]'(by omega) = cyc[i]'hi := by
        have h1 := cycRot_getElem (cyc := cyc) (start := rot) (t := s) (by omega) (by omega)
        have h2 := cycRot_getElem (cyc := cyc) (start := rot) (t := s - 1) (by omega) (by omega)
        rw [h1] at hcs
        have heq_idx := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) hi1 hcs
        have hmod : (rot + (s - 1)) % cyc.length = i := by
          have h1' : ((rot + s) % cyc.length + (cyc.length - 1)) % cyc.length = (rot + (s - 1)) % cyc.length := by
            rw [mod_add_mod_left, show rot + s + (cyc.length - 1) = (rot + (s - 1)) + cyc.length by omega, Nat.add_mod_right]
          have h2' : ((i + 1) % cyc.length + (cyc.length - 1)) % cyc.length = i := by
            rw [mod_add_mod_left, show i + 1 + (cyc.length - 1) = i + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          rw [← h1', heq_idx, h2']
        rw [h2]; simp only [hmod]
      have hs_eq1 : s = 1 := by
        apply Classical.byContradiction; intro hne
        have hd2 := hgap (s - 2) (by omega)
        have hidx_eq : (cycRot cyc rot)[s - 2 + 1]'(by omega) = (cycRot cyc rot)[s - 1]'(by omega) := by congr 1; omega
        rw [hidx_eq, hprev] at hd2
        have hd3 := hS_deg3 _ (List.getElem_mem hi) hi_S; omega
      refine ⟨rot, ℓ, 0, hℓ_le, Nat.zero_le _, hrot_lt, hh', h0S, hRS, hgap, ?_, ?_⟩
      · have h0eq : (cycRot cyc rot)[0]'(by omega) = (cycRot cyc rot)[s - 1]'(by omega) := by congr 1; omega
        rw [h0eq]; exact hprev
      · have h1eq : (cycRot cyc rot)[(0 + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by omega)) =
                    (cycRot cyc rot)[s]'(by omega) := by
          congr 1; rw [hc'_len, Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1eq]; exact hcs
  · -- `cyc[i] ∉ S`: classify `cyc[i]` directly (`k = s`, `1 ≤ s ≤ ℓ`)!
    rcases hairy_classify_vertex hh hS_cyc hi hi_S hhas_hub with ⟨rot, ℓ, s, hℓ_le, hs1, hsℓ, hrot_lt, hh', h0S, hRS, hgap, hcs⟩
    refine ⟨rot, ℓ, s, hℓ_le, hsℓ, hrot_lt, hh', h0S, hRS, hgap, hcs, ?_⟩
    have hc'_len : (cycRot cyc rot).length = cyc.length := cycRot_length cyc rot
    have h1 := cycRot_getElem (cyc := cyc) (start := rot) (t := s) (by omega) (by omega)
    have h2 := cycRot_getElem (cyc := cyc) (start := rot) (t := (s + 1) % (cycRot cyc rot).length) (by omega) (by rw [hc'_len]; exact Nat.mod_lt _ (by omega))
    rw [h1] at hcs
    have heq_idx := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) hi hcs
    have hmod : (rot + (s + 1) % (cycRot cyc rot).length) % cyc.length = (i + 1) % cyc.length := by
      rw [hc'_len, mod_add_mod_right, show rot + (s + 1) = (rot + s) + 1 by omega, ← mod_add_mod_left, heq_idx]
    rw [h2]; simp only [hmod]

/-! ## Section 5: Step 4 Subcase 4b Branch `a1' = 0` (`hairy_subcase4b_branch0_lb`) -/

/-- Companion to `hairy_del_leaf_and_adj_nu` for deleting the LEFT adjacent gap vertex `c_1 = cyc[ℓL]`
    when both `ℓL` and `ℓR` are odd (`Δν = 0`)! -/
theorem hairy_del_leaf_and_left_adj_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ cyc.length) (hℓL_odd : ℓL % 2 = 1) (hℓR_odd : ℓR % 2 = 1)
    (hL_S : cyc[0]'(by omega) ∈ S)
    (h_S : cyc[ℓL + 1]'(by omega) ∈ S)
    (hR_S : cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL_deg2 : ∀ t (ht : t < ℓL), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hAR_deg2 : ∀ t (ht : t < ℓR), G.deg (cyc[ℓL + 2 + t]'(by omega)) = 2)
    (hh_deg3 : G.deg (cyc[ℓL + 1]'(by omega)) = 3)
    {w : Nat} (hw : w < G.n) (h_adj_w : G.adj (cyc[ℓL + 1]'(by omega)) w) (hw_deg : G.deg w = 1)
    (hc1 : shiftDownVert w (cyc[ℓL]'(by omega)) < (G.deleteVertex w hw).n) :
    ((G.deleteVertex w hw).deleteVertex (shiftDownVert w (cyc[ℓL]'(by omega))) hc1).nu = G.nu := by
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
  have hcyc1_get : ∀ k (hk : k < cyc.length), cyc1[k]'(by rw [hcyc1_len]; exact hk) = shiftDownVert w (cyc[k]'hk) := fun k hk => by simp [cyc1]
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
  have hget_c1 : cyc1[ℓL]'(by rw [hcyc1_len]; omega) = shiftDownVert w (cyc[ℓL]'(by omega)) := hcyc1_get ℓL (by omega)
  have hdel2 := hairy_del_gap_vertex_nu (ℓ := ℓL + 1 + ℓR) (s := ℓL) hh1 hSw_valid (by rw [hcyc1_len]; omega)
    (by omega) (by omega) hH1_S0 hH1_SR hH1_gap (hget_c1.symm ▸ hc1)
  have hH2_eq : (H1.deleteVertex (cyc1[ℓL]'(by rw [hcyc1_len]; omega)) (hget_c1.symm ▸ hc1)).nu =
      (H1.deleteVertex (shiftDownVert w (cyc[ℓL]'(by omega))) hc1).nu := by
    have hEq : ∀ (x y : Nat) (hx : x < H1.n) (hy : y < H1.n), x = y → H1.deleteVertex x hx = H1.deleteVertex y hy := by
      intro x y hx hy heq; subst heq; rfl
    exact congrArg FinGraph.nu (hEq _ _ _ _ hget_c1)
  rw [hH2_eq] at hdel2
  dsimp only [H1] at hH1_nu hdel2
  omega

/-- **Exact Step 4 Subcase 4b (`a1' = false`) Circuit Reduction (`hairy_subcase4b_branch0_lb`):**
    In `H1 := G - w` with `S_H1 := S.map (shiftDownVert w)` and `a1' := shiftDownVert w cyc[ℓL + 2]`
    pinned to `false` (so `S_a1 := a1' :: S_H1`), applying `PIN_1(c1' = true)` + `fcLB_restrict_switch_true_pin_unpin`
    reduces to `H2 := H1 - c1'` with valid pinned set `S_c1 := (S_a1.filter (!H1.adj c1' ·)).map (shiftDownVert c1')`
    (where `h1` becomes a degree-1 leaf of `a1'` in `H2`!)! -/
theorem hairy_subcase4b_branch0_lb {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    (hS_deg3 : ∀ s ∈ S, 3 ≤ G.deg s)
    {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ cyc.length) (hℓL_odd : ℓL % 2 = 1) (hℓR_odd : ℓR % 2 = 1)
    (hL_S : cyc[0]'(by omega) ∈ S)
    (h_S : cyc[ℓL + 1]'(by omega) ∈ S)
    (hR_S : cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL_deg2 : ∀ t (ht : t < ℓL), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hAR_deg2 : ∀ t (ht : t < ℓR), G.deg (cyc[ℓL + 2 + t]'(by omega)) = 2)
    (hh_deg3 : G.deg (cyc[ℓL + 1]'(by omega)) = 3)
    {w : Nat} (hw : w < G.n) (h_adj_w : G.adj (cyc[ℓL + 1]'(by omega)) w) (hw_deg : G.deg w = 1)
    (hc1 : shiftDownVert w (cyc[ℓL]'(by omega)) < (G.deleteVertex w hw).n)
    (hIH : ∀ (H2 : FinGraph) (S2 : List Nat),
      H2 = (G.deleteVertex w hw).deleteVertex (shiftDownVert w (cyc[ℓL]'(by omega))) hc1 →
      ValidPinnedSet H2 S2 →
      FcLB (pinSwitches (protectedFn H2) S2) (H2.phi - S2.length)) :
    let H1 := G.deleteVertex w hw
    let S_H1 := S.map (shiftDownVert w)
    let a1' := shiftDownVert w (cyc[ℓL + 2]'(by omega))
    FcLB (restrictFn (pinSwitches (protectedFn H1) S_H1) a1' false) (G.phi - S.length - 6) := by
  intro H1 S_H1 a1'
  have hm := hh.1
  let h := cyc[ℓL + 1]'(by omega)
  let a1 := cyc[ℓL + 2]'(by omega)
  let c1 := cyc[ℓL]'(by omega)
  let h1 := shiftDownVert w h
  let c1' := shiftDownVert w c1
  let H2 := H1.deleteVertex c1' hc1
  have hw_not_cyc : w ∉ cyc := fun hm' => by
    rcases List.getElem_of_mem hm' with ⟨k, hk, rfl⟩; have := (hairy_cyc_neighbors hh hk).2.2.2.1; omega
  have hw_not_S : w ∉ S := fun hm' => by have := (hS.2 w hm').2.1; omega
  have hS_ne_w : ∀ s ∈ S, s ≠ w := fun s hs e => hw_not_S (e ▸ hs)
  have hw_only_h : ∀ z, G.adj w z → z = h := fun z hz => eq_of_adj_leaf hw_deg h_adj_w (adj_symm hz)
  have hh_ne_w : h ≠ w := adj_ne h_adj_w
  have ha1_ne_w : a1 ≠ w := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
  have hc1_ne_w : c1 ≠ w := fun e => hw_not_cyc (e ▸ List.getElem_mem _)
  have ha1_deg2 : G.deg a1 = 2 := hAR_deg2 0 (by omega)
  have hc1_deg2 : G.deg c1 = 2 := by
    have := hAL_deg2 (ℓL - 1) (by omega)
    have heq : cyc[ℓL - 1 + 1]'(by omega) = c1 := by dsimp only [c1]; congr 1; omega
    rwa [heq] at this
  have ha1_not_S : a1 ∉ S := fun hm' => by have := hS_deg3 a1 hm'; omega
  have hc1_not_S : c1 ∉ S := fun hm' => by have := hS_deg3 c1 hm'; omega
  have hm4 : 4 ≤ cyc.length := by omega
  have ha1_ne_h : a1 ≠ h := fun e => by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) e; omega
  have hc1_ne_h : c1 ≠ h := fun e => by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) e; omega
  have ha1_ne_c1 : a1 ≠ c1 := fun e => by have := nodup_getElem_inj hh.2.1 (by omega) (by omega) e; omega
  have hnot_adj_a1c1 : ¬ G.adj c1 a1 := fun hadj => by
    rcases hh.2.2.2.2.1 ℓL (by omega) (ℓL + 2) (by omega) hadj with h1' | h2'
    · rw [Nat.mod_eq_of_lt (by omega)] at h1'; omega
    · by_cases hlt : ℓL + 2 + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
      · rw [show ℓL + 2 + 1 = cyc.length by omega, Nat.mod_self] at h2'; omega
  have hadj_c1h : G.adj c1 h := by
    have := hh.2.2.2.1 ℓL (by omega); simp only [Nat.mod_eq_of_lt (by omega : ℓL + 1 < cyc.length)] at this; exact this
  have hadj_ha1 : G.adj h a1 := by
    have := hh.2.2.2.1 (ℓL + 1) (by omega); simp only [Nat.mod_eq_of_lt (by omega : ℓL + 1 + 1 < cyc.length)] at this; exact this
  have hH1_adj : ∀ x y, x ≠ w → y ≠ w → (H1.adj (shiftDownVert w x) (shiftDownVert w y) ↔ G.adj x y) := fun x y hx hy => by
    rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert hx, shiftUpVert_shiftDownVert hy]
    exact ⟨fun h' => h'.2.2, fun h' => ⟨shiftDownVert_lt hw (adj_lt h').1 hx, shiftDownVert_lt hw (adj_lt h').2 hy, h'⟩⟩
  have hH1_deg : ∀ v (hv : v < G.n), v ≠ w → H1.deg (shiftDownVert w v) + (if v = h then 1 else 0) = G.deg v := by
    intro v hv hvw
    have hd : H1.deg (shiftDownVert w v) + (if G.adj w v then 1 else 0) = G.deg v := deleteVertex_deg_eq hw hv hvw
    by_cases hvh : v = h
    · rw [hvh] at hd ⊢
      have ha : G.adj w h := adj_symm h_adj_w
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hd
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hd
    · have hna : ¬ G.adj w v := fun ha => hvh (hw_only_h v ha)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hna)] at hd
      rw [ite_eq_right_of_eq_false _ _ (eq_false hvh)]; exact hd
  have hSH1_nd : S_H1.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ w) → (L.map (shiftDownVert w)).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux S hS.1 hS_ne_w
  let S_a1 := a1' :: S_H1
  have ha1'_not_SH1 : a1' ∉ S_H1 := fun hm' => by
    rcases List.mem_map.mp hm' with ⟨s, hsS, hse⟩
    exact ha1_not_S ((shiftDown_inj (hS_ne_w s hsS) ha1_ne_w hse) ▸ hsS)
  have hSa1_nd : S_a1.Nodup := List.nodup_cons.mpr ⟨ha1'_not_SH1, hSH1_nd⟩
  have hSa1_lt : ∀ v ∈ S_a1, v < H1.n := fun v hv => by
    rw [List.mem_cons] at hv; rcases hv with rfl | hv'
    · exact shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) ha1_ne_w
    · rcases List.mem_map.mp hv' with ⟨s, hsS, rfl⟩; exact shiftDownVert_lt hw (hS.2 s hsS).1 (hS_ne_w s hsS)
  have hc1'_not_Sa1 : c1' ∉ S_a1 := fun hm' => by
    rw [List.mem_cons] at hm'; rcases hm' with heq | hm'
    · exact ha1_ne_c1 (shiftDown_inj ha1_ne_w hc1_ne_w heq.symm)
    · rcases List.mem_map.mp hm' with ⟨s, hsS, hse⟩
      exact hc1_not_S ((shiftDown_inj (hS_ne_w s hsS) hc1_ne_w hse) ▸ hsS)
  have hc1'_deg : H1.deg c1' = 2 := by
    have hd : H1.deg c1' + (if c1 = h then 1 else 0) = G.deg c1 :=
      hH1_deg c1 (hairy_cyc_lt hh _ (List.getElem_mem _)) hc1_ne_w
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc1_ne_h), Nat.add_zero] at hd; omega
  have hh1_deg : H1.deg h1 = 2 := by
    have hd : H1.deg h1 + (if h = h then 1 else 0) = G.deg h :=
      hH1_deg h (hairy_cyc_lt hh _ (List.getElem_mem _)) hh_ne_w
    have hd_h : G.deg h = 3 := hh_deg3
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hd; omega
  have ha1'_deg : H1.deg a1' = 2 := by
    have hd : H1.deg a1' + (if a1 = h then 1 else 0) = G.deg a1 :=
      hH1_deg a1 (hairy_cyc_lt hh _ (List.getElem_mem _)) ha1_ne_w
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha1_ne_h), Nat.add_zero] at hd; omega
  have hH1_adj_c1h : H1.adj c1' h1 := (hH1_adj c1 h hc1_ne_w hh_ne_w).mpr hadj_c1h
  have hH1_adj_ha1 : H1.adj h1 a1' := (hH1_adj h a1 hh_ne_w ha1_ne_w).mpr hadj_ha1
  have hH1_not_c1a1 : ¬ H1.adj c1' a1' := fun h' => hnot_adj_a1c1 ((hH1_adj c1 a1 hc1_ne_w ha1_ne_w).mp h')
  have hh1_in_SH1 : h1 ∈ S_H1 := List.mem_map.mpr ⟨h, h_S, rfl⟩
  -- Private edge property for `fcLB_restrict_switch_true_pin_unpin` at `c1'` in `(H1, S_a1)`!
  have hS_priv : ∀ v ∈ S_a1, ¬ H1.adj c1' v → ∀ z, H1.adj c1' z → z ∉ S_a1 →
      ∃ (j : Nat) (hj : j < H1.edges.length),
        edgeIncident (H1.edges[j]'hj) v = true ∧ edgeIncident (H1.edges[j]'hj) c1' = false ∧
        edgeIncident (H1.edges[j]'hj) z = false := by
    intro v hv hna z hcz hz_not
    rw [List.mem_cons] at hv; rcases hv with rfl | hv'
    · -- `v = a1'`: private edge is `(a1', h1)`!
      rcases adj_iff_exists_edge.mp (adj_symm hH1_adj_ha1) with ⟨j, hj, he⟩
      have hzh1 : z ≠ h1 := fun e => hz_not (List.mem_cons_of_mem _ (e ▸ hh1_in_SH1))
      have hza1 : z ≠ a1' := fun e => hz_not (e ▸ List.mem_cons_self ..)
      have hc1h1 : c1' ≠ h1 := adj_ne hH1_adj_c1h
      have hc1a1 : c1' ≠ a1' := fun e => ha1_ne_c1 (shiftDown_inj ha1_ne_w hc1_ne_w e.symm)
      refine ⟨j, hj, ?_, ?_, ?_⟩
      · rcases he with h' | h' <;> simp [edgeIncident, h']
      · rcases he with h' | h' <;> simp [edgeIncident, h', hc1a1.symm, hc1h1.symm]
      · rcases he with h' | h' <;> simp [edgeIncident, h', hza1.symm, hzh1.symm]
    · -- `v = shiftDownVert w s` (`s ∈ S, s ≠ h`): private edge is `(v, shiftDownVert w w_s)`!
      rcases List.mem_map.mp hv' with ⟨s, hsS, rfl⟩
      have hsh : s ≠ h := fun e => hna (e ▸ hH1_adj_c1h)
      rcases hS.2 s hsS with ⟨hs_lt, _, ws, hws_lt, hsws, hws_deg⟩
      have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
      have hsws_H1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws
      have hws_deg1 : H1.deg (shiftDownVert w ws) = 1 := by
        have hd := hH1_deg ws hws_lt hws_ne_w
        have hws_ne_h : ws ≠ h := fun e => by subst e; have hd3 : G.deg h = 3 := hh_deg3; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd; omega
      rcases adj_iff_exists_edge.mp hsws_H1 with ⟨j, hj, he⟩
      have hsc1 : shiftDownVert w s ≠ c1' := fun e => hc1_not_S (shiftDown_inj (hS_ne_w s hsS) hc1_ne_w e ▸ hsS)
      have hsz : shiftDownVert w s ≠ z := fun e => hz_not (List.mem_cons_of_mem _ (e ▸ List.mem_map.mpr ⟨s, hsS, rfl⟩))
      have hwsc1 : shiftDownVert w ws ≠ c1' := fun e => hna (e ▸ adj_symm hsws_H1)
      have hwsz : shiftDownVert w ws ≠ z := fun e => hsc1 (eq_of_adj_leaf hws_deg1 hsws_H1 (e ▸ hcz)).symm
      refine ⟨j, hj, ?_, ?_, ?_⟩
      · rcases he with h' | h' <;> simp [edgeIncident, h']
      · rcases he with h' | h' <;> simp [edgeIncident, h', hsc1, hwsc1]
      · rcases he with h' | h' <;> simp [edgeIncident, h', hsz, hwsz]
  -- Verify `ValidPinnedSet H2 S2` where `S2 := (S_a1.filter (!H1.adj c1' ·)).map (shiftDownVert c1')`!
  let S2_raw := S_a1.filter (fun v => !decide (H1.adj c1' v))
  let S2 := S2_raw.map (shiftDownVert c1')
  have hS2_nd : S2.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ c1') → (L.map (shiftDownVert c1')).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux S2_raw (nodup_filter _ hSa1_nd) (fun v hv e => hc1'_not_Sa1 (e ▸ (List.mem_filter.mp hv).1))
  have hS2_valid : ValidPinnedSet H2 S2 := by
    refine ⟨hS2_nd, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨v, hvF, rfl⟩
    rcases List.mem_filter.mp hvF with ⟨hvS, hvna⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hvna
    have hv_lt := hSa1_lt v hvS
    have hv_ne_c1 : v ≠ c1' := fun e => hc1'_not_Sa1 (e ▸ hvS)
    rw [List.mem_cons] at hvS; rcases hvS with rfl | hv'
    · -- `v = a1'`: in `H2 = H1 - c1'`, `a1'` has degree 2 and leaf `shiftDownVert c1' h1`!
      have hd_a1 : H2.deg (shiftDownVert c1' a1') = 2 := by
        have hd : H2.deg (shiftDownVert c1' a1') + (if H1.adj c1' a1' then 1 else 0) = H1.deg a1' :=
          deleteVertex_deg_eq hc1 hv_lt hv_ne_c1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hH1_not_c1a1), Nat.add_zero] at hd; omega
      have hh1_ne_c1 : h1 ≠ c1' := (adj_ne hH1_adj_c1h).symm
      have hh1_lt : h1 < H1.n := shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) hh_ne_w
      have hd_h1 : H2.deg (shiftDownVert c1' h1) = 1 := by
        have hd : H2.deg (shiftDownVert c1' h1) + (if H1.adj c1' h1 then 1 else 0) = H1.deg h1 :=
          deleteVertex_deg_eq hc1 hh1_lt hh1_ne_c1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hH1_adj_c1h)] at hd; omega
      have hadj_H2 : H2.adj (shiftDownVert c1' a1') (shiftDownVert c1' h1) := by
        apply (deleteVertex_adj_iff hc1 _ _).mpr
        refine ⟨shiftDownVert_lt hc1 hv_lt hv_ne_c1, shiftDownVert_lt hc1 hh1_lt hh1_ne_c1, ?_⟩
        rw [shiftUpVert_shiftDownVert hv_ne_c1, shiftUpVert_shiftDownVert hh1_ne_c1]; exact adj_symm hH1_adj_ha1
      exact ⟨shiftDownVert_lt hc1 hv_lt hv_ne_c1, by omega, shiftDownVert c1' h1, shiftDownVert_lt hc1 hh1_lt hh1_ne_c1, hadj_H2, hd_h1⟩
    · rcases List.mem_map.mp hv' with ⟨s, hsS, rfl⟩
      have hsh : s ≠ h := fun e => hvna (e ▸ hH1_adj_c1h)
      rcases hS.2 s hsS with ⟨hs_lt, hs_deg, ws, hws_lt, hsws, hws_deg⟩
      have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
      have hws_ne_h : ws ≠ h := fun e => by subst e; have hd3 : G.deg h = 3 := hh_deg3; omega
      have hws_lt1 : shiftDownVert w ws < H1.n := shiftDownVert_lt hw hws_lt hws_ne_w
      have hws_deg1 : H1.deg (shiftDownVert w ws) = 1 := by
        have hd := hH1_deg ws hws_lt hws_ne_w; rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd; omega
      have hsws_H1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws
      have hws_ne_c1 : shiftDownVert w ws ≠ c1' := fun e => by rw [e] at hws_deg1; omega
      have hws_na_c1 : ¬ H1.adj c1' (shiftDownVert w ws) := fun hadj =>
        hv_ne_c1 (eq_of_adj_leaf hws_deg1 hsws_H1 hadj).symm
      have hd_s : 2 ≤ H2.deg (shiftDownVert c1' (shiftDownVert w s)) := by
        have hd1 := hH1_deg s hs_lt (hS_ne_w s hsS); rw [ite_eq_right_of_eq_false _ _ (eq_false hsh), Nat.add_zero] at hd1
        have hd2 : H2.deg (shiftDownVert c1' (shiftDownVert w s)) + (if H1.adj c1' (shiftDownVert w s) then 1 else 0) = H1.deg (shiftDownVert w s) :=
          deleteVertex_deg_eq hc1 hv_lt hv_ne_c1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hvna), Nat.add_zero] at hd2
        have hd3 := hS_deg3 s hsS; omega
      have hd_ws : H2.deg (shiftDownVert c1' (shiftDownVert w ws)) = 1 := by
        have hd2 : H2.deg (shiftDownVert c1' (shiftDownVert w ws)) + (if H1.adj c1' (shiftDownVert w ws) then 1 else 0) = H1.deg (shiftDownVert w ws) :=
          deleteVertex_deg_eq hc1 hws_lt1 hws_ne_c1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hws_na_c1), Nat.add_zero] at hd2; omega
      have hadj_H2 : H2.adj (shiftDownVert c1' (shiftDownVert w s)) (shiftDownVert c1' (shiftDownVert w ws)) := by
        apply (deleteVertex_adj_iff hc1 _ _).mpr
        refine ⟨shiftDownVert_lt hc1 hv_lt hv_ne_c1, shiftDownVert_lt hc1 hws_lt1 hws_ne_c1, ?_⟩
        rw [shiftUpVert_shiftDownVert hv_ne_c1, shiftUpVert_shiftDownVert hws_ne_c1]; exact hsws_H1
      exact ⟨shiftDownVert_lt hc1 hv_lt hv_ne_c1, hd_s, shiftDownVert c1' (shiftDownVert w ws),
             shiftDownVert_lt hc1 hws_lt1 hws_ne_c1, hadj_H2, hd_ws⟩
  have hGn4 : 4 ≤ G.n := by
    have := nodup_length_le_of_subset hh.2.1 (fun v hv => List.mem_range.mpr (hairy_cyc_lt hh v hv))
    rw [List.length_range] at this; omega
  have hH1_n : H1.n = G.n - 1 := rfl
  have hH2_n_eq : H2.n = H1.n - 1 := rfl
  have hH2_n : 1 ≤ H2.n := by omega
  have hnc_H2 : NonConst (pinSwitches (protectedFn H2) S2) := pinSwitches_nonConst_of_valid hH2_n hS2_valid
  have hlb_H2 : FcLB (pinSwitches (protectedFn H2) S2) (H2.phi - S2.length) := hIH H2 S2 rfl hS2_valid
  have hlb_c1 : FcLB (restrictFn (pinSwitches (protectedFn H1) S_a1) c1' true)
      (H2.phi - S2.length + (H1.deg c1' - (S_a1.length - S2_raw.length))) :=
    fcLB_restrict_switch_true_pin_unpin hc1 hSa1_nd hSa1_lt hc1'_not_Sa1 hS_priv hnc_H2 hlb_H2
  -- Compute exact arithmetic!
  have hH2_nu : H2.nu = G.nu := hairy_del_leaf_and_left_adj_nu hh hS hsum hℓL_odd hℓR_odd hL_S h_S hR_S hAL_deg2 hAR_deg2 hh_deg3 hw h_adj_w hw_deg hc1
  have hH1_e : H1.edges.length + 1 = G.edges.length := by
    have hde : H1.edges.length + G.deg w = G.edges.length := deleteVertex_edges_length G w hw; omega
  have hH2_e : H2.edges.length + 2 = H1.edges.length := by
    have hde : H2.edges.length + H1.deg c1' = H1.edges.length := deleteVertex_edges_length H1 c1' hc1; omega
  have hH2_phi : H2.phi + 8 = G.phi := by
    have hnu_le := two_mul_nu_le_n H2
    have hnG : H2.n + 2 = G.n := by omega
    unfold FinGraph.phi; omega
  have hS2_len : S2.length = S2_raw.length := List.length_map _
  have hSa1_len : S_a1.length = S.length + 1 := by simp [S_a1, S_H1]
  have hS2_le_Sa1 : S2_raw.length ≤ S_a1.length := List.length_filter_le _ _
  have hk_le2 : S_a1.length - S2_raw.length ≤ 2 := by
    have hfilt_adj : (S_a1.filter (fun v => decide (H1.adj c1' v))).length + S2_raw.length = S_a1.length := by
      have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
        intro L p; induction L with | nil => rfl | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
      exact haux S_a1 (fun v => decide (H1.adj c1' v))
    have hsub := nodup_length_le_of_subset (nodup_filter _ hSa1_nd) (fun v hv =>
      (mem_neighbors_iff H1 c1' v).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
    rw [← deg_eq_neighbors_length] at hsub; omega
  -- Also `S2.length ≤ H2.phi` via `validPinnedSet_le_phi hS2_valid`!
  have hS2_le_phi : S2.length ≤ H2.phi := validPinnedSet_le_phi hS2_valid
  have hc1'_lt_H1 : c1' < H1.n := hc1
  -- And `DependsOn (pinSwitches (protectedFn H1) S_a1) c1'`!
  have hdep_c1 : DependsOn (pinSwitches (protectedFn H1) S_a1) c1' := by
    -- Set all edges incident to `c1'` to `false`, all other edges to `true`, all non-`S_a1` switches to `true`!
    let env : Nat → Bool := fun y =>
      if y < H1.n then true
      else if h' : y - H1.n < H1.edges.length then !edgeIncident (H1.edges[y - H1.n]'h') c1' else true
    refine ⟨env, ?_⟩
    have hge_not : ∀ y, H1.n ≤ y → y ∉ S_a1 := fun y hy hm' => by have := hSa1_lt y hm'; omega
    have hf : pinSwitches (protectedFn H1) S_a1 (update env c1' false) = false := by
      cases hc : pinSwitches (protectedFn H1) S_a1 (update env c1' false)
      · rfl
      · exfalso; simp only [pinSwitches_eval] at hc
        rcases (protectedFn_iff H1 _).mp hc c1' hc1'_lt_H1 with hsw | ⟨k, hk, hinc, hEk⟩
        · simp [hc1'_not_Sa1, update] at hsw
        · simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega,
                env, show ¬ (H1.n + k < H1.n) by omega, hk, hinc] at hEk
    have ht : pinSwitches (protectedFn H1) S_a1 (update env c1' true) = true := by
      simp only [pinSwitches_eval]; apply (protectedFn_iff H1 _).mpr; intro v hv
      by_cases hvc : v = c1'
      · rw [hvc]; left; simp [hc1'_not_Sa1, update]
      · by_cases hvS : v ∈ S_a1
        · by_cases hvh1 : v = h1
          · -- `h1` is covered by `(h1, a1')` (NOT incident to `c1'`)!
            rcases adj_iff_exists_edge.mp hH1_adj_ha1 with ⟨k, hk, hek⟩
            have hnot_c1 : edgeIncident (H1.edges[k]'hk) c1' = false := by
              have h1' : h1 ≠ c1' := (adj_ne hH1_adj_c1h).symm
              have h2' : a1' ≠ c1' := fun e => ha1_ne_c1 (shiftDown_inj ha1_ne_w hc1_ne_w e)
              rcases hek with h' | h' <;> simp [edgeIncident, h', h1', h2']
            have hinc_v : edgeIncident (H1.edges[k]'hk) v = true := by
              rw [hvh1]; rcases hek with h' | h' <;> simp [edgeIncident, h']
            right; refine ⟨k, hk, hinc_v, ?_⟩
            simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega,
                  env, show ¬ (H1.n + k < H1.n) by omega, hk, hnot_c1]
          · rw [List.mem_cons] at hvS; rcases hvS with rfl | hv'
            · -- `a1'` is covered by `(h1, a1')`!
              rcases adj_iff_exists_edge.mp hH1_adj_ha1 with ⟨k, hk, hek⟩
              have hnot_c1 : edgeIncident (H1.edges[k]'hk) c1' = false := by
                have h1' : h1 ≠ c1' := (adj_ne hH1_adj_c1h).symm
                have h2' : a1' ≠ c1' := fun e => ha1_ne_c1 (shiftDown_inj ha1_ne_w hc1_ne_w e)
                rcases hek with h' | h' <;> simp [edgeIncident, h', h1', h2']
              have hinc_v : edgeIncident (H1.edges[k]'hk) a1' = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
              right; refine ⟨k, hk, hinc_v, ?_⟩
              simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega,
                    env, show ¬ (H1.n + k < H1.n) by omega, hk, hnot_c1]
            · -- `s ∈ S \ {h}` is covered by its leaf edge `(s, ws)`!
              rcases List.mem_map.mp hv' with ⟨s, hsS, rfl⟩
              have hsh : s ≠ h := fun e => hvh1 (by congr 1)
              rcases hS.2 s hsS with ⟨_, _, ws, hws_lt, hsws, hws_deg⟩
              have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
              have hws_ne_h : ws ≠ h := fun e => by subst e; have hd3 : G.deg h = 3 := hh_deg3; omega
              have hsws_H1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws
              have hws_ne_c1 : shiftDownVert w ws ≠ c1' := fun e => by
                have hd := hH1_deg ws hws_lt hws_ne_w; rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd; rw [e] at hd; omega
              rcases adj_iff_exists_edge.mp hsws_H1 with ⟨k, hk, hek⟩
              have hnot_c1 : edgeIncident (H1.edges[k]'hk) c1' = false := by
                rcases hek with h' | h' <;> simp [edgeIncident, h', hvc, hws_ne_c1]
              have hinc_v : edgeIncident (H1.edges[k]'hk) (shiftDownVert w s) = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
              right; refine ⟨k, hk, hinc_v, ?_⟩
              simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega,
                    env, show ¬ (H1.n + k < H1.n) by omega, hk, hnot_c1]
        · left; simp [hvS, update, hvc, env, hv]
    rw [hf, ht]; simp
  have hnc_c1 : NonConst (restrictFn (pinSwitches (protectedFn H1) S_a1) c1' true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have hge_not : ∀ y, H1.n ≤ y → y ∉ S_a1 := fun y hy hm' => by have := hSa1_lt y hm'; omega
    have hf : restrictFn (pinSwitches (protectedFn H1) S_a1) c1' true (fun _ => false) = false := by
      cases hc : restrictFn (pinSwitches (protectedFn H1) S_a1) c1' true (fun _ => false)
      · rfl
      · exfalso; simp only [restrictFn, pinSwitches_eval] at hc
        have hh1_lt : h1 < H1.n := shiftDownVert_lt hw (hairy_cyc_lt hh _ (List.getElem_mem _)) hh_ne_w
        rcases (protectedFn_iff H1 _).mp hc h1 hh1_lt with hsw | ⟨k, hk, _, hEk⟩
        · simp at hsw; exact hsw.1 (List.mem_cons_of_mem _ hh1_in_SH1)
        · simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega] at hEk
    have ht : restrictFn (pinSwitches (protectedFn H1) S_a1) c1' true (fun _ => true) = true := by
      simp only [restrictFn, pinSwitches_eval]; apply (protectedFn_iff H1 _).mpr; intro v hv
      by_cases hvS : v ∈ S_a1
      · have hdeg1 : 1 ≤ H1.deg v := by
          rw [List.mem_cons] at hvS; rcases hvS with rfl | hv'
          · omega
          · rcases List.mem_map.mp hv' with ⟨s, hsS, rfl⟩
            have hd := hH1_deg s (hS.2 s hsS).1 (hS_ne_w s hsS)
            have hd3 := hS_deg3 s hsS
            by_cases hsh : s = h
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hsh)] at hd; omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hsh)] at hd; omega
        rcases deg_pos_exists_edge hdeg1 with ⟨k, hk, hinc⟩
        right; refine ⟨k, hk, hinc, ?_⟩
        simp [hge_not (H1.n + k) (by omega), update, show H1.n + k ≠ c1' by omega]
      · left; simp [hvS, update]
    rw [hf, ht]; simp
  rw [← pinSwitches_cons_restrict]
  have hlb_step := pin1_add (a := true) hdep_c1 hnc_c1 hlb_c1
  exact fcLB_mono hlb_step (by omega)

/-- Reversing `cyc` preserves `IsHairyCycle G V cyc`, letting Step 4 Type 4 assume WLOG `ℓR % 2 = 1`! -/
theorem isHairyCycle_rev {G : FinGraph} {V cyc : List Nat}
    (hh : IsHairyCycle G V cyc) :
    IsHairyCycle G V cyc.reverse := by
  have hm : 3 ≤ cyc.length := hh.1
  have hnd_rev : cyc.reverse.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → L.reverse.Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro hL; rw [List.nodup_cons] at hL; rw [List.reverse_cons]
        have happ : ∀ L1 L2 : List Nat, L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∉ L2) → (L1 ++ L2).Nodup := by
          intro L1; induction L1 with
          | nil => intro _ _ h2 _; exact h2
          | cons b t iht =>
            intro L2 h1 h2 hdisj; rw [List.nodup_cons] at h1; rw [List.cons_append, List.nodup_cons]
            refine ⟨fun hm' => ?_, iht L2 h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
            rcases List.mem_append.mp hm' with h' | h'
            · exact h1.1 h'
            · exact hdisj b (List.mem_cons_self ..) h'
        exact happ r.reverse [a] (ih hL.2) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
          (fun x hx ha' => by rw [List.mem_singleton] at ha'; exact hL.1 (ha' ▸ List.mem_reverse.mp hx))
    exact haux cyc hh.2.1
  refine ⟨by simp [hm], hnd_rev,
          fun v hv => hh.2.2.1 v (List.mem_reverse.mp hv), ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_reverse] at hi ⊢
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : (cyc.length - 1 - (i + 1) % cyc.length + 1) % cyc.length = cyc.length - 1 - i := by
      by_cases hlast : i + 1 = cyc.length
      · rw [hlast, Nat.mod_self]; simp only [Nat.sub_zero]
        rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]; omega
      · have hlt : i + 1 < cyc.length := by omega
        rw [Nat.mod_eq_of_lt hlt, show cyc.length - 1 - (i + 1) + 1 = cyc.length - 1 - i by omega,
            Nat.mod_eq_of_lt (by omega)]
    have hadj := hh.2.2.2.1 (cyc.length - 1 - (i + 1) % cyc.length) (by omega)
    have heq : cyc[(cyc.length - 1 - (i + 1) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) =
               cyc[cyc.length - 1 - i]'(by omega) := by simp only [hidx]
    rw [heq] at hadj
    exact adj_symm hadj
  · intro i hi j hj hadj
    simp only [List.length_reverse] at hi hj ⊢
    rw [List.getElem_reverse, List.getElem_reverse] at hadj
    rcases hh.2.2.2.2.1 (cyc.length - 1 - i) (by omega) (cyc.length - 1 - j) (by omega) hadj with h1 | h2
    · right
      by_cases hlast : j + 1 = cyc.length
      · rw [hlast, Nat.mod_self]
        by_cases hi0 : i = 0
        · exact hi0
        · exfalso
          have h1' : cyc.length - 1 - j = 0 := by omega
          rw [h1', show cyc.length - 1 - i + 1 = cyc.length - i by omega, Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hi0 : i = 0
        · exfalso
          rw [hi0, Nat.sub_zero, show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self] at h1
          omega
        · rw [show cyc.length - 1 - i + 1 = cyc.length - i by omega, Nat.mod_eq_of_lt (by omega)] at h1
          omega
    · left
      by_cases hlast : i + 1 = cyc.length
      · rw [hlast, Nat.mod_self]
        by_cases hj0 : j = 0
        · exact hj0
        · exfalso
          have h2' : cyc.length - 1 - i = 0 := by omega
          rw [h2', show cyc.length - 1 - j + 1 = cyc.length - j by omega, Nat.mod_eq_of_lt (by omega)] at h2
          omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hj0 : j = 0
        · exfalso
          rw [hj0, Nat.sub_zero, show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self] at h2
          omega
        · rw [show cyc.length - 1 - j + 1 = cyc.length - j by omega, Nat.mod_eq_of_lt (by omega)] at h2
          omega
  · intro w hw hw_not
    rcases hh.2.2.2.2.2 w hw (fun hm' => hw_not (List.mem_reverse.mpr hm')) with ⟨hd1, v, hv, hvw⟩
    exact ⟨hd1, v, List.mem_reverse.mpr hv, hvw⟩

end FcKernel
