/-
  FcKernel/T78910_HairyCycle.lean
  Hairy-Cycle Matching, Structural Reduction & Lemma P2 Engine for Theorem 8:
  1. Universal matching helpers: `nonConst_of_fcLB_pos`, `two_mul_nu_le_n`,
     `nu_eq_div_two_of_path_span`, `nu_eq_of_graphIso`, `phi_eq_of_graphIso`,
     `cycleCount_deleteEdge_of_on_cycle`, `nu_induced_split_of_closed`, `nu_split_three`.
  2. Hairy-cycle structure (`IsHairyCycle`): `hairy_cyc_lt`, `hairy_cyc_neighbors`,
     `hairy_deg_cyc_ge_two`, `hairy_isHub_iff`, `hairy_leaf_unique_hub`, `hairy_cycle_edge_on_cycle`,
     `isHairyCycle_rot`, bare-cycle `Δν` (`hairy_bare_cycle_del_edge_nu`, `hairy_bare_cycle_del_vert_nu`).
  3. Step 3.1 multi-leaf isomorphism (`hairy_multi_leaf_iso`) and Step 3.2 single-hub even cycle
     isomorphism (`hairy_single_hub_even_iso` to `pendantCycleGraph (2*k)`).
  4. Universal gap-based `Δν` theorems for Steps 3.3, 3.4, and Step 4 Types 1–4:
     `hairy_del_edge_in_gap_nu`, `hairy_del_leaf_nu`, `hairy_del_gap_vertex_nu`,
     `hairy_del_three_ell1_nu`, `hairy_del_hub_leaf_nu`, `hairy_del_leaf_and_adj_nu`.
  5. Step 4 Type 3 `ℓ = 1` reduction (`hairy_ell1_pin_lb`) and
     Step 4 Lemma P2 (`reduced_pseudoforest_no_three_cof`).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_PseudoStruct
import FcKernel.T78910_Theorem6

namespace FcKernel

open Classical

/-! ## Section 1: Universal `NonConst`, Matching & `cycleCount` Helpers -/

/-- Any `BoolFn` with `FcLB f k` for `1 ≤ k` is automatically `NonConst`! -/
theorem nonConst_of_fcLB_pos {f : BoolFn Nat} {k : Nat} (hk : 1 ≤ k) (hlb : FcLB f k) :
    NonConst f := by
  apply Classical.byContradiction
  intro hnot
  have hconst : ∀ env, f env = f (fun _ => false) := fun env =>
    Classical.byContradiction fun hne => hnot ⟨env, fun _ => false, hne⟩
  let C : Circuit Nat :=
    { size := 0
      gate := fun _ => ⟨.and, ⟨.const false, false⟩, ⟨.const false, false⟩⟩
      out := ⟨.const (f (fun _ => false)), false⟩ }
  have hwf : C.WellFormed := ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), trivial⟩
  have hev : C.eval = f := funext fun env => by
    simp only [Circuit.eval, Circuit.evalLit, Circuit.evalWire, C, Bool.xor_false]
    exact (hconst env).symm
  have hle := hlb C hwf hev
  change k ≤ 0 at hle
  omega

/-- **Spanning-Path Matching Formula:**
    If `H` has a spanning simple path `P` (`P.Nodup`, `P.length = H.n`, `IsWalk H P`), then **`H.nu = H.n / 2`**!
    Works simultaneously for EVERY path AND EVERY bare cycle! -/
theorem nu_eq_div_two_of_path_span {H : FinGraph} {P : List Nat}
    (hnd : P.Nodup) (hlen : P.length = H.n) (hwalk : IsWalk H P) :
    H.nu = H.n / 2 := by
  have hub := two_mul_nu_le_n H
  have hwalk_idx : ∀ q : List Nat, IsWalk H q →
      ∀ i (hi : i + 1 < q.length), H.adj (q[i]'(by omega)) (q[i + 1]'hi) := by
    intro q; induction q with
    | nil => intro _ _ hi; simp at hi
    | cons a r ih =>
      intro hw i hi; cases r with
      | nil => simp at hi
      | cons b t => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simp at hi ⊢; omega)
  have hex_e : ∀ k (hk : k < H.n / 2), ∃ (j : Nat) (hj : j < H.edges.length),
      H.edges[j]'hj = (P[2 * k]'(by omega), P[2 * k + 1]'(by omega)) ∨
      H.edges[j]'hj = (P[2 * k + 1]'(by omega), P[2 * k]'(by omega)) := fun k hk =>
    adj_iff_exists_edge.mp (hwalk_idx P hwalk (2 * k) (by omega))
  let edgeAt (k : Nat) : Nat := if hk : k < H.n / 2 then Classical.choose (hex_e k hk) else 0
  have hedge_spec : ∀ k (hk : k < H.n / 2), ∃ (hj : edgeAt k < H.edges.length),
      H.edges[edgeAt k]'hj = (P[2 * k]'(by omega), P[2 * k + 1]'(by omega)) ∨
      H.edges[edgeAt k]'hj = (P[2 * k + 1]'(by omega), P[2 * k]'(by omega)) := fun k hk => by
    simp only [edgeAt, hk, dite_true]; exact Classical.choose_spec (hex_e k hk)
  have hdisj : ∀ k1 (hk1 : k1 < H.n / 2) k2 (hk2 : k2 < H.n / 2), k1 ≠ k2 →
      ∀ (h1 : edgeAt k1 < H.edges.length) (h2 : edgeAt k2 < H.edges.length),
        (H.edges[edgeAt k1]'h1).1 ≠ (H.edges[edgeAt k2]'h2).1 ∧
        (H.edges[edgeAt k1]'h1).1 ≠ (H.edges[edgeAt k2]'h2).2 ∧
        (H.edges[edgeAt k1]'h1).2 ≠ (H.edges[edgeAt k2]'h2).1 ∧
        (H.edges[edgeAt k1]'h1).2 ≠ (H.edges[edgeAt k2]'h2).2 := by
    intro k1 hk1 k2 hk2 hne h1 h2
    rcases hedge_spec k1 hk1 with ⟨_, he1⟩
    rcases hedge_spec k2 hk2 with ⟨_, he2⟩
    have hPne : ∀ i j (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i]'hi ≠ P[j]'hj :=
      fun i j hi hj hij e => hij (nodup_getElem_inj hnd hi hj e)
    rcases he1 with a | a <;> rcases he2 with b | b <;> rw [a, b] <;> dsimp only <;>
      exact ⟨hPne _ _ _ _ (by omega), hPne _ _ _ _ (by omega),
             hPne _ _ _ _ (by omega), hPne _ _ _ _ (by omega)⟩
  let M := (List.range (H.n / 2)).map edgeAt
  have hM_valid : H.IsMatching M := by
    refine ⟨?_, ?_, ?_⟩
    · have haux : ∀ L : List Nat, L.Nodup → (∀ k ∈ L, k < H.n / 2) → (L.map edgeAt).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hL hltL; rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
          have hd := hdisj b hb' a ha (fun e => hL.1 (e ▸ hb)) (hedge_spec b hb').1 (hedge_spec a ha).1
          have hEq : H.edges[edgeAt b]'(hedge_spec b hb').1 = H.edges[edgeAt a]'(hedge_spec a ha).1 := by simp only [hba]
          exact hd.1 (congrArg Prod.fst hEq)
      exact haux _ List.nodup_range (fun k hk => List.mem_range.mp hk)
    · intro j hj; rcases List.mem_map.mp hj with ⟨k, hk, rfl⟩
      exact (hedge_spec k (List.mem_range.mp hk)).1
    · intro j1 hj1 j2 hj2 hne h1 h2
      rcases List.mem_map.mp hj1 with ⟨k1, hk1, rfl⟩
      rcases List.mem_map.mp hj2 with ⟨k2, hk2, rfl⟩
      exact hdisj k1 (List.mem_range.mp hk1) k2 (List.mem_range.mp hk2) (fun e => hne (congrArg edgeAt e)) h1 h2
  have hlb := matching_le_nu hM_valid
  simp only [M, List.length_map, List.length_range] at hlb
  omega

/-- `GraphIso` preserves matching number `nu` and potential `phi`! -/
theorem nu_eq_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.nu = G2.nu := by
  have hle : ∀ (A B : FinGraph) (f : GraphIso A B), A.nu ≤ B.nu := by
    intro A B f
    rcases exists_max_matching A with ⟨M, hM, hMlen⟩
    have hM2 : B.IsMatching (M.map f.efwd) := by
      have hinj : ∀ a b, a < A.edges.length → b < A.edges.length → f.efwd a = f.efwd b → a = b := fun a b ha hb h => by
        have := congrArg f.ebwd h; rw [f.e_left a ha, f.e_left b hb] at this; exact this
      have hvinj : ∀ u v, u < A.n → v < A.n → f.vfwd u = f.vfwd v → u = v := fun u v hu hv h => by
        have := congrArg f.vbwd h; rw [f.v_left u hu, f.v_left v hv] at this; exact this
      refine ⟨?_, ?_, ?_⟩
      · have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j < A.edges.length) → (L.map f.efwd).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hL hltL; rw [List.nodup_cons] at hL
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            exact hL.1 ((hinj b a (hltL b (List.mem_cons_of_mem _ hb)) (hltL a (List.mem_cons_self ..)) hba) ▸ hb)
        exact haux M hM.1 hM.2.1
      · intro j hj; rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩; exact f.efwd_lt i (hM.2.1 i hi)
      · intro j1 hj1 j2 hj2 hne h1 h2
        rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩
        rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
        have hlt1 := hM.2.1 i1 hi1; have hlt2 := hM.2.1 i2 hi2
        have hd := hM.2.2 i1 hi1 i2 hi2 (fun e => hne (congrArg f.efwd e)) hlt1 hlt2
        have hm1 := graphIso_edge_map f i1 hlt1; dsimp only at hm1
        have hm2 := graphIso_edge_map f i2 hlt2; dsimp only at hm2
        have hw1 := A.wf_lt _ (List.getElem_mem hlt1); have hw2 := A.wf_lt _ (List.getElem_mem hlt2)
        rcases hm1 with a | a <;> rcases hm2 with b | b <;> rw [a, b] <;> dsimp only
        · exact ⟨fun e => hd.1 (hvinj _ _ hw1.1 hw2.1 e), fun e => hd.2.1 (hvinj _ _ hw1.1 hw2.2.1 e),
                 fun e => hd.2.2.1 (hvinj _ _ hw1.2.1 hw2.1 e), fun e => hd.2.2.2 (hvinj _ _ hw1.2.1 hw2.2.1 e)⟩
        · exact ⟨fun e => hd.2.1 (hvinj _ _ hw1.1 hw2.2.1 e), fun e => hd.1 (hvinj _ _ hw1.1 hw2.1 e),
                 fun e => hd.2.2.2 (hvinj _ _ hw1.2.1 hw2.2.1 e), fun e => hd.2.2.1 (hvinj _ _ hw1.2.1 hw2.1 e)⟩
        · exact ⟨fun e => hd.2.2.1 (hvinj _ _ hw1.2.1 hw2.1 e), fun e => hd.2.2.2 (hvinj _ _ hw1.2.1 hw2.2.1 e),
                 fun e => hd.1 (hvinj _ _ hw1.1 hw2.1 e), fun e => hd.2.1 (hvinj _ _ hw1.1 hw2.2.1 e)⟩
        · exact ⟨fun e => hd.2.2.2 (hvinj _ _ hw1.2.1 hw2.2.1 e), fun e => hd.2.2.1 (hvinj _ _ hw1.2.1 hw2.1 e),
                 fun e => hd.2.1 (hvinj _ _ hw1.1 hw2.2.1 e), fun e => hd.1 (hvinj _ _ hw1.1 hw2.1 e)⟩
    have := matching_le_nu hM2
    simp only [List.length_map, hMlen] at this; exact this
  have inv : GraphIso G2 G1 :=
    { vn := iso.vn.symm, en := iso.en.symm
      vfwd := iso.vbwd, vbwd := iso.vfwd, efwd := iso.ebwd, ebwd := iso.efwd
      vfwd_lt := iso.vbwd_lt, vbwd_lt := iso.vfwd_lt
      v_left := iso.v_right, v_right := iso.v_left
      efwd_lt := iso.ebwd_lt, ebwd_lt := iso.efwd_lt
      e_left := iso.e_right, e_right := iso.e_left
      inc_iff := fun j hj v hv => by
        have h := iso.inc_iff (iso.ebwd j) (iso.ebwd_lt j hj) (iso.vbwd v) (iso.vbwd_lt v hv)
        have heq_j : G2.edges[iso.efwd (iso.ebwd j)]'(iso.efwd_lt _ (iso.ebwd_lt j hj)) = G2.edges[j]'hj := by
          congr 1; exact iso.e_right j hj
        rw [heq_j, iso.v_right v hv] at h
        exact h.symm }
  exact Nat.le_antisymm (hle G1 G2 iso) (hle G2 G1 inv)

theorem phi_eq_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.phi = G2.phi := by
  unfold FinGraph.phi
  rw [iso.vn, iso.en, nu_eq_of_graphIso iso]

/-- Deleting an edge on a cycle drops `cycleCount` by EXACTLY 1! -/
theorem cycleCount_deleteEdge_of_on_cycle {G : FinGraph} {j : Nat} (hj : j < G.edges.length)
    (hreach : Reachable (G.deleteEdge j) (G.edges[j]'hj).1 (G.edges[j]'hj).2) :
    cycleCount (G.deleteEdge j) + 1 = cycleCount G := by
  let H := G.deleteEdge j
  have hnc : numComponents H = numComponents G := ((numComponents_deleteEdge G hj).1 hreach).2
  have he : H.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  have hn : H.n = G.n := rfl
  have hle := n_le_edges_add_numComponents H
  change cycleCount H + 1 = cycleCount G
  unfold cycleCount; omega

/-- Matching number of ANY 0-vertex graph is 0. -/
theorem nu_eq_zero_of_n_zero {H : FinGraph} (hn : H.n = 0) : H.nu = 0 := by
  have := two_mul_nu_le_n H; omega

/-- **Boundary-free Disjoint Matching Split:**
    For ANY adjacency-closed `V1 ⊆ [0, G.n)` (including `V1 = []` or `V1.length = G.n`),
    `G.nu = G1.nu + G2.nu` where `V2 := (List.range G.n).filter (fun v => !V1.contains v)`! -/
theorem nu_induced_split_of_closed {G : FinGraph} {V1 : List Nat}
    (hnd1 : V1.Nodup) (hlt1 : ∀ v ∈ V1, v < G.n)
    (hcl1 : ∀ v ∈ V1, ∀ w, G.adj v w → w ∈ V1) :
    let V2 := (List.range G.n).filter (fun v => !V1.contains v)
    let hnd2 : V2.Nodup := nodup_filter _ List.nodup_range
    let hlt2 : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    G.nu = (G.inducedSubgraph V1 hnd1 hlt1).nu + (G.inducedSubgraph V2 hnd2 hlt2).nu := by
  intro V2 hnd2 hlt2
  let G1 := G.inducedSubgraph V1 hnd1 hlt1
  let G2 := G.inducedSubgraph V2 hnd2 hlt2
  have hV1_le : V1.length ≤ G.n := by
    have := nodup_length_le_of_subset hnd1 (fun v hv => List.mem_range.mpr (hlt1 v hv))
    simpa [List.length_range] using this
  by_cases h0 : V1.length = 0
  · have hG1_nu : G1.nu = 0 := nu_eq_zero_of_n_zero h0
    have hV1_nil : V1 = [] := List.eq_nil_of_length_eq_zero h0
    have hV2_eq : V2 = List.range G.n := by
      simp only [V2, hV1_nil]
      exact List.filter_eq_self.mpr (fun _ _ => rfl)
    have hiso : GraphIso G2 G := by
      refine graphIso_of_vertBij ?_ (fun i => V2.getD i 0) (fun v => findPosAux V2 0 v) ?_ ?_ ?_ ?_ ?_
      · change V2.length = G.n; rw [hV2_eq, List.length_range]
      · intro i hi; rw [getD_eq_getElem V2 i 0 hi]; exact hlt2 _ (List.getElem_mem hi)
      · intro v hv
        have hv2 : v ∈ V2 := by rw [hV2_eq]; exact List.mem_range.mpr hv
        rcases List.getElem_of_mem hv2 with ⟨i, hi, rfl⟩
        change findPosAux V2 0 (V2[i]'hi) < V2.length
        rw [findPosAux_get hnd2 0 i hi]; omega
      · intro i hi
        rw [getD_eq_getElem V2 i 0 hi]; simpa using findPosAux_get hnd2 0 i hi
      · intro v hv
        have hv2 : v ∈ V2 := by rw [hV2_eq]; exact List.mem_range.mpr hv
        rcases List.getElem_of_mem hv2 with ⟨i, hi, rfl⟩
        have hfp : findPosAux V2 0 (V2[i]'hi) = i := by simpa using findPosAux_get hnd2 0 i hi
        rw [hfp, getD_eq_getElem V2 i 0 hi]
      · intro i j hi hj
        rw [getD_eq_getElem V2 i 0 hi, getD_eq_getElem V2 j 0 hj]
        exact inducedSubgraph_adj hi hj
    have hG2_nu := nu_eq_of_graphIso hiso
    change G.nu = G1.nu + G2.nu; omega
  · by_cases hfull : V1.length = G.n
    · have hV2_emp : V2.length = 0 := by
        have hV1_all : ∀ v < G.n, v ∈ V1 := by
          intro v hv
          apply Classical.byContradiction; intro hv1
          have hsub : ∀ x ∈ v :: V1, x ∈ List.range G.n := fun x hx => by
            rw [List.mem_cons] at hx; rcases hx with rfl | hx1
            exact List.mem_range.mpr hv; exact List.mem_range.mpr (hlt1 x hx1)
          have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hv1, hnd1⟩) hsub
          simp at hle; omega
        have hnil : V2 = [] := by
          cases h : V2 with
          | nil => rfl
          | cons a _ =>
            have ha : a ∈ V2 := by rw [h]; exact List.mem_cons_self ..
            rcases List.mem_filter.mp ha with ⟨haR, hna⟩
            have ha1 := hV1_all a (List.mem_range.mp haR)
            rw [List.contains_iff_mem.mpr ha1] at hna; cases hna
        rw [hnil]; rfl
      have hG2_nu : G2.nu = 0 := nu_eq_zero_of_n_zero hV2_emp
      have hV1_all : ∀ v < G.n, v ∈ V1 := fun v hv => by
        apply Classical.byContradiction; intro hv1
        have hsub : ∀ x ∈ v :: V1, x ∈ List.range G.n := fun x hx => by
          rw [List.mem_cons] at hx; rcases hx with rfl | hx1
          exact List.mem_range.mpr hv; exact List.mem_range.mpr (hlt1 x hx1)
        have hle := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hv1, hnd1⟩) hsub
        simp at hle; omega
      have hiso : GraphIso G1 G := by
        refine graphIso_of_vertBij ?_ (fun i => V1.getD i 0) (fun v => findPosAux V1 0 v) ?_ ?_ ?_ ?_ ?_
        · exact hfull
        · intro i hi; rw [getD_eq_getElem V1 i 0 hi]; exact hlt1 _ (List.getElem_mem hi)
        · intro v hv
          rcases List.getElem_of_mem (hV1_all v hv) with ⟨i, hi, rfl⟩
          change findPosAux V1 0 (V1[i]'hi) < V1.length
          rw [findPosAux_get hnd1 0 i hi]; omega
        · intro i hi; rw [getD_eq_getElem V1 i 0 hi]; simpa using findPosAux_get hnd1 0 i hi
        · intro v hv
          rcases List.getElem_of_mem (hV1_all v hv) with ⟨i, hi, rfl⟩
          have hfp : findPosAux V1 0 (V1[i]'hi) = i := by simpa using findPosAux_get hnd1 0 i hi
          rw [hfp, getD_eq_getElem V1 i 0 hi]
        · intro i j hi hj
          rw [getD_eq_getElem V1 i 0 hi, getD_eq_getElem V1 j 0 hj]
          exact inducedSubgraph_adj hi hj
      have hG1_nu := nu_eq_of_graphIso hiso
      change G.nu = G1.nu + G2.nu; omega
    · have ⟨_, _, _, _, hnu, _, _⟩ :=
        disjoint_split_phi_and_equiv hnd1 hlt1 (by omega) (by omega) hcl1
      change G1.nu + G2.nu = G.nu at hnu
      change G.nu = G1.nu + G2.nu; omega

/-- **Three-Way Universal Matching Decomposition (`nu_split_three`):**
    Given ANY graph `G`, `ValidPinnedSet G S`, and a partition `V_A ⊔ V_U` of `V_rem(G, S)`
    with NO `G`-edge between `V_A` and `V_U`:
    **`G.nu = S.length + (G.inducedSubgraph V_A ...).nu + (G.inducedSubgraph V_U ...).nu`**! -/
theorem nu_split_three {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    {VA VU : List Nat}
    (hndA : VA.Nodup) (hltA : ∀ v ∈ VA, v < G.n)
    (hndU : VU.Nodup) (hltU : ∀ v ∈ VU, v < G.n)
    (hdisj : ∀ v, v ∈ VA → v ∉ VU)
    (hcov : ∀ v, (v ∈ VA ∨ v ∈ VU) ↔ v < G.n ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ u ∈ S, G.adj u v))
    (hno_edge : ∀ a ∈ VA, ∀ b ∈ VU, ¬ G.adj a b) :
    G.nu = S.length + (G.inducedSubgraph VA hndA hltA).nu + (G.inducedSubgraph VU hndU hltU).nu := by
  let V_rem := (List.range G.n).filter (fun v => !S.contains v && !(decide (G.deg v = 1) && (G.neighbors v).any (fun u => S.contains u)))
  have hV_nd : V_rem.Nodup := nodup_filter _ List.nodup_range
  have hV_lt : ∀ v ∈ V_rem, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  let G_rem := G.inducedSubgraph V_rem hV_nd hV_lt
  have hnu_rem : G.nu = S.length + G_rem.nu := nu_eq_hubs_add_rem hS
  have hV_mem : ∀ v, v ∈ V_rem ↔ v < G.n ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ u ∈ S, G.adj u v) := by
    intro v; simp only [V_rem, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, h1, h2⟩
      refine ⟨hv, (fun hm => by rw [List.contains_iff_mem.mpr hm] at h1; cases h1), ?_⟩
      rintro ⟨hd1, u, huS, huv⟩
      have ha : decide (G.deg v = 1) = true := decide_eq_true hd1
      have hb : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨u, (mem_neighbors_iff G v u).mpr (adj_symm huv), List.contains_iff_mem.mpr huS⟩
      rw [ha, hb] at h2; cases h2
    · rintro ⟨hv, h1, h2⟩
      refine ⟨hv, (by cases hc : S.contains v; rfl; exact (h1 (List.contains_iff_mem.mp hc)).elim), ?_⟩
      cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun u => S.contains u))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, u, hu_nb, huS⟩
        exact h2 ⟨hd1, u, huS, adj_symm ((mem_neighbors_iff G v u).mp hu_nb)⟩
  have hVA_sub : ∀ v ∈ VA, v ∈ V_rem := fun v hv => (hV_mem v).mpr ((hcov v).mp (Or.inl hv))
  have hVU_sub : ∀ v ∈ VU, v ∈ V_rem := fun v hv => (hV_mem v).mpr ((hcov v).mp (Or.inr hv))
  -- Split `G_rem` by `IA := VA.map (findPosAux V_rem 0)`!
  let IA := VA.map (findPosAux V_rem 0)
  have hIA_lt : ∀ i ∈ IA, i < G_rem.n := fun i hi => by
    rcases List.mem_map.mp hi with ⟨v, hv, rfl⟩
    rcases List.getElem_of_mem (hVA_sub v hv) with ⟨k, hk, rfl⟩
    change findPosAux V_rem 0 (V_rem[k]'hk) < V_rem.length
    rw [findPosAux_get hV_nd 0 k hk]; omega
  have hIA_nd : IA.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ∈ V_rem) → (L.map (findPosAux V_rem 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hsub; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        rcases List.getElem_of_mem (hsub a (List.mem_cons_self ..)) with ⟨ia, hia, hga⟩
        rcases List.getElem_of_mem (hsub b (List.mem_cons_of_mem _ hb)) with ⟨ib, hib, hgb⟩
        rw [← hga, ← hgb] at hba
        have h1 := findPosAux_get hV_nd 0 ia hia; have h2 := findPosAux_get hV_nd 0 ib hib
        have hieq : ib = ia := by omega
        have : b = a := by rw [← hgb, ← hga]; simp only [hieq]
        exact hL.1 (this ▸ hb)
    exact haux VA hndA hVA_sub
  have hIA_mem_iff : ∀ k (hk : k < V_rem.length), k ∈ IA ↔ V_rem[k]'hk ∈ VA := by
    intro k hk; simp only [IA, List.mem_map]
    constructor
    · rintro ⟨v, hv, hfp⟩
      rcases List.getElem_of_mem (hVA_sub v hv) with ⟨j, hj, hgv⟩
      rw [← hgv] at hfp
      have h1 := findPosAux_get hV_nd 0 j hj
      have hjk : j = k := by omega
      have heq : V_rem[k]'hk = v := by simp only [← hjk, hgv]
      rw [heq]; exact hv
    · intro hmem; exact ⟨V_rem[k]'hk, hmem, by simpa using findPosAux_get hV_nd 0 k hk⟩
  have hIA_closed : ∀ i ∈ IA, ∀ j, G_rem.adj i j → j ∈ IA := by
    intro i hi j hij
    have hi_lt : i < V_rem.length := hIA_lt i hi
    have hj_lt : j < V_rem.length := (adj_lt hij).2
    have hi_VA : V_rem[i]'hi_lt ∈ VA := (hIA_mem_iff i hi_lt).mp hi
    have hadjG : G.adj (V_rem[i]'hi_lt) (V_rem[j]'hj_lt) := (inducedSubgraph_adj hi_lt hj_lt).mp hij
    have hj_in : V_rem[j]'hj_lt ∈ VA ∨ V_rem[j]'hj_lt ∈ VU :=
      (hcov _).mpr ((hV_mem _).mp (List.getElem_mem hj_lt))
    rcases hj_in with hA | hU
    · exact (hIA_mem_iff j hj_lt).mpr hA
    · exact (hno_edge _ hi_VA _ hU hadjG).elim
  let IU := (List.range G_rem.n).filter (fun i => !IA.contains i)
  have hIU_nd : IU.Nodup := nodup_filter _ List.nodup_range
  have hIU_lt : ∀ i ∈ IU, i < G_rem.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hsplit := nu_induced_split_of_closed hIA_nd hIA_lt hIA_closed
  -- Show `(G_rem.inducedSubgraph IA) ≅ G.inducedSubgraph VA` and `(G_rem.inducedSubgraph IU) ≅ G.inducedSubgraph VU`!
  have hisoA : GraphIso (G_rem.inducedSubgraph IA hIA_nd hIA_lt) (G.inducedSubgraph VA hndA hltA) := by
    refine graphIso_of_vertBij ?_ id id ?_ ?_ ?_ ?_ ?_
    · simp [FinGraph.inducedSubgraph, IA]
    · intro k hk; simp [FinGraph.inducedSubgraph, IA] at hk ⊢; exact hk
    · intro k hk; simp [FinGraph.inducedSubgraph, IA] at hk ⊢; exact hk
    · intro _ _; rfl
    · intro _ _; rfl
    · intro i j hi hj
      have hiA : i < VA.length := by simpa [FinGraph.inducedSubgraph, IA] using hi
      have hjA : j < VA.length := by simpa [FinGraph.inducedSubgraph, IA] using hj
      have hiI : i < IA.length := by simpa [IA] using hiA
      have hjI : j < IA.length := by simpa [IA] using hjA
      have hIAi : IA[i]'hiI = findPosAux V_rem 0 (VA[i]'hiA) := by simp [IA]
      have hIAj : IA[j]'hjI = findPosAux V_rem 0 (VA[j]'hjA) := by simp [IA]
      rcases List.getElem_of_mem (hVA_sub _ (List.getElem_mem hiA)) with ⟨ki, hki, hgki⟩
      rcases List.getElem_of_mem (hVA_sub _ (List.getElem_mem hjA)) with ⟨kj, hkj, hgkj⟩
      have hfi : IA[i]'hiI = ki := by rw [hIAi, ← hgki]; simpa using findPosAux_get hV_nd 0 ki hki
      have hfj : IA[j]'hjI = kj := by rw [hIAj, ← hgkj]; simpa using findPosAux_get hV_nd 0 kj hkj
      change (G_rem.inducedSubgraph IA hIA_nd hIA_lt).adj i j ↔ (G.inducedSubgraph VA hndA hltA).adj i j
      rw [inducedSubgraph_adj hiI hjI, inducedSubgraph_adj hiA hjA]
      rw [hfi, hfj, inducedSubgraph_adj hki hkj, hgki, hgkj]
  have hIU_mem_iff : ∀ k (hk : k < V_rem.length), k ∈ IU ↔ V_rem[k]'hk ∈ VU := by
    intro k hk; simp only [IU, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨_, hnotA⟩
      have hnotIA : k ∉ IA := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnotA; cases hnotA
      rcases (hcov _).mpr ((hV_mem _).mp (List.getElem_mem hk)) with hA | hU
      · exact (hnotIA ((hIA_mem_iff k hk).mpr hA)).elim
      · exact hU
    · intro hU
      refine ⟨hk, ?_⟩
      cases hc : IA.contains k
      · rfl
      · exact (hdisj _ ((hIA_mem_iff k hk).mp (List.contains_iff_mem.mp hc)) hU).elim
  have hVU_len : IU.length = VU.length := by
    have hmap_nd : (IU.map (fun k => V_rem.getD k 0)).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ k ∈ L, k < V_rem.length) → (L.map (fun k => V_rem.getD k 0)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hL hltL; rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
          rw [getD_eq_getElem V_rem b 0 hb', getD_eq_getElem V_rem a 0 ha] at hba
          exact hL.1 ((nodup_getElem_inj hV_nd hb' ha hba) ▸ hb)
      exact haux IU hIU_nd hIU_lt
    have hiff : ∀ v, v ∈ IU.map (fun k => V_rem.getD k 0) ↔ v ∈ VU := by
      intro v; rw [List.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hklt := hIU_lt k hk
        rw [getD_eq_getElem V_rem k 0 hklt]
        exact (hIU_mem_iff k hklt).mp hk
      · intro hv
        rcases List.getElem_of_mem (hVU_sub v hv) with ⟨k, hk, rfl⟩
        exact ⟨k, (hIU_mem_iff k hk).mpr hv, getD_eq_getElem V_rem k 0 hk⟩
    have := nodup_length_eq hmap_nd hndU hiff
    simpa [List.length_map] using this
  have hisoU : GraphIso (G_rem.inducedSubgraph IU hIU_nd hIU_lt) (G.inducedSubgraph VU hndU hltU) := by
    refine graphIso_of_vertBij ?_ (fun i => findPosAux VU 0 (V_rem.getD (IU.getD i 0) 0))
                              (fun j => findPosAux IU 0 (findPosAux V_rem 0 (VU.getD j 0))) ?_ ?_ ?_ ?_ ?_
    · exact hVU_len
    · intro i hi
      have hiI : i < IU.length := hi
      have hklt : IU[i]'hiI < V_rem.length := hIU_lt _ (List.getElem_mem hiI)
      have hvU : V_rem[IU[i]'hiI]'hklt ∈ VU := (hIU_mem_iff _ hklt).mp (List.getElem_mem hiI)
      rcases List.getElem_of_mem hvU with ⟨j, hj, hgj⟩
      rw [getD_eq_getElem IU i 0 hiI, getD_eq_getElem V_rem _ 0 hklt, ← hgj]
      change findPosAux VU 0 (VU[j]'hj) < VU.length
      rw [findPosAux_get hndU 0 j hj]; omega
    · intro j hj
      have hjU : j < VU.length := hj
      rcases List.getElem_of_mem (hVU_sub _ (List.getElem_mem hjU)) with ⟨k, hk, hgk⟩
      have hkI : k ∈ IU := (hIU_mem_iff k hk).mpr (hgk ▸ List.getElem_mem hjU)
      rcases List.getElem_of_mem hkI with ⟨i, hi, hgi⟩
      rw [getD_eq_getElem VU j 0 hjU, ← hgk]
      have hfp1 : findPosAux V_rem 0 (V_rem[k]'hk) = k := by simpa using findPosAux_get hV_nd 0 k hk
      rw [hfp1, ← hgi]
      change findPosAux IU 0 (IU[i]'hi) < IU.length
      rw [findPosAux_get hIU_nd 0 i hi]; omega
    · intro i hi
      have hiI : i < IU.length := hi
      have hklt : IU[i]'hiI < V_rem.length := hIU_lt _ (List.getElem_mem hiI)
      have hvU : V_rem[IU[i]'hiI]'hklt ∈ VU := (hIU_mem_iff _ hklt).mp (List.getElem_mem hiI)
      rcases List.getElem_of_mem hvU with ⟨j, hj, hgj⟩
      rw [getD_eq_getElem IU i 0 hiI, getD_eq_getElem V_rem _ 0 hklt, ← hgj]
      have hfp1 : findPosAux VU 0 (VU[j]'hj) = j := by simpa using findPosAux_get hndU 0 j hj
      rw [hfp1, getD_eq_getElem VU j 0 hj, hgj]
      have hfp2 : findPosAux V_rem 0 (V_rem[IU[i]'hiI]'hklt) = IU[i]'hiI := by
        simpa using findPosAux_get hV_nd 0 (IU[i]'hiI) hklt
      rw [hfp2]; simpa using findPosAux_get hIU_nd 0 i hiI
    · intro j hj
      have hjU : j < VU.length := hj
      rcases List.getElem_of_mem (hVU_sub _ (List.getElem_mem hjU)) with ⟨k, hk, hgk⟩
      have hkI : k ∈ IU := (hIU_mem_iff k hk).mpr (hgk ▸ List.getElem_mem hjU)
      rcases List.getElem_of_mem hkI with ⟨i, hi, hgi⟩
      rw [getD_eq_getElem VU j 0 hjU, ← hgk]
      have hfp1 : findPosAux V_rem 0 (V_rem[k]'hk) = k := by simpa using findPosAux_get hV_nd 0 k hk
      rw [hfp1, ← hgi]
      have hfp2 : findPosAux IU 0 (IU[i]'hi) = i := by simpa using findPosAux_get hIU_nd 0 i hi
      rw [hfp2, getD_eq_getElem IU i 0 hi, hgi, getD_eq_getElem V_rem k 0 hk, hgk]
      simpa using findPosAux_get hndU 0 j hjU
    · intro i1 i2 hi1 hi2
      have hk1 : IU[i1]'hi1 < V_rem.length := hIU_lt _ (List.getElem_mem hi1)
      have hk2 : IU[i2]'hi2 < V_rem.length := hIU_lt _ (List.getElem_mem hi2)
      rcases List.getElem_of_mem ((hIU_mem_iff _ hk1).mp (List.getElem_mem hi1)) with ⟨j1, hj1, hgj1⟩
      rcases List.getElem_of_mem ((hIU_mem_iff _ hk2).mp (List.getElem_mem hi2)) with ⟨j2, hj2, hgj2⟩
      rw [getD_eq_getElem IU i1 0 hi1, getD_eq_getElem IU i2 0 hi2,
          getD_eq_getElem V_rem _ 0 hk1, getD_eq_getElem V_rem _ 0 hk2]
      have hf1 : findPosAux VU 0 (V_rem[IU[i1]'hi1]'hk1) = j1 := by rw [← hgj1]; simpa using findPosAux_get hndU 0 j1 hj1
      have hf2 : findPosAux VU 0 (V_rem[IU[i2]'hi2]'hk2) = j2 := by rw [← hgj2]; simpa using findPosAux_get hndU 0 j2 hj2
      rw [hf1, hf2]
      rw [inducedSubgraph_adj hi1 hi2, inducedSubgraph_adj hk1 hk2, inducedSubgraph_adj hj1 hj2, hgj1, hgj2]
  have hA := nu_eq_of_graphIso hisoA
  have hU := nu_eq_of_graphIso hisoU
  dsimp only [IU, hIU_nd, hIU_lt] at hsplit hU
  omega

/-- Helper: `GraphIso` between two induced subgraphs under a vertex map `f` (e.g. `id` or `shiftDownVert`). -/
theorem inducedSubgraph_nu_eq_of_map {G1 G2 : FinGraph}
    {V1 V2 : List Nat} {hnd1 : V1.Nodup} {hlt1 : ∀ v ∈ V1, v < G1.n}
    {hnd2 : V2.Nodup} {hlt2 : ∀ v ∈ V2, v < G2.n}
    (f : Nat → Nat) (hf_eq : V2 = V1.map f)
    (hf_adj : ∀ a ∈ V1, ∀ b ∈ V1, G1.adj a b ↔ G2.adj (f a) (f b)) :
    (G1.inducedSubgraph V1 hnd1 hlt1).nu = (G2.inducedSubgraph V2 hnd2 hlt2).nu := by
  apply nu_eq_of_graphIso
  refine graphIso_of_vertBij ?_ id id ?_ ?_ ?_ ?_ ?_
  · change V1.length = V2.length; rw [hf_eq, List.length_map]
  · intro i hi; change i < V2.length; rw [hf_eq, List.length_map]; exact hi
  · intro i hi; change i < V1.length; change i < V2.length at hi; rw [hf_eq, List.length_map] at hi; exact hi
  · intro _ _; rfl
  · intro _ _; rfl
  · intro i j hi hj
    have hi2 : i < V2.length := by rw [hf_eq, List.length_map]; exact hi
    have hj2 : j < V2.length := by rw [hf_eq, List.length_map]; exact hj
    change (G1.inducedSubgraph V1 hnd1 hlt1).adj i j ↔ (G2.inducedSubgraph V2 hnd2 hlt2).adj i j
    rw [inducedSubgraph_adj hi hj, inducedSubgraph_adj hi2 hj2]
    have hgi : V2[i]'hi2 = f (V1[i]'hi) := by simp [hf_eq]; rfl
    have hgj : V2[j]'hj2 = f (V1[j]'hj) := by simp [hf_eq]; rfl
    rw [hgi, hgj]
    exact hf_adj _ (List.getElem_mem hi) _ (List.getElem_mem hj)

/-! ## Section 2: Hairy-Cycle Basic Properties & Bare-Cycle Deletions -/

theorem hairy_cyc_lt {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) :
    ∀ v ∈ cyc, v < G.n := fun v hv => compVerts_lt G u0 v (hh.2.2.1 v hv)

/-- Cyclic predecessor index `(i + m - 1) % m` on a cycle of length `m ≥ 3`. -/
theorem mod_pred_succ {i m : Nat} (hm : 3 ≤ m) (hi : i < m) :
    ((i + m - 1) % m + 1) % m = i := by
  by_cases h0 : i = 0
  · subst h0
    have h1 : (0 + m - 1) % m = m - 1 := by rw [show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : (i + m - 1) % m = i - 1 := by
      rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

theorem mod_add_mod_left (a b m : Nat) : (a % m + b) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_mod_right (a b m : Nat) : (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_cancel {a b c m : Nat} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : (c + a) % m = (c + b) % m) : a = b := by
  rw [← mod_add_mod_left c a m, ← mod_add_mod_left c b m] at h
  have hc : c % m < m := Nat.mod_lt c hm
  by_cases h1 : c % m + a < m <;> by_cases h2 : c % m + b < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have hb' : (c % m + b) % m = c % m + b - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hb'] at h; omega
  · have ha' : (c % m + a) % m = c % m + a - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', Nat.mod_eq_of_lt h2] at h; omega
  · have ha' : (c % m + a) % m = c % m + a - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb' : (c % m + b) % m = c % m + b - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha', hb'] at h; omega

theorem mod_succ_ne_self {i m : Nat} (hm : 3 ≤ m) (hi : i < m) :
    (i + 1) % m ≠ i := by
  by_cases hlast : i + 1 < m
  · rw [Nat.mod_eq_of_lt hlast]; omega
  · rw [show i + 1 = m by omega, Nat.mod_self]; omega

theorem mod_pred_ne_succ {i m : Nat} (hm : 3 ≤ m) (hi : i < m) :
    (i + m - 1) % m ≠ (i + 1) % m := by
  by_cases h0 : i = 0
  · subst h0; rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hlast : i + 1 < m
    · rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlast]; omega
    · rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show i + 1 = m by omega, Nat.mod_self]; omega

theorem hairy_cyc_adj_pred {G : FinGraph} {Vc cyc : List Nat}
    (hh : IsHairyCycle G Vc cyc) {i : Nat} (hi : i < cyc.length) :
    G.adj (cyc[i]'hi) (cyc[(i + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
  have hm := hh.1
  have h1 := hh.2.2.2.1 ((i + cyc.length - 1) % cyc.length) (Nat.mod_lt _ (by omega))
  have hmod : ((i + cyc.length - 1) % cyc.length + 1) % cyc.length = i := mod_pred_succ hm hi
  have heq : cyc[((i + cyc.length - 1) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[i]'hi := by
    simp only [hmod]
  rw [heq] at h1
  exact adj_symm h1

/-- Every cycle vertex `cyc[i]` has degree `≥ 2`, and every neighbor of `cyc[i]` other than its
    two distinct cycle neighbors `cyc[(i + 1) % m]` and `cyc[(i + m - 1) % m]` is a degree-1 leaf `∉ cyc`! -/
theorem hairy_cyc_neighbors {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {i : Nat} (hi : i < cyc.length) :
    let m := cyc.length
    let v := cyc[i]'hi
    let vNext := cyc[(i + 1) % m]'(Nat.mod_lt _ (by omega))
    let vPrev := cyc[(i + m - 1) % m]'(Nat.mod_lt _ (by omega))
    vNext ≠ vPrev ∧ G.adj v vNext ∧ G.adj v vPrev ∧ 2 ≤ G.deg v ∧
    (∀ w, G.adj v w → w = vNext ∨ w = vPrev ∨ (w ∉ cyc ∧ G.deg w = 1)) := by
  intro m v vNext vPrev
  have hm : 3 ≤ m := hh.1
  have hne : vNext ≠ vPrev := fun e =>
    (mod_pred_ne_succ hm hi).symm (nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e)
  have hadjN : G.adj v vNext := hh.2.2.2.1 i hi
  have hadjP : G.adj v vPrev := hairy_cyc_adj_pred hh hi
  have hdeg2 : 2 ≤ G.deg v := by
    rw [deg_eq_neighbors_length]
    have hsub : ∀ x ∈ [vNext, vPrev], x ∈ G.neighbors v := fun x hx => by
      simp at hx; rcases hx with rfl | rfl
      exact (mem_neighbors_iff G v vNext).mpr hadjN
      exact (mem_neighbors_iff G v vPrev).mpr hadjP
    have hle := nodup_length_le_of_subset (by simp [hne]) hsub
    simpa using hle
  refine ⟨hne, hadjN, hadjP, hdeg2, fun w hvw => ?_⟩
  by_cases hw_cyc : w ∈ cyc
  · rcases List.getElem_of_mem hw_cyc with ⟨j, hj, rfl⟩
    rcases hh.2.2.2.2.1 i hi j hj hvw with hj1 | hi1
    · left; dsimp only [vNext, m]; simp only [hj1]
    · right; left
      have hj_eq : j = (i + m - 1) % m := by
        have h1 : ((i + m - 1) % m + 1) % m = (j + 1) % m := by rw [mod_pred_succ hm hi, ← hi1]
        have hlt1 : (i + m - 1) % m < m := Nat.mod_lt _ (by omega)
        by_cases ha : (i + m - 1) % m + 1 < m <;> by_cases hb : j + 1 < m
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
        · rw [Nat.mod_eq_of_lt ha, show j + 1 = m by omega, Nat.mod_self] at h1; omega
        · rw [show (i + m - 1) % m + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1; omega
        · omega
      dsimp only [vPrev, m] at hj_eq ⊢; simp only [hj_eq]
  · right; right
    have hw_Vc : w ∈ compVerts G u0 := compVerts_closed G u0 v (hh.2.2.1 v (List.getElem_mem hi)) w hvw
    exact ⟨hw_cyc, (hh.2.2.2.2.2 w hw_Vc hw_cyc).1⟩

/-- A cycle vertex `v ∈ cyc` has a leaf neighbor iff `3 ≤ G.deg v`! -/
theorem hairy_isHub_iff {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {v : Nat} (hv : v ∈ cyc) :
    3 ≤ G.deg v ↔ ∃ w < G.n, G.adj v w ∧ G.deg w = 1 := by
  rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
  rcases hairy_cyc_neighbors hh hi with ⟨hne, hadjN, hadjP, _, hclass⟩
  let m := cyc.length
  let vNext := cyc[(i + 1) % m]'(Nat.mod_lt _ (by omega))
  let vPrev := cyc[(i + m - 1) % m]'(Nat.mod_lt _ (by omega))
  constructor
  · intro hdeg3
    -- `G.neighbors v` has length ≥ 3, so it contains some `w ∉ {vNext, vPrev}`!
    have hex : ∃ w ∈ G.neighbors (cyc[i]'hi), w ≠ vNext ∧ w ≠ vPrev := by
      apply Classical.byContradiction; intro hnone
      have hsub : ∀ x ∈ G.neighbors (cyc[i]'hi), x ∈ [vNext, vPrev] := fun x hx => by
        apply Classical.byContradiction; intro hn
        simp at hn; exact hnone ⟨x, hx, hn.1, hn.2⟩
      have hle := nodup_length_le_of_subset (neighbors_nodup G (cyc[i]'hi)) hsub
      rw [← deg_eq_neighbors_length] at hle; simp at hle; omega
    rcases hex with ⟨w, hwnb, hwN, hwP⟩
    have hvw := (mem_neighbors_iff G _ w).mp hwnb
    rcases hclass w hvw with rfl | rfl | ⟨_, hd1⟩
    · exact (hwN rfl).elim
    · exact (hwP rfl).elim
    · exact ⟨w, (adj_lt hvw).2, hvw, hd1⟩
  · rintro ⟨w, _, hvw, hd1⟩
    have hwN : w ≠ vNext := fun e => by
      subst e; have h2 := (hairy_cyc_neighbors hh (Nat.mod_lt (i + 1) (by omega))).2.2.2.1
      dsimp only [vNext, m] at hd1; omega
    have hwP : w ≠ vPrev := fun e => by
      subst e; have h2 := (hairy_cyc_neighbors hh (Nat.mod_lt (i + cyc.length - 1) (by omega))).2.2.2.1
      dsimp only [vPrev, m] at hd1; omega
    rw [deg_eq_neighbors_length]
    have hsub : ∀ x ∈ [w, vNext, vPrev], x ∈ G.neighbors (cyc[i]'hi) := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      exact (mem_neighbors_iff G _ _).mpr hvw
      exact (mem_neighbors_iff G _ _).mpr hadjN
      exact (mem_neighbors_iff G _ _).mpr hadjP
    have hne' : vNext ≠ vPrev := hne
    have hle := nodup_length_le_of_subset (by simp [hwN, hwP, hne']) hsub
    simpa using hle

/-- Cyclic rotation of `cyc` starting at `start` preserves `IsHairyCycle`! -/
def cycRot (cyc : List Nat) (start : Nat) : List Nat :=
  (List.range cyc.length).map (fun t => cyc.getD ((start + t) % cyc.length) 0)

theorem cycRot_length (cyc : List Nat) (start : Nat) : (cycRot cyc start).length = cyc.length := by
  simp [cycRot]

theorem cycRot_getElem {cyc : List Nat} {start t : Nat} (hm : 0 < cyc.length) (ht : t < cyc.length) :
    (cycRot cyc start)[t]'(by rw [cycRot_length]; exact ht) =
    cyc[(start + t) % cyc.length]'(Nat.mod_lt _ hm) := by
  simp only [cycRot, List.getElem_map, List.getElem_range]
  exact getD_eq_getElem cyc _ 0 (Nat.mod_lt _ hm)

theorem cycRot_mem_iff {cyc : List Nat} (hm : 0 < cyc.length) (start v : Nat) :
    v ∈ cycRot cyc start ↔ v ∈ cyc := by
  constructor
  · intro h; rcases List.getElem_of_mem h with ⟨t, ht, rfl⟩
    have ht' : t < cyc.length := by rwa [cycRot_length] at ht
    rw [cycRot_getElem hm ht']; exact List.getElem_mem _
  · intro h; rcases List.getElem_of_mem h with ⟨idx, hidx, rfl⟩
    let t := (idx + cyc.length - start % cyc.length) % cyc.length
    have ht : t < cyc.length := Nat.mod_lt _ hm
    have hmod : (start + t) % cyc.length = idx := by
      have h1 : start % cyc.length < cyc.length := Nat.mod_lt _ hm
      have h2 : (start + t) % cyc.length = (start % cyc.length + (idx + cyc.length - start % cyc.length)) % cyc.length := by
        dsimp only [t]; rw [mod_add_mod_right, ← mod_add_mod_left]
      rw [h2, show start % cyc.length + (idx + cyc.length - start % cyc.length) = idx + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    have hget := cycRot_getElem (start := start) hm ht
    have heq : cyc[(start + t) % cyc.length]'(Nat.mod_lt _ hm) = cyc[idx]'hidx := by simp only [hmod]
    rw [← heq, ← hget]; exact List.getElem_mem (by rw [cycRot_length]; exact ht)

theorem isHairyCycle_rot {G : FinGraph} {Vc cyc : List Nat}
    (hh : IsHairyCycle G Vc cyc) (start : Nat) :
    IsHairyCycle G Vc (cycRot cyc start) := by
  have hm : 3 ≤ cyc.length := hh.1
  have hm0 : 0 < cyc.length := by omega
  have hlen := cycRot_length cyc start
  have hnd : (cycRot cyc start).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ t ∈ L, t < cyc.length) →
        (L.map (fun t => cyc.getD ((start + t) % cyc.length) 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hltL; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
        rw [getD_eq_getElem cyc _ 0 (Nat.mod_lt _ hm0), getD_eq_getElem cyc _ 0 (Nat.mod_lt _ hm0)] at hba
        have hmeq := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) hba
        have hba_eq : b = a := mod_add_cancel hm0 hb' ha hmeq
        exact hL.1 (hba_eq ▸ hb)
    exact haux _ List.nodup_range (fun t ht => List.mem_range.mp ht)
  refine ⟨by omega, hnd, fun v hv => hh.2.2.1 v ((cycRot_mem_iff hm0 start v).mp hv), ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < cyc.length := by omega
    have hi1 : (i + 1) % (cycRot cyc start).length < cyc.length := by rw [hlen]; exact Nat.mod_lt _ hm0
    rw [cycRot_getElem hm0 hi', cycRot_getElem hm0 hi1]
    have hmod : (start + (i + 1) % (cycRot cyc start).length) % cyc.length =
                ((start + i) % cyc.length + 1) % cyc.length := by
      rw [hlen, mod_add_mod_right, mod_add_mod_left, Nat.add_assoc]
    have heq : cyc[(start + (i + 1) % (cycRot cyc start).length) % cyc.length]'(Nat.mod_lt _ hm0) =
               cyc[((start + i) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ hm0) := by simp only [hmod]
    rw [heq]; exact hh.2.2.2.1 _ (Nat.mod_lt _ hm0)
  · intro i hi j hj hadj
    have hi' : i < cyc.length := by omega
    have hj' : j < cyc.length := by omega
    rw [cycRot_getElem hm0 hi', cycRot_getElem hm0 hj'] at hadj
    rcases hh.2.2.2.2.1 _ (Nat.mod_lt _ hm0) _ (Nat.mod_lt _ hm0) hadj with h1 | h2
    · left; rw [hlen]
      have h1' : (start + j) % cyc.length = (start + (i + 1) % cyc.length) % cyc.length := by
        rw [h1, mod_add_mod_left, Nat.add_assoc, ← mod_add_mod_right]
      exact mod_add_cancel hm0 hj' (Nat.mod_lt _ hm0) h1'
    · right; rw [hlen]
      have h2' : (start + i) % cyc.length = (start + (j + 1) % cyc.length) % cyc.length := by
        rw [h2, mod_add_mod_left, Nat.add_assoc, ← mod_add_mod_right]
      exact mod_add_cancel hm0 hi' (Nat.mod_lt _ hm0) h2'
  · intro w hw hw_not
    have hw_not' : w ∉ cyc := fun hm' => hw_not ((cycRot_mem_iff hm0 start w).mpr hm')
    rcases hh.2.2.2.2.2 w hw hw_not' with ⟨hd1, v, hv, hvw⟩
    exact ⟨hd1, v, (cycRot_mem_iff hm0 start v).mpr hv, hvw⟩

/-- Every cycle edge of a hairy cycle lies on a cycle (`Reachable (G.deleteEdge j)` between its endpoints)! -/
theorem hairy_cycle_edge_on_cycle {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {i j : Nat}
    (hi : i < cyc.length) (hj : j < G.edges.length)
    (he : G.edges[j]'hj = (cyc[i]'hi, cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ∨
          G.edges[j]'hj = (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), cyc[i]'hi)) :
    Reachable (G.deleteEdge j) (G.edges[j]'hj).1 (G.edges[j]'hj).2 := by
  have hm := hh.1
  let R := cycRot cyc ((i + 1) % cyc.length)
  have hrot : IsHairyCycle G (compVerts G u0) R := isHairyCycle_rot hh ((i + 1) % cyc.length)
  have hRlen : R.length = cyc.length := cycRot_length cyc _
  have hR0 : R[0]'(by omega) = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
    rw [cycRot_getElem (by omega) (by omega)]; congr 1; simp
  have hRlast : R[R.length - 1]'(by omega) = cyc[i]'hi := by
    rw [cycRot_getElem (by omega) (by omega)]; congr 1
    rw [hRlen, mod_add_mod_left, show i + 1 + (cyc.length - 1) = i + cyc.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hwalk : IsWalk (G.deleteEdge j) R := by
    have hfrom : ∀ q : List Nat, (∀ k (hk : k + 1 < q.length), (G.deleteEdge j).adj (q[k]'(by omega)) (q[k + 1]'hk)) →
        IsWalk (G.deleteEdge j) q := by
      intro q; induction q with
      | nil => intro _; trivial
      | cons a r ih => intro h; cases r with | nil => trivial | cons b t =>
        exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩
    apply hfrom R; intro k hk
    have hGk : G.adj (R[k]'(by omega)) (R[k + 1]'hk) := by
      have h1 := hrot.2.2.2.1 k (by omega)
      have hmod : (k + 1) % R.length = k + 1 := Nat.mod_eq_of_lt hk
      have heq : R[(k + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[k + 1]'hk := by simp only [hmod]
      rw [heq] at h1; exact h1
    apply (deleteEdge_adj_iff hj _ _).mpr
    refine ⟨hGk, ?_, ?_⟩
    · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
      · have h1 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hRlast.symm)
        have h2 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans hR0.symm); omega
      · have h1 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hR0.symm)
        have h2 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans hRlast.symm); omega
    · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
      · have h1 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans hRlast.symm)
        have h2 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hR0.symm); omega
      · have h1 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans hR0.symm)
        have h2 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hRlast.symm); omega
  have hhead : R.head? = some (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hR0]
  have hlast : R.getLast? = some (cyc[i]'hi) := by
    rw [@List.getLast?_eq_getElem? _ R, List.getElem?_eq_getElem (by omega), hRlast]
  have hr : Reachable (G.deleteEdge j) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) (cyc[i]'hi) :=
    ⟨hairy_cyc_lt hh _ (List.getElem_mem _), hairy_cyc_lt hh _ (List.getElem_mem _),
     R, hwalk, fun x hx => hairy_cyc_lt hrot x hx, hhead, hlast⟩
  rcases he with h' | h' <;> rw [h']
  · exact reachable_symm hr
  · exact hr

/-- Helper: build `IsWalk (G.inducedSubgraph P hnd hlt) (List.range P.length)` when consecutive elements of `P` are adjacent in `G`! -/
theorem inducedSubgraph_path_nu {G : FinGraph} {P : List Nat}
    (hnd : P.Nodup) (hlt : ∀ v ∈ P, v < G.n)
    (hadj : ∀ k (hk : k + 1 < P.length), G.adj (P[k]'(by omega)) (P[k + 1]'hk)) :
    (G.inducedSubgraph P hnd hlt).nu = P.length / 2 := by
  let H := G.inducedSubgraph P hnd hlt
  apply nu_eq_div_two_of_path_span (P := List.range P.length) List.nodup_range (by simp [FinGraph.inducedSubgraph])
  have hfrom : ∀ (q : List Nat), (∀ k (hk : k + 1 < q.length), H.adj (q[k]'(by omega)) (q[k + 1]'hk)) → IsWalk H q := by
    intro q; induction q with
    | nil => intro _; trivial
    | cons a r ih => intro h; cases r with | nil => trivial | cons b t =>
      exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩
  apply hfrom (List.range P.length)
  intro k hk
  simp only [List.length_range] at hk
  simp only [List.getElem_range]
  exact (inducedSubgraph_adj (by omega) hk).mpr (hadj k hk)

/-- Bare cycle component (`∀ v ∈ cyc, G.deg v = 2`, so `compVerts G u0` has same vertices as `cyc`):
    deleting any edge `e` of `cyc` preserves `G.nu`, and deleting any vertex `u` of `cyc` gives
    `Δν = 0` (`m` odd) or `Δν = -1` (`m` even)! -/
theorem hairy_bare_cycle_dels {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    (hbare : ∀ v ∈ cyc, G.deg v = 2)
    {S : List Nat} (hS : ValidPinnedSet G S) :
    (∀ v ∈ compVerts G u0, v ∈ cyc ∧ v ∉ S) ∧
    (∀ i (hi : i < cyc.length) j (hj : j < G.edges.length),
      (G.edges[j]'hj = (cyc[i]'hi, cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ∨
       G.edges[j]'hj = (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), cyc[i]'hi)) →
      (G.deleteEdge j).nu = G.nu) ∧
    (∀ i (hi : i < cyc.length) (hu : cyc[i]'hi < G.n),
      (cyc.length % 2 = 1 → (G.deleteVertex (cyc[i]'hi) hu).nu = G.nu) ∧
      (cyc.length % 2 = 0 → (G.deleteVertex (cyc[i]'hi) hu).nu + 1 = G.nu)) := by
  have hm := hh.1
  have hall_cyc : ∀ v ∈ compVerts G u0, v ∈ cyc ∧ v ∉ S := by
    intro v hv
    have hvc : v ∈ cyc := by
      apply Classical.byContradiction; intro hnot
      rcases hh.2.2.2.2.2 v hv hnot with ⟨hd1, c, hc, hcv⟩
      have h3 := (hairy_isHub_iff hh hc).mpr ⟨v, compVerts_lt G u0 v hv, hcv, hd1⟩
      have h2 := hbare c hc; omega
    have hnotS : v ∉ S := fun hmS => by
      have h3 := (hairy_isHub_iff hh hvc).mpr (hS.2 v hmS).2.2
      have h2 := hbare v hvc; omega
    exact ⟨hvc, hnotS⟩
  have hS_out : ∀ s ∈ S, s ∉ compVerts G u0 := fun s hs hm' => (hall_cyc s hm').2 hs
  have hnu_G_split : ∀ (Vother : List Nat) (hndO : Vother.Nodup) (hltO : ∀ v ∈ Vother, v < G.n),
      (∀ v, v ∈ Vother ↔ v < G.n ∧ v ∉ compVerts G u0 ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v)) →
      G.nu = S.length + cyc.length / 2 + (G.inducedSubgraph Vother hndO hltO).nu := by
    intro Vother hndO hltO hO_iff
    have hsplit := nu_split_three hS hh.2.1 (hairy_cyc_lt hh) hndO hltO
      (fun v hv hmO => ((hO_iff v).mp hmO).2.1 (hh.2.2.1 v hv))
      (fun v => by
        constructor
        · rintro (hc | ho)
          · refine ⟨hairy_cyc_lt hh v hc, (hall_cyc v (hh.2.2.1 v hc)).2, ?_⟩
            rintro ⟨hd1, _⟩; have := hbare v hc; omega
          · have h := (hO_iff v).mp ho; exact ⟨h.1, h.2.2.1, h.2.2.2⟩
        · rintro ⟨hv, hnotS, hnotL⟩
          by_cases hVc : v ∈ compVerts G u0
          · exact Or.inl (hall_cyc v hVc).1
          · exact Or.inr ((hO_iff v).mpr ⟨hv, hVc, hnotS, hnotL⟩))
      (fun a ha b hb hab => ((hO_iff b).mp hb).2.1 (compVerts_closed G u0 a (hh.2.2.1 a ha) b hab))
    have hP_nu : (G.inducedSubgraph cyc hh.2.1 (hairy_cyc_lt hh)).nu = cyc.length / 2 :=
      inducedSubgraph_path_nu hh.2.1 (hairy_cyc_lt hh) (fun k hk => by
        have h1 := hh.2.2.2.1 k (by omega)
        have hmod : (k + 1) % cyc.length = k + 1 := Nat.mod_eq_of_lt hk
        have heq : cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[k + 1]'hk := by simp only [hmod]
        rw [heq] at h1; exact h1)
    rw [hP_nu] at hsplit; exact hsplit
  let Vother := (List.range G.n).filter (fun v => !(compVerts G u0).contains v && !S.contains v &&
    !(decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s)))
  have hndO : Vother.Nodup := nodup_filter _ List.nodup_range
  have hltO : ∀ v ∈ Vother, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hO_iff : ∀ v, v ∈ Vother ↔ v < G.n ∧ v ∉ compVerts G u0 ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v) := by
    intro v; simp only [Vother, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, ⟨hnC, hnS⟩, hnL⟩
      refine ⟨hv, (fun h => by rw [List.contains_iff_mem.mpr h] at hnC; cases hnC),
                  (fun h => by rw [List.contains_iff_mem.mpr h] at hnS; cases hnS), ?_⟩
      rintro ⟨hd1, s, hsS, hsv⟩
      have h1 : decide (G.deg v = 1) = true := decide_eq_true hd1
      have h2 : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff G v s).mpr (adj_symm hsv), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hv, hnC, hnS, hnL⟩
      refine ⟨hv, ⟨(by cases hc : (compVerts G u0).contains v; rfl; exact (hnC (List.contains_iff_mem.mp hc)).elim),
                   (by cases hc : S.contains v; rfl; exact (hnS (List.contains_iff_mem.mp hc)).elim)⟩, ?_⟩
      cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩
        exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff G v s).mp hsnb)⟩
  have hG_nu := hnu_G_split Vother hndO hltO hO_iff
  refine ⟨hall_cyc, ?_, ?_⟩
  · -- Edge deletion on bare cycle: `R := cycRot cyc ((i + 1) % m)` is STILL a spanning path of `cyc` in `G - j`!
    intro i hi j hj he
    let H := G.deleteEdge j
    have he_in_C : (G.edges[j]'hj).1 ∈ compVerts G u0 ∧ (G.edges[j]'hj).2 ∈ compVerts G u0 := by
      rcases he with h' | h' <;> rw [h'] <;> exact ⟨hh.2.2.1 _ (List.getElem_mem _), hh.2.2.1 _ (List.getElem_mem _)⟩
    have hdeg_out : ∀ v, v ∉ compVerts G u0 → H.deg v = G.deg v := fun v hv => by
      have hinc : edgeIncident (G.edges[j]'hj) v = false := by
        cases hc : edgeIncident (G.edges[j]'hj) v
        · rfl
        · rw [edgeIncident_iff] at hc; rcases hc with h1 | h2
          · exact (hv (h1 ▸ he_in_C.1)).elim
          · exact (hv (h2 ▸ he_in_C.2)).elim
      have := deleteEdge_deg_eq hj v; simp [hinc] at this; exact this
    have hadj_out : ∀ a b, a ∉ compVerts G u0 → (H.adj a b ↔ G.adj a b) := fun a b ha => by
      rw [deleteEdge_adj_iff hj]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
      · intro e; exact ha (by have : (G.edges[j]'hj).1 = a := congrArg Prod.fst e; exact this ▸ he_in_C.1)
      · intro e; exact ha (by have : (G.edges[j]'hj).2 = a := congrArg Prod.snd e; exact this ▸ he_in_C.2)
    have hS_H : ValidPinnedSet H S := by
      refine ⟨hS.1, fun s hs => ?_⟩
      rcases hS.2 s hs with ⟨hs_lt, hs_deg, w, hw_lt, hsw, hw_deg⟩
      have hs_out : s ∉ compVerts G u0 := hS_out s hs
      have hw_out : w ∉ compVerts G u0 := fun hwC => hs_out (compVerts_closed G u0 w hwC s (adj_symm hsw))
      exact ⟨hs_lt, by rw [hdeg_out s hs_out]; exact hs_deg, w, hw_lt, (hadj_out s w hs_out).mpr hsw,
             by rw [hdeg_out w hw_out]; exact hw_deg⟩
    let R := cycRot cyc ((i + 1) % cyc.length)
    have hrot : IsHairyCycle G (compVerts G u0) R := isHairyCycle_rot hh ((i + 1) % cyc.length)
    have hRlen : R.length = cyc.length := cycRot_length cyc _
    have hR_lt : ∀ v ∈ R, v < H.n := fun v hv => hairy_cyc_lt hrot v hv
    have hR_adj : ∀ k (hk : k + 1 < R.length), H.adj (R[k]'(by omega)) (R[k + 1]'hk) := by
      intro k hk
      have hR0 : R[0]'(by omega) = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
        rw [cycRot_getElem (by omega) (by omega)]; congr 1; simp
      have hRlast : R[R.length - 1]'(by omega) = cyc[i]'hi := by
        rw [cycRot_getElem (by omega) (by omega)]; congr 1
        rw [hRlen, mod_add_mod_left, show i + 1 + (cyc.length - 1) = i + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hGk : G.adj (R[k]'(by omega)) (R[k + 1]'hk) := by
        have h1 := hrot.2.2.2.1 k (by omega)
        have hmod : (k + 1) % R.length = k + 1 := Nat.mod_eq_of_lt hk
        have heq : R[(k + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[k + 1]'hk := by simp only [hmod]
        rw [heq] at h1; exact h1
      apply (deleteEdge_adj_iff hj _ _).mpr; refine ⟨hGk, ?_, ?_⟩
      · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
        · have h1 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hRlast.symm)
          have h2 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans hR0.symm); omega
        · have h1 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hR0.symm)
          have h2 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.snd hEq).symm.trans hRlast.symm); omega
      · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
        · have h1 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans hRlast.symm)
          have h2 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hR0.symm); omega
        · have h1 := nodup_getElem_inj hrot.2.1 hk (by omega) ((congrArg Prod.fst hEq).symm.trans hR0.symm)
          have h2 := nodup_getElem_inj hrot.2.1 (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hRlast.symm); omega
    have hsplitH := nu_split_three hS_H hrot.2.1 hR_lt hndO hltO
      (fun v hv hmO => ((hO_iff v).mp hmO).2.1 (hrot.2.2.1 v hv))
      (fun v => by
        constructor
        · rintro (hr | ho)
          · have hvc := (cycRot_mem_iff (by omega) _ v).mp hr
            refine ⟨hairy_cyc_lt hh v hvc, (hall_cyc v (hh.2.2.1 v hvc)).2, ?_⟩
            rintro ⟨_, s, hsS, hsv⟩
            exact hS_out s hsS (compVerts_closed G u0 v (hh.2.2.1 v hvc) s (adj_symm ((deleteEdge_adj_iff hj s v).mp hsv).1))
          · have h := (hO_iff v).mp ho
            refine ⟨h.1, h.2.2.1, ?_⟩
            rintro ⟨hd1, s, hsS, hsv⟩
            exact h.2.2.2 ⟨by rw [← hdeg_out v h.2.1]; exact hd1, s, hsS, ((deleteEdge_adj_iff hj s v).mp hsv).1⟩
        · rintro ⟨hv, hnS, hnL⟩
          by_cases hVc : v ∈ compVerts G u0
          · exact Or.inl ((cycRot_mem_iff (by omega) _ v).mpr (hall_cyc v hVc).1)
          · refine Or.inr ((hO_iff v).mpr ⟨hv, hVc, hnS, ?_⟩)
            rintro ⟨hd1, s, hsS, hsv⟩
            exact hnL ⟨by rw [hdeg_out v hVc]; exact hd1, s, hsS, (hadj_out s v (hS_out s hsS)).mpr hsv⟩)
      (fun a ha b hb hab => ((hO_iff b).mp hb).2.1 (compVerts_closed G u0 a (hrot.2.2.1 a ha) b ((deleteEdge_adj_iff hj a b).mp hab).1))
    have hR_nu : (H.inducedSubgraph R hrot.2.1 hR_lt).nu = cyc.length / 2 := by
      rw [inducedSubgraph_path_nu hrot.2.1 hR_lt hR_adj, hRlen]
    have hO_nu : (G.inducedSubgraph Vother hndO hltO).nu = (H.inducedSubgraph Vother hndO hltO).nu :=
      inducedSubgraph_nu_eq_of_map id (by simp) (fun a ha b _ => (hadj_out a b ((hO_iff a).mp ha).2.1).symm)
    rw [hR_nu] at hsplitH
    change H.nu = G.nu; omega
  · -- Vertex deletion `u = cyc[i]` on bare cycle: remaining `m - 1` vertices form a path!
    intro i hi hu
    let u := cyc[i]'hi
    let H := G.deleteVertex u hu
    let S_del := S.map (shiftDownVert u)
    have hS_ne_u : ∀ s ∈ S, s ≠ u := fun s hs e => hS_out s hs (e ▸ hh.2.2.1 u (List.getElem_mem hi))
    have hS_not_adj_u : ∀ s ∈ S, ¬ G.adj u s := fun s hs h =>
      hS_out s hs (compVerts_closed G u0 u (hh.2.2.1 u (List.getElem_mem hi)) s h)
    have hS_del_eq : (S.filter (fun v => !decide (G.adj u v))).map (shiftDownVert u) = S_del := by
      congr 1; apply List.filter_eq_self.mpr; intro s hs; simp [hS_not_adj_u s hs]
    have ⟨hS_H, _, _⟩ := validPinnedSet_deleteVertex_unpin hu hS.1 (fun s hs => (hS.2 s hs).1)
      (fun hm => hS_out u hm (hh.2.2.1 u (List.getElem_mem hi)))
      (fun s hs _ => ⟨(hS.2 s hs).2.1, (hS.2 s hs).2.2⟩)
    rw [hS_del_eq] at hS_H
    let R := (cycRot cyc ((i + 1) % cyc.length)).take (cyc.length - 1)
    have hrot := isHairyCycle_rot hh ((i + 1) % cyc.length)
    have hRlen : R.length = cyc.length - 1 := by simp [R, cycRot_length]
    have hR_sub : ∀ v ∈ R, v ∈ cyc ∧ v ≠ u := by
      intro v hv; rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      have hk' : k < cyc.length - 1 := by omega
      have hget : R[k]'hk = (cycRot cyc ((i + 1) % cyc.length))[k]'(by rw [cycRot_length]; omega) := by
        simp [R]
      rw [hget, cycRot_getElem (by omega) (by omega)]
      refine ⟨List.getElem_mem _, fun e => ?_⟩
      have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) hi e
      have h2 : ((i + 1) % cyc.length + k) % cyc.length = (i + 1 + k) % cyc.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2] at h1
      by_cases hlt : i + 1 + k < cyc.length
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [show i + 1 + k = (i + 1 + k - cyc.length) + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    let R' := R.map (shiftDownVert u)
    let Vother' := Vother.map (shiftDownVert u)
    have hR_nd : R.Nodup := by
      have hsp := List.take_append_drop (cyc.length - 1) (cycRot cyc ((i + 1) % cyc.length))
      have hnd := hrot.2.1; rw [← hsp, List.nodup_append] at hnd; exact hnd.1
    have hmap_nd : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ u) → (L.map (shiftDownVert u)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hL hne; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
    have hndR' : R'.Nodup := hmap_nd R hR_nd (fun v hv => (hR_sub v hv).2)
    have hltR' : ∀ v ∈ R', v < H.n := fun v hv => by
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact shiftDownVert_lt hu (hairy_cyc_lt hh x (hR_sub x hx).1) (hR_sub x hx).2
    have hndO' : Vother'.Nodup := hmap_nd Vother hndO (fun v hv e => ((hO_iff v).mp hv).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi)))
    have hltO' : ∀ v ∈ Vother', v < H.n := fun v hv => by
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact shiftDownVert_lt hu (hltO x hx) (fun e => ((hO_iff x).mp hx).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi)))
    have hdeg_out : ∀ v (hv : v < G.n), v ∉ compVerts G u0 → H.deg (shiftDownVert u v) = G.deg v := fun v hv hnotC => by
      have hvu : v ≠ u := fun e => hnotC (e ▸ hh.2.2.1 u (List.getElem_mem hi))
      have hna : ¬ G.adj u v := fun h => hnotC (compVerts_closed G u0 u (hh.2.2.1 u (List.getElem_mem hi)) v h)
      have hd := deleteVertex_deg_eq hu hv hvu
      rw [ite_eq_right_iff.mpr (fun h => (hna h).elim), Nat.add_zero] at hd; exact hd
    have hR_mem_iff : ∀ v, v ∈ R ↔ v ∈ cyc ∧ v ≠ u := by
      intro v; constructor
      · exact hR_sub v
      · rintro ⟨hvc, hvu⟩
        have hvr := (cycRot_mem_iff (by omega) ((i + 1) % cyc.length) v).mpr hvc
        rcases List.getElem_of_mem hvr with ⟨k, hk, rfl⟩
        by_cases hlast : k = cyc.length - 1
        · exfalso; apply hvu
          have h1 : (cycRot cyc ((i + 1) % cyc.length))[k]'hk = (cycRot cyc ((i + 1) % cyc.length))[cyc.length - 1]'(by rw [cycRot_length]; omega) := by
            simp only [hlast]
          rw [h1, cycRot_getElem (by omega) (by omega)]
          congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i + 1 + (cyc.length - 1) = i + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hklt : k < cyc.length - 1 := by rw [cycRot_length] at hk; omega
          have hget : R[k]'(by omega) = (cycRot cyc ((i + 1) % cyc.length))[k]'hk := by simp [R]
          rw [← hget]; exact List.getElem_mem (by omega)
    have hsplitH := nu_split_three hS_H hndR' hltR' hndO' hltO'
      (fun v hvR hvO => by
        rcases List.mem_map.mp hvR with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hvO with ⟨b, hb, hba⟩
        have ha_ne : a ≠ u := (hR_sub a ha).2
        have hb_ne : b ≠ u := fun e => ((hO_iff b).mp hb).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi))
        have hab := shiftDown_inj hb_ne ha_ne hba
        exact ((hO_iff b).mp hb).2.1 (hab ▸ hh.2.2.1 a (hR_sub a ha).1))
      (fun v => by
        constructor
        · rintro (hR' | hO')
          · rcases List.mem_map.mp hR' with ⟨a, ha, rfl⟩
            have ha_lt := hairy_cyc_lt hh a (hR_sub a ha).1
            have ha_ne := (hR_sub a ha).2
            refine ⟨shiftDownVert_lt hu ha_lt ha_ne, ?_, ?_⟩
            · intro hmS; rcases List.mem_map.mp hmS with ⟨s, hs, hse⟩
              have := shiftDown_inj (hS_ne_u s hs) ha_ne hse
              exact (hall_cyc a (hh.2.2.1 a (hR_sub a ha).1)).2 (this ▸ hs)
            · rintro ⟨_, s', hs', hsv⟩
              rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
              have hadjG := ((deleteVertex_adj_iff hu _ _).mp hsv).2.2
              rw [shiftUpVert_shiftDownVert (hS_ne_u s hs), shiftUpVert_shiftDownVert ha_ne] at hadjG
              exact hS_out s hs (compVerts_closed G u0 a (hh.2.2.1 a (hR_sub a ha).1) s (adj_symm hadjG))
          · rcases List.mem_map.mp hO' with ⟨a, ha, rfl⟩
            have h := (hO_iff a).mp ha
            have ha_ne : a ≠ u := fun e => h.2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi))
            refine ⟨shiftDownVert_lt hu h.1 ha_ne, ?_, ?_⟩
            · intro hmS; rcases List.mem_map.mp hmS with ⟨s, hs, hse⟩
              exact h.2.2.1 ((shiftDown_inj (hS_ne_u s hs) ha_ne hse) ▸ hs)
            · rintro ⟨hd1, s', hs', hsv⟩
              rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
              have hadjG := ((deleteVertex_adj_iff hu _ _).mp hsv).2.2
              rw [shiftUpVert_shiftDownVert (hS_ne_u s hs), shiftUpVert_shiftDownVert ha_ne] at hadjG
              exact h.2.2.2 ⟨by rw [← hdeg_out a h.1 h.2.1]; exact hd1, s, hs, hadjG⟩
        · rintro ⟨hv, hnS, hnL⟩
          let a := shiftUpVert u v
          have ha_lt : a < G.n := shiftUpVert_lt hv
          have ha_ne : a ≠ u := shiftUpVert_ne u v
          have hsd : shiftDownVert u a = v := shiftDownVert_shiftUpVert u v
          by_cases hVc : a ∈ compVerts G u0
          · left; rw [← hsd]; exact List.mem_map.mpr ⟨a, (hR_mem_iff a).mpr ⟨(hall_cyc a hVc).1, ha_ne⟩, rfl⟩
          · right; rw [← hsd]; refine List.mem_map.mpr ⟨a, (hO_iff a).mpr ⟨ha_lt, hVc, ?_, ?_⟩, rfl⟩
            · intro hmS; exact hnS (hsd ▸ List.mem_map.mpr ⟨a, hmS, rfl⟩)
            · rintro ⟨hd1, s, hsS, hsa⟩
              apply hnL; refine ⟨by rw [← hsd, hdeg_out a ha_lt hVc]; exact hd1, shiftDownVert u s, List.mem_map.mpr ⟨s, hsS, rfl⟩, ?_⟩
              rw [← hsd]; apply (deleteVertex_adj_iff hu _ _).mpr
              refine ⟨shiftDownVert_lt hu (hS.2 s hsS).1 (hS_ne_u s hsS), shiftDownVert_lt hu ha_lt ha_ne, ?_⟩
              rw [shiftUpVert_shiftDownVert (hS_ne_u s hsS), shiftUpVert_shiftDownVert ha_ne]; exact hsa)
      (fun a' ha' b' hb' hab => by
        rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
        have ha_ne := (hR_sub a ha).2
        have hb_ne : b ≠ u := fun e => ((hO_iff b).mp hb).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi))
        have hadjG := ((deleteVertex_adj_iff hu _ _).mp hab).2.2
        rw [shiftUpVert_shiftDownVert ha_ne, shiftUpVert_shiftDownVert hb_ne] at hadjG
        exact ((hO_iff b).mp hb).2.1 (compVerts_closed G u0 a (hh.2.2.1 a (hR_sub a ha).1) b hadjG))
    have hR'_nu : (H.inducedSubgraph R' hndR' hltR').nu = (cyc.length - 1) / 2 := by
      have hlenR' : R'.length = cyc.length - 1 := by simp [R', hRlen]
      rw [← hlenR']
      apply inducedSubgraph_path_nu hndR' hltR'
      intro k hk
      have hkR : k + 1 < R.length := by simp [R'] at hk; exact hk
      have hget1 : R'[k]'(by omega) = shiftDownVert u (R[k]'(by omega)) := by simp [R']
      have hget2 : R'[k + 1]'hk = shiftDownVert u (R[k + 1]'hkR) := by simp [R']
      rw [hget1, hget2]
      have h1 := hR_sub _ (List.getElem_mem (by omega : k < R.length))
      have h2 := hR_sub _ (List.getElem_mem hkR)
      apply (deleteVertex_adj_iff hu _ _).mpr
      refine ⟨shiftDownVert_lt hu (hairy_cyc_lt hh _ h1.1) h1.2,
              shiftDownVert_lt hu (hairy_cyc_lt hh _ h2.1) h2.2, ?_⟩
      rw [shiftUpVert_shiftDownVert h1.2, shiftUpVert_shiftDownVert h2.2]
      have hg1 : R[k]'(by omega) = (cycRot cyc ((i + 1) % cyc.length))[k]'(by rw [cycRot_length]; omega) := by simp [R]
      have hg2 : R[k + 1]'hkR = (cycRot cyc ((i + 1) % cyc.length))[k + 1]'(by rw [cycRot_length]; omega) := by simp [R]
      rw [hg1, hg2]
      have hadj := hrot.2.2.2.1 k (by rw [cycRot_length]; omega)
      have hmod : (k + 1) % (cycRot cyc ((i + 1) % cyc.length)).length = k + 1 :=
        Nat.mod_eq_of_lt (by rw [cycRot_length]; omega)
      have heq : (cycRot cyc ((i + 1) % cyc.length))[(k + 1) % (cycRot cyc ((i + 1) % cyc.length)).length]'(Nat.mod_lt _ (by rw [cycRot_length]; omega)) =
                 (cycRot cyc ((i + 1) % cyc.length))[k + 1]'(by rw [cycRot_length]; omega) := by simp only [hmod]
      rw [heq] at hadj; exact hadj
    have hO_nu : (G.inducedSubgraph Vother hndO hltO).nu = (H.inducedSubgraph Vother' hndO' hltO').nu := by
      apply inducedSubgraph_nu_eq_of_map (shiftDownVert u) rfl
      intro a ha b hb
      have ha_ne : a ≠ u := fun e => ((hO_iff a).mp ha).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi))
      have hb_ne : b ≠ u := fun e => ((hO_iff b).mp hb).2.1 (e ▸ hh.2.2.1 u (List.getElem_mem hi))
      rw [deleteVertex_adj_iff hu]
      rw [shiftUpVert_shiftDownVert ha_ne, shiftUpVert_shiftDownVert hb_ne]
      exact ⟨fun h => ⟨shiftDownVert_lt hu (hltO a ha) ha_ne, shiftDownVert_lt hu (hltO b hb) hb_ne, h⟩, fun h => h.2.2⟩
    have hSlen : S_del.length = S.length := List.length_map _
    change H.nu = S_del.length + (H.inducedSubgraph R' hndR' hltR').nu + (H.inducedSubgraph Vother' hndO' hltO').nu at hsplitH
    rw [hR'_nu, hSlen] at hsplitH
    change (cyc.length % 2 = 1 → H.nu = G.nu) ∧ (cyc.length % 2 = 0 → H.nu + 1 = G.nu)
    constructor <;> intro hpar <;> omega

/-! ## Section 3: Step 3.1 (Multi-Leaf Hub Iso) & Step 3.2 (Single-Hub Even Cycle Iso) -/

theorem attachLeaves_peel_last (H : FinGraph) (u : Nat) (hu : u < H.n) (k : Nat) :
    (attachLeaves H u hu (k + 1)).deleteVertex (H.n + k) (by simp [attachLeaves]) =
    attachLeaves H u hu k := by
  cases H with | mk n es wf1 wf2 wf3 =>
  have hu' : u < n := hu
  have hsd_lt : ∀ x, x < n + k → shiftDownVert (n + k) x = x := fun x hx => by simp [shiftDownVert, hx]
  simp only [FinGraph.deleteVertex, attachLeaves, deleteVertexEdges]
  congr 1
  rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, List.filter_append, List.filter_cons, List.filter_nil]
  have hnot_last : edgeIncident (u, n + k) (n + k) = true := by simp [edgeIncident]
  simp only [hnot_last, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil]
  have hkeep : (es ++ (List.range k).map (fun i => (u, n + i))).filter (fun e => !edgeIncident e (n + k)) =
      es ++ (List.range k).map (fun i => (u, n + i)) := by
    apply List.filter_eq_self.mpr; intro e he; rw [List.mem_append] at he
    rcases he with he | he
    · have := wf1 e he; simp [edgeIncident, show e.1 ≠ n + k by omega, show e.2 ≠ n + k by omega]
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩; have := List.mem_range.mp hi
      simp [edgeIncident, show u ≠ n + k by omega, show i ≠ k by omega]
  rw [hkeep]
  have hmap_id : ∀ L : List (Nat × Nat), (∀ e ∈ L, e.1 < n + k ∧ e.2 < n + k) →
      L.map (fun e => (shiftDownVert (n + k) e.1, shiftDownVert (n + k) e.2)) = L := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons e rest ihr =>
      intro hltL; simp only [List.map_cons]; have he := hltL e (List.mem_cons_self ..)
      rw [hsd_lt e.1 he.1, hsd_lt e.2 he.2, ihr (fun x hx => hltL x (List.mem_cons_of_mem _ hx))]
  exact hmap_id _ (fun e he => by
    rw [List.mem_append] at he; rcases he with he | he
    · have := wf1 e he; exact ⟨by omega, by omega⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩; have := List.mem_range.mp hi; exact ⟨by omega, by omega⟩)

/-- **Step 3.1 Multi-Leaf Isomorphism (`hairy_multi_leaf_iso`):**
    If hub `u = cyc[idx]` has `r := G.deg u - 2 ≥ 2` leaf neighbors in a hairy-cycle component,
    removing those `r` leaves gives `G0` with `G0.deg u0 = 2`, `attachLeaves G0 u0 hu0 r ≅ G`,
    and exact `IsPseudoforest`, `cycleCount`, `S0`, and `nu` properties ready for `lemma_4C_pinned`! -/
theorem hairy_multi_leaf_iso {G : FinGraph} (hp : IsPseudoforest G) {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S) (hS_all : ∀ v < G.n, 2 ≤ G.deg v → (∃ w < G.n, G.adj v w ∧ G.deg w = 1) → v ∈ S)
    {idx : Nat} (hidx : idx < cyc.length)
    (hdeg4 : 4 ≤ G.deg (cyc[idx]'hidx)) :
    let u := cyc[idx]'hidx
    let r := G.deg u - 2
    ∃ (G0 : FinGraph) (v0 : Nat) (hv0 : v0 < G0.n) (S0 : List Nat) (iso : GraphIso (attachLeaves G0 v0 hv0 r) G),
      2 ≤ r ∧
      G0.deg v0 = 2 ∧
      1 ≤ (G0.deleteVertex v0 hv0).n ∧
      iso.vfwd v0 = u ∧
      S0.Nodup ∧
      (∀ s ∈ S0, s < G0.n ∧ s ≠ v0 ∧ 2 ≤ G0.deg s ∧ ∃ w < G0.n, G0.adj s w ∧ G0.deg w = 1) ∧
      (∀ s, s ∈ S ↔ (s = u ∨ ∃ s0 ∈ S0, iso.vfwd s0 = s)) ∧
      S0.length + 1 = S.length ∧
      IsPseudoforest (attachLeaves G0 v0 hv0 1) ∧
      cycleCount (attachLeaves G0 v0 hv0 1) = cycleCount G ∧
      (attachLeaves G0 v0 hv0 1).n + (attachLeaves G0 v0 hv0 1).edges.length < G.n + G.edges.length ∧
      IsPseudoforest (G0.deleteVertex v0 hv0) ∧
      cycleCount (G0.deleteVertex v0 hv0) + 1 ≤ cycleCount G ∧
      ValidPinnedSet (attachLeaves G0 v0 hv0 1) S0 ∧
      ValidPinnedSet (attachLeaves G0 v0 hv0 1) (v0 :: S0) ∧
      (attachLeaves G0 v0 hv0 1).phi = (G0.deleteVertex v0 hv0).phi + 7 ∧
      G.phi = (G0.deleteVertex v0 hv0).phi + 3 * r + 4 := by
  intro u r
  have hdeg4' : 4 ≤ G.deg u := hdeg4
  have hr2 : 2 ≤ r := by omega
  have hm := hh.1
  have hu_lt : u < G.n := hairy_cyc_lt hh u (List.getElem_mem hidx)
  have hu_S : u ∈ S := hS_all u hu_lt (by omega) ((hairy_isHub_iff hh (List.getElem_mem hidx)).mp (by omega))
  rcases hairy_cyc_neighbors hh hidx with ⟨hneNP, hadjN, hadjP, _, hclass⟩
  -- Leaf neighbors of `u`: `W := (G.neighbors u).filter (fun w => decide (G.deg w = 1))`!
  let W := (G.neighbors u).filter (fun w => decide (G.deg w = 1))
  have hW_nd : W.Nodup := nodup_filter _ (neighbors_nodup G u)
  have hW_iff : ∀ w, w ∈ W ↔ G.adj u w ∧ G.deg w = 1 := fun w => by
    simp only [W, List.mem_filter, mem_neighbors_iff, decide_eq_true_eq]
  have hW_not_cyc : ∀ w ∈ W, w ∉ cyc := fun w hw hm' => by
    rcases List.getElem_of_mem hm' with ⟨k, hk, rfl⟩
    have := (hairy_cyc_neighbors hh hk).2.2.2.1; have := ((hW_iff _).mp hw).2; omega
  have hW_len : W.length = r := by
    let vNext := cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    let vPrev := cyc[(idx + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    have hiff : ∀ w, w ∈ G.neighbors u ↔ w ∈ vNext :: vPrev :: W := by
      intro w; simp only [List.mem_cons, mem_neighbors_iff, hW_iff]
      constructor
      · intro huw; rcases hclass w huw with rfl | rfl | ⟨_, hd1⟩
        exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨huw, hd1⟩)
      · rintro (rfl | rfl | ⟨huw, _⟩); exact hadjN; exact hadjP; exact huw
    have hvN_not : vNext ∉ W := fun h => hW_not_cyc vNext h (List.getElem_mem _)
    have hvP_not : vPrev ∉ W := fun h => hW_not_cyc vPrev h (List.getElem_mem _)
    have hneNP' : vNext ≠ vPrev := hneNP
    have hlen := nodup_length_eq (neighbors_nodup G u)
      (List.nodup_cons.mpr ⟨by simp [hneNP', hvN_not], List.nodup_cons.mpr ⟨hvP_not, hW_nd⟩⟩) hiff
    rw [← deg_eq_neighbors_length] at hlen; simp at hlen; omega
  -- `V0 := (List.range G.n).filter (fun v => !W.contains v)`, `G0 := G.inducedSubgraph V0`!
  let V0 := (List.range G.n).filter (fun v => !W.contains v)
  have hV0_nd : V0.Nodup := nodup_filter _ List.nodup_range
  have hV0_lt : ∀ v ∈ V0, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hV0_iff : ∀ v, v ∈ V0 ↔ v < G.n ∧ v ∉ W := fun v => by simp [V0]
  let G0 := G.inducedSubgraph V0 hV0_nd hV0_lt
  have hV0_len : V0.length + r = G.n := by
    have hW_sub : ∀ w ∈ W, w < G.n := fun w hw => (adj_lt ((hW_iff w).mp hw).1).2
    have h1 : ((List.range G.n).filter (fun v => W.contains v)).length = W.length :=
      nodup_length_eq (nodup_filter _ List.nodup_range) hW_nd (fun v => by
        simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
        exact ⟨fun h => h.2, fun h => ⟨hW_sub v h, h⟩⟩)
    have haux : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    have hsp := haux (List.range G.n) (fun v => W.contains v)
    rw [List.length_range, h1, hW_len] at hsp; exact Nat.add_comm _ _ ▸ hsp
  have hu_V0 : u ∈ V0 := (hV0_iff u).mpr ⟨hu_lt, fun hw => hW_not_cyc u hw (List.getElem_mem hidx)⟩
  let v0 := findPosAux V0 0 u
  have hv0 : v0 < G0.n := by
    rcases List.getElem_of_mem hu_V0 with ⟨k, hk, hgk⟩
    change findPosAux V0 0 u < V0.length
    rw [← hgk, findPosAux_get hV0_nd 0 k hk]; omega
  have hV0_v0 : V0[v0]'hv0 = u := by
    rcases List.getElem_of_mem hu_V0 with ⟨k, hk, hgk⟩
    have hvk : v0 = k := by simp only [v0, ← hgk]; simpa using findPosAux_get hV0_nd 0 k hk
    simp only [hvk, hgk]
  -- Every `w ∈ W` has UNIQUE neighbor `u` in `G`!
  have hW_only_u : ∀ w ∈ W, ∀ z, G.adj w z → z = u := fun w hw z hwz =>
    eq_of_adj_leaf ((hW_iff w).mp hw).2 ((hW_iff w).mp hw).1 (adj_symm hwz)
  -- Vertex bijection `attachLeaves G0 v0 hv0 r ≅ G`!
  let vfwd (k : Nat) : Nat :=
    if hk : k < V0.length then V0[k]'hk else W.getD (k - V0.length) 0
  let vbwd (v : Nat) : Nat :=
    if W.contains v then V0.length + findPosAux W 0 v else findPosAux V0 0 v
  let hiso : GraphIso (attachLeaves G0 v0 hv0 r) G := by
    refine graphIso_of_vertBij ?_ vfwd vbwd ?_ ?_ ?_ ?_ ?_
    · change V0.length + r = G.n; exact hV0_len
    · intro k hk; change k < V0.length + r at hk
      by_cases h1 : k < V0.length
      · simp only [vfwd, h1, dite_true]; exact hV0_lt _ (List.getElem_mem h1)
      · simp only [vfwd, h1, dite_false]
        have hk' : k - V0.length < W.length := by omega
        rw [getD_eq_getElem W _ 0 hk']; exact (adj_lt ((hW_iff _).mp (List.getElem_mem hk')).1).2
    · intro v hv
      change vbwd v < V0.length + r
      by_cases hw : v ∈ W
      · simp only [vbwd, List.contains_iff_mem.mpr hw, ite_true]
        rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
        rw [findPosAux_get hW_nd 0 k hk]; omega
      · have hc : W.contains v = false := by cases h : W.contains v; rfl; exact (hw (List.contains_iff_mem.mp h)).elim
        simp only [vbwd, hc, Bool.false_eq_true, ite_false]
        rcases List.getElem_of_mem ((hV0_iff v).mpr ⟨hv, hw⟩) with ⟨k, hk, rfl⟩
        rw [findPosAux_get hV0_nd 0 k hk]; omega
    · intro k hk; change k < V0.length + r at hk
      by_cases h1 : k < V0.length
      · simp only [vfwd, h1, dite_true]
        have hnotW : V0[k]'h1 ∉ W := ((hV0_iff _).mp (List.getElem_mem h1)).2
        have hc : W.contains (V0[k]'h1) = false := by cases h : W.contains (V0[k]'h1); rfl; exact (hnotW (List.contains_iff_mem.mp h)).elim
        simp only [vbwd, hc, Bool.false_eq_true, ite_false]
        simpa using findPosAux_get hV0_nd 0 k h1
      · simp only [vfwd, h1, dite_false]
        have hk' : k - V0.length < W.length := by omega
        rw [getD_eq_getElem W _ 0 hk']
        simp only [vbwd, List.contains_iff_mem.mpr (List.getElem_mem hk'), ite_true]
        have hfp : findPosAux W 0 (W[k - V0.length]'hk') = k - V0.length := by
          simpa using findPosAux_get hW_nd 0 (k - V0.length) hk'
        rw [hfp]; omega
    · intro v hv
      by_cases hw : v ∈ W
      · simp only [vbwd, List.contains_iff_mem.mpr hw, ite_true]
        rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
        have hfp : findPosAux W 0 (W[k]'hk) = k := by simpa using findPosAux_get hW_nd 0 k hk
        rw [hfp]; simp only [vfwd, show ¬ (V0.length + k < V0.length) by omega, dite_false, Nat.add_sub_cancel_left]
        exact getD_eq_getElem W k 0 hk
      · have hc : W.contains v = false := by cases h : W.contains v; rfl; exact (hw (List.contains_iff_mem.mp h)).elim
        simp only [vbwd, hc, Bool.false_eq_true, ite_false]
        rcases List.getElem_of_mem ((hV0_iff v).mpr ⟨hv, hw⟩) with ⟨k, hk, rfl⟩
        have hfp : findPosAux V0 0 (V0[k]'hk) = k := by simpa using findPosAux_get hV0_nd 0 k hk
        rw [hfp]; simp [vfwd, hk]
    · intro a b ha hb
      change a < V0.length + r at ha; change b < V0.length + r at hb
      have hadj_AL : ∀ x y, (attachLeaves G0 v0 hv0 r).adj x y ↔
          G0.adj x y ∨ (x = v0 ∧ V0.length ≤ y ∧ y < V0.length + r) ∨
          (y = v0 ∧ V0.length ≤ x ∧ x < V0.length + r) := by
        intro x y; have hG0n : G0.n = V0.length := rfl
        simp only [FinGraph.adj, attachLeaves, List.mem_append, List.mem_map, List.mem_range]
        constructor
        · rintro ((h | ⟨k, hk, hp⟩) | (h | ⟨k, hk, hp⟩))
          · exact Or.inl (Or.inl h)
          · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
          · exact Or.inl (Or.inr h)
          · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
        · rintro ((h | h) | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr ⟨y - V0.length, by omega, Prod.ext rfl (by change V0.length + (y - V0.length) = y; omega)⟩)
          · exact Or.inr (Or.inr ⟨x - V0.length, by omega, Prod.ext rfl (by change V0.length + (x - V0.length) = x; omega)⟩)
      rw [hadj_AL]
      by_cases ha0 : a < V0.length <;> by_cases hb0 : b < V0.length
      · simp only [vfwd, ha0, hb0, dite_true, show ¬ (V0.length ≤ a) by omega, show ¬ (V0.length ≤ b) by omega, false_and, and_false, or_false]
        exact inducedSubgraph_adj ha0 hb0
      · have hbW : b - V0.length < W.length := by omega
        simp only [vfwd, ha0, hb0, dite_true, dite_false, getD_eq_getElem W _ 0 hbW,
                   show ¬ (V0.length ≤ a) by omega, false_and, and_false, or_false]
        have hnotG0 : ¬ G0.adj a b := fun h => hb0 (adj_lt h).2
        simp only [hnotG0, false_or, show V0.length ≤ b ∧ b < V0.length + r by omega, and_true]
        constructor
        · rintro rfl; have hEq : V0[v0]'ha0 = u := hV0_v0; rw [hEq]; exact ((hW_iff _).mp (List.getElem_mem hbW)).1
        · intro hG
          have heq := hW_only_u _ (List.getElem_mem hbW) _ (adj_symm hG)
          exact nodup_getElem_inj hV0_nd ha0 hv0 (heq.trans hV0_v0.symm)
      · have haW : a - V0.length < W.length := by omega
        simp only [vfwd, ha0, hb0, dite_true, dite_false, getD_eq_getElem W _ 0 haW,
                   show ¬ (V0.length ≤ b) by omega, false_and, and_false]
        have hnotG0 : ¬ G0.adj a b := fun h => ha0 (adj_lt h).1
        simp only [hnotG0, false_or, show V0.length ≤ a ∧ a < V0.length + r by omega, and_true]
        constructor
        · rintro rfl; have hEq : V0[v0]'hb0 = u := hV0_v0; rw [hEq]; exact adj_symm ((hW_iff _).mp (List.getElem_mem haW)).1
        · intro hG
          have heq := hW_only_u _ (List.getElem_mem haW) _ hG
          exact nodup_getElem_inj hV0_nd hb0 hv0 (heq.trans hV0_v0.symm)
      · have haW : a - V0.length < W.length := by omega
        have hbW : b - V0.length < W.length := by omega
        simp only [vfwd, ha0, hb0, dite_false, getD_eq_getElem W _ 0 haW, getD_eq_getElem W _ 0 hbW]
        have hnotG0 : ¬ G0.adj a b := fun h => ha0 (adj_lt h).1
        have hv0_lt' : v0 < V0.length := hv0
        have ha_ne : a ≠ v0 := by omega
        have hb_ne : b ≠ v0 := by omega
        simp only [hnotG0, ha_ne, hb_ne, false_and, or_self, false_iff]
        intro hG
        have heq := hW_only_u _ (List.getElem_mem haW) _ hG
        exact hW_not_cyc _ (List.getElem_mem hbW) (heq ▸ List.getElem_mem hidx)
  -- `G0.deg v0 = 2`, and every vertex `x ≠ v0` in `G0` has `G0.deg x = G.deg (V0[x])`!
  have hdeg_G0_other : ∀ k (hk : k < V0.length), k ≠ v0 → G0.deg k = G.deg (V0[k]'hk) := fun k hk hne =>
    inducedSubgraph_deg_eq_of_closed hk (fun z hz => (hV0_iff z).mpr ⟨(adj_lt hz).2, fun hzw =>
      hne (nodup_getElem_inj hV0_nd hk hv0 ((hW_only_u z hzw _ (adj_symm hz)).trans hV0_v0.symm))⟩)
  have hdeg_v0 : G0.deg v0 = 2 := by
    let vNext := cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    let vPrev := cyc[(idx + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    have hvN_V0 : vNext ∈ V0 := (hV0_iff vNext).mpr ⟨hairy_cyc_lt hh _ (List.getElem_mem _), fun hw => hW_not_cyc _ hw (List.getElem_mem _)⟩
    have hvP_V0 : vPrev ∈ V0 := (hV0_iff vPrev).mpr ⟨hairy_cyc_lt hh _ (List.getElem_mem _), fun hw => hW_not_cyc _ hw (List.getElem_mem _)⟩
    rcases List.getElem_of_mem hvN_V0 with ⟨iN, hiN, hgN⟩
    rcases List.getElem_of_mem hvP_V0 with ⟨iP, hiP, hgP⟩
    have hiNP : iN ≠ iP := fun e => hneNP (by dsimp only [vNext, vPrev] at hgN hgP; subst e; exact hgN.symm.trans hgP)
    rw [deg_eq_neighbors_length]
    have hiff : ∀ k, k ∈ G0.neighbors v0 ↔ k ∈ [iN, iP] := by
      intro k; simp only [mem_neighbors_iff, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h0
        have hk : k < V0.length := (adj_lt h0).2
        have hG := (inducedSubgraph_adj hv0 hk).mp h0; rw [hV0_v0] at hG
        rcases hclass _ hG with h1 | h2 | ⟨_, hd1⟩
        · left; exact nodup_getElem_inj hV0_nd hk hiN (h1.trans hgN.symm)
        · right; exact nodup_getElem_inj hV0_nd hk hiP (h2.trans hgP.symm)
        · exact (((hV0_iff _).mp (List.getElem_mem hk)).2 ((hW_iff _).mpr ⟨hG, hd1⟩)).elim
      · rintro (rfl | rfl)
        · exact (inducedSubgraph_adj hv0 hiN).mpr (by rw [hV0_v0, hgN]; exact hadjN)
        · exact (inducedSubgraph_adj hv0 hiP).mpr (by rw [hV0_v0, hgP]; exact hadjP)
    have := nodup_length_eq (neighbors_nodup G0 v0) (by simp [hiNP]) hiff
    simpa using this
  -- Build `S0 := (S.erase u).map (findPosAux V0 0)`!
  let S0 := (S.erase u).map (findPosAux V0 0)
  have hS_V0 : ∀ s ∈ S, s ∈ V0 := fun s hs =>
    (hV0_iff s).mpr ⟨(hS.2 s hs).1, fun hw => by have := (hS.2 s hs).2.1; have := ((hW_iff s).mp hw).2; omega⟩
  have hS0_nd : S0.Nodup := by
    have her_nd : (S.erase u).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.erase u).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r' ih =>
          intro hL; rw [List.nodup_cons] at hL
          by_cases ha : a = u
          · subst ha; simp [hL.2]
          · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
            exact ⟨fun hm' => hL.1 ((mem_erase_iff_of_nodup r' u a hL.2).mp hm').1, ih hL.2⟩
      exact haux S hS.1
    have haux : ∀ L : List Nat, L.Nodup → (∀ s ∈ L, s ∈ V0) → (L.map (findPosAux V0 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r' ih =>
        intro hL hsub; rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        rcases List.getElem_of_mem (hsub a (List.mem_cons_self ..)) with ⟨ia, hia, hga⟩
        rcases List.getElem_of_mem (hsub b (List.mem_cons_of_mem _ hb)) with ⟨ib, hib, hgb⟩
        rw [← hga, ← hgb] at hba
        have h1 := findPosAux_get hV0_nd 0 ia hia; have h2 := findPosAux_get hV0_nd 0 ib hib
        have : b = a := by rw [← hgb, ← hga]; congr 1; omega
        exact hL.1 (this ▸ hb)
    exact haux _ her_nd (fun s hs => hS_V0 s ((mem_erase_iff_of_nodup S u s hS.1).mp hs).1)
  have hS0_len : S0.length + 1 = S.length := by
    simp only [S0, List.length_map]; exact erase_length_of_mem S u hu_S
  have hS0_spec : ∀ s0 ∈ S0, s0 < G0.n ∧ s0 ≠ v0 ∧ 2 ≤ G0.deg s0 ∧ ∃ w < G0.n, G0.adj s0 w ∧ G0.deg w = 1 := by
    intro s0 hs0
    rcases List.mem_map.mp hs0 with ⟨s, hser, rfl⟩
    rcases (mem_erase_iff_of_nodup S u s hS.1).mp hser with ⟨hsS, hsu⟩
    rcases List.getElem_of_mem (hS_V0 s hsS) with ⟨ks, hks, hgks⟩
    have hfp : findPosAux V0 0 s = ks := by rw [← hgks]; simpa using findPosAux_get hV0_nd 0 ks hks
    rw [hfp]
    have hks_ne : ks ≠ v0 := fun e => hsu (by subst e; exact hgks.symm.trans hV0_v0)
    rcases hS.2 s hsS with ⟨_, hs_deg, w, hw_lt, hsw, hw_deg⟩
    have hw_V0 : w ∈ V0 := (hV0_iff w).mpr ⟨hw_lt, fun hwW => hsu (hW_only_u w hwW s (adj_symm hsw))⟩
    rcases List.getElem_of_mem hw_V0 with ⟨kw, hkw, hgkw⟩
    have hkw_ne : kw ≠ v0 := fun e => by
      have : w = u := by subst e; exact hgkw.symm.trans hV0_v0
      subst this; omega
    refine ⟨hks, hks_ne, by rw [hdeg_G0_other ks hks hks_ne, hgks]; exact hs_deg,
            kw, hkw, (inducedSubgraph_adj hks hkw).mpr (by rw [hgks, hgkw]; exact hsw),
            by rw [hdeg_G0_other kw hkw hkw_ne, hgkw]; exact hw_deg⟩
  have hiso_vfwd : ∀ k, hiso.vfwd k = vfwd k := fun _ => rfl
  have hS_iff : ∀ s, s ∈ S ↔ (s = u ∨ ∃ s0 ∈ S0, hiso.vfwd s0 = s) := by
    intro s; constructor
    · intro hs
      by_cases hsu : s = u
      · exact Or.inl hsu
      · right
        have hs0 : findPosAux V0 0 s ∈ S0 := List.mem_map.mpr ⟨s, (mem_erase_iff_of_nodup S u s hS.1).mpr ⟨hs, hsu⟩, rfl⟩
        rcases List.getElem_of_mem (hS_V0 s hs) with ⟨ks, hks, hgks⟩
        have hfp : findPosAux V0 0 s = ks := by rw [← hgks]; simpa using findPosAux_get hV0_nd 0 ks hks
        exact ⟨findPosAux V0 0 s, hs0, by rw [hiso_vfwd, hfp]; simp [vfwd, hks, hgks]⟩
    · rintro (rfl | ⟨s0, hs0, rfl⟩)
      · exact hu_S
      · rcases List.mem_map.mp hs0 with ⟨s, hser, rfl⟩
        have hsS := ((mem_erase_iff_of_nodup S u s hS.1).mp hser).1
        rcases List.getElem_of_mem (hS_V0 s hsS) with ⟨ks, hks, hgks⟩
        have hfp : findPosAux V0 0 s = ks := by rw [← hgks]; simpa using findPosAux_get hV0_nd 0 ks hks
        have heq : hiso.vfwd (findPosAux V0 0 s) = s := by rw [hiso_vfwd, hfp]; simp [vfwd, hks, hgks]
        rw [heq]; exact hsS
  -- Pseudoforest & `cycleCount` facts:
  -- Note `attachLeaves G0 v0 hv0 r ≅ G`! Removing leaves one by one preserves `IsPseudoforest` and `cycleCount`!
  have hiso_inv : GraphIso G (attachLeaves G0 v0 hv0 r) :=
    { vn := hiso.vn.symm, en := hiso.en.symm
      vfwd := hiso.vbwd, vbwd := hiso.vfwd, efwd := hiso.ebwd, ebwd := hiso.efwd
      vfwd_lt := hiso.vbwd_lt, vbwd_lt := hiso.vfwd_lt
      v_left := hiso.v_right, v_right := hiso.v_left
      efwd_lt := hiso.ebwd_lt, ebwd_lt := hiso.efwd_lt
      e_left := hiso.e_right, e_right := hiso.e_left
      inc_iff := fun j hj v hv => by
        have h := hiso.inc_iff (hiso.ebwd j) (hiso.ebwd_lt j hj) (hiso.vbwd v) (hiso.vbwd_lt v hv)
        have heq_j : G.edges[hiso.efwd (hiso.ebwd j)]'(hiso.efwd_lt _ (hiso.ebwd_lt j hj)) = G.edges[j]'hj := by
          congr 1; exact hiso.e_right j hj
        rw [heq_j, hiso.v_right v hv] at h; exact h.symm }
  have hp_ALr : IsPseudoforest (attachLeaves G0 v0 hv0 r) := isPseudoforest_of_graphIso hiso_inv hp
  -- Peel `m` leaves from `attachLeaves G0 v0 hv0 (k + 1)` preserves `IsPseudoforest` and `cycleCount`!
  have hpeel_one : ∀ k, (IsPseudoforest (attachLeaves G0 v0 hv0 (k + 1)) → IsPseudoforest (attachLeaves G0 v0 hv0 k)) ∧
      cycleCount (attachLeaves G0 v0 hv0 (k + 1)) = cycleCount (attachLeaves G0 v0 hv0 k) := by
    intro k
    let H1 := attachLeaves G0 v0 hv0 (k + 1)
    let H0 := attachLeaves G0 v0 hv0 k
    have hlast : G0.n + k < H1.n := by simp [H1, attachLeaves]
    have hdeg1 : H1.deg (G0.n + k) = 1 := by
      unfold FinGraph.deg
      have hiff : ∀ j, j ∈ incidentEdgeIdxs H1.edges (G0.n + k) ↔ j ∈ [G0.edges.length + k] := by
        intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
        constructor
        · rintro ⟨hj, hinc⟩
          have hlen : H1.edges.length = G0.edges.length + (k + 1) := by simp [H1, attachLeaves]
          by_cases hlt : j < G0.edges.length
          · have heq : H1.edges[j]'hj = G0.edges[j]'hlt := by simp [H1, attachLeaves, List.getElem_append_left hlt]
            rw [heq] at hinc; have := G0.wf_lt _ (List.getElem_mem hlt)
            simp [edgeIncident, show (G0.edges[j]'hlt).1 ≠ G0.n + k by omega, show (G0.edges[j]'hlt).2 ≠ G0.n + k by omega] at hinc
          · have heq : H1.edges[j]'hj = (v0, G0.n + (j - G0.edges.length)) := by
              simp only [H1, attachLeaves, List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_map, List.getElem_range]
            rw [heq] at hinc; simp only [edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
            rcases hinc with h1 | h2 <;> omega
        · rintro rfl; refine ⟨by simp [H1, attachLeaves], ?_⟩
          have heq : H1.edges[G0.edges.length + k]'(by simp [H1, attachLeaves]) = (v0, G0.n + k) := by simp [H1, attachLeaves]
          rw [heq]; simp [edgeIncident]
      have := nodup_length_eq (incidentEdgeIdxs_nodup H1.edges (G0.n + k)) (by simp) hiff
      simpa using this
    have hdel : H1.deleteVertex (G0.n + k) hlast = H0 := attachLeaves_peel_last G0 v0 hv0 k
    have hcc := deleteVertex_of_deg_one_cycleCount hlast hdeg1
    rw [hdel] at hcc
    exact ⟨fun hp1 => by have h' := isPseudoforest_deleteVertex hp1 hlast; rw [hdel] at h'; exact h', hcc.symm⟩
  have hpeel_many : ∀ k m, (IsPseudoforest (attachLeaves G0 v0 hv0 (k + m)) → IsPseudoforest (attachLeaves G0 v0 hv0 k)) ∧
      cycleCount (attachLeaves G0 v0 hv0 (k + m)) = cycleCount (attachLeaves G0 v0 hv0 k) := by
    intro k m; induction m with
    | zero => exact ⟨id, rfl⟩
    | succ m' ih =>
      have h1 := hpeel_one (k + m')
      exact ⟨fun hp' => ih.1 (h1.1 hp'), h1.2.trans ih.2⟩
  -- Also `cycleCount` is invariant under `GraphIso`!
  have hcc_iso : cycleCount (attachLeaves G0 v0 hv0 r) = cycleCount G := by
    -- Actually prove `numComponents` is invariant under `GraphIso` directly? Even easier: `cycleCount` for `attachLeaves G0 v0 hv0 r` vs `G`!
    -- Wait: `hiso : GraphIso (attachLeaves G0 v0 hv0 r) G` preserves `n`, `edges.length`, and `numComponents`!
    have hnc_iso : ∀ (A B : FinGraph) (f : GraphIso A B), numComponents A = numComponents B := by
      intro A B f
      have hadj : ∀ a b, a < A.n → b < A.n → (A.adj a b ↔ B.adj (f.vfwd a) (f.vfwd b)) := by
        intro a b ha hb; constructor
        · intro h; rcases adj_iff_exists_edge.mp h with ⟨j, hj, he⟩
          have hm' := graphIso_edge_map f j hj; dsimp only at hm'
          refine adj_iff_exists_edge.mpr ⟨f.efwd j, f.efwd_lt j hj, ?_⟩
          rcases he with h' | h' <;> rw [h'] at hm'; exact hm'; exact Or.symm hm'
        · intro h; rcases adj_iff_exists_edge.mp h with ⟨j2, hj2, he⟩
          let j1 := f.ebwd j2; have hj1 := f.ebwd_lt j2 hj2
          have hm' := graphIso_edge_map f j1 hj1; dsimp only at hm'
          have heq_j2 : B.edges[f.efwd j1]'(f.efwd_lt j1 hj1) = B.edges[j2]'hj2 := by congr 1; exact f.e_right j2 hj2
          rw [heq_j2] at hm'
          have hvinj : ∀ x y, x < A.n → y < A.n → f.vfwd x = f.vfwd y → x = y := fun x y hx hy h' => by
            have := congrArg f.vbwd h'; rw [f.v_left x hx, f.v_left y hy] at this; exact this
          have hwf1 := A.wf_lt _ (List.getElem_mem hj1)
          refine adj_iff_exists_edge.mpr ⟨j1, hj1, ?_⟩
          rcases he with h1 | h1 <;> rcases hm' with h2 | h2 <;> rw [h1] at h2
          · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.snd h2).symm)
          · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.fst h2).symm)
          · right; exact Prod.ext (hvinj _ _ hwf1.1 hb (congrArg Prod.fst h2).symm) (hvinj _ _ hwf1.2.1 ha (congrArg Prod.snd h2).symm)
          · left; exact Prod.ext (hvinj _ _ hwf1.1 ha (congrArg Prod.snd h2).symm) (hvinj _ _ hwf1.2.1 hb (congrArg Prod.fst h2).symm)
      have hreach : ∀ a b, a < A.n → b < A.n → (Reachable A a b ↔ Reachable B (f.vfwd a) (f.vfwd b)) := by
        intro a b ha hb; constructor
        · rintro ⟨_, _, p, hw, hltp, hhp, hlp⟩
          refine ⟨f.vfwd_lt a ha, f.vfwd_lt b hb, p.map f.vfwd, ?_, ?_, ?_, ?_⟩
          · have haux : ∀ q, IsWalk A q → (∀ x ∈ q, x < A.n) → IsWalk B (q.map f.vfwd) := by
              intro q; induction q with
              | nil => intro _ _; trivial
              | cons x r' ih => intro hwq hltq; cases r' with | nil => trivial | cons y t =>
                exact ⟨(hadj x y (hltq x (List.mem_cons_self ..)) (hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).mp hwq.1,
                       ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
            exact haux p hw hltp
          · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact f.vfwd_lt k (hltp k hk)
          · cases p with | nil => simp at hhp | cons x _ => simp at hhp ⊢; exact congrArg f.vfwd hhp
          · rw [List.getLast?_map, hlp]; rfl
        · rintro ⟨_, _, p, hw, hltp, hhp, hlp⟩
          refine ⟨ha, hb, p.map f.vbwd, ?_, ?_, ?_, ?_⟩
          · have haux : ∀ q, IsWalk B q → (∀ x ∈ q, x < B.n) → IsWalk A (q.map f.vbwd) := by
              intro q; induction q with
              | nil => intro _ _; trivial
              | cons x r' ih => intro hwq hltq; cases r' with | nil => trivial | cons y t =>
                have hx := hltq x (List.mem_cons_self ..); have hy := hltq y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                refine ⟨(hadj _ _ (f.vbwd_lt x hx) (f.vbwd_lt y hy)).mpr ?_,
                        ih hwq.2 (fun z hz => hltq z (List.mem_cons_of_mem _ hz))⟩
                rw [f.v_right x hx, f.v_right y hy]; exact hwq.1
            exact haux p hw hltp
          · intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact f.vbwd_lt k (hltp k hk)
          · cases p with | nil => simp at hhp | cons x _ => simp at hhp ⊢; subst hhp; exact f.v_left a ha
          · rw [List.getLast?_map, hlp]; simp [f.v_left b hb]
      -- Bijection between min-reps of `A` and min-reps of `B`: map each min-rep `a` of `A` to `min(compVerts B (f.vfwd a))`!
      have hmin_rep : ∀ (H : FinGraph) (u : Nat), u < H.n →
          ∃ m < H.n, Reachable H u m ∧ (∀ v < m, ¬ Reachable H m v) := by
        intro H u hu
        rcases nat_exists_min (P := fun v => Reachable H u v) ⟨u, reachable_refl hu⟩ with ⟨m, hum, hmin⟩
        exact ⟨m, hum.2.1, hum, fun v hvm hmv => by have := hmin v (reachable_trans hum hmv); omega⟩
      let repsA := (List.range A.n).filter (fun u => decide (∀ v < u, ¬ Reachable A u v))
      let repsB := (List.range B.n).filter (fun u => decide (∀ v < u, ¬ Reachable B u v))
      let mapRep (a : Nat) : Nat :=
        if ha : a < A.n then Classical.choose (hmin_rep B (f.vfwd a) (f.vfwd_lt a ha)) else 0
      have hmap_spec : ∀ a (ha : a < A.n), mapRep a < B.n ∧ Reachable B (f.vfwd a) (mapRep a) ∧
          (∀ v < mapRep a, ¬ Reachable B (mapRep a) v) := fun a ha => by
        simp only [mapRep, ha, dite_true]; exact Classical.choose_spec (hmin_rep B (f.vfwd a) (f.vfwd_lt a ha))
      have hmap_nd : (repsA.map mapRep).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a ∈ repsA) → (L.map mapRep).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r' ih =>
            intro hL hsub; rw [List.nodup_cons] at hL
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
            have haA := List.mem_filter.mp (hsub a (List.mem_cons_self ..))
            have hbA := List.mem_filter.mp (hsub b (List.mem_cons_of_mem _ hb))
            have ha_lt := List.mem_range.mp haA.1; have hb_lt := List.mem_range.mp hbA.1
            have hrB : Reachable B (f.vfwd a) (f.vfwd b) :=
              reachable_trans (hmap_spec a ha_lt).2.1 (hba ▸ reachable_symm (hmap_spec b hb_lt).2.1)
            have hrA := (hreach a b ha_lt hb_lt).mpr hrB
            have h1 := decide_eq_true_eq.mp haA.2; have h2 := decide_eq_true_eq.mp hbA.2
            have hab_eq : b = a := by
              by_cases hlt : b < a
              · exact (h1 b hlt hrA).elim
              · by_cases hgt : a < b
                · exact (h2 a hgt (reachable_symm hrA)).elim
                · omega
            exact hL.1 (hab_eq ▸ hb)
        exact haux repsA (nodup_filter _ List.nodup_range) (fun _ h => h)
      have hiff : ∀ b, b ∈ repsA.map mapRep ↔ b ∈ repsB := by
        intro b; rw [List.mem_map]
        constructor
        · rintro ⟨a, haA, rfl⟩
          have ha_lt := List.mem_range.mp (List.mem_filter.mp haA).1
          have hsp := hmap_spec a ha_lt
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hsp.1, decide_eq_true hsp.2.2⟩
        · intro hbB
          rcases List.mem_filter.mp hbB with ⟨hbR, hbmin⟩
          have hb_lt := List.mem_range.mp hbR
          have hbmin' := decide_eq_true_eq.mp hbmin
          rcases hmin_rep A (f.vbwd b) (f.vbwd_lt b hb_lt) with ⟨a, ha_lt, hra, hamin⟩
          refine ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, decide_eq_true hamin⟩, ?_⟩
          have hsp := hmap_spec a ha_lt
          have hrb : Reachable B b (mapRep a) := by
            have h1 := (hreach (f.vbwd b) a (f.vbwd_lt b hb_lt) ha_lt).mp hra
            rw [f.v_right b hb_lt] at h1
            exact reachable_trans h1 hsp.2.1
          by_cases hlt : mapRep a < b
          · exact (hbmin' _ hlt hrb).elim
          · by_cases hgt : b < mapRep a
            · exact (hsp.2.2 b hgt (reachable_symm hrb)).elim
            · omega
      have hlen := nodup_length_eq hmap_nd (nodup_filter _ List.nodup_range) hiff
      simpa [numComponents, repsA, repsB, List.length_map] using hlen
    unfold cycleCount; rw [hiso.vn, hiso.en, hnc_iso _ _ hiso]
  have hp_AL1 : IsPseudoforest (attachLeaves G0 v0 hv0 1) := by
    have h1 := (hpeel_many 1 (r - 1)).1
    have hr_eq : 1 + (r - 1) = r := by omega
    rw [hr_eq] at h1; exact h1 hp_ALr
  have hcc_AL1 : cycleCount (attachLeaves G0 v0 hv0 1) = cycleCount G := by
    have h1 := (hpeel_many 1 (r - 1)).2
    have hr_eq : 1 + (r - 1) = r := by omega
    rw [hr_eq] at h1; exact h1.symm.trans hcc_iso
  have hp_G0 : IsPseudoforest G0 := by
    have h1 := (hpeel_many 0 r).1; rw [Nat.zero_add, attachLeaves_zero] at h1; exact h1 hp_ALr
  have hcc_G0 : cycleCount G0 = cycleCount G := by
    have h1 := (hpeel_many 0 r).2; rw [Nat.zero_add, attachLeaves_zero] at h1; exact h1.symm.trans hcc_iso
  -- `v0` lies on a cycle of `G0` (since `cyc` sits inside `V0`!), so `cycleCount (G0.deleteVertex v0 hv0) + 1 ≤ cycleCount G0 = cycleCount G`!
  have hcc_del : cycleCount (G0.deleteVertex v0 hv0) + 1 ≤ cycleCount G := by
    let vNext := cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    have hcyc_V0 : ∀ v ∈ cyc, v ∈ V0 := fun v hv => (hV0_iff v).mpr ⟨hairy_cyc_lt hh v hv, fun hw => hW_not_cyc v hw hv⟩
    rcases List.getElem_of_mem (hcyc_V0 vNext (List.getElem_mem _)) with ⟨iN, hiN, hgN⟩
    have hadj0 : G0.adj v0 iN := (inducedSubgraph_adj hv0 hiN).mpr (by rw [hV0_v0, hgN]; exact hadjN)
    rcases adj_iff_exists_edge.mp hadj0 with ⟨j0, hj0, he0⟩
    have hinc0 : edgeIncident (G0.edges[j0]'hj0) v0 = true := by rcases he0 with h' | h' <;> simp [edgeIncident, h']
    -- Walk in `G0.deleteEdge j0` along `cycRot cyc ((idx + 1) % m)` mapped into `V0`!
    let R0 := (cycRot cyc ((idx + 1) % cyc.length)).map (findPosAux V0 0)
    have hrot := isHairyCycle_rot hh ((idx + 1) % cyc.length)
    have hR0_len : R0.length = cyc.length := by simp [R0, cycRot_length]
    have hR0_lt : ∀ k ∈ R0, k < G0.n := fun k hk => by
      rcases List.mem_map.mp hk with ⟨v, hv, rfl⟩
      rcases List.getElem_of_mem (hcyc_V0 v ((cycRot_mem_iff (by omega) _ v).mp hv)) with ⟨kv, hkv, hgkv⟩
      rw [← hgkv]; change findPosAux V0 0 (V0[kv]'hkv) < V0.length
      rw [findPosAux_get hV0_nd 0 kv hkv]; omega
    have hR0_nd : R0.Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ∈ V0) → (L.map (findPosAux V0 0)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r' ih =>
          intro hL hsub; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
          rcases List.getElem_of_mem (hsub a (List.mem_cons_self ..)) with ⟨ia, hia, hga⟩
          rcases List.getElem_of_mem (hsub b (List.mem_cons_of_mem _ hb)) with ⟨ib, hib, hgb⟩
          rw [← hga, ← hgb] at hba
          have h1 := findPosAux_get hV0_nd 0 ia hia; have h2 := findPosAux_get hV0_nd 0 ib hib
          have : b = a := by rw [← hgb, ← hga]; congr 1; omega
          exact hL.1 (this ▸ hb)
      exact haux _ hrot.2.1 (fun v hv => hcyc_V0 v ((cycRot_mem_iff (by omega) _ v).mp hv))
    have hR0_0 : R0[0]'(by omega) = iN := by
      simp only [R0, List.getElem_map]
      have h1 : (cycRot cyc ((idx + 1) % cyc.length))[0]'(by rw [cycRot_length]; omega) = vNext := by
        rw [cycRot_getElem (by omega) (by omega)]; congr 1; simp
      rw [h1, ← hgN]; simpa using findPosAux_get hV0_nd 0 iN hiN
    have hR0_last : R0[R0.length - 1]'(by omega) = v0 := by
      simp only [R0, List.getElem_map]
      have h1 : (cycRot cyc ((idx + 1) % cyc.length))[R0.length - 1]'(by rw [cycRot_length]; omega) = u := by
        rw [cycRot_getElem (by omega) (by omega)]; congr 1
        rw [hR0_len, mod_add_mod_left,
            show idx + 1 + (cyc.length - 1) = idx + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
      rw [h1]
    have hwalk0 : IsWalk (G0.deleteEdge j0) R0 := by
      have hfrom : ∀ q : List Nat, (∀ k (hk : k + 1 < q.length), (G0.deleteEdge j0).adj (q[k]'(by omega)) (q[k + 1]'hk)) →
          IsWalk (G0.deleteEdge j0) q := by
        intro q; induction q with
        | nil => intro _; trivial
        | cons a r' ih => intro h; cases r' with | nil => trivial | cons b t =>
          exact ⟨h 0 (by simp), ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩
      apply hfrom R0; intro k hk
      have hG0k : G0.adj (R0[k]'(by omega)) (R0[k + 1]'hk) := by
        have h1 := hR0_lt _ (List.getElem_mem (by omega : k < R0.length))
        have h2 := hR0_lt _ (List.getElem_mem hk)
        apply (inducedSubgraph_adj h1 h2).mpr
        have hgetV : ∀ t (ht : t < R0.length), V0[R0[t]'ht]'(hR0_lt _ (List.getElem_mem ht)) =
            (cycRot cyc ((idx + 1) % cyc.length))[t]'(by rw [cycRot_length]; omega) := by
          intro t ht
          have hm' : (cycRot cyc ((idx + 1) % cyc.length))[t]'(by rw [cycRot_length]; omega) ∈ V0 :=
            hcyc_V0 _ ((cycRot_mem_iff (by omega) _ _).mp (List.getElem_mem _))
          rcases List.getElem_of_mem hm' with ⟨kv, hkv, hgkv⟩
          have hfp : R0[t]'ht = kv := by
            simp only [R0, List.getElem_map]; rw [← hgkv]; simpa using findPosAux_get hV0_nd 0 kv hkv
          simp only [hfp, hgkv]
        rw [hgetV k (by omega), hgetV (k + 1) hk]
        have hadj := hrot.2.2.2.1 k (by rw [cycRot_length]; omega)
        have hmod : (k + 1) % (cycRot cyc ((idx + 1) % cyc.length)).length = k + 1 :=
          Nat.mod_eq_of_lt (by rw [cycRot_length]; omega)
        have heq : (cycRot cyc ((idx + 1) % cyc.length))[(k + 1) % (cycRot cyc ((idx + 1) % cyc.length)).length]'(Nat.mod_lt _ (by rw [cycRot_length]; omega)) =
                   (cycRot cyc ((idx + 1) % cyc.length))[k + 1]'(by rw [cycRot_length]; omega) := by simp only [hmod]
        rw [heq] at hadj; exact hadj
      apply (deleteEdge_adj_iff hj0 _ _).mpr; refine ⟨hG0k, ?_, ?_⟩
      · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
        · have h1 := nodup_getElem_inj hR0_nd (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hR0_last.symm)
          have h2 := nodup_getElem_inj hR0_nd hk (by omega) ((congrArg Prod.snd hEq).symm.trans hR0_0.symm); omega
        · have h1 := nodup_getElem_inj hR0_nd (by omega) (by omega) ((congrArg Prod.fst hEq).symm.trans hR0_0.symm)
          have h2 := nodup_getElem_inj hR0_nd hk (by omega) ((congrArg Prod.snd hEq).symm.trans hR0_last.symm); omega
      · intro hEq; rcases he0 with h' | h' <;> rw [h'] at hEq
        · have h1 := nodup_getElem_inj hR0_nd hk (by omega) ((congrArg Prod.fst hEq).symm.trans hR0_last.symm)
          have h2 := nodup_getElem_inj hR0_nd (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hR0_0.symm); omega
        · have h1 := nodup_getElem_inj hR0_nd hk (by omega) ((congrArg Prod.fst hEq).symm.trans hR0_0.symm)
          have h2 := nodup_getElem_inj hR0_nd (by omega) (by omega) ((congrArg Prod.snd hEq).symm.trans hR0_last.symm); omega
    have hreach0 : Reachable (G0.deleteEdge j0) (G0.edges[j0]'hj0).1 (G0.edges[j0]'hj0).2 := by
      have hr : Reachable (G0.deleteEdge j0) iN v0 :=
        ⟨hiN, hv0, R0, hwalk0, hR0_lt,
         by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hR0_0],
         by rw [@List.getLast?_eq_getElem? _ R0, List.getElem?_eq_getElem (by omega), hR0_last]⟩
      rcases he0 with h' | h' <;> rw [h']
      · exact reachable_symm hr
      · exact hr
    have hle := cycleCount_deleteVertex_of_on_cycle hv0 hj0 hinc0 hreach0
    omega
  -- `attachLeaves G0 v0 hv0 m` has `nu = (G0.deleteVertex v0 hv0).nu + 1` for EVERY `m ≥ 1`!
  have hnu_AL : ∀ m ≥ 1, (attachLeaves G0 v0 hv0 m).nu = (G0.deleteVertex v0 hv0).nu + 1 := by
    intro m hm1
    let Hm := attachLeaves G0 v0 hv0 m
    have hdeg_Hm : ∀ k (hk : k < m), Hm.deg (G0.n + k) = 1 := by
      intro k hk; unfold FinGraph.deg
      have hiff : ∀ j, j ∈ incidentEdgeIdxs Hm.edges (G0.n + k) ↔ j ∈ [G0.edges.length + k] := by
        intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
        constructor
        · rintro ⟨hj, hinc⟩
          have hlen : Hm.edges.length = G0.edges.length + m := by simp [Hm, attachLeaves]
          by_cases hlt : j < G0.edges.length
          · have heq : Hm.edges[j]'hj = G0.edges[j]'hlt := by simp [Hm, attachLeaves, List.getElem_append_left hlt]
            rw [heq] at hinc; have := G0.wf_lt _ (List.getElem_mem hlt)
            simp [edgeIncident, show (G0.edges[j]'hlt).1 ≠ G0.n + k by omega, show (G0.edges[j]'hlt).2 ≠ G0.n + k by omega] at hinc
          · have heq : Hm.edges[j]'hj = (v0, G0.n + (j - G0.edges.length)) := by
              simp only [Hm, attachLeaves, List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_map, List.getElem_range]
            rw [heq] at hinc; simp only [edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
            rcases hinc with h1 | h2 <;> omega
        · rintro rfl; refine ⟨by simp [Hm, attachLeaves]; omega, ?_⟩
          have heq : Hm.edges[G0.edges.length + k]'(by simp [Hm, attachLeaves]; omega) = (v0, G0.n + k) := by
            simp [Hm, attachLeaves]
          rw [heq]; simp [edgeIncident]
      have := nodup_length_eq (incidentEdgeIdxs_nodup Hm.edges (G0.n + k)) (by simp) hiff
      simpa using this
    have hv0_valid : ValidPinnedSet Hm [v0] := by
      refine ⟨by simp, fun x hx => ?_⟩
      simp at hx; subst hx
      refine ⟨by simp [Hm, attachLeaves]; omega, ?_, G0.n + 0, by simp [Hm, attachLeaves]; omega, ?_, hdeg_Hm 0 (by omega)⟩
      · have h2 : G0.deg v0 ≤ Hm.deg v0 := by
          rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
          apply nodup_length_le_of_subset (neighbors_nodup G0 v0)
          intro z hz; rw [mem_neighbors_iff] at hz ⊢
          rcases hz with h1 | h2
          · exact Or.inl (List.mem_append_left _ h1)
          · exact Or.inr (List.mem_append_left _ h2)
        omega
      · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
    have hnu1 := nu_eq_hubs_add_rem hv0_valid
    -- `V_rem(Hm, [v0])` is literally `(List.range G0.n).erase v0` (all vertices of `G0 - v0`), isomorphic to `G0.deleteVertex v0 hv0`!
    let Vrem := (List.range Hm.n).filter (fun v => ![v0].contains v && !(decide (Hm.deg v = 1) && (Hm.neighbors v).any (fun u' => [v0].contains u')))
    have hVrem_nd : Vrem.Nodup := nodup_filter _ List.nodup_range
    have hVrem_lt : ∀ v ∈ Vrem, v < Hm.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    have hVrem_iff : ∀ v, v ∈ Vrem ↔ v < G0.n ∧ v ≠ v0 := by
      intro v; simp only [Vrem, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hv, hne, hnL⟩
        have hvne : v ≠ v0 := fun e => by subst e; simp at hne
        have hvlt : v < G0.n := by
          apply Classical.byContradiction; intro hge
          have hk : v - G0.n < m := by change v < G0.n + m at hv; omega
          have hd1 : Hm.deg v = 1 := by
            have := hdeg_Hm (v - G0.n) hk; rwa [show G0.n + (v - G0.n) = v by omega] at this
          have hadj : Hm.adj v v0 := Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨v - G0.n, List.mem_range.mpr hk, by
            simp [show G0.n + (v - G0.n) = v by omega]⟩))
          have h1 : decide (Hm.deg v = 1) = true := decide_eq_true hd1
          have h2 : (Hm.neighbors v).any (fun u' => [v0].contains u') = true :=
            List.any_eq_true.mpr ⟨v0, (mem_neighbors_iff Hm v v0).mpr hadj, by simp⟩
          rw [h1, h2] at hnL; cases hnL
        exact ⟨hvlt, hvne⟩
      · rintro ⟨hv, hvne⟩
        refine ⟨by change v < G0.n + m; omega, by simp [hvne], ?_⟩
        -- Could `v < G0.n, v ≠ v0` have `Hm.deg v = 1 ∧ Hm.adj v v0`?
        -- In `G0`, the ONLY neighbors of `v0` are `vNext` and `vPrev` on `cyc`, which have `G0.deg ≥ 2`!
        cases hc : (decide (Hm.deg v = 1) && (Hm.neighbors v).any (fun u' => [v0].contains u'))
        · rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem, List.mem_singleton] at hc
          rcases hc with ⟨hd1, _, hnb, rfl⟩
          have hadjHm := (mem_neighbors_iff Hm v v0).mp hnb
          have hadjG0 : G0.adj v v0 := by
            rcases hadjHm with h1 | h2
            · rcases List.mem_append.mp h1 with h | h; exact Or.inl h
              rcases List.mem_map.mp h with ⟨k, _, hp⟩; have := congrArg Prod.snd hp; omega
            · rcases List.mem_append.mp h2 with h | h; exact Or.inr h
              rcases List.mem_map.mp h with ⟨k, _, hp⟩; have := congrArg Prod.snd hp; omega
          have hG0_adjG := (inducedSubgraph_adj hv hv0).mp hadjG0
          rw [hV0_v0] at hG0_adjG
          have hdeg_ge2 : 2 ≤ G0.deg v := by
            rw [hdeg_G0_other v hv hvne]
            rcases hclass _ (adj_symm hG0_adjG) with h1 | h2 | ⟨_, hd⟩
            · rw [h1]; exact (hairy_cyc_neighbors hh (Nat.mod_lt _ (by omega))).2.2.2.1
            · rw [h2]; exact (hairy_cyc_neighbors hh (Nat.mod_lt _ (by omega))).2.2.2.1
            · exact (((hV0_iff _).mp (List.getElem_mem hv)).2 ((hW_iff _).mpr ⟨adj_symm hG0_adjG, hd⟩)).elim
          have hle : G0.deg v ≤ Hm.deg v := by
            rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
            apply nodup_length_le_of_subset (neighbors_nodup G0 v)
            intro z hz; rw [mem_neighbors_iff] at hz ⊢
            rcases hz with h1 | h2; exact Or.inl (List.mem_append_left _ h1); exact Or.inr (List.mem_append_left _ h2)
          omega
    have hVrem_eq : Vrem = (List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0) := by
      have hlen : Vrem.length = G0.n - 1 := by
        have hiff : ∀ v, v ∈ Vrem ↔ v ∈ (List.range G0.n).erase v0 := fun v => by
          rw [hVrem_iff, mem_erase_iff_of_nodup _ v0 v List.nodup_range, List.mem_range]
        have := nodup_length_eq hVrem_nd (by
          have haux : ∀ L : List Nat, L.Nodup → (L.erase v0).Nodup := by
            intro L; induction L with | nil => intro _; exact List.nodup_nil | cons a r' ih =>
              intro hL; rw [List.nodup_cons] at hL; by_cases h : a = v0
              · subst h; simp [hL.2]
              · simp only [List.erase, beq_false_of_ne h, List.nodup_cons]
                exact ⟨fun hm' => hL.1 ((mem_erase_iff_of_nodup r' v0 a hL.2).mp hm').1, ih hL.2⟩
          exact haux _ List.nodup_range) hiff
        have her := erase_length_of_mem (List.range G0.n) v0 (List.mem_range.mpr hv0)
        rw [List.length_range] at her; omega
      apply List.ext_getElem
      · simp [FinGraph.deleteVertex, hlen]
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range]
        have hsm := filter_range_strictMono (fun v => ![v0].contains v && !(decide (Hm.deg v = 1) && (Hm.neighbors v).any (fun u' => [v0].contains u'))) Hm.n
        -- Both lists are strictly increasing with the EXACT same membership!
        have hmem_map : ∀ v, v ∈ (List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0) ↔ v ∈ Vrem := by
          intro v; rw [List.mem_map, hVrem_iff]; constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨shiftUpVert_lt (List.mem_range.mp hj), shiftUpVert_ne v0 j⟩
          · rintro ⟨hv, hvne⟩; exact ⟨shiftDownVert v0 v, List.mem_range.mpr (shiftDownVert_lt hv0 hv hvne), shiftUpVert_shiftDownVert hvne⟩
        have hsm_map : ∀ i j (hi : i < ((List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0)).length)
            (hj : j < ((List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0)).length), i < j →
            ((List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0))[i]'hi <
            ((List.range (G0.deleteVertex v0 hv0).n).map (shiftUpVert v0))[j]'hj := by
          intro i j hi hj hij; simp only [List.getElem_map, List.getElem_range]
          unfold shiftUpVert; split <;> split <;> omega
        -- Two strictly increasing lists with identical membership are elementwise equal!
        have hstrict_eq : ∀ (A B : List Nat),
            (∀ i j (hi : i < A.length) (hj : j < A.length), i < j → A[i]'hi < A[j]'hj) →
            (∀ i j (hi : i < B.length) (hj : j < B.length), i < j → B[i]'hi < B[j]'hj) →
            (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
          intro A; induction A with
          | nil =>
            intro B _ _ hiff; cases B with
            | nil => rfl
            | cons b _ => have := (hiff b).mpr (List.mem_cons_self ..); simp at this
          | cons a rA ihA =>
            intro B hsmA hsmB hiff; cases B with
            | nil => have := (hiff a).mp (List.mem_cons_self ..); simp at this
            | cons b rB =>
              have ha_lt : ∀ x ∈ rA, a < x := fun x hx => by
                rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
                have := hsmA 0 (j + 1) (by simp) (by simp; omega) (by omega); simpa using this
              have hb_lt : ∀ x ∈ rB, b < x := fun x hx => by
                rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
                have := hsmB 0 (j + 1) (by simp) (by simp; omega) (by omega); simpa using this
              have hab : a = b := by
                have haB := (hiff a).mp (List.mem_cons_self ..)
                have hbA := (hiff b).mpr (List.mem_cons_self ..)
                rw [List.mem_cons] at haB hbA
                rcases haB with rfl | h1
                · rfl
                · rcases hbA with rfl | h2
                  · rfl
                  · have := hb_lt a h1; have := ha_lt b h2; omega
              subst hab; congr 1
              apply ihA rB
              · intro i j hi hj hij
                have h := hsmA (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
                simpa [List.getElem_cons_succ] using h
              · intro i j hi hj hij
                have h := hsmB (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
                simpa [List.getElem_cons_succ] using h
              · intro x; constructor
                · intro hx; have h := (hiff x).mp (List.mem_cons_of_mem _ hx); rw [List.mem_cons] at h
                  rcases h with rfl | h'; have := ha_lt x hx; omega; exact h'
                · intro hx; have h := (hiff x).mpr (List.mem_cons_of_mem _ hx); rw [List.mem_cons] at h
                  rcases h with rfl | h'; have := hb_lt x hx; omega; exact h'
        have heq_list := hstrict_eq Vrem _ hsm hsm_map (fun x => (hmem_map x).symm)
        simp only [heq_list, List.getElem_map, List.getElem_range]
    have hnu_iso : (G0.deleteVertex v0 hv0).nu = (Hm.inducedSubgraph Vrem hVrem_nd hVrem_lt).nu := by
      have hisoD : GraphIso (G0.deleteVertex v0 hv0) (Hm.inducedSubgraph Vrem hVrem_nd hVrem_lt) := by
        refine graphIso_of_vertBij ?_ id id ?_ ?_ ?_ ?_ ?_
        · change (G0.deleteVertex v0 hv0).n = Vrem.length; rw [hVrem_eq]; simp
        · intro i hi; change i < Vrem.length; rw [hVrem_eq]; simpa using hi
        · intro i hi; change i < Vrem.length at hi; rw [hVrem_eq] at hi; simpa using hi
        · intro _ _; rfl
        · intro _ _; rfl
        · intro a b ha hb
          have ha' : a < Vrem.length := by rw [hVrem_eq]; simpa using ha
          have hb' : b < Vrem.length := by rw [hVrem_eq]; simpa using hb
          have hga : Vrem[a]'ha' = shiftUpVert v0 a := by simp [hVrem_eq]
          have hgb : Vrem[b]'hb' = shiftUpVert v0 b := by simp [hVrem_eq]
          change (G0.deleteVertex v0 hv0).adj a b ↔ (Hm.inducedSubgraph Vrem hVrem_nd hVrem_lt).adj a b
          rw [deleteVertex_adj_iff hv0, inducedSubgraph_adj ha' hb', hga, hgb]
          have ha_lt : shiftUpVert v0 a < G0.n := shiftUpVert_lt ha
          have hb_lt : shiftUpVert v0 b < G0.n := shiftUpVert_lt hb
          have hadj_iff : G0.adj (shiftUpVert v0 a) (shiftUpVert v0 b) ↔ Hm.adj (shiftUpVert v0 a) (shiftUpVert v0 b) := by
            constructor
            · rintro (h | h); exact Or.inl (List.mem_append_left _ h); exact Or.inr (List.mem_append_left _ h)
            · rintro (h | h)
              · rcases List.mem_append.mp h with h1 | h1; exact Or.inl h1
                rcases List.mem_map.mp h1 with ⟨k, _, hp⟩; have := congrArg Prod.snd hp; omega
              · rcases List.mem_append.mp h with h1 | h1; exact Or.inr h1
                rcases List.mem_map.mp h1 with ⟨k, _, hp⟩; have := congrArg Prod.snd hp; omega
          exact ⟨fun h => hadj_iff.mp h.2.2, fun h => ⟨ha, hb, hadj_iff.mpr h⟩⟩
      exact nu_eq_of_graphIso hisoD
    change Hm.nu = 1 + (Hm.inducedSubgraph Vrem hVrem_nd hVrem_lt).nu at hnu1
    change Hm.nu = (G0.deleteVertex v0 hv0).nu + 1
    omega
  -- Verify `ValidPinnedSet (attachLeaves G0 v0 hv0 1) S0` and `(v0 :: S0)`!
  have hdeg_AL1_other : ∀ k (hk : k < G0.n), k ≠ v0 → (attachLeaves G0 v0 hv0 1).deg k = G0.deg k := by
    intro k hk hne; unfold FinGraph.deg
    have hiff : ∀ j, j ∈ incidentEdgeIdxs (attachLeaves G0 v0 hv0 1).edges k ↔ j ∈ incidentEdgeIdxs G0.edges k := by
      intro j; rw [mem_incidentEdgeIdxs_iff, mem_incidentEdgeIdxs_iff]
      constructor
      · rintro ⟨hj, hinc⟩
        have hlen : (attachLeaves G0 v0 hv0 1).edges.length = G0.edges.length + 1 := by simp [attachLeaves]
        by_cases hlt : j < G0.edges.length
        · have heq : (attachLeaves G0 v0 hv0 1).edges[j]'hj = G0.edges[j]'hlt := by simp [attachLeaves, List.getElem_append_left hlt]
          rw [heq] at hinc; exact ⟨hlt, hinc⟩
        · have hj_eq : j = G0.edges.length := by omega
          have heq : (attachLeaves G0 v0 hv0 1).edges[j]'hj = (v0, G0.n) := by simp [attachLeaves, hj_eq]
          rw [heq] at hinc; simp [edgeIncident, hne.symm, show G0.n ≠ k by omega] at hinc
      · rintro ⟨hj, hinc⟩
        refine ⟨by simp [attachLeaves]; omega, ?_⟩
        have heq : (attachLeaves G0 v0 hv0 1).edges[j]'(by simp [attachLeaves]; omega) = G0.edges[j]'hj := by
          simp [attachLeaves, List.getElem_append_left hj]
        rw [heq]; exact hinc
    exact nodup_length_eq (incidentEdgeIdxs_nodup _ k) (incidentEdgeIdxs_nodup _ k) hiff
  have hvalid_S0 : ValidPinnedSet (attachLeaves G0 v0 hv0 1) S0 := by
    refine ⟨hS0_nd, fun s hs => ?_⟩
    rcases hS0_spec s hs with ⟨hs_lt, hs_ne, hs_deg, w, hw_lt, hsw, hw_deg⟩
    have hw_ne : w ≠ v0 := fun e => by subst e; omega
    refine ⟨by simp [attachLeaves]; omega, by rw [hdeg_AL1_other s hs_lt hs_ne]; exact hs_deg,
            w, by simp [attachLeaves]; omega, ?_, by rw [hdeg_AL1_other w hw_lt hw_ne]; exact hw_deg⟩
    rcases hsw with h1 | h2; exact Or.inl (List.mem_append_left _ h1); exact Or.inr (List.mem_append_left _ h2)
  have hvalid_v0S0 : ValidPinnedSet (attachLeaves G0 v0 hv0 1) (v0 :: S0) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hm' => (hS0_spec v0 hm').2.1 rfl, hS0_nd⟩, fun s hs => ?_⟩
    rw [List.mem_cons] at hs; rcases hs with rfl | hs0
    · refine ⟨by simp [attachLeaves]; omega, ?_, G0.n, by simp [attachLeaves], ?_, ?_⟩
      · have hle : G0.deg v0 ≤ (attachLeaves G0 v0 hv0 1).deg v0 := by
          rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
          apply nodup_length_le_of_subset (neighbors_nodup G0 v0)
          intro z hz; rw [mem_neighbors_iff] at hz ⊢
          rcases hz with h1 | h2; exact Or.inl (List.mem_append_left _ h1); exact Or.inr (List.mem_append_left _ h2)
        omega
      · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
      · unfold FinGraph.deg
        have hiff : ∀ j, j ∈ incidentEdgeIdxs (attachLeaves G0 v0 hv0 1).edges G0.n ↔ j ∈ [G0.edges.length] := by
          intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
          constructor
          · rintro ⟨hj, hinc⟩
            have hlen : (attachLeaves G0 v0 hv0 1).edges.length = G0.edges.length + 1 := by simp [attachLeaves]
            by_cases hlt : j < G0.edges.length
            · have heq : (attachLeaves G0 v0 hv0 1).edges[j]'hj = G0.edges[j]'hlt := by simp [attachLeaves, List.getElem_append_left hlt]
              rw [heq] at hinc; have := G0.wf_lt _ (List.getElem_mem hlt)
              simp [edgeIncident, show (G0.edges[j]'hlt).1 ≠ G0.n by omega, show (G0.edges[j]'hlt).2 ≠ G0.n by omega] at hinc
            · omega
          · rintro rfl; refine ⟨by simp [attachLeaves], ?_⟩
            have heq : (attachLeaves G0 v0 hv0 1).edges[G0.edges.length]'(by simp [attachLeaves]) = (v0, G0.n) := by simp [attachLeaves]
            rw [heq]; simp [edgeIncident]
        simpa using nodup_length_eq (incidentEdgeIdxs_nodup _ G0.n) (by simp) hiff
    · exact hvalid_S0.2 s hs0
  -- Potential formulas:
  have hdel_n : 1 ≤ (G0.deleteVertex v0 hv0).n := by
    have hV0_ge3 : 3 ≤ V0.length := by
      have hsub : ∀ v ∈ cyc, v ∈ V0 := fun v hv => (hV0_iff v).mpr ⟨hairy_cyc_lt hh v hv, fun hw => hW_not_cyc v hw hv⟩
      have := nodup_length_le_of_subset hh.2.1 hsub; omega
    change 1 ≤ V0.length - 1; omega
  have hdel_e : (G0.deleteVertex v0 hv0).edges.length + 2 = G0.edges.length := by
    have := deleteVertex_edges_length G0 v0 hv0; omega
  have hphi_AL1 : (attachLeaves G0 v0 hv0 1).phi = (G0.deleteVertex v0 hv0).phi + 7 := by
    have h1 := hnu_AL 1 (by omega)
    have h1n : (attachLeaves G0 v0 hv0 1).n = G0.n + 1 := rfl
    have h1e : (attachLeaves G0 v0 hv0 1).edges.length = G0.edges.length + 1 := by simp [attachLeaves]
    have hdn : (G0.deleteVertex v0 hv0).n + 1 = G0.n := by change G0.n - 1 + 1 = G0.n; omega
    have hnu_le := two_mul_nu_le_n (G0.deleteVertex v0 hv0)
    unfold FinGraph.phi; omega
  have hphi_G : G.phi = (G0.deleteVertex v0 hv0).phi + 3 * r + 4 := by
    rw [← phi_eq_of_graphIso hiso]
    have hr_nu := hnu_AL r (by omega)
    have hrn : (attachLeaves G0 v0 hv0 r).n = G0.n + r := rfl
    have hre : (attachLeaves G0 v0 hv0 r).edges.length = G0.edges.length + r := by simp [attachLeaves]
    have hdn : (G0.deleteVertex v0 hv0).n + 1 = G0.n := by change G0.n - 1 + 1 = G0.n; omega
    have hnu_le := two_mul_nu_le_n (G0.deleteVertex v0 hv0)
    unfold FinGraph.phi; omega
  have hsz_lt : (attachLeaves G0 v0 hv0 1).n + (attachLeaves G0 v0 hv0 1).edges.length < G.n + G.edges.length := by
    rw [← hiso.vn, ← hiso.en]
    simp only [attachLeaves, List.length_append, List.length_map, List.length_range]; omega
  exact ⟨G0, v0, hv0, S0, hiso, hr2, hdeg_v0, hdel_n,
         by rw [hiso_vfwd]; dsimp only [vfwd]; have hv0' : v0 < V0.length := hv0; simp only [hv0', dite_true]; exact hV0_v0,
         hS0_nd, hS0_spec, hS_iff, hS0_len,
         hp_AL1, hcc_AL1, hsz_lt,
         isPseudoforest_deleteVertex hp_G0 hv0, hcc_del,
         hvalid_S0, hvalid_v0S0, hphi_AL1, hphi_G⟩

/-- **Step 3.2 Single-Hub Even Cycle Isomorphism (`hairy_single_hub_even_iso`):**
    If component `C = compGraph G u0` has cycle `cyc` of even length `2 * k` (`k ≥ 2`) with
    UNIQUE hub `h0 = cyc[0]` having `G.deg h0 = 3` (`r_{h0} = 1`), then
    `GraphIso C (pendantCycleGraph (2 * k))` with `h0` mapped to `0`! -/
theorem hairy_single_hub_even_iso {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {k : Nat} (hk : 2 ≤ k) (hm : cyc.length = 2 * k)
    (hdeg0 : G.deg (cyc[0]'(by omega)) = 3)
    (hother : ∀ i (hi : i < cyc.length), i ≠ 0 → G.deg (cyc[i]'hi) = 2) :
    let Vc := compVerts G u0
    let C := compGraph G u0
    ∃ (iso : GraphIso C (pendantCycleGraph (2 * k))),
      Vc.getD (iso.vbwd 0) 0 = cyc[0]'(by omega) ∧
      C.phi = 5 * k + 2 := by
  intro Vc C
  have hm3 : 3 ≤ cyc.length := hh.1
  let h0 := cyc[0]'(by omega)
  rcases (hairy_isHub_iff hh (List.getElem_mem (by omega : 0 < cyc.length))).mp (by omega) with ⟨w0, hw0_lt, hh0w0, hw0_deg⟩
  have hw0_not_cyc : w0 ∉ cyc := fun hm' => by
    rcases List.getElem_of_mem hm' with ⟨i, hi, rfl⟩
    have := (hairy_cyc_neighbors hh hi).2.2.2.1; omega
  have hw0_Vc : w0 ∈ Vc := compVerts_closed G u0 h0 (hh.2.2.1 h0 (List.getElem_mem _)) w0 hh0w0
  -- Every vertex of `Vc` is either in `cyc` or equal to `w0`!
  have hVc_eq_set : ∀ v, v ∈ Vc ↔ v ∈ cyc ++ [w0] := by
    intro v; rw [List.mem_append, List.mem_singleton]
    constructor
    · intro hv
      by_cases hvc : v ∈ cyc
      · exact Or.inl hvc
      · right
        rcases hh.2.2.2.2.2 v hv hvc with ⟨hd1, c, hc, hcv⟩
        rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
        have hi0 : i = 0 := by
          apply Classical.byContradiction; intro hne
          have h3 := (hairy_isHub_iff hh (List.getElem_mem hi)).mpr ⟨v, compVerts_lt G u0 v hv, hcv, hd1⟩
          have h2 := hother i hi hne; omega
        subst hi0
        -- `v` and `w0` are both leaf neighbors of `h0`, and `G.deg h0 = 3` (2 cycle neighbors + 1 leaf)!
        rcases hairy_cyc_neighbors hh (by omega : 0 < cyc.length) with ⟨hneNP, hadjN, hadjP, _, _⟩
        let vN := cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
        let vP := cyc[(0 + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))
        have hw0N : w0 ≠ vN := fun e => hw0_not_cyc (e ▸ List.getElem_mem _)
        have hw0P : w0 ≠ vP := fun e => hw0_not_cyc (e ▸ List.getElem_mem _)
        have hvN : v ≠ vN := fun e => hvc (e ▸ List.getElem_mem _)
        have hvP : v ≠ vP := fun e => hvc (e ▸ List.getElem_mem _)
        apply Classical.byContradiction; intro hvw0
        have hsub : ∀ x ∈ [v, w0, vN, vP], x ∈ G.neighbors h0 := fun x hx => by
          simp at hx; rcases hx with rfl | rfl | rfl | rfl
          exact (mem_neighbors_iff G _ _).mpr hcv
          exact (mem_neighbors_iff G _ _).mpr hh0w0
          exact (mem_neighbors_iff G _ _).mpr hadjN
          exact (mem_neighbors_iff G _ _).mpr hadjP
        have hneNP' : vN ≠ vP := hneNP
        have hdeg0' : G.deg h0 = 3 := hdeg0
        have hle := nodup_length_le_of_subset (by simp [hvw0, hvN, hvP, hw0N, hw0P, hneNP']) hsub
        rw [← deg_eq_neighbors_length] at hle; simp at hle; omega
    · rintro (hvc | rfl); exact hh.2.2.1 v hvc; exact hw0_Vc
  let L := cyc ++ [w0]
  have hL_nd : L.Nodup := by
    rw [List.nodup_append]; refine ⟨hh.2.1, by simp, fun a ha b hb hab => ?_⟩
    simp at hb; subst hb; subst hab; exact hw0_not_cyc ha
  have hL_len : L.length = 2 * k + 1 := by simp [L, hm]
  have hVc_len : Vc.length = 2 * k + 1 := by
    have h := nodup_length_eq (compVerts_nodup G u0) hL_nd hVc_eq_set
    rw [hL_len] at h; exact h
  -- `pendantCycleGraph (2*k)` has `2*k + 1` vertices: cycle on `0..2*k-1`, pendant edge `(0, 2*k)`!
  have hm3' : 3 ≤ 2 * k := by omega
  have hpc_eq : pendantCycleGraph (2 * k) = attachLeaves (cycleGraph (2 * k)) 0 (by simp [cycleGraph]; omega) 1 := by
    simp [pendantCycleGraph, hm3']
  have hpc_n : (pendantCycleGraph (2 * k)).n = 2 * k + 1 := by
    rw [hpc_eq]; simp [attachLeaves, cycleGraph]
  have hpc_e : (pendantCycleGraph (2 * k)).edges.length = 2 * k + 1 := by
    rw [hpc_eq]; simp [attachLeaves, cycleGraph, hm3']
  have hadj_PC : ∀ a b, a < 2 * k + 1 → b < 2 * k + 1 →
      ((pendantCycleGraph (2 * k)).adj a b ↔
       (a < 2 * k ∧ b < 2 * k ∧ (b = (a + 1) % (2 * k) ∨ a = (b + 1) % (2 * k))) ∨
       (a = 0 ∧ b = 2 * k) ∨ (a = 2 * k ∧ b = 0)) := by
    intro a b ha hb
    have hrange1 : (List.range 1).map (fun i => (0, 2 * k + i)) = [(0, 2 * k)] := by simp
    rw [hpc_eq]
    simp only [FinGraph.adj, attachLeaves, cycleGraph, hm3', ite_true, hrange1,
               List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
    constructor
    · rintro ((⟨i, hi, hp⟩ | hp) | (⟨i, hi, hp⟩ | hp))
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; left; exact ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; right; left; exact ⟨rfl, rfl⟩
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; left; exact ⟨Nat.mod_lt _ (by omega), hi, Or.inr rfl⟩
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; right; right; exact ⟨rfl, rfl⟩
    · rintro (⟨ha', hb', rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨a, ha', rfl⟩)
      · exact Or.inr (Or.inl ⟨b, hb', rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
  let vfwd (i : Nat) : Nat := findPosAux L 0 (Vc.getD i 0)
  let vbwd (j : Nat) : Nat := findPosAux Vc 0 (L.getD j 0)
  let hiso : GraphIso C (pendantCycleGraph (2 * k)) := by
    refine graphIso_of_vertBij ?_ vfwd vbwd ?_ ?_ ?_ ?_ ?_
    · change Vc.length = (pendantCycleGraph (2 * k)).n; rw [hpc_n]; exact hVc_len
    · intro i hi
      have hi' : i < Vc.length := hi
      rcases List.getElem_of_mem ((hVc_eq_set _).mp (List.getElem_mem hi')) with ⟨j, hj, hgj⟩
      dsimp only [vfwd]; rw [getD_eq_getElem Vc i 0 hi', ← hgj, hpc_n]
      have hL_len' : (cyc ++ [w0]).length = 2 * k + 1 := hL_len
      rw [findPosAux_get hL_nd 0 j hj]; omega
    · intro j hj
      have hjL : j < L.length := by rw [hpc_n] at hj; omega
      rcases List.getElem_of_mem ((hVc_eq_set _).mpr (List.getElem_mem hjL)) with ⟨i, hi, hgi⟩
      dsimp only [vbwd]; rw [getD_eq_getElem L j 0 hjL, ← hgi]
      change findPosAux Vc 0 (Vc[i]'hi) < Vc.length
      rw [findPosAux_get (compVerts_nodup G u0) 0 i hi]; omega
    · intro i hi
      have hi' : i < Vc.length := hi
      rcases List.getElem_of_mem ((hVc_eq_set _).mp (List.getElem_mem hi')) with ⟨j, hj, hgj⟩
      have h1 : vfwd i = j := by dsimp only [vfwd]; rw [getD_eq_getElem Vc i 0 hi', ← hgj]; simpa using findPosAux_get hL_nd 0 j hj
      rw [h1]; dsimp only [vbwd]; rw [getD_eq_getElem L j 0 hj, hgj]
      simpa using findPosAux_get (compVerts_nodup G u0) 0 i hi'
    · intro j hj
      have hjL : j < L.length := by rw [hpc_n] at hj; omega
      rcases List.getElem_of_mem ((hVc_eq_set _).mpr (List.getElem_mem hjL)) with ⟨i, hi, hgi⟩
      have h1 : vbwd j = i := by dsimp only [vbwd]; rw [getD_eq_getElem L j 0 hjL, ← hgi]; simpa using findPosAux_get (compVerts_nodup G u0) 0 i hi
      rw [h1]; dsimp only [vfwd]; rw [getD_eq_getElem Vc i 0 hi, hgi]
      simpa using findPosAux_get hL_nd 0 j hjL
    · intro i1 i2 hi1 hi2
      have hi1' : i1 < Vc.length := hi1; have hi2' : i2 < Vc.length := hi2
      rcases List.getElem_of_mem ((hVc_eq_set _).mp (List.getElem_mem hi1')) with ⟨j1, hj1, hgj1⟩
      rcases List.getElem_of_mem ((hVc_eq_set _).mp (List.getElem_mem hi2')) with ⟨j2, hj2, hgj2⟩
      have hf1 : vfwd i1 = j1 := by dsimp only [vfwd]; rw [getD_eq_getElem Vc i1 0 hi1', ← hgj1]; simpa using findPosAux_get hL_nd 0 j1 hj1
      have hf2 : vfwd i2 = j2 := by dsimp only [vfwd]; rw [getD_eq_getElem Vc i2 0 hi2', ← hgj2]; simpa using findPosAux_get hL_nd 0 j2 hj2
      have hL_len' : (cyc ++ [w0]).length = 2 * k + 1 := hL_len
      rw [hf1, hf2]
      change (G.inducedSubgraph Vc (compVerts_nodup G u0) (compVerts_lt G u0)).adj i1 i2 ↔ _
      rw [inducedSubgraph_adj hi1' hi2', ← hgj1, ← hgj2, hadj_PC j1 j2 (by omega) (by omega)]
      by_cases h1 : j1 < 2 * k <;> by_cases h2 : j2 < 2 * k
      · have hL1 : L[j1]'hj1 = cyc[j1]'(by omega) := by simp [L, List.getElem_append_left (by omega : j1 < cyc.length)]
        have hL2 : L[j2]'hj2 = cyc[j2]'(by omega) := by simp [L, List.getElem_append_left (by omega : j2 < cyc.length)]
        rw [hL1, hL2]
        simp only [h1, h2, true_and, show ¬ (j1 = 2 * k) by omega, show ¬ (j2 = 2 * k) by omega, and_false, false_and, or_false]
        constructor
        · intro hadj; rcases hh.2.2.2.2.1 j1 (by omega) j2 (by omega) hadj with hEq | hEq
          · rw [hm] at hEq; exact Or.inl hEq
          · rw [hm] at hEq; exact Or.inr hEq
        · rintro (hEq | hEq)
          · have h1' := hh.2.2.2.1 j1 (by omega)
            have hEq' : cyc[(j1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[j2]'(by omega) := by congr 1; rw [hm]; exact hEq.symm
            rw [hEq'] at h1'; exact h1'
          · have h1' := hh.2.2.2.1 j2 (by omega)
            have hEq' : cyc[(j2 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[j1]'(by omega) := by congr 1; rw [hm]; exact hEq.symm
            rw [hEq'] at h1'; exact adj_symm h1'
      · have hj2_eq : j2 = 2 * k := by omega
        have hL1 : L[j1]'hj1 = cyc[j1]'(by omega) := by simp [L, List.getElem_append_left (by omega : j1 < cyc.length)]
        have hL2 : L[j2]'hj2 = w0 := by simp [L, hj2_eq, hm]
        rw [hL1, hL2]
        simp only [hj2_eq, show ¬ (2 * k < 2 * k) by omega, show ¬ (j1 = 2 * k) by omega, false_and, and_false, false_or, or_false, and_true]
        constructor
        · intro hadj
          have heq := eq_of_adj_leaf hw0_deg hh0w0 hadj
          exact nodup_getElem_inj hh.2.1 (by omega) (by omega) heq
        · rintro rfl; exact hh0w0
      · have hj1_eq : j1 = 2 * k := by omega
        have hL1 : L[j1]'hj1 = w0 := by simp [L, hj1_eq, hm]
        have hL2 : L[j2]'hj2 = cyc[j2]'(by omega) := by simp [L, List.getElem_append_left (by omega : j2 < cyc.length)]
        rw [hL1, hL2]
        simp only [hj1_eq, show ¬ (2 * k < 2 * k) by omega, show ¬ (j2 = 2 * k) by omega, false_and, and_false, false_or, true_and]
        constructor
        · intro hadj
          have heq := eq_of_adj_leaf hw0_deg hh0w0 (adj_symm hadj)
          exact nodup_getElem_inj hh.2.1 (by omega) (by omega) heq
        · rintro rfl; exact adj_symm hh0w0
      · have hj1_eq : j1 = 2 * k := by omega
        have hj2_eq : j2 = 2 * k := by omega
        subst hj1_eq; subst hj2_eq
        simp only [show ¬ (2 * k < 2 * k) by omega, false_and, false_or, and_true, true_and, or_self]
        exact ⟨fun h => (adj_ne h rfl).elim, fun h => by omega⟩
  have hphi_C : C.phi = 5 * k + 2 := by
    rw [phi_eq_of_graphIso hiso]
    have hpc_nu : (pendantCycleGraph (2 * k)).nu = k := by
      -- Spanning path `[2*k, 0, 1, 2, ..., 2*k - 1]` of length `2*k + 1`!
      let P := (2 * k) :: List.range (2 * k)
      have hP_nd : P.Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_range⟩
      have hP_len : P.length = (pendantCycleGraph (2 * k)).n := by simp [P, hpc_n]
      have hP_walk : IsWalk (pendantCycleGraph (2 * k)) P := by
        have hfrom : ∀ q : List Nat, (∀ i (hi : i + 1 < q.length), (pendantCycleGraph (2 * k)).adj (q[i]'(by omega)) (q[i + 1]'hi)) →
            IsWalk (pendantCycleGraph (2 * k)) q := by
          intro q; induction q with | nil => intro _; trivial | cons a r ih =>
            intro h; cases r with | nil => trivial | cons b t => exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simp at hi ⊢; omega))⟩
        apply hfrom P; intro i hi
        cases i with
        | zero =>
          simp only [P, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_range]
          exact (hadj_PC (2 * k) 0 (by omega) (by omega)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | succ i' =>
          simp only [P, List.getElem_cons_succ, List.getElem_range]
          simp only [P, List.length_cons, List.length_range] at hi
          exact (hadj_PC i' (i' + 1) (by omega) (by omega)).mpr
            (Or.inl ⟨by omega, by omega, Or.inl (Nat.mod_eq_of_lt (by omega)).symm⟩)
      have hnu := nu_eq_div_two_of_path_span hP_nd hP_len hP_walk
      rw [hpc_n] at hnu; omega
    unfold FinGraph.phi; rw [hpc_n, hpc_e, hpc_nu]; omega
  refine ⟨hiso, ?_, hphi_C⟩
  -- Check `Vc.getD (hiso.vbwd 0) 0 = cyc[0]`!
  have hL0 : L.getD 0 0 = cyc[0]'(by omega) := by
    rw [getD_eq_getElem L 0 0 (by omega)]; simp [L, List.getElem_append_left (by omega : 0 < cyc.length)]
  rcases List.getElem_of_mem (hh.2.2.1 (cyc[0]'(by omega)) (List.getElem_mem _)) with ⟨i0, hi0, hgi0⟩
  have hvb : hiso.vbwd 0 = i0 := by
    change findPosAux Vc 0 (L.getD 0 0) = i0
    rw [hL0, ← hgi0]; simpa using findPosAux_get (compVerts_nodup G u0) 0 i0 hi0
  rw [hvb, getD_eq_getElem Vc i0 0 hi0, hgi0]

/-! ## Section 4: Universal Gap Decomposition & All 6 Hairy-Cycle `Δν` Lemmas -/

/-- Helper: given a hairy cycle `cyc` (`m = cyc.length ≥ 3`), `S = H(G)` (`r_h = 1` for every hub),
    and a gap `A := (cyc.drop 1).take ℓ` starting right after hub `h_L = cyc[0] ∈ S` and ending right before
    hub `h_R = cyc[(ℓ + 1) % m] ∈ S` (with `0 ≤ ℓ ≤ m - 1`, every `v ∈ A` having `G.deg v = 2`, `v ∉ S`):
    `A` is disjoint from `S` + leaves, and has NO `G`-edge to `V_rem \ A`! -/
theorem hairy_gap_split_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓ : Nat} (hℓ_lt : ℓ + 1 ≤ cyc.length)
    (h0_S : cyc[0]'(by omega) ∈ S)
    (hR_S : cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hgap_deg2 : ∀ t (ht : t < ℓ), G.deg (cyc[t + 1]'(by omega)) = 2) :
    let A := (cyc.drop 1).take ℓ
    let Vrest := (List.range G.n).filter (fun v => !A.contains v && !S.contains v &&
      !(decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s)))
    let hndR : Vrest.Nodup := nodup_filter _ List.nodup_range
    let hltR : ∀ v ∈ Vrest, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    G.nu = S.length + ℓ / 2 + (G.inducedSubgraph Vrest hndR hltR).nu ∧
    (∀ v, v ∈ A ↔ ∃ (t : Nat) (ht : t < ℓ), v = cyc[t + 1]'(by omega)) ∧
    (∀ v, v ∈ Vrest ↔ v < G.n ∧ v ∉ A ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v)) := by
  intro A Vrest hndR hltR
  have hndA : A.Nodup := by
    have h1 := List.take_append_drop 1 cyc
    have h2 := List.take_append_drop ℓ (cyc.drop 1)
    have hnd := hh.2.1
    rw [← h1, List.nodup_append] at hnd
    have hnd_d := hnd.2.1
    rw [← h2, List.nodup_append] at hnd_d; exact hnd_d.1
  have hltA : ∀ v ∈ A, v < G.n := fun v hv =>
    hairy_cyc_lt hh v (by
      have h1 := List.take_append_drop 1 cyc; have h2 := List.take_append_drop ℓ (cyc.drop 1)
      rw [← h1, List.mem_append]; right; rw [← h2, List.mem_append]; exact Or.inl hv)
  have hm := hh.1
  have hAlen : A.length = ℓ := by simp [A]; omega
  have hA_get : ∀ t (ht : t < ℓ), A[t]'(by omega) = cyc[t + 1]'(by omega) := fun t ht => by
    simp [A]
  have hA_iff : ∀ v, v ∈ A ↔ ∃ (t : Nat) (ht : t < ℓ), v = cyc[t + 1]'(by omega) := by
    intro v; constructor
    · intro hv; rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩
      exact ⟨t, by omega, hA_get t (by omega)⟩
    · rintro ⟨t, ht, rfl⟩; rw [← hA_get t ht]; exact List.getElem_mem (by omega)
  have hVrest_iff : ∀ v, v ∈ Vrest ↔ v < G.n ∧ v ∉ A ∧ v ∉ S ∧ ¬ (G.deg v = 1 ∧ ∃ s ∈ S, G.adj s v) := by
    intro v; simp only [Vrest, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, ⟨hnA, hnS⟩, hnL⟩
      refine ⟨hv, (fun h => by rw [List.contains_iff_mem.mpr h] at hnA; cases hnA),
                  (fun h => by rw [List.contains_iff_mem.mpr h] at hnS; cases hnS), ?_⟩
      rintro ⟨hd1, s, hsS, hsv⟩
      have h1 : decide (G.deg v = 1) = true := decide_eq_true hd1
      have h2 : (G.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff G v s).mpr (adj_symm hsv), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hv, hnA, hnS, hnL⟩
      refine ⟨hv, ⟨(by cases hc : A.contains v; rfl; exact (hnA (List.contains_iff_mem.mp hc)).elim),
                   (by cases hc : S.contains v; rfl; exact (hnS (List.contains_iff_mem.mp hc)).elim)⟩, ?_⟩
      cases hc : (decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩
        exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff G v s).mp hsnb)⟩
  have hA_notS : ∀ v ∈ A, v ∉ S := fun v hv hmS => by
    rcases (hA_iff v).mp hv with ⟨t, ht, rfl⟩
    have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr (hS.2 _ hmS).2.2
    have h2 := hgap_deg2 t ht; omega
  have hno_edge : ∀ a ∈ A, ∀ b ∈ Vrest, ¬ G.adj a b := by
    intro a ha b hb hab
    rcases (hA_iff a).mp ha with ⟨t, ht, rfl⟩
    have hb_spec := (hVrest_iff b).mp hb
    rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 b hab with hN | hP | ⟨_, hd1⟩
    · -- `b = cyc[(t + 2) % m]`: if `t + 1 < ℓ` then `b ∈ A`, else `t + 1 = ℓ` so `b = cyc[(ℓ + 1) % m] ∈ S`!
      by_cases hlast : t + 1 < ℓ
      · apply hb_spec.2.1
        rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]
        exact (hA_iff _).mpr ⟨t + 1, hlast, rfl⟩
      · apply hb_spec.2.2.1
        have hteq : t + 1 = ℓ := by omega
        rw [hN]; have : (t + 1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by rw [hteq]
        simp only [this]; exact hR_S
    · -- `b = cyc[t]`: if `t = 0` then `b = cyc[0] ∈ S`, else `b = cyc[(t - 1) + 1] ∈ A`!
      have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
        rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb_eq : b = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
      by_cases ht0 : t = 0
      · subst ht0; exact hb_spec.2.2.1 (hb_eq ▸ h0_S)
      · exact hb_spec.2.1 (hb_eq ▸ (hA_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩)
    · -- `b` is a degree-1 leaf of `a = cyc[t + 1]`: contradicts `G.deg a = 2`!
      have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr ⟨b, (adj_lt hab).2, hab, hd1⟩
      have h2 := hgap_deg2 t ht; omega
  have hsplit := nu_split_three hS hndA hltA hndR hltR
    (fun v hv hmR => ((hVrest_iff v).mp hmR).2.1 hv)
    (fun v => by
      constructor
      · rintro (hA | hR)
        · rcases (hA_iff v).mp hA with ⟨t, ht, rfl⟩
          exact ⟨hltA _ hA, hA_notS _ hA, fun ⟨hd1, _⟩ => by have := hgap_deg2 t ht; omega⟩
        · have h := (hVrest_iff v).mp hR; exact ⟨h.1, h.2.2.1, h.2.2.2⟩
      · rintro ⟨hv, hnS, hnL⟩
        by_cases hA : v ∈ A
        · exact Or.inl hA
        · exact Or.inr ((hVrest_iff v).mpr ⟨hv, hA, hnS, hnL⟩))
    hno_edge
  have hAnu : (G.inducedSubgraph A hndA hltA).nu = ℓ / 2 := by
    rw [← hAlen]
    apply inducedSubgraph_path_nu hndA hltA
    intro k hk
    have hk' : k + 1 < ℓ := by omega
    rw [hA_get k (by omega), hA_get (k + 1) hk']
    have h1 := hh.2.2.2.1 (k + 1) (by omega)
    have hmod : (k + 1 + 1) % cyc.length = k + 1 + 1 := Nat.mod_eq_of_lt (by omega)
    have heq : cyc[(k + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[k + 1 + 1]'(by omega) := by simp only [hmod]
    rw [heq] at h1; exact h1
  rw [hAnu] at hsplit
  exact ⟨hsplit, hA_iff, hVrest_iff⟩

/-- **1. Gap Edge Deletion (`hairy_del_edge_in_gap_nu`):**
    Deleting cycle edge `e = (cyc[k], cyc[(k + 1) % m])` inside a gap `A` of length `ℓ` (`0 ≤ k ≤ ℓ`):
    - If `k = 0` or `k = ℓ` (endpoint touching a hub, including `0`-gap `ℓ = 0`): **`(G - j).nu = G.nu`**!
    - If `1 ≤ k < ℓ` (interior edge splitting `A` into lengths `k` and `ℓ - k`):
      **`(G - j).nu + ℓ / 2 = G.nu + k / 2 + (ℓ - k) / 2`**!
      (In particular: `ℓ` even, `k = 1` → **`(G - j).nu + 1 = G.nu`** (Step 3.3);
       `ℓ` odd, any `1 ≤ k < ℓ` → **`(G - j).nu = G.nu`** (Step 4 Type 1)!) -/
theorem hairy_del_edge_in_gap_nu {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc)
    {S : List Nat} (hS : ValidPinnedSet G S)
    {ℓ : Nat} (hℓ_lt : ℓ + 1 ≤ cyc.length)
    (h0_S : cyc[0]'(by omega) ∈ S)
    (hR_S : cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hgap_deg2 : ∀ t (ht : t < ℓ), G.deg (cyc[t + 1]'(by omega)) = 2)
    {k j : Nat} (hk : k ≤ ℓ) (hj : j < G.edges.length)
    (he : G.edges[j]'hj = (cyc[k]'(by omega), cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ∨
          G.edges[j]'hj = (cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), cyc[k]'(by omega))) :
    ValidPinnedSet (G.deleteEdge j) S ∧
    (k = 0 ∨ k = ℓ → (G.deleteEdge j).nu = G.nu) ∧
    (1 ≤ k ∧ k < ℓ → (G.deleteEdge j).nu + ℓ / 2 = G.nu + k / 2 + (ℓ - k) / 2) := by
  have hm := hh.1
  let H := G.deleteEdge j
  have hsp := hairy_gap_split_nu hh hS hℓ_lt h0_S hR_S hgap_deg2
  let A := (cyc.drop 1).take ℓ
  let Vrest := (List.range G.n).filter (fun v => !A.contains v && !S.contains v &&
    !(decide (G.deg v = 1) && (G.neighbors v).any (fun s => S.contains s)))
  have hA_iff := hsp.2.1
  have hVrest_iff := hsp.2.2
  -- Endpoints of `G.edges[j]` are BOTH cycle vertices (hence neither is a degree-1 leaf, and neither is in `Vrest`)!
  have he_ep_not_leaf : ∀ w, G.deg w = 1 → edgeIncident (G.edges[j]'hj) w = false := by
    intro w hd1; cases hc : edgeIncident (G.edges[j]'hj) w
    · rfl
    · rw [edgeIncident_iff] at hc
      have hge2 : 2 ≤ G.deg w := by
        rcases he with h' | h' <;> rw [h'] at hc <;> dsimp only at hc <;> rcases hc with h1 | h1 <;> rw [← h1]
        · exact (hairy_cyc_neighbors hh (by omega)).2.2.2.1
        · exact (hairy_cyc_neighbors hh (Nat.mod_lt _ (by omega))).2.2.2.1
        · exact (hairy_cyc_neighbors hh (Nat.mod_lt _ (by omega))).2.2.2.1
        · exact (hairy_cyc_neighbors hh (by omega)).2.2.2.1
      omega
  have he_not_Vrest : ∀ v ∈ Vrest, edgeIncident (G.edges[j]'hj) v = false := by
    intro v hv; cases hc : edgeIncident (G.edges[j]'hj) v
    · rfl
    · exfalso; have hvs := (hVrest_iff v).mp hv
      rw [edgeIncident_iff] at hc
      have he_in : (G.edges[j]'hj).1 ∈ A ∨ (G.edges[j]'hj).1 ∈ S := by
        have hck : cyc[k]'(by omega) ∈ A ∨ cyc[k]'(by omega) ∈ S := by
          by_cases hk0 : k = 0; subst hk0; exact Or.inr h0_S; exact Or.inl ((hA_iff _).mpr ⟨k - 1, by omega, by congr 1; omega⟩)
        have hck1 : cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ A ∨ cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
          by_cases hkl : k = ℓ; subst hkl; exact Or.inr hR_S
          left; simp only [Nat.mod_eq_of_lt (by omega : k + 1 < cyc.length)]; exact (hA_iff _).mpr ⟨k, by omega, rfl⟩
        rcases he with h' | h' <;> rw [h'] <;> dsimp only; exact hck; exact hck1
      have he_in2 : (G.edges[j]'hj).2 ∈ A ∨ (G.edges[j]'hj).2 ∈ S := by
        have hck : cyc[k]'(by omega) ∈ A ∨ cyc[k]'(by omega) ∈ S := by
          by_cases hk0 : k = 0; subst hk0; exact Or.inr h0_S; exact Or.inl ((hA_iff _).mpr ⟨k - 1, by omega, by congr 1; omega⟩)
        have hck1 : cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ A ∨ cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
          by_cases hkl : k = ℓ; subst hkl; exact Or.inr hR_S
          left; simp only [Nat.mod_eq_of_lt (by omega : k + 1 < cyc.length)]; exact (hA_iff _).mpr ⟨k, by omega, rfl⟩
        rcases he with h' | h' <;> rw [h'] <;> dsimp only; exact hck1; exact hck
      rcases hc with h1 | h2
      · rcases he_in with hA | hS'; exact hvs.2.1 (h1 ▸ hA); exact hvs.2.2.1 (h1 ▸ hS')
      · rcases he_in2 with hA | hS'; exact hvs.2.1 (h2 ▸ hA); exact hvs.2.2.1 (h2 ▸ hS')
  -- `ValidPinnedSet H S`: every `s ∈ S` has `G.deg s ≥ 3` (since `s` is a cycle hub or other-comp hub — wait:
  -- if `s ∉ cyc`, `s` is not incident to `G.edges[j]`, so `H.deg s = G.deg s ≥ 2`; if `s ∈ cyc`, `G.deg s ≥ 3` so `H.deg s ≥ 2`!)
  have hS_H : ValidPinnedSet H S := by
    refine ⟨hS.1, fun s hs => ?_⟩
    rcases hS.2 s hs with ⟨hs_lt, hs_deg, w, hw_lt, hsw, hw_deg⟩
    have hw_not_inc := he_ep_not_leaf w hw_deg
    have hsw_H : H.adj s w := by
      apply (deleteEdge_adj_iff hj s w).mpr; refine ⟨hsw, ?_, ?_⟩
      · intro e; rw [e] at hw_not_inc; simp [edgeIncident] at hw_not_inc
      · intro e; rw [e] at hw_not_inc; simp [edgeIncident] at hw_not_inc
    have hw_deg_H : H.deg w = 1 := by
      have hd := deleteEdge_deg_eq hj w; rw [hw_not_inc] at hd
      change H.deg w + 0 = G.deg w at hd; omega
    have hs_deg_H : 2 ≤ H.deg s := by
      have hde : H.deg s + (if edgeIncident (G.edges[j]'hj) s = true then 1 else 0) = G.deg s := deleteEdge_deg_eq hj s
      by_cases hinc : edgeIncident (G.edges[j]'hj) s = true
      · simp only [hinc, ite_true] at hde
        have hs_cyc : s ∈ cyc := by
          rw [edgeIncident_iff] at hinc
          rcases he with h' | h' <;> rw [h'] at hinc <;> dsimp only at hinc <;> rcases hinc with h1 | h1 <;> rw [← h1] <;> exact List.getElem_mem _
        have h3 := (hairy_isHub_iff hh hs_cyc).mpr ⟨w, hw_lt, hsw, hw_deg⟩
        omega
      · have hincF : edgeIncident (G.edges[j]'hj) s = false := by cases hc : edgeIncident (G.edges[j]'hj) s; rfl; exact (hinc hc).elim
        simp only [hincF, Bool.false_eq_true, ite_false] at hde; omega
    exact ⟨hs_lt, hs_deg_H, w, hw_lt, hsw_H, hw_deg_H⟩
  -- Check `V_rem(H, S)` = `A ⊔ Vrest` STILL! (Careful: what if `ℓ = 1` or `k = 1` makes `a_1` a degree-1 leaf of `h_L ∈ S`?!)
  -- WAIT A SECOND! CHECK THAT!
  -- If `k = 1` (`e = (a_1, a_2)`), then in `H = G - e`, `a_1` HAS DEGREE 1 AND IS ADJACENT TO `h_L = cyc[0] ∈ S`!!
  -- So in `H`, `a_1` becomes a LEAF OF `h_L ∈ S`, which means `a_1` IS EXCLUDED FROM `V_rem(H, S)`!!
  -- AHA!! WHAT A CATCH!! Look what happens to `A` in `H`:
  -- Let `A_H := A.filter (fun v => !(decide (H.deg v = 1) && (H.neighbors v).any (fun s => S.contains s)))`!
  -- - If `k = 0`: `a_1` loses `(h_L, a_1)`. If `ℓ = 1`, `a_1` is now a leaf of `h_R ∈ S` (`|A_H| = 0`, `0/2 = 0 = 1/2`!). If `ℓ ≥ 2`, `a_1` is adjacent ONLY to `a_2 ∉ S`, so `A_H = A` (`ℓ/2 = ℓ/2`)!
  -- - If `k = ℓ`: symmetric! `a_ℓ` loses `(a_ℓ, h_R)`. If `ℓ = 1`, `a_1` is leaf of `h_L` (`0/2 = 1/2`). If `ℓ ≥ 2`, `A_H = A`!
  -- - If `1 ≤ k < ℓ`: `A` splits into `A1 := A.take k` (length `k`, ends at `a_1` adj `h_L`) and `A2 := A.drop k` (length `ℓ - k`, ends at `a_ℓ` adj `h_R`)!
  --   - For `A1`: if `k = 1`, `a_1` is a leaf of `h_L ∈ S` (`A1_H = []`, `ν = 0 = 1 / 2`!); if `k ≥ 2`, `a_1` has deg 2 (not leaf!), `a_k` has deg 1 adj `a_{k-1} ∉ S` (not leaf of `S`!), so `A1_H = A1` (`ν = k / 2`)!
  --   - For `A2`: if `ℓ - k = 1`, `a_ℓ` is a leaf of `h_R ∈ S` (`A2_H = []`, `ν = 0 = 1 / 2`!); if `ℓ - k ≥ 2`, `A2_H = A2` (`ν = (ℓ - k) / 2`)!
  -- IN EVERY SINGLE CASE, `ν(A1_H) = k / 2` AND `ν(A2_H) = (ℓ - k) / 2`!!
  have hndA : A.Nodup := by
    have h1 := List.take_append_drop 1 cyc; have h2 := List.take_append_drop ℓ (cyc.drop 1)
    have hnd := hh.2.1; rw [← h1, List.nodup_append] at hnd; have hnd_d := hnd.2.1
    rw [← h2, List.nodup_append] at hnd_d; exact hnd_d.1
  have hltA : ∀ v ∈ A, v < H.n := fun v hv => by
    rcases (hA_iff v).mp hv with ⟨t, ht, rfl⟩; exact hairy_cyc_lt hh _ (List.getElem_mem _)
  have hndR : Vrest.Nodup := nodup_filter _ List.nodup_range
  have hltR : ∀ v ∈ Vrest, v < H.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hG_nu : G.nu = S.length + ℓ / 2 + (G.inducedSubgraph Vrest hndR hltR).nu := hsp.1
  have hdeg_Vrest : ∀ v ∈ Vrest, H.deg v = G.deg v := fun v hv => by
    have := deleteEdge_deg_eq hj v; simp [he_not_Vrest v hv] at this; exact this
  have hadj_Vrest : ∀ v ∈ Vrest, ∀ w, H.adj v w ↔ G.adj v w := fun v hv w => by
    rw [deleteEdge_adj_iff hj]; have hni := he_not_Vrest v hv
    refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
    · intro e; rw [e] at hni; simp [edgeIncident] at hni
    · intro e; rw [e] at hni; simp [edgeIncident] at hni
  -- Define `AH := A.filter (fun v => !(decide (H.deg v = 1) && (H.neighbors v).any (fun s => S.contains s)))`!
  let AH := A.filter (fun v => !(decide (H.deg v = 1) && (H.neighbors v).any (fun s => S.contains s)))
  have hndAH : AH.Nodup := nodup_filter _ hndA
  have hltAH : ∀ v ∈ AH, v < H.n := fun v hv => hltA v (List.mem_filter.mp hv).1
  have hAH_iff : ∀ v, v ∈ AH ↔ v ∈ A ∧ ¬ (H.deg v = 1 ∧ ∃ s ∈ S, H.adj s v) := by
    intro v; simp only [AH, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨hvA, hnL⟩; refine ⟨hvA, ?_⟩
      rintro ⟨hd1, s, hsS, hsv⟩
      have h1 : decide (H.deg v = 1) = true := decide_eq_true hd1
      have h2 : (H.neighbors v).any (fun x => S.contains x) = true :=
        List.any_eq_true.mpr ⟨s, (mem_neighbors_iff H v s).mpr (adj_symm hsv), List.contains_iff_mem.mpr hsS⟩
      rw [h1, h2] at hnL; cases hnL
    · rintro ⟨hvA, hnL⟩; refine ⟨hvA, ?_⟩
      cases hc : (decide (H.deg v = 1) && (H.neighbors v).any (fun s => S.contains s))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hc
        rcases hc with ⟨hd1, s, hsnb, hsS⟩
        exact hnL ⟨hd1, s, hsS, adj_symm ((mem_neighbors_iff H v s).mp hsnb)⟩
  have hsplitH := nu_split_three hS_H hndAH hltAH hndR hltR
    (fun v hv hmR => ((hVrest_iff v).mp hmR).2.1 (List.mem_filter.mp hv).1)
    (fun v => by
      constructor
      · rintro (h1 | h2)
        · rcases (hAH_iff v).mp h1 with ⟨hvA, hnL⟩
          have hvNotS : v ∉ S := fun hmS => by
            rcases (hA_iff v).mp hvA with ⟨t, ht, rfl⟩
            have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr (hS.2 _ hmS).2.2
            have h2 := hgap_deg2 t ht; omega
          exact ⟨hltA v hvA, hvNotS, hnL⟩
        · have h := (hVrest_iff v).mp h2
          refine ⟨h.1, h.2.2.1, ?_⟩
          rintro ⟨hd1, s, hsS, hsv⟩
          exact h.2.2.2 ⟨by rw [← hdeg_Vrest v h2]; exact hd1, s, hsS, ((deleteEdge_adj_iff hj s v).mp hsv).1⟩
      · rintro ⟨hv, hnS, hnL⟩
        by_cases hA : v ∈ A
        · exact Or.inl ((hAH_iff v).mpr ⟨hA, hnL⟩)
        · refine Or.inr ((hVrest_iff v).mpr ⟨hv, hA, hnS, ?_⟩)
          rintro ⟨hd1, s, hsS, hsv⟩
          have hni := he_ep_not_leaf v hd1
          have hdH : H.deg v = 1 := by
            have hd : H.deg v + (if edgeIncident (G.edges[j]'hj) v = true then 1 else 0) = G.deg v := deleteEdge_deg_eq hj v
            rw [hni] at hd; simp at hd; omega
          have hadjH : H.adj s v := (deleteEdge_adj_iff hj s v).mpr ⟨hsv,
            fun e => by rw [e] at hni; simp [edgeIncident] at hni,
            fun e => by rw [e] at hni; simp [edgeIncident] at hni⟩
          exact hnL ⟨hdH, s, hsS, hadjH⟩)
    (fun a ha b hb hab => by
      have haA := (List.mem_filter.mp ha).1
      rcases (hA_iff a).mp haA with ⟨t, ht, rfl⟩
      have hadjG := ((deleteEdge_adj_iff hj _ b).mp hab).1
      have hvs := (hVrest_iff b).mp hb
      rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 b hadjG with hN | hP | ⟨_, hd1⟩
      · by_cases hlast : t + 1 < ℓ
        · apply hvs.2.1; rw [hN]; simp only [Nat.mod_eq_of_lt (by omega : t + 1 + 1 < cyc.length)]; exact (hA_iff _).mpr ⟨t + 1, hlast, rfl⟩
        · apply hvs.2.2.1
          have hteq : t + 1 = ℓ := by omega
          rw [hN]
          have hmod : (t + 1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by rw [hteq]
          simp only [hmod]; exact hR_S
      · have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
          rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb_eq : b = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
        by_cases ht0 : t = 0
        · subst ht0; exact hvs.2.2.1 (hb_eq ▸ h0_S)
        · exact hvs.2.1 (hb_eq ▸ (hA_iff _).mpr ⟨t - 1, by omega, by congr 1; omega⟩)
      · have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 < cyc.length))).mpr ⟨b, (adj_lt hadjG).2, hadjG, hd1⟩
        have h2 := hgap_deg2 t ht; omega)
  have hR_nu : (G.inducedSubgraph Vrest hndR hltR).nu = (H.inducedSubgraph Vrest hndR hltR).nu :=
    inducedSubgraph_nu_eq_of_map id (by simp) (fun a ha b _ => (hadj_Vrest a ha b).symm)
  -- Helper: consecutive vertices `cyc[t+1], cyc[t+2]` inside `A` (`t + 1 < ℓ`) are adjacent in `H` iff `t + 1 ≠ k`!
  have hA_adjH : ∀ t (ht : t + 1 < ℓ), t + 1 ≠ k →
      H.adj (cyc[t + 1]'(by omega)) (cyc[t + 2]'(by omega)) := by
    intro t ht hne
    have hGk : G.adj (cyc[t + 1]'(by omega)) (cyc[t + 2]'(by omega)) := by
      have h1 := hh.2.2.2.1 (t + 1) (by omega)
      have hmod : (t + 1 + 1) % cyc.length = t + 2 := Nat.mod_eq_of_lt (by omega)
      have heq : cyc[(t + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[t + 2]'(by omega) := by simp only [hmod]
      rw [heq] at h1; exact h1
    apply (deleteEdge_adj_iff hj _ _).mpr; refine ⟨hGk, ?_, ?_⟩
    · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
      · exact hne (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq).symm)
      · have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.fst hEq)
        have h2 := nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq)
        by_cases hk1 : k + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hk1] at h1; omega
        · rw [show k + 1 = cyc.length by omega, Nat.mod_self] at h1; omega
    · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
      · have h1 := nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq)
        have h2 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.snd hEq)
        by_cases hk1 : k + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hk1] at h2; omega
        · rw [show k + 1 = cyc.length by omega, Nat.mod_self] at h2; omega
      · exact hne (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq).symm)
  -- Helper: compute `H.deg (cyc[t + 1])` and whether `cyc[t + 1] ∈ AH`!
  have hAH_spec : ∀ t (ht : t < ℓ),
      (cyc[t + 1]'(by omega) ∉ AH ↔ (t = 0 ∧ k = 1) ∨ (t + 1 = ℓ ∧ k + 1 = ℓ) ∨ (ℓ = 1 ∧ (k = 0 ∨ k = 1))) := by
    intro t ht
    have hvA : cyc[t + 1]'(by omega) ∈ A := (hA_iff _).mpr ⟨t, ht, rfl⟩
    have hd2 : G.deg (cyc[t + 1]'(by omega)) = 2 := hgap_deg2 t ht
    rw [hAH_iff, not_and, not_not]
    have hinc_iff : edgeIncident (G.edges[j]'hj) (cyc[t + 1]'(by omega)) = true ↔ t + 1 = k ∨ t = k := by
      rw [edgeIncident_iff]
      have hk1_eq : (k + 1) % cyc.length = t + 1 ↔ k = t := by
        by_cases hkl : k + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hkl]; omega
        · rw [show k + 1 = cyc.length by omega, Nat.mod_self]; omega
      constructor
      · intro h; rcases he with h' | h' <;> rw [h'] at h <;> dsimp only at h <;> rcases h with h1 | h1
        · left; exact (nodup_getElem_inj hh.2.1 (by omega) (by omega) h1).symm
        · right; exact (hk1_eq.mp (nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) h1)).symm
        · right; exact (hk1_eq.mp (nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) h1)).symm
        · left; exact (nodup_getElem_inj hh.2.1 (by omega) (by omega) h1).symm
      · rintro (rfl | rfl)
        · rcases he with h' | h' <;> rw [h'] <;> simp
        · rcases he with h' | h' <;> rw [h']
          · right; dsimp only; congr 1; exact Nat.mod_eq_of_lt (by omega)
          · left; dsimp only; congr 1; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro hL; rcases hL hvA with ⟨hd1, s, hsS, hsv⟩
      have hde : H.deg (cyc[t + 1]'(by omega)) + (if edgeIncident (G.edges[j]'hj) (cyc[t + 1]'(by omega)) = true then 1 else 0) =
          G.deg (cyc[t + 1]'(by omega)) := deleteEdge_deg_eq hj (cyc[t + 1]'(by omega))
      have hinc : edgeIncident (G.edges[j]'hj) (cyc[t + 1]'(by omega)) = true := by
        cases hc : edgeIncident (G.edges[j]'hj) (cyc[t + 1]'(by omega))
        · simp [hc] at hde; omega
        · rfl
      have htk := hinc_iff.mp hinc
      -- `s ∈ S` is adjacent to `cyc[t + 1]` in `H` (and hence in `G`), so `s` MUST be `cyc[0]` (`t = 0`) OR `cyc[(ℓ+1)%m]` (`t + 1 = ℓ`)!
      have hadjG := ((deleteEdge_adj_iff hj s _).mp hsv).1
      rcases (hairy_cyc_neighbors hh (by omega : t + 1 < cyc.length)).2.2.2.2 s (adj_symm hadjG) with hN | hP | ⟨_, hsd1⟩
      · -- `s = cyc[(t + 2) % m]`, so `t + 1 = ℓ` (otherwise `s ∈ A`, contradicting `G.deg s = 2` vs `s ∈ S`)!
        have htl : t + 1 = ℓ := by
          apply Classical.byContradiction; intro hne
          have hmod : (t + 1 + 1) % cyc.length = t + 1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hs_eq : s = cyc[t + 1 + 1]'(by omega) := by rw [hN]; simp only [hmod]
          have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t + 1 + 1 < cyc.length))).mpr (hs_eq ▸ (hS.2 s hsS).2.2)
          have h2 := hgap_deg2 (t + 1) (by omega); omega
        rcases htk with h1 | h2
        · -- `k = t + 1 = ℓ` → `s = cyc[(ℓ+1)%m] = cyc[(k+1)%m]`, so edge `(cyc[t+1], s)` WAS the deleted edge `j`, contradicting `H.adj s cyc[t+1]`!
          exfalso; have := (deleteEdge_adj_iff hj s (cyc[t + 1]'(by omega))).mp hsv
          have hsk1 : s = cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by rw [hN]; congr 1; simp only [h1]
          have htk' : cyc[t + 1]'(by omega) = cyc[k]'(by omega) := by congr 1
          rw [hsk1, htk'] at this; rcases he with h' | h'
          · exact this.2.2 h'
          · exact this.2.1 h'
        · by_cases hℓ1 : ℓ = 1
          · exact Or.inr (Or.inr ⟨hℓ1, Or.inl (by omega)⟩)
          · exact Or.inr (Or.inl ⟨htl, by omega⟩)
      · -- `s = cyc[t]`, so `t = 0`!
        have hmod : (t + 1 + cyc.length - 1) % cyc.length = t := by
          rw [show t + 1 + cyc.length - 1 = t + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs_eq : s = cyc[t]'(by omega) := by rw [hP]; simp only [hmod]
        have ht0 : t = 0 := by
          apply Classical.byContradiction; intro hne
          have h3 := (hairy_isHub_iff hh (List.getElem_mem (by omega : t < cyc.length))).mpr (hs_eq ▸ (hS.2 s hsS).2.2)
          have h2 := hgap_deg2 (t - 1) (by omega)
          have heq : cyc[t - 1 + 1]'(by omega) = cyc[t]'(by omega) := by congr 1; omega
          rw [heq] at h2; omega
        rcases htk with h1 | h2
        · by_cases hℓ1 : ℓ = 1
          · exact Or.inr (Or.inr ⟨hℓ1, Or.inr (by omega)⟩)
          · exact Or.inl ⟨ht0, by omega⟩
        · exfalso; have := (deleteEdge_adj_iff hj s (cyc[t + 1]'(by omega))).mp hsv
          have hsk : s = cyc[k]'(by omega) := by rw [hs_eq]; simp only [h2]
          have htk1 : cyc[t + 1]'(by omega) = cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsk, htk1] at this; rcases he with h' | h'
          · exact this.2.1 h'
          · exact this.2.2 h'
      · have := (hS.2 s hsS).2.1; omega
    · intro hcase _
      have htk : t + 1 = k ∨ t = k := by rcases hcase with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, rfl | rfl⟩ <;> omega
      have hd1 : H.deg (cyc[t + 1]'(by omega)) = 1 := by
        have hd : H.deg (cyc[t + 1]'(by omega)) + (if edgeIncident (G.edges[j]'hj) (cyc[t + 1]'(by omega)) = true then 1 else 0) =
            G.deg (cyc[t + 1]'(by omega)) := deleteEdge_deg_eq hj (cyc[t + 1]'(by omega))
        rw [hinc_iff.mpr htk] at hd; simp at hd; omega
      refine ⟨hd1, ?_⟩
      rcases hcase with ⟨rfl, rfl⟩ | ⟨htl, hkl⟩ | ⟨hℓ1, rfl | rfl⟩
      · -- `t = 0, k = 1`: `s = cyc[0] ∈ S`, edge `(cyc[0], cyc[1])` ≠ `e_j = (cyc[1], cyc[2 % m])`!
        refine ⟨cyc[0]'(by omega), h0_S, (deleteEdge_adj_iff hj _ _).mpr ⟨by
          have h1 := hh.2.2.2.1 0 (by omega); simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < cyc.length)] at h1; exact h1, ?_, ?_⟩⟩
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq)) (by omega)
          · have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.fst hEq)
            rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < cyc.length)] at h1; omega
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.snd hEq)
            rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < cyc.length)] at h1; omega
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq)) (by omega)
      · -- `t + 1 = ℓ, k + 1 = ℓ`: `s = cyc[(ℓ + 1) % m] ∈ S`!
        have hkne : k ≠ (ℓ + 1) % cyc.length := by
          by_cases hlt : ℓ + 1 < cyc.length
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show ℓ + 1 = cyc.length by omega, Nat.mod_self]; omega
        refine ⟨cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), hR_S, (deleteEdge_adj_iff hj _ _).mpr ⟨by
          have h1 := hh.2.2.2.1 (t + 1) (by omega)
          have hmod : (t + 1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by congr 1; omega
          have heq : cyc[(t + 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by simp only [hmod]
          rw [heq] at h1; exact adj_symm h1, ?_, ?_⟩⟩
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · exact hkne (nodup_getElem_inj hh.2.1 (by omega) (Nat.mod_lt _ (by omega)) (congrArg Prod.fst hEq))
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq)) (by omega)
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq)) (by omega)
          · exact hkne (nodup_getElem_inj hh.2.1 (by omega) (Nat.mod_lt _ (by omega)) (congrArg Prod.snd hEq))
      · -- `ℓ = 1, k = 0`: `t = 0`, `s = cyc[2 % m] ∈ S`!
        have ht0 : t = 0 := by omega
        subst ht0
        refine ⟨cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), hR_S, (deleteEdge_adj_iff hj _ _).mpr ⟨by
          have h1 := hh.2.2.2.1 1 (by omega)
          have hmod : (1 + 1) % cyc.length = (ℓ + 1) % cyc.length := by rw [hℓ1]
          have heq : cyc[(1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by simp only [hmod]
          rw [heq] at h1; exact adj_symm h1, ?_, ?_⟩⟩
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · have h1 := nodup_getElem_inj hh.2.1 (by omega) (Nat.mod_lt _ (by omega)) (congrArg Prod.fst hEq)
            rw [hℓ1, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · have h1 := nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq); omega
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · have h1 := nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq); omega
          · have h1 := nodup_getElem_inj hh.2.1 (by omega) (Nat.mod_lt _ (by omega)) (congrArg Prod.snd hEq)
            rw [hℓ1, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · -- `ℓ = 1, k = 1`: `t = 0`, `s = cyc[0] ∈ S`!
        have ht0 : t = 0 := by omega
        subst ht0
        refine ⟨cyc[0]'(by omega), h0_S, (deleteEdge_adj_iff hj _ _).mpr ⟨by
          have h1 := hh.2.2.2.1 0 (by omega); simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < cyc.length)] at h1; exact h1, ?_, ?_⟩⟩
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.fst hEq)) (by omega)
          · have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.fst hEq)
            rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < cyc.length)] at h1; omega
        · intro hEq; rcases he with h' | h' <;> rw [h'] at hEq
          · have h1 := nodup_getElem_inj hh.2.1 (Nat.mod_lt _ (by omega)) (by omega) (congrArg Prod.snd hEq)
            rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < cyc.length)] at h1; omega
          · exact absurd (nodup_getElem_inj hh.2.1 (by omega) (by omega) (congrArg Prod.snd hEq)) (by omega)
  refine ⟨hS_H, ?_, ?_⟩
  · -- Case `k = 0 ∨ k = ℓ`:
    intro hk_end
    by_cases hℓ1 : ℓ ≤ 1
    · -- `ℓ = 0` or `ℓ = 1`: `AH = []`, so `AH.nu = 0 = ℓ / 2`!
      have hAH_nil : AH.length = 0 := by
        cases h : AH with
        | nil => rfl
        | cons x _ =>
          have hx : x ∈ AH := by rw [h]; exact List.mem_cons_self ..
          rcases (hA_iff x).mp (List.mem_filter.mp hx).1 with ⟨t, ht, rfl⟩
          have h1 : ℓ = 1 := by omega
          exact ((hAH_spec t ht).mpr (Or.inr (Or.inr ⟨h1, by omega⟩)) hx).elim
      have hAH_nu : (H.inducedSubgraph AH hndAH hltAH).nu = 0 := nu_eq_zero_of_n_zero hAH_nil
      rw [hAH_nu] at hsplitH
      have hdiv0 : ℓ / 2 = 0 := by omega
      change H.nu = G.nu; omega
    · -- `ℓ ≥ 2`: `AH = A`, and EVERY edge `(cyc[t+1], cyc[t+2])` (`t + 1 < ℓ`) survives in `H`!
      have hAH_eq : AH = A := by
        apply List.filter_eq_self.mpr; intro v hv
        rcases (hA_iff v).mp hv with ⟨t, ht, rfl⟩
        have hmem : cyc[t + 1]'(by omega) ∈ AH := by
          apply Classical.byContradiction; intro hnot
          have := (hAH_spec t ht).mp hnot; omega
        exact (List.mem_filter.mp hmem).2
      have hAH_nu : (H.inducedSubgraph AH hndAH hltAH).nu = ℓ / 2 := by
        have hlen : AH.length = ℓ := by rw [hAH_eq]; simp [A]; omega
        rw [inducedSubgraph_path_nu hndAH hltAH, hlen]
        intro t ht
        have ht' : t + 1 < ℓ := by omega
        have hg1 : AH[t]'(by omega) = cyc[t + 1]'(by omega) := by simp [hAH_eq, A]
        have hg2 : AH[t + 1]'ht = cyc[t + 2]'(by omega) := by
          simp only [hAH_eq, A, List.getElem_take, List.getElem_drop]; congr 1; omega
        rw [hg1, hg2]
        exact hA_adjH t ht' (by omega)
      rw [hAH_nu] at hsplitH
      change H.nu = G.nu; omega
  · -- Case `1 ≤ k ∧ k < ℓ`: split `AH` into `P1` (prefix before `k`, length `k` if `k ≥ 2`, `0` if `k = 1`)
    -- and `P2` (suffix after `k`, length `ℓ - k` if `ℓ - k ≥ 2`, `0` if `ℓ - k = 1`), NO `H`-edge between `P1` and `P2`!
    rintro ⟨hk1, hkl⟩
    let P1 := AH.filter (fun v => (A.take k).contains v)
    let P2 := AH.filter (fun v => !(A.take k).contains v)
    -- Show `P1` is adjacency-closed inside `H_AH := H.inducedSubgraph AH`, and compute `P1.nu = k / 2`, `P2.nu = (ℓ - k) / 2`!
    have hA_len : A.length = ℓ := by simp [A]; omega
    have hA_get : ∀ t (ht : t < ℓ), A[t]'(by omega) = cyc[t + 1]'(by omega) := fun t ht => by simp [A]
    have htake_iff : ∀ t (ht : t < ℓ), cyc[t + 1]'(by omega) ∈ A.take k ↔ t < k := by
      intro t ht; constructor
      · intro h; rcases List.getElem_of_mem h with ⟨i, hi, hgi⟩
        have hi' : i < k := by simp at hi; omega
        have h1 : (A.take k)[i]'hi = cyc[i + 1]'(by omega) := by simp [A]
        rw [h1] at hgi
        have := nodup_getElem_inj hh.2.1 (by omega) (by omega) hgi; omega
      · intro htk
        have h1 : (A.take k)[t]'(by simp; omega) = cyc[t + 1]'(by omega) := by simp [A]
        rw [← h1]; exact List.getElem_mem (by simp; omega)
    let H_AH := H.inducedSubgraph AH hndAH hltAH
    let I1 := (List.range H_AH.n).filter (fun i => (A.take k).contains (AH.getD i 0))
    have hI1_nd : I1.Nodup := nodup_filter _ List.nodup_range
    have hI1_lt : ∀ i ∈ I1, i < H_AH.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hI1_closed : ∀ i ∈ I1, ∀ j', H_AH.adj i j' → j' ∈ I1 := by
      intro i hi j' hij'
      have hi_lt : i < AH.length := hI1_lt i hi
      have hj'_lt : j' < AH.length := (adj_lt hij').2
      have hAi := (List.mem_filter.mp (List.getElem_mem hi_lt)).1
      have hAj := (List.mem_filter.mp (List.getElem_mem hj'_lt)).1
      rcases (hA_iff _).mp hAi with ⟨ti, hti, hgi⟩
      rcases (hA_iff _).mp hAj with ⟨tj, htj, hgj⟩
      have hti_lt_k : ti < k := by
        have h1 := (List.mem_filter.mp hi).2
        rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hi_lt, hgi] at h1
        exact (htake_iff ti hti).mp h1
      have hadjH : H.adj (cyc[ti + 1]'(by omega)) (cyc[tj + 1]'(by omega)) := by
        rw [← hgi, ← hgj]; exact (inducedSubgraph_adj hi_lt hj'_lt).mp hij'
      have hadjG := ((deleteEdge_adj_iff hj _ _).mp hadjH).1
      rcases hh.2.2.2.2.1 (ti + 1) (by omega) (tj + 1) (by omega) hadjG with h1 | h2
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        -- `tj + 1 = ti + 2`, so `tj = ti + 1`; could `tj = k` (`ti + 1 = k`)? NO, edge `(cyc[k], cyc[k+1])` was DELETED!
        have htj_lt_k : tj < k := by
          by_cases htk : ti + 1 = k
          · exfalso; have hnot := (deleteEdge_adj_iff hj _ _).mp hadjH
            have h1' : cyc[ti + 1]'(by omega) = cyc[k]'(by omega) := by congr 1
            have h2' : cyc[tj + 1]'(by omega) = cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
              congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [h1', h2'] at hnot; rcases he with h' | h'
            · exact hnot.2.1 h'
            · exact hnot.2.2 h'
          · omega
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hj'_lt, by
          rw [List.contains_iff_mem, getD_eq_getElem AH j' 0 hj'_lt, hgj]; exact (htake_iff tj htj).mpr htj_lt_k⟩
      · have htj_lt_k : tj < k := by
          by_cases hlt : tj + 2 < cyc.length
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [show tj + 1 + 1 = cyc.length by omega, Nat.mod_self] at h2; omega
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hj'_lt, by
          rw [List.contains_iff_mem, getD_eq_getElem AH j' 0 hj'_lt, hgj]; exact (htake_iff tj htj).mpr htj_lt_k⟩
    have hAH_split := nu_induced_split_of_closed hI1_nd hI1_lt hI1_closed
    let I2 := (List.range H_AH.n).filter (fun i => !I1.contains i)
    have hI2_nd : I2.Nodup := nodup_filter _ List.nodup_range
    have hI2_lt : ∀ i ∈ I2, i < H_AH.n := fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
    -- `H_AH.inducedSubgraph I1 ≅ H.inducedSubgraph (A.take k)` when `k ≥ 2`, else `I1 = []` (`nu = 0 = 1/2`)!
    have hI1_nu : (H_AH.inducedSubgraph I1 hI1_nd hI1_lt).nu = k / 2 := by
      by_cases hk2 : k = 1
      · have hI1_nil : I1.length = 0 := by
          cases h : I1 with
          | nil => rfl
          | cons i _ =>
            have hi : i ∈ I1 := by rw [h]; exact List.mem_cons_self ..
            have hilt : i < AH.length := List.mem_range.mp (List.mem_filter.mp hi).1
            have hmem := List.getElem_mem hilt
            rcases (hA_iff _).mp (List.mem_filter.mp hmem).1 with ⟨t, ht, hgt⟩
            have htk := (htake_iff t ht).mp (by have := (List.mem_filter.mp hi).2; rwa [List.contains_iff_mem, getD_eq_getElem AH i 0 hilt, hgt] at this)
            have ht0 : t = 0 := by omega
            exact ((hAH_spec t ht).mpr (Or.inl ⟨ht0, hk2⟩) (hgt ▸ hmem)).elim
        rw [nu_eq_zero_of_n_zero hI1_nil, hk2]
      · -- `k ≥ 2`: `H_AH.inducedSubgraph I1 ≅ H.inducedSubgraph (A.take k)`!
        have htake_sub_AH : ∀ v ∈ A.take k, v ∈ AH := fun v hv => by
          have hvA : v ∈ A := by have := List.take_append_drop k A; rw [← this, List.mem_append]; exact Or.inl hv
          rcases (hA_iff v).mp hvA with ⟨t, ht, rfl⟩
          have htk := (htake_iff t ht).mp hv
          apply Classical.byContradiction; intro hnot
          have := (hAH_spec t ht).mp hnot; omega
        have hndT : (A.take k).Nodup := by
          have := List.take_append_drop k A; rw [← this, List.nodup_append] at hndA; exact hndA.1
        have hltT : ∀ v ∈ A.take k, v < H.n := fun v hv => hltAH v (htake_sub_AH v hv)
        have hI1_len : I1.length = (A.take k).length := by
          have hmap_nd : (I1.map (fun i => AH.getD i 0)).Nodup := by
            have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < AH.length) → (L.map (fun i => AH.getD i 0)).Nodup := by
              intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
                intro hL hltL; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
                rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
                have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
                rw [getD_eq_getElem AH b 0 hb', getD_eq_getElem AH a 0 ha] at hba
                exact hL.1 ((nodup_getElem_inj hndAH hb' ha hba) ▸ hb)
            exact haux I1 hI1_nd hI1_lt
          have hiff : ∀ v, v ∈ I1.map (fun i => AH.getD i 0) ↔ v ∈ A.take k := by
            intro v; rw [List.mem_map]; constructor
            · rintro ⟨i, hi, rfl⟩; exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
            · intro hv; rcases List.getElem_of_mem (htake_sub_AH v hv) with ⟨i, hi, hgi⟩
              exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hi, hgi]; exact hv⟩,
                     by rw [getD_eq_getElem AH i 0 hi, hgi]⟩
          simpa [List.length_map] using nodup_length_eq hmap_nd hndT hiff
        have hiso1 : GraphIso (H_AH.inducedSubgraph I1 hI1_nd hI1_lt) (H.inducedSubgraph (A.take k) hndT hltT) := by
          refine graphIso_of_vertBij ?_ (fun a => findPosAux (A.take k) 0 (AH.getD (I1.getD a 0) 0))
                                    (fun b => findPosAux I1 0 (findPosAux AH 0 ((A.take k).getD b 0))) ?_ ?_ ?_ ?_ ?_
          · exact hI1_len
          · intro a ha
            have haI : a < I1.length := ha
            have hi : I1[a]'haI < AH.length := hI1_lt _ (List.getElem_mem haI)
            have hvT : AH[I1[a]'haI]'hi ∈ A.take k := by
              have := (List.mem_filter.mp (List.getElem_mem haI)).2
              rwa [List.contains_iff_mem, getD_eq_getElem AH _ 0 hi] at this
            rcases List.getElem_of_mem hvT with ⟨b, hb, hgb⟩
            rw [getD_eq_getElem I1 a 0 haI, getD_eq_getElem AH _ 0 hi, ← hgb]
            change findPosAux (A.take k) 0 ((A.take k)[b]'hb) < (A.take k).length
            rw [findPosAux_get hndT 0 b hb]; omega
          · intro b hb
            have hbT : b < (A.take k).length := hb
            rcases List.getElem_of_mem (htake_sub_AH _ (List.getElem_mem hbT)) with ⟨i, hi, hgi⟩
            have hiI : i ∈ I1 := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hi, hgi]; exact List.getElem_mem hbT⟩
            rcases List.getElem_of_mem hiI with ⟨a, ha, hga⟩
            rw [getD_eq_getElem (A.take k) b 0 hbT, ← hgi]
            have hfp : findPosAux AH 0 (AH[i]'hi) = i := by simpa using findPosAux_get hndAH 0 i hi
            rw [hfp, ← hga]
            change findPosAux I1 0 (I1[a]'ha) < I1.length
            rw [findPosAux_get hI1_nd 0 a ha]; omega
          · intro a ha
            have haI : a < I1.length := ha
            have hi : I1[a]'haI < AH.length := hI1_lt _ (List.getElem_mem haI)
            have hvT : AH[I1[a]'haI]'hi ∈ A.take k := by
              have := (List.mem_filter.mp (List.getElem_mem haI)).2
              rwa [List.contains_iff_mem, getD_eq_getElem AH _ 0 hi] at this
            rcases List.getElem_of_mem hvT with ⟨b, hb, hgb⟩
            rw [getD_eq_getElem I1 a 0 haI, getD_eq_getElem AH _ 0 hi, ← hgb]
            have hf1 : findPosAux (A.take k) 0 ((A.take k)[b]'hb) = b := by simpa using findPosAux_get hndT 0 b hb
            rw [hf1, getD_eq_getElem (A.take k) b 0 hb, hgb]
            have hf2 : findPosAux AH 0 (AH[I1[a]'haI]'hi) = I1[a]'haI := by simpa using findPosAux_get hndAH 0 (I1[a]'haI) hi
            rw [hf2]; simpa using findPosAux_get hI1_nd 0 a haI
          · intro b hb
            have hbT : b < (A.take k).length := hb
            rcases List.getElem_of_mem (htake_sub_AH _ (List.getElem_mem hbT)) with ⟨i, hi, hgi⟩
            have hiI : i ∈ I1 := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
              rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hi, hgi]; exact List.getElem_mem hbT⟩
            rcases List.getElem_of_mem hiI with ⟨a, ha, hga⟩
            rw [getD_eq_getElem (A.take k) b 0 hbT, ← hgi]
            have hf1 : findPosAux AH 0 (AH[i]'hi) = i := by simpa using findPosAux_get hndAH 0 i hi
            rw [hf1, ← hga]
            have hf2 : findPosAux I1 0 (I1[a]'ha) = a := by simpa using findPosAux_get hI1_nd 0 a ha
            rw [hf2, getD_eq_getElem I1 a 0 ha, hga, getD_eq_getElem AH i 0 hi, hgi]
            simpa using findPosAux_get hndT 0 b hbT
          · intro a1 a2 ha1 ha2
            have hi1 : I1[a1]'ha1 < AH.length := hI1_lt _ (List.getElem_mem ha1)
            have hi2 : I1[a2]'ha2 < AH.length := hI1_lt _ (List.getElem_mem ha2)
            have hv1 : AH[I1[a1]'ha1]'hi1 ∈ A.take k := by
              have := (List.mem_filter.mp (List.getElem_mem ha1)).2; rwa [List.contains_iff_mem, getD_eq_getElem AH _ 0 hi1] at this
            have hv2 : AH[I1[a2]'ha2]'hi2 ∈ A.take k := by
              have := (List.mem_filter.mp (List.getElem_mem ha2)).2; rwa [List.contains_iff_mem, getD_eq_getElem AH _ 0 hi2] at this
            rcases List.getElem_of_mem hv1 with ⟨b1, hb1, hgb1⟩
            rcases List.getElem_of_mem hv2 with ⟨b2, hb2, hgb2⟩
            rw [getD_eq_getElem I1 a1 0 ha1, getD_eq_getElem I1 a2 0 ha2,
                getD_eq_getElem AH _ 0 hi1, getD_eq_getElem AH _ 0 hi2]
            have hf1 : findPosAux (A.take k) 0 (AH[I1[a1]'ha1]'hi1) = b1 := by rw [← hgb1]; simpa using findPosAux_get hndT 0 b1 hb1
            have hf2 : findPosAux (A.take k) 0 (AH[I1[a2]'ha2]'hi2) = b2 := by rw [← hgb2]; simpa using findPosAux_get hndT 0 b2 hb2
            rw [hf1, hf2, inducedSubgraph_adj ha1 ha2, inducedSubgraph_adj hi1 hi2, inducedSubgraph_adj hb1 hb2, hgb1, hgb2]
        rw [nu_eq_of_graphIso hiso1]
        have hlenT : (A.take k).length = k := by simp [hA_len]; omega
        rw [inducedSubgraph_path_nu hndT hltT, hlenT]
        intro t ht
        have ht' : t + 1 < k := by omega
        have hg1 : (A.take k)[t]'(by omega) = cyc[t + 1]'(by omega) := by simp [A]
        have hg2 : (A.take k)[t + 1]'ht = cyc[t + 2]'(by omega) := by
          simp only [List.getElem_take, A, List.getElem_drop]; congr 1; omega
        rw [hg1, hg2]; exact hA_adjH t (by omega) (by omega)
    -- Symmetrically `H_AH.inducedSubgraph I2 ≅ H.inducedSubgraph (A.drop k)` when `ℓ - k ≥ 2`, else `I2 = []` (`nu = 0 = 1/2`)!
    have hI2_nu : (H_AH.inducedSubgraph I2 hI2_nd hI2_lt).nu = (ℓ - k) / 2 := by
      have hdrop_iff : ∀ v ∈ A, (v ∈ A.drop k ↔ v ∉ A.take k) := fun v hv => by
        have hspA := List.take_append_drop k A
        have hnd_sp := hndA; rw [← hspA, List.nodup_append] at hnd_sp
        constructor
        · intro hd ht; exact hnd_sp.2.2 v ht v hd rfl
        · intro hnt; rw [← hspA, List.mem_append] at hv; exact hv.resolve_left hnt
      by_cases hlk2 : ℓ - k = 1
      · have hI2_nil : I2.length = 0 := by
          cases h : I2 with
          | nil => rfl
          | cons i _ =>
            have hi : i ∈ I2 := by rw [h]; exact List.mem_cons_self ..
            have hilt : i < AH.length := List.mem_range.mp (List.mem_filter.mp hi).1
            have hnotI1 : i ∉ I1 := fun hm' => by have := (List.mem_filter.mp hi).2; rw [List.contains_iff_mem.mpr hm'] at this; cases this
            have hmem := List.getElem_mem hilt
            rcases (hA_iff _).mp (List.mem_filter.mp hmem).1 with ⟨t, ht, hgt⟩
            have hnotT : cyc[t + 1]'(by omega) ∉ A.take k := fun hmT =>
              hnotI1 (List.mem_filter.mpr ⟨List.mem_range.mpr hilt, by rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hilt, hgt]; exact hmT⟩)
            have ht_ge : k ≤ t := by
              apply Classical.byContradiction; intro hlt
              exact hnotT ((htake_iff t ht).mpr (by omega))
            exact ((hAH_spec t ht).mpr (Or.inr (Or.inl ⟨by omega, by omega⟩)) (hgt ▸ hmem)).elim
        rw [nu_eq_zero_of_n_zero hI2_nil, hlk2]
      · have hdrop_sub_AH : ∀ v ∈ A.drop k, v ∈ AH := fun v hv => by
          have hvA : v ∈ A := by have := List.take_append_drop k A; rw [← this, List.mem_append]; exact Or.inr hv
          rcases (hA_iff v).mp hvA with ⟨t, ht, rfl⟩
          have hnotT : cyc[t + 1]'(by omega) ∉ A.take k := (hdrop_iff _ hvA).mp hv
          have ht_ge : k ≤ t := by apply Classical.byContradiction; intro hlt; exact hnotT ((htake_iff t ht).mpr (by omega))
          apply Classical.byContradiction; intro hnot
          have := (hAH_spec t ht).mp hnot; omega
        have hndD : (A.drop k).Nodup := by
          have := List.take_append_drop k A; rw [← this, List.nodup_append] at hndA; exact hndA.2.1
        have hltD : ∀ v ∈ A.drop k, v < H.n := fun v hv => hltAH v (hdrop_sub_AH v hv)
        have hI2_iff_D : ∀ i (hi : i < AH.length), i ∈ I2 ↔ AH[i]'hi ∈ A.drop k := by
          intro i hi; simp only [I2, List.mem_filter, List.mem_range, Bool.not_eq_true']
          have hvA := (List.mem_filter.mp (List.getElem_mem hi)).1
          rw [hdrop_iff _ hvA]
          constructor
          · rintro ⟨_, hni1⟩ hmT
            have hi1 : i ∈ I1 := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [List.contains_iff_mem, getD_eq_getElem AH i 0 hi]; exact hmT⟩
            rw [List.contains_iff_mem.mpr hi1] at hni1; cases hni1
          · intro hnt; refine ⟨hi, ?_⟩
            cases hc : I1.contains i
            · rfl
            · have hi1 := List.contains_iff_mem.mp hc
              have hmT := List.contains_iff_mem.mp (List.mem_filter.mp hi1).2
              rw [getD_eq_getElem AH i 0 hi] at hmT; exact (hnt hmT).elim
        have hI2_len : I2.length = (A.drop k).length := by
          have hmap_nd : (I2.map (fun i => AH.getD i 0)).Nodup := by
            have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < AH.length) → (L.map (fun i => AH.getD i 0)).Nodup := by
              intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
                intro hL hltL; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hltL z (List.mem_cons_of_mem _ hz))⟩
                rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
                have ha := hltL a (List.mem_cons_self ..); have hb' := hltL b (List.mem_cons_of_mem _ hb)
                rw [getD_eq_getElem AH b 0 hb', getD_eq_getElem AH a 0 ha] at hba
                exact hL.1 ((nodup_getElem_inj hndAH hb' ha hba) ▸ hb)
            exact haux I2 hI2_nd hI2_lt
          have hiff : ∀ v, v ∈ I2.map (fun i => AH.getD i 0) ↔ v ∈ A.drop k := by
            intro v; rw [List.mem_map]; constructor
            · rintro ⟨i, hi, rfl⟩; have hilt := hI2_lt i hi; rw [getD_eq_getElem AH i 0 hilt]; exact (hI2_iff_D i hilt).mp hi
            · intro hv; rcases List.getElem_of_mem (hdrop_sub_AH v hv) with ⟨i, hi, hgi⟩
              exact ⟨i, (hI2_iff_D i hi).mpr (hgi ▸ hv), by rw [getD_eq_getElem AH i 0 hi, hgi]⟩
          simpa [List.length_map] using nodup_length_eq hmap_nd hndD hiff
        have hiso2 : GraphIso (H_AH.inducedSubgraph I2 hI2_nd hI2_lt) (H.inducedSubgraph (A.drop k) hndD hltD) := by
          refine graphIso_of_vertBij ?_ (fun a => findPosAux (A.drop k) 0 (AH.getD (I2.getD a 0) 0))
                                    (fun b => findPosAux I2 0 (findPosAux AH 0 ((A.drop k).getD b 0))) ?_ ?_ ?_ ?_ ?_
          · exact hI2_len
          · intro a ha
            have haI : a < I2.length := ha
            have hi : I2[a]'haI < AH.length := hI2_lt _ (List.getElem_mem haI)
            have hvD : AH[I2[a]'haI]'hi ∈ A.drop k := (hI2_iff_D _ hi).mp (List.getElem_mem haI)
            rcases List.getElem_of_mem hvD with ⟨b, hb, hgb⟩
            rw [getD_eq_getElem I2 a 0 haI, getD_eq_getElem AH _ 0 hi, ← hgb]
            change findPosAux (A.drop k) 0 ((A.drop k)[b]'hb) < (A.drop k).length
            rw [findPosAux_get hndD 0 b hb]; omega
          · intro b hb
            have hbD : b < (A.drop k).length := hb
            rcases List.getElem_of_mem (hdrop_sub_AH _ (List.getElem_mem hbD)) with ⟨i, hi, hgi⟩
            have hiI : i ∈ I2 := (hI2_iff_D i hi).mpr (hgi ▸ List.getElem_mem hbD)
            rcases List.getElem_of_mem hiI with ⟨a, ha, hga⟩
            rw [getD_eq_getElem (A.drop k) b 0 hbD, ← hgi]
            have hfp : findPosAux AH 0 (AH[i]'hi) = i := by simpa using findPosAux_get hndAH 0 i hi
            rw [hfp, ← hga]
            change findPosAux I2 0 (I2[a]'ha) < I2.length
            rw [findPosAux_get hI2_nd 0 a ha]; omega
          · intro a ha
            have haI : a < I2.length := ha
            have hi : I2[a]'haI < AH.length := hI2_lt _ (List.getElem_mem haI)
            have hvD : AH[I2[a]'haI]'hi ∈ A.drop k := (hI2_iff_D _ hi).mp (List.getElem_mem haI)
            rcases List.getElem_of_mem hvD with ⟨b, hb, hgb⟩
            rw [getD_eq_getElem I2 a 0 haI, getD_eq_getElem AH _ 0 hi, ← hgb]
            have hf1 : findPosAux (A.drop k) 0 ((A.drop k)[b]'hb) = b := by simpa using findPosAux_get hndD 0 b hb
            rw [hf1, getD_eq_getElem (A.drop k) b 0 hb, hgb]
            have hf2 : findPosAux AH 0 (AH[I2[a]'haI]'hi) = I2[a]'haI := by simpa using findPosAux_get hndAH 0 (I2[a]'haI) hi
            rw [hf2]; simpa using findPosAux_get hI2_nd 0 a haI
          · intro b hb
            have hbD : b < (A.drop k).length := hb
            rcases List.getElem_of_mem (hdrop_sub_AH _ (List.getElem_mem hbD)) with ⟨i, hi, hgi⟩
            have hiI : i ∈ I2 := (hI2_iff_D i hi).mpr (hgi ▸ List.getElem_mem hbD)
            rcases List.getElem_of_mem hiI with ⟨a, ha, hga⟩
            rw [getD_eq_getElem (A.drop k) b 0 hbD, ← hgi]
            have hf1 : findPosAux AH 0 (AH[i]'hi) = i := by simpa using findPosAux_get hndAH 0 i hi
            rw [hf1, ← hga]
            have hf2 : findPosAux I2 0 (I2[a]'ha) = a := by simpa using findPosAux_get hI2_nd 0 a ha
            rw [hf2, getD_eq_getElem I2 a 0 ha, hga, getD_eq_getElem AH i 0 hi, hgi]
            simpa using findPosAux_get hndD 0 b hbD
          · intro a1 a2 ha1 ha2
            have hi1 : I2[a1]'ha1 < AH.length := hI2_lt _ (List.getElem_mem ha1)
            have hi2 : I2[a2]'ha2 < AH.length := hI2_lt _ (List.getElem_mem ha2)
            rcases List.getElem_of_mem ((hI2_iff_D _ hi1).mp (List.getElem_mem ha1)) with ⟨b1, hb1, hgb1⟩
            rcases List.getElem_of_mem ((hI2_iff_D _ hi2).mp (List.getElem_mem ha2)) with ⟨b2, hb2, hgb2⟩
            rw [getD_eq_getElem I2 a1 0 ha1, getD_eq_getElem I2 a2 0 ha2,
                getD_eq_getElem AH _ 0 hi1, getD_eq_getElem AH _ 0 hi2]
            have hf1 : findPosAux (A.drop k) 0 (AH[I2[a1]'ha1]'hi1) = b1 := by rw [← hgb1]; simpa using findPosAux_get hndD 0 b1 hb1
            have hf2 : findPosAux (A.drop k) 0 (AH[I2[a2]'ha2]'hi2) = b2 := by rw [← hgb2]; simpa using findPosAux_get hndD 0 b2 hb2
            rw [hf1, hf2, inducedSubgraph_adj ha1 ha2, inducedSubgraph_adj hi1 hi2, inducedSubgraph_adj hb1 hb2, hgb1, hgb2]
        rw [nu_eq_of_graphIso hiso2]
        have hlenD : (A.drop k).length = ℓ - k := by simp [hA_len]
        rw [inducedSubgraph_path_nu hndD hltD, hlenD]
        intro t ht
        have ht' : t + 1 < ℓ - k := by omega
        have hg1 : (A.drop k)[t]'(by omega) = cyc[k + t + 1]'(by omega) := by
          simp only [List.getElem_drop, A, List.getElem_take]; congr 1; omega
        have hg2 : (A.drop k)[t + 1]'ht = cyc[k + t + 2]'(by omega) := by
          simp only [List.getElem_drop, A, List.getElem_take]; congr 1; omega
        rw [hg1, hg2]; exact hA_adjH (k + t) (by omega) (by omega)
    dsimp only [H_AH, I2, hI2_nd, hI2_lt] at hAH_split hI1_nu hI2_nu
    change H.nu + ℓ / 2 = G.nu + k / 2 + (ℓ - k) / 2
    omega

end FcKernel
