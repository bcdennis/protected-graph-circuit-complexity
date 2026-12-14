/-
  FcKernel/Theorem8.lean
  Theorem 8 (ALL Protected Unicyclic Graphs & ALL Protected Pseudoforests):
  For every finite graph `G` (`1 ≤ G.n`) where every connected component satisfies
  `|E_C| ≤ |V_C|` (pseudoforest, including every connected unicyclic graph), and for
  every valid leaf-adjacent hub set `S`:
    `ExactComplexity (pinSwitches (protectedFn G) S) (G.phi - S.length)`
  and in particular for unpinned `G`:
    `ExactComplexity (protectedFn G) G.phi`.

  Complete 4-step nested induction (`(cycleCount G, G.n + G.edges.length, hubCount G - S.length)`):
  - Base `cycleCount G = 0`: Theorem 7 (`theorem_7_pinned_forest_exact`).
  - Step 1: `pseudoforest_structure_dichotomy` — peel tree components (`disjoint_split` + Theorem 7)
    and star witnesses (`star_peel_conj_pin_step`).
  - Step 2: Pin all unpinned leaf-adjacent hubs via `PIN_1(x_v = 0)`.
  - Step 3: Exhaust the 4 structural reductions:
      3.1 Multi-leaf hub (`deg u ≥ 4`): `hairy_multi_leaf_iso` + `lemma_4C_pinned`.
      3.2 Single-hub even cycle component: `hairy_single_hub_even_iso` + `t6_disjoint_lemma_4B`.
      3.3 Even gap `ℓ ≥ 2` (covers single-hub odd cycles automatically): delete edge `(cyc[1], cyc[2])`.
      3.4 Double `0`-gap hub (`ℓL = ℓR = 0`): `PIN_1(p_i = 1)` via `hairy_del_leaf_nu`.
  - Step 4: Reduced pseudoforest — `first_gate_kill_of_bounds` + `pinSwitches_no_three_cof`
    across bare cycles, Type 1 cycle edges, Type 2 leaf switches, Type 3 gap switches (`s` even,
    `s` odd `ℓ ≥ 3`, `s` odd `ℓ = 1` via `hairy_ell1_pin_lb`), and Type 4 leaf edges
    (`b_i = 1`, `b_i = 0` Subcases 4a & 4b via `hairy_subcase4b_branch0_lb`).

  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_T8Helpers

namespace FcKernel

open Classical

/-! ## Section 1: Small Glue Helpers for Theorem 8 -/

theorem list_length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons x r ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [beq_iff_eq, hxa, ite_false, List.length_cons]
      have hmem : a ∈ r := by rw [List.mem_cons] at h; exact h.resolve_left (Ne.symm hxa)
      have := ih hmem; omega

theorem list_nodup_erase {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : l.Nodup) : (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x r ih =>
    rw [List.nodup_cons] at h
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simp [h.2]
    · simp only [beq_iff_eq, hxa, ite_false, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ih h.2⟩

theorem graphIso_deg_eq {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (v : Nat) (hv : v < G1.n) :
    G1.deg v = G2.deg (iso.vfwd v) := by
  rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
  have hmap_nd : ((G1.neighbors v).map iso.vfwd).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, u < G1.n) → (L.map iso.vfwd).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hlt; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have h1 := congrArg iso.vbwd hba
        rw [iso.v_left b (hlt b (List.mem_cons_of_mem _ hb)), iso.v_left a (hlt a (List.mem_cons_self ..))] at h1
        exact hL.1 (h1 ▸ hb)
    exact haux _ (neighbors_nodup G1 v) (fun u hu => (adj_lt ((mem_neighbors_iff G1 v u).mp hu)).2)
  have hiff : ∀ w, w ∈ (G1.neighbors v).map iso.vfwd ↔ w ∈ G2.neighbors (iso.vfwd v) := by
    intro w; rw [List.mem_map, mem_neighbors_iff]; constructor
    · rintro ⟨u, hu, rfl⟩
      have hadj := (mem_neighbors_iff G1 v u).mp hu
      exact (graphIso_adj_iff iso hv (adj_lt hadj).2).mp hadj
    · intro hadj
      have hw : w < G2.n := (adj_lt hadj).2
      refine ⟨iso.vbwd w, (mem_neighbors_iff G1 v _).mpr ?_, iso.v_right w hw⟩
      exact (graphIso_adj_iff iso hv (iso.vbwd_lt w hw)).mpr (by rw [iso.v_right w hw]; exact hadj)
  have hlen := nodup_length_eq hmap_nd (neighbors_nodup G2 (iso.vfwd v)) hiff
  rw [List.length_map] at hlen; exact hlen

/-- If `V` is a `Nodup` list of `G.n` vertices `< G.n`, then `G.inducedSubgraph V` is isomorphic to `G`. -/
theorem inducedSubgraph_full_iso {G : FinGraph} {V : List Nat}
    (hnd : V.Nodup) (hlt : ∀ v ∈ V, v < G.n) (hlen : V.length = G.n) :
    ∃ iso : GraphIso (G.inducedSubgraph V hnd hlt) G,
      ∀ (i : Nat) (hi : i < V.length), iso.vfwd i = V[i]'hi := by
  have hall : ∀ v < G.n, v ∈ V := fun v hv => by
    apply Classical.byContradiction; intro hnot
    have hsub : ∀ x ∈ V, x ∈ (List.range G.n).erase v := fun x hx =>
      (mem_erase_iff_of_nodup _ v x List.nodup_range).mpr ⟨List.mem_range.mpr (hlt x hx), fun e => hnot (e ▸ hx)⟩
    have hle := nodup_length_le_of_subset hnd hsub
    have her : ((List.range G.n).erase v).length + 1 = G.n := by
      have := list_length_erase_of_mem (List.mem_range.mpr hv)
      rw [List.length_range] at this; omega
    omega
  let vfwd (i : Nat) : Nat := V.getD i 0
  let vbwd (v : Nat) : Nat := findPosAux V 0 v
  have hvfwd_lt : ∀ i < (G.inducedSubgraph V hnd hlt).n, vfwd i < G.n := fun i hi => by
    change i < V.length at hi
    dsimp only [vfwd]; rw [getD_eq_getElem V i 0 hi]; exact hlt _ (List.getElem_mem hi)
  have hvbwd_lt : ∀ v < G.n, vbwd v < (G.inducedSubgraph V hnd hlt).n := fun v hv => by
    rcases List.getElem_of_mem (hall v hv) with ⟨i, hi, rfl⟩
    change findPosAux V 0 (V[i]'hi) < V.length
    rw [findPosAux_get hnd 0 i hi]; omega
  have hv_left : ∀ i < (G.inducedSubgraph V hnd hlt).n, vbwd (vfwd i) = i := fun i hi => by
    change i < V.length at hi
    dsimp only [vfwd, vbwd]; rw [getD_eq_getElem V i 0 hi]
    simpa using findPosAux_get hnd 0 i hi
  have hv_right : ∀ v < G.n, vfwd (vbwd v) = v := fun v hv => by
    rcases List.getElem_of_mem (hall v hv) with ⟨i, hi, rfl⟩
    dsimp only [vfwd, vbwd]
    have hfp : findPosAux V 0 (V[i]'hi) = i := by simpa using findPosAux_get hnd 0 i hi
    rw [hfp, getD_eq_getElem V i 0 hi]
  have hadj : ∀ a b, a < (G.inducedSubgraph V hnd hlt).n → b < (G.inducedSubgraph V hnd hlt).n →
      ((G.inducedSubgraph V hnd hlt).adj a b ↔ G.adj (vfwd a) (vfwd b)) := fun a b ha hb => by
    change a < V.length at ha; change b < V.length at hb
    dsimp only [vfwd]; rw [getD_eq_getElem V a 0 ha, getD_eq_getElem V b 0 hb]
    exact inducedSubgraph_adj ha hb
  refine ⟨graphIso_of_vertBij hlen vfwd vbwd hvfwd_lt hvbwd_lt hv_left hv_right hadj, fun i hi => ?_⟩
  simp only [graphIso_of_vertBij, vfwd]
  exact getD_eq_getElem V i 0 hi

/-- Compose two `GraphIso`s. -/
def graphIso_trans {G1 G2 G3 : FinGraph} (f : GraphIso G1 G2) (g : GraphIso G2 G3) :
    GraphIso G1 G3 :=
  { vn := f.vn.trans g.vn, en := f.en.trans g.en
    vfwd := fun v => g.vfwd (f.vfwd v), vbwd := fun v => f.vbwd (g.vbwd v)
    efwd := fun e => g.efwd (f.efwd e), ebwd := fun e => f.ebwd (g.ebwd e)
    vfwd_lt := fun v hv => g.vfwd_lt _ (f.vfwd_lt v hv)
    vbwd_lt := fun v hv => f.vbwd_lt _ (g.vbwd_lt v hv)
    v_left := fun v hv => by rw [g.v_left _ (f.vfwd_lt v hv), f.v_left v hv]
    v_right := fun v hv => by rw [f.v_right _ (g.vbwd_lt v hv), g.v_right v hv]
    efwd_lt := fun e he => g.efwd_lt _ (f.efwd_lt e he)
    ebwd_lt := fun e he => f.ebwd_lt _ (g.ebwd_lt e he)
    e_left := fun e he => by rw [g.e_left _ (f.efwd_lt e he), f.e_left e he]
    e_right := fun e he => by rw [f.e_right _ (g.ebwd_lt e he), g.e_right e he]
    inc_iff := fun j hj v hv => by
      have h1 := f.inc_iff j hj v hv
      have h2 := g.inc_iff (f.efwd j) (f.efwd_lt j hj) (f.vfwd v) (f.vfwd_lt v hv)
      exact h1.trans h2 }

/-- Essentiality of a leaf switch `w` whose hub `h ∈ S` has `2 ≤ G.deg h`. -/
theorem pinSwitches_dependsOn_leaf_switch {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    {h w : Nat} (hw : w < G.n) (h_adj_w : G.adj h w) (hw_deg : G.deg w = 1)
    (hh_deg2 : 2 ≤ G.deg h) :
    DependsOn (pinSwitches (protectedFn G) S) w := by
  have hw_not_S : w ∉ S := fun hm => by have := (hS.2 w hm).2.1; omega
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
  rcases adj_iff_exists_edge.mp h_adj_w with ⟨jw, hjw, hew⟩
  have honly_w : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = true → k = jw := by
    rcases deg_eq_one_elim hw_deg with ⟨k0, _, _, hall0⟩
    have hi0 : edgeIncident (G.edges[jw]'hjw) w = true := by rcases hew with h' | h' <;> simp [edgeIncident, h']
    have hjk := hall0 jw hjw hi0
    intro k hk hinc; exact (hall0 k hk hinc).trans hjk.symm
  -- Find an edge `j_other ≠ jw` incident to `h` (exists since `2 ≤ G.deg h`)!
  have hex_other : ∃ (k : Nat) (hk : k < G.edges.length), k ≠ jw ∧ edgeIncident (G.edges[k]'hk) h = true := by
    cases hL : incidentEdgeIdxs G.edges h with
    | nil => unfold FinGraph.deg at hh_deg2; rw [hL] at hh_deg2; simp at hh_deg2
    | cons j1 r =>
      cases r with
      | nil => unfold FinGraph.deg at hh_deg2; rw [hL] at hh_deg2; simp at hh_deg2
      | cons j2 t =>
        have hnd := incidentEdgeIdxs_nodup G.edges h; rw [hL] at hnd
        have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
        by_cases h1 : j1 = jw
        · have hm2 : j2 ∈ incidentEdgeIdxs G.edges h := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          rcases (mem_incidentEdgeIdxs_iff G.edges h j2).mp hm2 with ⟨hj2, hinc2⟩
          exact ⟨j2, hj2, by omega, hinc2⟩
        · have hm1 : j1 ∈ incidentEdgeIdxs G.edges h := by rw [hL]; exact List.mem_cons_self ..
          rcases (mem_incidentEdgeIdxs_iff G.edges h j1).mp hm1 with ⟨hj1, hinc1⟩
          exact ⟨j1, hj1, h1, hinc1⟩
  let env : Nat → Bool := fun y => y != (G.n + jw)
  refine ⟨env, ?_⟩
  have hf : pinSwitches (protectedFn G) S (update env w false) = false := by
    cases hc : pinSwitches (protectedFn G) S (update env w false)
    · rfl
    · exfalso; simp only [pinSwitches_eval] at hc
      rcases (protectedFn_iff G _).mp hc w hw with hsw | ⟨k, hk, hinc, hEk⟩
      · simp [hw_not_S, update] at hsw
      · have hkw := honly_w k hk hinc; subst hkw
        simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ w by omega, env] at hEk
  have ht : pinSwitches (protectedFn G) S (update env w true) = true := by
    simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
    by_cases hvw : v = w
    · rw [hvw]; left; simp [hw_not_S, update]
    · by_cases hvS : v ∈ S
      · by_cases hvh : v = h
        · rcases hex_other with ⟨k, hk, hkne, hinc⟩
          right; refine ⟨k, hk, hvh ▸ hinc, ?_⟩
          simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ w by omega, env, hkne]
        · rcases (hS.2 v hvS).2.2 with ⟨wv, _, hvwv, hwv_deg⟩
          have hwv_ne_w : wv ≠ w := fun e => hvh (eq_of_adj_leaf hw_deg h_adj_w (e ▸ hvwv))
          rcases adj_iff_exists_edge.mp hvwv with ⟨k, hk, hek⟩
          have hkne : k ≠ jw := fun e => by
            subst e; have hinc : edgeIncident (G.edges[k]'hk) w = true := by rcases hew with h' | h' <;> simp [edgeIncident, h']
            rcases hek with h' | h' <;> rw [h', edgeIncident_iff] at hinc <;> dsimp only at hinc <;>
            rcases hinc with a | a <;> first | exact (hvw a) | exact (hwv_ne_w a)
          have hinc_v : edgeIncident (G.edges[k]'hk) v = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
          right; refine ⟨k, hk, hinc_v, ?_⟩
          simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ w by omega, env, hkne]
      · left; simp [hvS, update, hvw, env, show v ≠ G.n + jw by omega]
  rw [hf, ht]; simp

/-- Reversal symmetry for Step 4 Type 4: if `h = cyc[ℓL + 1]` has flanking gaps `ℓL, ℓR ∈ {0} ∪ {odd}`
    and not both `0`, we may orient the cycle so **`ℓR' % 2 = 1`** and `(ℓL' = 0 ∨ ℓL' % 2 = 1)`! -/
theorem hairy_hub_wlog_odd_right {G : FinGraph} {u0 : Nat} {cyc : List Nat}
    (hh : IsHairyCycle G (compVerts G u0) cyc) {S : List Nat}
    {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ cyc.length)
    (hL_par : ℓL = 0 ∨ ℓL % 2 = 1) (hR_par : ℓR = 0 ∨ ℓR % 2 = 1)
    (hnot00 : ¬ (ℓL = 0 ∧ ℓR = 0))
    (hL_S : cyc[0]'(by omega) ∈ S)
    (h_S : cyc[ℓL + 1]'(by omega) ∈ S)
    (hR_S : cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL_deg2 : ∀ t (ht : t < ℓL), G.deg (cyc[t + 1]'(by omega)) = 2)
    (hAR_deg2 : ∀ t (ht : t < ℓR), G.deg (cyc[ℓL + 2 + t]'(by omega)) = 2) :
    ∃ (c' : List Nat) (ℓL' ℓR' : Nat) (hsum' : ℓL' + ℓR' + 2 ≤ c'.length),
      IsHairyCycle G (compVerts G u0) c' ∧
      ℓR' % 2 = 1 ∧ (ℓL' = 0 ∨ ℓL' % 2 = 1) ∧
      c'[0]'(by omega) ∈ S ∧
      c'[ℓL' + 1]'(by omega) = cyc[ℓL + 1]'(by omega) ∧
      c'[(ℓL' + ℓR' + 2) % c'.length]'(Nat.mod_lt _ (by omega)) ∈ S ∧
      (∀ t (ht : t < ℓL'), G.deg (c'[t + 1]'(by omega)) = 2) ∧
      (∀ t (ht : t < ℓR'), G.deg (c'[ℓL' + 2 + t]'(by omega)) = 2) := by
  rcases hR_par with rfl | hR_odd
  · -- `ℓR = 0`, so `ℓL % 2 = 1`! Reverse `cyc` and rotate so `cyc[(ℓL + 2) % m]` is at index 0!
    have hL_odd : ℓL % 2 = 1 := hL_par.resolve_left (fun h => hnot00 ⟨h, rfl⟩)
    have hm := hh.1
    let rev := cyc.reverse
    have hrev_len : rev.length = cyc.length := List.length_reverse
    let start := cyc.length - 1 - (ℓL + 2) % cyc.length
    let c' := cycRot rev start
    have hc'_len : c'.length = cyc.length := by rw [cycRot_length, hrev_len]
    have hget : ∀ k (hk : k < cyc.length),
        c'[k]'(by omega) = cyc[((ℓL + 2) % cyc.length + cyc.length - k) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
      intro k hk
      have h1 := cycRot_getElem (cyc := rev) (start := start) (t := k) (by omega) (by omega)
      have hmod_lt : (start + k) % rev.length < rev.length := Nat.mod_lt _ (by omega)
      have h2 : rev[(start + k) % rev.length]'hmod_lt = cyc[cyc.length - 1 - (start + k) % cyc.length]'(by omega) := by
        simp only [rev, List.getElem_reverse, hrev_len]
      have hidx : cyc.length - 1 - (start + k) % cyc.length = ((ℓL + 2) % cyc.length + cyc.length - k) % cyc.length := by
        let q := (ℓL + 2) % cyc.length
        have hq : q < cyc.length := Nat.mod_lt _ (by omega)
        have hs : start = cyc.length - 1 - q := rfl
        rw [hs]
        by_cases hlt : cyc.length - 1 - q + k < cyc.length
        · rw [Nat.mod_eq_of_lt hlt]
          have hge : q + cyc.length - k = cyc.length + (q - k) := by omega
          rw [hge, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · have hsub : cyc.length - 1 - q + k = cyc.length + (k - 1 - q) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [c']; rw [h1, h2]; simp only [hidx]
    refine ⟨c', 0, ℓL, by omega, isHairyCycle_rot (isHairyCycle_rev hh) start, hL_odd, Or.inl rfl, ?_, ?_, ?_, fun _ ht => by omega, ?_⟩
    · rw [hget 0 (by omega)]
      have hmod : ((ℓL + 2) % cyc.length + cyc.length - 0) % cyc.length = (ℓL + 0 + 2) % cyc.length := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      simp only [hmod]; exact hR_S
    · rw [hget 1 (by omega)]
      have hmod : ((ℓL + 2) % cyc.length + cyc.length - 1) % cyc.length = ℓL + 1 := by
        have h1 : (ℓL + 2) % cyc.length + cyc.length - 1 = (ℓL + 2) % cyc.length + (cyc.length - 1) := by omega
        rw [h1, mod_add_mod_left, show ℓL + 2 + (cyc.length - 1) = (ℓL + 1) + cyc.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
    · have hlt_m : (0 + ℓL + 2) % c'.length < cyc.length := by rw [hc'_len]; exact Nat.mod_lt _ (by omega)
      rw [hget _ hlt_m]
      have hmod : ((ℓL + 2) % cyc.length + cyc.length - (0 + ℓL + 2) % c'.length) % cyc.length = 0 := by
        rw [hc'_len, show 0 + ℓL + 2 = ℓL + 2 by omega, Nat.add_sub_cancel_left, Nat.mod_self]
      simp only [hmod]; exact hL_S
    · intro t ht
      rw [hget (0 + 2 + t) (by omega)]
      have hmod : ((ℓL + 2) % cyc.length + cyc.length - (0 + 2 + t)) % cyc.length = (ℓL - 1 - t) + 1 := by
        by_cases hlt : ℓL + 2 < cyc.length
        · rw [Nat.mod_eq_of_lt hlt, show ℓL + 2 + cyc.length - (0 + 2 + t) = cyc.length + (ℓL - t) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show ℓL + 2 = cyc.length by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod]; exact hAL_deg2 (ℓL - 1 - t) (by omega)
  · exact ⟨cyc, ℓL, ℓR, hsum, hh, hR_odd, hL_par, hL_S, rfl, hR_S, hAL_deg2, hAR_deg2⟩

/-- Helper: count of leaf-adjacent hubs (`2 ≤ deg v ∧ ∃ w, adj v w ∧ deg w = 1`). -/
noncomputable def hubCount (G : FinGraph) : Nat :=
  ((List.range G.n).filter (fun v => decide (2 ≤ G.deg v ∧ ∃ w < G.n, G.adj v w ∧ G.deg w = 1))).length

/-- Step 4 Type 4 Branch 1 (`b_i = true`): deleting hub `h` and its leaf `w` yields `FcLB ≥ N - 4`. -/
theorem hairy_step4_type4_branch1 {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    (hS_deg_eq3 : ∀ s ∈ S, G.deg s = 3)
    (ih_del2 : ∀ (u1 : Nat) (hu1 : u1 < G.n) (u2 : Nat) (hu2 : u2 < (G.deleteVertex u1 hu1).n) (S2 : List Nat),
      ValidPinnedSet ((G.deleteVertex u1 hu1).deleteVertex u2 hu2) S2 →
      FcLB (pinSwitches (protectedFn ((G.deleteVertex u1 hu1).deleteVertex u2 hu2)) S2)
           (((G.deleteVertex u1 hu1).deleteVertex u2 hu2).phi - S2.length))
    {u0 : Nat} {c' : List Nat} {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ c'.length)
    (hh' : IsHairyCycle G (compVerts G u0) c')
    (hL_S : c'[0]'(by omega) ∈ S)
    (hh_S' : c'[ℓL + 1]'(by omega) ∈ S)
    {j w : Nat} (hj : j < G.edges.length) (hw : w < G.n) (hw_deg : G.deg w = 1)
    (he_hw' : G.edges[j]'hj = (c'[ℓL + 1]'(by omega), w) ∨ G.edges[j]'hj = (w, c'[ℓL + 1]'(by omega))) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) (G.n + j) true) (G.phi - S.length - 4) := by
  let h := c'[ℓL + 1]'(by omega)
  have hh_deg3' : G.deg h = 3 := hS_deg_eq3 h hh_S'
  have h_adj_w' : G.adj h w := adj_iff_exists_edge.mpr ⟨j, hj, he_hw'⟩
  have hw_not_S : w ∉ S := fun hm' => by have := hS_deg_eq3 w hm'; omega
  have hw_only_h : ∀ z, G.adj w z → z = h := fun z hz => eq_of_adj_leaf hw_deg h_adj_w' (adj_symm hz)
  have hh_ne_w : h ≠ w := adj_ne h_adj_w'
  have hGn5 : 5 ≤ G.n := by
    rcases (hS.2 _ hL_S).2.2 with ⟨wL, hwL, hhL_wL, hwL_deg⟩
    have hwL_not : wL ∉ c' := fun hm' => by
      rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
    have hw_not : w ∉ c' := fun hm' => by
      rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
    have hL_ne_h : c'[0]'(by omega) ≠ h := fun e => by
      have := nodup_getElem_inj hh'.2.1 (by omega : 0 < c'.length) (by omega : ℓL + 1 < c'.length) e; omega
    have hwL_ne_w : wL ≠ w := fun e => hL_ne_h (hw_only_h _ (adj_symm (e ▸ hhL_wL)))
    have hnd5 : (wL :: w :: c').Nodup := List.nodup_cons.mpr ⟨by simp [hwL_ne_w, hwL_not], List.nodup_cons.mpr ⟨hw_not, hh'.2.1⟩⟩
    have hle := nodup_length_le_of_subset hnd5 (fun v hv => by
      rw [List.mem_range]; simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'; exact hwL; exact hw; exact hairy_cyc_lt hh' v hv')
    rw [List.length_range] at hle; have := hh'.1; simp at hle; omega
  let H1 := G.deleteVertex w hw
  let h1 := shiftDownVert w h
  have hh1 : h1 < H1.n := shiftDownVert_lt hw (hS.2 h hh_S').1 hh_ne_w
  have hH1_e : H1.edges.length + 1 = G.edges.length := by
    have h1' : H1.edges.length + G.deg w = G.edges.length := deleteVertex_edges_length G w hw; omega
  have hH1_deg : ∀ v (hv : v < G.n), v ≠ w → H1.deg (shiftDownVert w v) + (if v = h then 1 else 0) = G.deg v := by
    intro v hv hvw
    have hd : H1.deg (shiftDownVert w v) + (if G.adj w v then 1 else 0) = G.deg v := deleteVertex_deg_eq hw hv hvw
    by_cases hvh : v = h
    · rw [hvh] at hd ⊢; rw [ite_eq_left_of_eq_true _ _ (eq_true (adj_symm h_adj_w'))] at hd
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hd
    · have hna : ¬ G.adj w v := fun ha => hvh (hw_only_h v ha)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hna)] at hd
      rw [ite_eq_right_of_eq_false _ _ (eq_false hvh)]; exact hd
  have hH1_adj : ∀ u1 u2, u1 ≠ w → u2 ≠ w → (H1.adj (shiftDownVert w u1) (shiftDownVert w u2) ↔ G.adj u1 u2) := fun u1 u2 h1' h2' => by
    rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert h1', shiftUpVert_shiftDownVert h2']
    exact ⟨fun h' => h'.2.2, fun h' => ⟨shiftDownVert_lt hw (adj_lt h').1 h1', shiftDownVert_lt hw (adj_lt h').2 h2', h'⟩⟩
  have hh1_deg : H1.deg h1 = 2 := by
    have hd : H1.deg h1 + (if h = h then 1 else 0) = G.deg h := hH1_deg h (hS.2 h hh_S').1 hh_ne_w
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hd; omega
  rcases restrict_leaf_edge_true_pin_equiv hw hw_deg hj he_hw' hS hh_S' with ⟨φ1, hφ1⟩
  let S_w := (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w)
  have hSw_prop := validPinnedSet_deleteVertex_unpin hw hS.1 (fun v hv => (hS.2 v hv).1) hw_not_S
    (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩)
  have hSw_valid : ValidPinnedSet H1 S_w := hSw_prop.1
  have hSw_len : S_w.length + 1 = S.length := by
    have hfilt_eq : S.filter (fun v => !decide (G.adj w v)) = S.erase h := by
      have haux : ∀ L : List Nat, L.Nodup → L.filter (fun v => !decide (G.adj w v)) = L.erase h := by
        intro L; induction L with | nil => intro _; rfl | cons a r' ih =>
          intro hL; rw [List.nodup_cons] at hL; simp only [List.filter_cons, List.erase_cons]
          by_cases hah : a = h
          · subst hah; simp only [adj_symm h_adj_w', decide_true, Bool.not_true, beq_self_eq_true, ite_true]
            exact List.filter_eq_self.mpr (fun z hz => by
              have hzh : z ≠ h := fun e => hL.1 (e ▸ hz)
              have hna : ¬ G.adj w z := fun ha => hzh (hw_only_h z ha)
              simp [hna])
          · have hna : ¬ G.adj w a := fun ha => hah (hw_only_h a ha)
            simp only [hna, decide_false, Bool.not_false, beq_iff_eq, hah, ite_true, ite_false]
            rw [ih hL.2]
      exact haux S hS.1
    simp only [S_w, List.length_map, hfilt_eq]; exact list_length_erase_of_mem hh_S'
  have hh1_not_Sw : h1 ∉ S_w := fun hm' => by
    rcases List.mem_map.mp hm' with ⟨s, hsf, hse⟩
    rcases List.mem_filter.mp hsf with ⟨hsS, hna⟩
    have hsw : s ≠ w := fun e => hw_not_S (e ▸ hsS)
    have hsh := shiftDown_inj hsw hh_ne_w hse
    subst hsh; simp [adj_symm h_adj_w'] at hna
  let H2 := H1.deleteVertex h1 hh1
  have hH2_n : 1 ≤ H2.n := by change 1 ≤ G.n - 1 - 1; omega
  have hS2_valid := (validPinnedSet_deleteVertex_unpin hh1 hSw_valid.1 (fun v hv => (hSw_valid.2 v hv).1) hh1_not_Sw
    (fun v hv _ => ⟨(hSw_valid.2 v hv).2.1, (hSw_valid.2 v hv).2.2⟩)).1
  have hlb_h1_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hh1 hH2_n hSw_valid.1
    (fun v hv => (hSw_valid.2 v hv).1) hh1_not_Sw (fun v hv _ => ⟨(hSw_valid.2 v hv).2.1, (hSw_valid.2 v hv).2.2⟩)
    (ih_del2 w hw h1 hh1 _ hS2_valid)
  have hH2_nu : H2.nu + 1 = G.nu := hairy_del_hub_leaf_nu hh' hS (i := ℓL + 1) (by omega) hh_S' hh_deg3' hw h_adj_w' hw_deg hh1
  have hH2_e : H2.edges.length + 2 = H1.edges.length := by
    have h1' : H2.edges.length + H1.deg h1 = H1.edges.length := deleteVertex_edges_length H1 h1 hh1; omega
  have hH2_phi : H2.phi + 7 = G.phi := by
    have := two_mul_nu_le_n H2; have hn2 : H2.n + 2 = G.n := by change G.n - 1 - 1 + 2 = G.n; omega
    unfold FinGraph.phi; omega
  have hSw_le_H2 : S_w.length ≤ H2.phi := by
    let S_w_sh := S_w.map (shiftDownVert h1)
    have hnd_sh : S_w_sh.Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ h1) → (L.map (shiftDownVert h1)).Nodup := by
        intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
          intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
          exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
      exact haux S_w hSw_valid.1 (fun v hv e => hh1_not_Sw (e ▸ hv))
    have hle := phi_ge_of_hubs hH2_n hnd_sh (fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, hvSw, rfl⟩
      rcases List.mem_map.mp hvSw with ⟨s, hsf, rfl⟩
      rcases List.mem_filter.mp hsf with ⟨hsS, hna_w⟩
      have hsh : s ≠ h := fun e => by subst e; simp [adj_symm h_adj_w'] at hna_w
      have hsw : s ≠ w := fun e => hw_not_S (e ▸ hsS)
      rcases hS.2 s hsS with ⟨hs_lt, _, ws, hws_lt, hsws, hws_deg⟩
      have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
      have hws_ne_h : ws ≠ h := fun e => by subst e; omega
      have hv_lt : shiftDownVert w s < H1.n := shiftDownVert_lt hw hs_lt hsw
      have hws_lt1 : shiftDownVert w ws < H1.n := shiftDownVert_lt hw hws_lt hws_ne_w
      have hv_ne : shiftDownVert w s ≠ h1 := fun e => hsh (shiftDown_inj hsw hh_ne_w e)
      have hws_ne : shiftDownVert w ws ≠ h1 := fun e => hws_ne_h (shiftDown_inj hws_ne_w hh_ne_w e)
      have hds1 : H1.deg (shiftDownVert w s) = 3 := by
        have hd := hH1_deg s hs_lt hsw; rw [ite_eq_right_of_eq_false _ _ (eq_false hsh), Nat.add_zero] at hd
        have h3 := hS_deg_eq3 s hsS; omega
      have hdws1 : H1.deg (shiftDownVert w ws) = 1 := by
        have hd := hH1_deg ws hws_lt hws_ne_w; rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd; omega
      have hsws1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws hsw hws_ne_w).mpr hsws
      have hws_na_h1 : ¬ H1.adj h1 (shiftDownVert w ws) := fun ha => hv_ne (eq_of_adj_leaf hdws1 hsws1 ha).symm
      have hd_s2 : 2 ≤ H2.deg (shiftDownVert h1 (shiftDownVert w s)) := by
        have hd : H2.deg (shiftDownVert h1 (shiftDownVert w s)) + (if H1.adj h1 (shiftDownVert w s) then 1 else 0) = H1.deg (shiftDownVert w s) :=
          deleteVertex_deg_eq hh1 hv_lt hv_ne
        by_cases ha : H1.adj h1 (shiftDownVert w s) <;> simp [ha] at hd <;> omega
      have hd_ws2 : H2.deg (shiftDownVert h1 (shiftDownVert w ws)) = 1 := by
        have hd : H2.deg (shiftDownVert h1 (shiftDownVert w ws)) + (if H1.adj h1 (shiftDownVert w ws) then 1 else 0) = H1.deg (shiftDownVert w ws) :=
          deleteVertex_deg_eq hh1 hws_lt1 hws_ne
        rw [ite_eq_right_of_eq_false _ _ (eq_false hws_na_h1), Nat.add_zero] at hd; omega
      have hadj2 : H2.adj (shiftDownVert h1 (shiftDownVert w s)) (shiftDownVert h1 (shiftDownVert w ws)) := by
        apply (deleteVertex_adj_iff hh1 _ _).mpr
        refine ⟨shiftDownVert_lt hh1 hv_lt hv_ne, shiftDownVert_lt hh1 hws_lt1 hws_ne, ?_⟩
        rw [shiftUpVert_shiftDownVert hv_ne, shiftUpVert_shiftDownVert hws_ne]; exact hsws1
      exact ⟨shiftDownVert_lt hh1 hv_lt hv_ne, hd_s2, shiftDownVert h1 (shiftDownVert w ws),
             shiftDownVert_lt hh1 hws_lt1 hws_ne, hadj2, hd_ws2⟩)
    simpa [S_w_sh] using hle
  have hfilt_le : (S_w.filter (fun v => !decide (H1.adj h1 v))).length ≤ S_w.length := List.length_filter_le _ _
  have hk_le2 : S_w.length - (S_w.filter (fun v => !decide (H1.adj h1 v))).length ≤ 2 := by
    have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
      intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
    have hsp := haux S_w (fun v => decide (H1.adj h1 v))
    have hsub := nodup_length_le_of_subset (nodup_filter _ hSw_valid.1) (fun v hv =>
      (mem_neighbors_iff H1 h1 v).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
    rw [← deg_eq_neighbors_length, hh1_deg] at hsub; omega
  exact fcLB_of_var_equiv φ1 (fcLB_mono hlb_h1_raw (by rw [hh1_deg, List.length_map]; change H2.phi - _ + _ ≥ G.phi - S.length - 4; omega)) hφ1

/-- Step 4 Type 4 Branch 0 (`b_i = false`): Subcases 4a & 4b yield `FcLB ≥ N - 3`. -/
theorem hairy_step4_type4_branch0 {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S)
    (hS_deg3 : ∀ s ∈ S, 3 ≤ G.deg s) (hS_deg_eq3 : ∀ s ∈ S, G.deg s = 3)
    (hGe_n : G.edges.length = G.n) (hS_le_nu : S.length ≤ G.nu)
    (ih_del2 : ∀ (u1 : Nat) (hu1 : u1 < G.n) (u2 : Nat) (hu2 : u2 < (G.deleteVertex u1 hu1).n) (S2 : List Nat),
      ValidPinnedSet ((G.deleteVertex u1 hu1).deleteVertex u2 hu2) S2 →
      FcLB (pinSwitches (protectedFn ((G.deleteVertex u1 hu1).deleteVertex u2 hu2)) S2)
           (((G.deleteVertex u1 hu1).deleteVertex u2 hu2).phi - S2.length))
    {u0 : Nat} {c' : List Nat} {ℓL ℓR : Nat} (hsum : ℓL + ℓR + 2 ≤ c'.length)
    (hh' : IsHairyCycle G (compVerts G u0) c') (hℓR_odd : ℓR % 2 = 1) (hℓL_par : ℓL = 0 ∨ ℓL % 2 = 1)
    (hL_S : c'[0]'(by omega) ∈ S)
    (hh_S' : c'[ℓL + 1]'(by omega) ∈ S)
    (hR_S : c'[(ℓL + ℓR + 2) % c'.length]'(Nat.mod_lt _ (by omega)) ∈ S)
    (hAL : ∀ t (ht : t < ℓL), G.deg (c'[t + 1]'(by omega)) = 2)
    (hAR : ∀ t (ht : t < ℓR), G.deg (c'[ℓL + 2 + t]'(by omega)) = 2)
    {j w : Nat} (hj : j < G.edges.length) (hw : w < G.n) (hw_deg : G.deg w = 1)
    (he_hw' : G.edges[j]'hj = (c'[ℓL + 1]'(by omega), w) ∨ G.edges[j]'hj = (w, c'[ℓL + 1]'(by omega))) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) (G.n + j) false) (G.phi - S.length - 3) := by
  let F := pinSwitches (protectedFn G) S
  let N := G.phi - S.length
  let h := c'[ℓL + 1]'(by omega)
  have hh_deg3' : G.deg h = 3 := hS_deg_eq3 h hh_S'
  have h_adj_w' : G.adj h w := adj_iff_exists_edge.mpr ⟨j, hj, he_hw'⟩
  have hw_not_S : w ∉ S := fun hm' => by have := hS_deg_eq3 w hm'; omega
  have hw_only_h : ∀ z, G.adj w z → z = h := fun z hz => eq_of_adj_leaf hw_deg h_adj_w' (adj_symm hz)
  have hh_ne_w : h ≠ w := adj_ne h_adj_w'
  have hnu2 := two_mul_nu_le_n G
  have hGn5 : 5 ≤ G.n := by
    rcases (hS.2 _ hL_S).2.2 with ⟨wL, hwL, hhL_wL, hwL_deg⟩
    have hwL_not : wL ∉ c' := fun hm' => by
      rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
    have hw_not : w ∉ c' := fun hm' => by
      rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
    have hL_ne_h : c'[0]'(by omega) ≠ h := fun e => by
      have := nodup_getElem_inj hh'.2.1 (by omega : 0 < c'.length) (by omega : ℓL + 1 < c'.length) e; omega
    have hwL_ne_w : wL ≠ w := fun e => hL_ne_h (hw_only_h _ (adj_symm (e ▸ hhL_wL)))
    have hnd5 : (wL :: w :: c').Nodup := List.nodup_cons.mpr ⟨by simp [hwL_ne_w, hwL_not], List.nodup_cons.mpr ⟨hw_not, hh'.2.1⟩⟩
    have hle := nodup_length_le_of_subset hnd5 (fun v hv => by
      rw [List.mem_range]; simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'; exact hwL; exact hw; exact hairy_cyc_lt hh' v hv')
    rw [List.length_range] at hle; have := hh'.1; simp at hle; omega
  have hN5 : 5 ≤ N := by dsimp only [N]; unfold FinGraph.phi; omega
  let H1 := G.deleteVertex w hw
  let h1 := shiftDownVert w h
  have hh1 : h1 < H1.n := shiftDownVert_lt hw (hS.2 h hh_S').1 hh_ne_w
  have hH1_e : H1.edges.length + 1 = G.edges.length := by
    have h1' : H1.edges.length + G.deg w = G.edges.length := deleteVertex_edges_length G w hw; omega
  have hH1_deg : ∀ v (hv : v < G.n), v ≠ w → H1.deg (shiftDownVert w v) + (if v = h then 1 else 0) = G.deg v := by
    intro v hv hvw
    have hd : H1.deg (shiftDownVert w v) + (if G.adj w v then 1 else 0) = G.deg v := deleteVertex_deg_eq hw hv hvw
    by_cases hvh : v = h
    · rw [hvh] at hd ⊢; rw [ite_eq_left_of_eq_true _ _ (eq_true (adj_symm h_adj_w'))] at hd
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hd
    · have hna : ¬ G.adj w v := fun ha => hvh (hw_only_h v ha)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hna)] at hd
      rw [ite_eq_right_of_eq_false _ _ (eq_false hvh)]; exact hd
  have hH1_adj : ∀ u1 u2, u1 ≠ w → u2 ≠ w → (H1.adj (shiftDownVert w u1) (shiftDownVert w u2) ↔ G.adj u1 u2) := fun u1 u2 h1' h2' => by
    rw [deleteVertex_adj_iff hw, shiftUpVert_shiftDownVert h1', shiftUpVert_shiftDownVert h2']
    exact ⟨fun h' => h'.2.2, fun h' => ⟨shiftDownVert_lt hw (adj_lt h').1 h1', shiftDownVert_lt hw (adj_lt h').2 h2', h'⟩⟩
  let S_H1 := S.map (shiftDownVert w)
  let F1 := pinSwitches (protectedFn H1) S_H1
  have hS_ne_w : ∀ s ∈ S, s ≠ w := fun s hs e => hw_not_S (e ▸ hs)
  have hSH1_nd : S_H1.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ w) → (L.map (shiftDownVert w)).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
        intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
        exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux S hS.1 hS_ne_w
  have hSH1_lt : ∀ v ∈ S_H1, v < H1.n := fun v hv => by
    rcases List.mem_map.mp hv with ⟨s, hsS, rfl⟩; exact shiftDownVert_lt hw (hS.2 s hsS).1 (hS_ne_w s hsS)
  have hdep_w : DependsOn (restrictFn F (G.n + j) false) w := by
    have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
    have hex_h_other : ∃ (k : Nat) (hk : k < G.edges.length), k ≠ j ∧ edgeIncident (G.edges[k]'hk) h = true := by
      cases hL : incidentEdgeIdxs G.edges h with
      | nil => unfold FinGraph.deg at hh_deg3'; rw [hL] at hh_deg3'; simp at hh_deg3'
      | cons j1 r =>
        cases r with
        | nil => unfold FinGraph.deg at hh_deg3'; rw [hL] at hh_deg3'; simp at hh_deg3'
        | cons j2 t =>
          have hnd := incidentEdgeIdxs_nodup G.edges h; rw [hL] at hnd
          have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
          by_cases h1' : j1 = j
          · have hm2 : j2 ∈ incidentEdgeIdxs G.edges h := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            rcases (mem_incidentEdgeIdxs_iff G.edges h j2).mp hm2 with ⟨hj2, hinc2⟩
            exact ⟨j2, hj2, by omega, hinc2⟩
          · have hm1 : j1 ∈ incidentEdgeIdxs G.edges h := by rw [hL]; exact List.mem_cons_self ..
            rcases (mem_incidentEdgeIdxs_iff G.edges h j1).mp hm1 with ⟨hj1, hinc1⟩
            exact ⟨j1, hj1, h1', hinc1⟩
    have honly_w : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = true → k = j := by
      rcases deg_eq_one_elim hw_deg with ⟨k0, _, _, hall0⟩
      have hi0 : edgeIncident (G.edges[j]'hj) w = true := by rcases he_hw' with h' | h' <;> simp [edgeIncident, h']
      have hjk := hall0 j hj hi0
      intro k hk hinc; exact (hall0 k hk hinc).trans hjk.symm
    refine ⟨fun _ => true, ?_⟩
    have hf : restrictFn F (G.n + j) false (update (fun _ => true) w false) = false := by
      cases hc : restrictFn F (G.n + j) false (update (fun _ => true) w false); · rfl
      · exfalso; simp only [restrictFn, F, pinSwitches_eval] at hc
        rcases (protectedFn_iff G _).mp hc w hw with hsw | ⟨k, hk, hinc, hEk⟩
        · simp [hw_not_S, update, show w ≠ G.n + j by omega] at hsw
        · have hkj := honly_w k hk hinc
          rw [hkj] at hEk
          simp [hge_notS (G.n + j) (by omega), update] at hEk
    have ht : restrictFn F (G.n + j) false (update (fun _ => true) w true) = true := by
      simp only [restrictFn, F, pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro v hv
      by_cases hvw : v = w
      · rw [hvw]; left; simp [hw_not_S, update, show w ≠ G.n + j by omega]
      · by_cases hvS : v ∈ S
        · by_cases hvh : v = h
          · rcases hex_h_other with ⟨k, hk, hkj, hinc⟩
            right; refine ⟨k, hk, hvh ▸ hinc, ?_⟩
            simp [hge_notS (G.n + k) (by omega), update, hkj, show G.n + k ≠ w by omega]
          · rcases (hS.2 v hvS).2.2 with ⟨wv, _, hvwv, _⟩
            have hwv_ne_w : wv ≠ w := fun e => hvh (hw_only_h v (adj_symm (e ▸ hvwv)))
            rcases adj_iff_exists_edge.mp hvwv with ⟨k, hk, hek⟩
            have hkj : k ≠ j := fun e => by
              have heq_e : G.edges[k]'hk = G.edges[j]'hj := by congr 1
              have hinc : edgeIncident (G.edges[k]'hk) w = true := by
                rw [heq_e]; rcases he_hw' with h' | h' <;> simp [edgeIncident, h']
              rcases hek with h' | h' <;> rw [h', edgeIncident_iff] at hinc <;> dsimp only at hinc <;>
              rcases hinc with a' | a' <;> first | exact hvw a' | exact hwv_ne_w a'
            have hinc_v : edgeIncident (G.edges[k]'hk) v = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
            right; refine ⟨k, hk, hinc_v, ?_⟩
            simp [hge_notS (G.n + k) (by omega), update, hkj, show G.n + k ≠ w by omega]
        · left; simp [hvS, update, hvw, show v ≠ G.n + j by omega]
    rw [hf, ht]; simp
  let a1 := c'[ℓL + 2]'(by omega)
  let a1' := shiftDownVert w a1
  have ha1_deg2 : G.deg a1 = 2 := by have := hAR 0 (by omega); simpa [a1] using this
  have ha1_notS : a1 ∉ S := fun hm => by have := hS_deg_eq3 a1 hm; omega
  have ha1_ne_w : a1 ≠ w := fun e => by rw [e] at ha1_deg2; omega
  have ha1_ne_h : a1 ≠ h := fun e => by
    have := nodup_getElem_inj hh'.2.1 (by omega : ℓL + 2 < c'.length) (by omega : ℓL + 1 < c'.length) e; omega
  have ha1' : a1' < H1.n := shiftDownVert_lt hw (hairy_cyc_lt hh' a1 (List.getElem_mem _)) ha1_ne_w
  have ha1'_not_SH1 : a1' ∉ S_H1 := fun hm => by
    rcases List.mem_map.mp hm with ⟨s, hsS, hse⟩
    exact ha1_notS ((shiftDown_inj (hS_ne_w s hsS) ha1_ne_w hse) ▸ hsS)
  have ha1'_deg : H1.deg a1' = 2 := by
    have hd : H1.deg a1' + (if a1 = h then 1 else 0) = G.deg a1 :=
      hH1_deg a1 (hairy_cyc_lt hh' a1 (List.getElem_mem _)) ha1_ne_w
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha1_ne_h), Nat.add_zero] at hd; omega
  have hadj_ha1 : G.adj h a1 := by
    have := hh'.2.2.2.1 (ℓL + 1) (by omega)
    simpa [h, a1, Nat.mod_eq_of_lt (by omega : ℓL + 1 + 1 < c'.length)] using this
  have hH1_adj_ha1 : H1.adj h1 a1' := (hH1_adj h a1 hh_ne_w ha1_ne_w).mpr hadj_ha1
  have hh1_in_SH1 : h1 ∈ S_H1 := List.mem_map.mpr ⟨h, hh_S', rfl⟩
  have hdep_a1' : DependsOn F1 a1' := by
    let cL := c'[ℓL]'(by omega)
    have hcL_ne_w : cL ≠ w := fun e => by
      have h2 : 2 ≤ G.deg cL := (hairy_cyc_neighbors hh' (by omega : ℓL < c'.length)).2.2.2.1
      rw [e] at h2; omega
    have hcL_ne_a1 : cL ≠ a1 := fun e => by
      have := nodup_getElem_inj hh'.2.1 (by omega : ℓL < c'.length) (by omega : ℓL + 2 < c'.length) e; omega
    have hadj_cLh : G.adj cL h := by
      have := hh'.2.2.2.1 ℓL (by omega)
      simpa [cL, h, Nat.mod_eq_of_lt (by omega : ℓL + 1 < c'.length)] using this
    have hH1_adj_cLh : H1.adj (shiftDownVert w cL) h1 := (hH1_adj cL h hcL_ne_w hh_ne_w).mpr hadj_cLh
    rcases adj_iff_exists_edge.mp hH1_adj_cLh with ⟨kL, hkL, hekL⟩
    have hnot_a1_kL : edgeIncident (H1.edges[kL]'hkL) a1' = false := by
      have h1' : shiftDownVert w cL ≠ a1' := fun e => hcL_ne_a1 (shiftDown_inj hcL_ne_w ha1_ne_w e)
      have h2' : h1 ≠ a1' := adj_ne hH1_adj_ha1
      rcases hekL with h' | h' <;> simp [edgeIncident, h', h1', h2']
    have hinc_h1_kL : edgeIncident (H1.edges[kL]'hkL) h1 = true := by rcases hekL with h' | h' <;> simp [edgeIncident, h']
    let env : Nat → Bool := fun y =>
      if y < H1.n then true
      else if h' : y - H1.n < H1.edges.length then !edgeIncident (H1.edges[y - H1.n]'h') a1' else true
    have hge_notSH1 : ∀ y, H1.n ≤ y → y ∉ S_H1 := fun y hy hm => by have := hSH1_lt y hm; omega
    refine ⟨env, ?_⟩
    have hf : F1 (update env a1' false) = false := by
      cases hc : F1 (update env a1' false); · rfl
      · exfalso; simp only [F1, pinSwitches_eval] at hc
        rcases (protectedFn_iff H1 _).mp hc a1' ha1' with hsw | ⟨k, hk, hinc, hEk⟩
        · simp [ha1'_not_SH1, update] at hsw
        · simp [hge_notSH1 (H1.n + k) (by omega), update, show H1.n + k ≠ a1' by omega,
                env, show ¬ (H1.n + k < H1.n) by omega, hk, hinc] at hEk
    have ht : F1 (update env a1' true) = true := by
      simp only [F1, pinSwitches_eval]; apply (protectedFn_iff H1 _).mpr; intro v hv
      by_cases hva : v = a1'
      · rw [hva]; left; simp [ha1'_not_SH1, update]
      · by_cases hvS : v ∈ S_H1
        · by_cases hvh1 : v = h1
          · right; refine ⟨kL, hkL, hvh1 ▸ hinc_h1_kL, ?_⟩
            simp [hge_notSH1 (H1.n + kL) (by omega), update, show H1.n + kL ≠ a1' by omega,
                  env, show ¬ (H1.n + kL < H1.n) by omega, hkL, hnot_a1_kL]
          · rcases List.mem_map.mp hvS with ⟨s, hsS, rfl⟩
            have hsh : s ≠ h := fun e => hvh1 (by congr 1)
            rcases (hS.2 s hsS).2.2 with ⟨ws, hws_lt, hsws, hws_deg⟩
            have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
            have hws_ne_a1 : ws ≠ a1 := fun e => by rw [e] at hws_deg; omega
            have hsws1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws
            rcases adj_iff_exists_edge.mp hsws1 with ⟨k, hk, hek⟩
            have hws1_ne_a1 : shiftDownVert w ws ≠ a1' := fun e => hws_ne_a1 (shiftDown_inj hws_ne_w ha1_ne_w e)
            have hnot_a1 : edgeIncident (H1.edges[k]'hk) a1' = false := by
              rcases hek with h' | h' <;> simp [edgeIncident, h', hva, hws1_ne_a1]
            have hinc_s : edgeIncident (H1.edges[k]'hk) (shiftDownVert w s) = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
            right; refine ⟨k, hk, hinc_s, ?_⟩
            simp [hge_notSH1 (H1.n + k) (by omega), update, show H1.n + k ≠ a1' by omega,
                  env, show ¬ (H1.n + k < H1.n) by omega, hk, hnot_a1]
        · left; simp [hvS, update, hva, env, hv]
    rw [hf, ht]; simp
  let H2 := H1.deleteVertex a1' ha1'
  have hH2_n : 1 ≤ H2.n := by change 1 ≤ G.n - 1 - 1; omega
  have hSH1_leaf : ∀ v ∈ S_H1, ¬ H1.adj a1' v → 2 ≤ H1.deg v ∧ ∃ wv < H1.n, H1.adj v wv ∧ H1.deg wv = 1 := by
    intro v hv hna
    rcases List.mem_map.mp hv with ⟨s, hsS, rfl⟩
    have hsh : s ≠ h := fun e => hna (e ▸ adj_symm hH1_adj_ha1)
    rcases hS.2 s hsS with ⟨hs_lt, _, ws, hws_lt, hsws, hws_deg⟩
    have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
    have hws_ne_h : ws ≠ h := fun e => by subst e; omega
    have hd_s := hH1_deg s hs_lt (hS_ne_w s hsS); rw [ite_eq_right_of_eq_false _ _ (eq_false hsh), Nat.add_zero] at hd_s
    have hd_ws := hH1_deg ws hws_lt hws_ne_w; rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd_ws
    have h3 := hS_deg_eq3 s hsS
    exact ⟨by omega, shiftDownVert w ws, shiftDownVert_lt hw hws_lt hws_ne_w,
           (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws, by omega⟩
  have hS2_valid := (validPinnedSet_deleteVertex_unpin ha1' hSH1_nd hSH1_lt ha1'_not_SH1 hSH1_leaf).1
  have hlb_a1_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf ha1' hH2_n hSH1_nd hSH1_lt ha1'_not_SH1 hSH1_leaf
    (ih_del2 w hw a1' ha1' _ hS2_valid)
  have hH2_e : H2.edges.length + 2 = H1.edges.length := by
    have h1' : H2.edges.length + H1.deg a1' = H1.edges.length := deleteVertex_edges_length H1 a1' ha1'; omega
  have hSH1_len : S_H1.length = S.length := List.length_map _
  have hfilt_a1_le : (S_H1.filter (fun v => !decide (H1.adj a1' v))).length ≤ S_H1.length := List.length_filter_le _ _
  have hka1_le2 : S_H1.length - (S_H1.filter (fun v => !decide (H1.adj a1' v))).length ≤ 2 := by
    have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
      intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
    have hsp := haux S_H1 (fun v => decide (H1.adj a1' v))
    have hsub := nodup_length_le_of_subset (nodup_filter _ hSH1_nd) (fun v hv =>
      (mem_neighbors_iff H1 a1' v).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
    rw [← deg_eq_neighbors_length, ha1'_deg] at hsub; omega
  have hka1_ge1 : 1 ≤ S_H1.length - (S_H1.filter (fun v => !decide (H1.adj a1' v))).length := by
    have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
      intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
    have hsp := haux S_H1 (fun v => decide (H1.adj a1' v))
    have hmem : h1 ∈ S_H1.filter (fun v => decide (H1.adj a1' v)) :=
      List.mem_filter.mpr ⟨hh1_in_SH1, decide_eq_true (adj_symm hH1_adj_ha1)⟩
    have hpos : 1 ≤ (S_H1.filter (fun v => decide (H1.adj a1' v))).length := by
      cases hF : S_H1.filter (fun v => decide (H1.adj a1' v)) with
      | nil => rw [hF] at hmem; simp at hmem
      | cons _ _ => simp
    omega
  have hS_sub1_le_H2 : S.length - 1 ≤ H2.phi := by
    let S_no_h := (S.erase h).map (fun s => shiftDownVert a1' (shiftDownVert w s))
    have hnd_nh : S_no_h.Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ s ∈ L, s ≠ w ∧ s ≠ a1) →
          (L.map (fun s => shiftDownVert a1' (shiftDownVert w s))).Nodup := by
        intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
          intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
          have ha := hne a (List.mem_cons_self ..); have hb' := hne b (List.mem_cons_of_mem _ hb)
          have h1 := shiftDown_inj (fun e => hb'.2 (shiftDown_inj hb'.1 ha1_ne_w e))
            (fun e => ha.2 (shiftDown_inj ha.1 ha1_ne_w e)) hba
          exact hL.1 ((shiftDown_inj hb'.1 ha.1 h1) ▸ hb)
      exact haux (S.erase h) (list_nodup_erase hS.1) (fun s hs => by
        have hsS := ((mem_erase_iff_of_nodup S h s hS.1).mp hs).1
        exact ⟨hS_ne_w s hsS, fun e => ha1_notS (e ▸ hsS)⟩)
    have hle := phi_ge_of_hubs hH2_n hnd_nh (fun y hy => by
      rcases List.mem_map.mp hy with ⟨s, hse, rfl⟩
      rcases (mem_erase_iff_of_nodup S h s hS.1).mp hse with ⟨hsS, hsh⟩
      rcases hS.2 s hsS with ⟨hs_lt, _, ws, hws_lt, hsws, hws_deg⟩
      have hws_ne_w : ws ≠ w := fun e => hsh (hw_only_h s (adj_symm (e ▸ hsws)))
      have hws_ne_h : ws ≠ h := fun e => by rw [e] at hws_deg; omega
      have hs_ne_a1 : s ≠ a1 := fun e => ha1_notS (e ▸ hsS)
      have hws_ne_a1 : ws ≠ a1 := fun e => by rw [e] at hws_deg; omega
      have hs1_lt := shiftDownVert_lt hw hs_lt (hS_ne_w s hsS)
      have hws1_lt := shiftDownVert_lt hw hws_lt hws_ne_w
      have hs1_ne := fun e => hs_ne_a1 (shiftDown_inj (hS_ne_w s hsS) ha1_ne_w e)
      have hws1_ne := fun e => hws_ne_a1 (shiftDown_inj hws_ne_w ha1_ne_w e)
      have hd_s1 := hH1_deg s hs_lt (hS_ne_w s hsS); rw [ite_eq_right_of_eq_false _ _ (eq_false hsh), Nat.add_zero] at hd_s1
      have hd_ws1 := hH1_deg ws hws_lt hws_ne_w; rw [ite_eq_right_of_eq_false _ _ (eq_false hws_ne_h), Nat.add_zero] at hd_ws1
      have hsws1 : H1.adj (shiftDownVert w s) (shiftDownVert w ws) := (hH1_adj s ws (hS_ne_w s hsS) hws_ne_w).mpr hsws
      have hws1_na_a1 : ¬ H1.adj a1' (shiftDownVert w ws) := fun ha => hs1_ne (eq_of_adj_leaf (by omega) hsws1 ha).symm
      have hd_s2 : 2 ≤ H2.deg (shiftDownVert a1' (shiftDownVert w s)) := by
        have hd : H2.deg (shiftDownVert a1' (shiftDownVert w s)) + (if H1.adj a1' (shiftDownVert w s) then 1 else 0) = H1.deg (shiftDownVert w s) :=
          deleteVertex_deg_eq ha1' hs1_lt hs1_ne
        have h3 := hS_deg_eq3 s hsS
        by_cases ha : H1.adj a1' (shiftDownVert w s) <;> simp [ha] at hd <;> omega
      have hd_ws2 : H2.deg (shiftDownVert a1' (shiftDownVert w ws)) = 1 := by
        have hd : H2.deg (shiftDownVert a1' (shiftDownVert w ws)) + (if H1.adj a1' (shiftDownVert w ws) then 1 else 0) = H1.deg (shiftDownVert w ws) :=
          deleteVertex_deg_eq ha1' hws1_lt hws1_ne
        rw [ite_eq_right_of_eq_false _ _ (eq_false hws1_na_a1), Nat.add_zero] at hd; omega
      have hadj2 : H2.adj (shiftDownVert a1' (shiftDownVert w s)) (shiftDownVert a1' (shiftDownVert w ws)) := by
        apply (deleteVertex_adj_iff ha1' _ _).mpr
        refine ⟨shiftDownVert_lt ha1' hs1_lt hs1_ne, shiftDownVert_lt ha1' hws1_lt hws1_ne, ?_⟩
        rw [shiftUpVert_shiftDownVert hs1_ne, shiftUpVert_shiftDownVert hws1_ne]; exact hsws1
      exact ⟨shiftDownVert_lt ha1' hs1_lt hs1_ne, hd_s2, shiftDownVert a1' (shiftDownVert w ws),
             shiftDownVert_lt ha1' hws1_lt hws1_ne, hadj2, hd_ws2⟩)
    have hlen_er : (S.erase h).length + 1 = S.length := list_length_erase_of_mem hh_S'
    simp only [S_no_h, List.length_map] at hle; omega
  have hnu_a1 := hairy_del_leaf_and_adj_nu hh' hS hsum hℓR_odd hL_S hh_S' hR_S hAL hAR hh_deg3' hw h_adj_w' hw_deg ha1'
  have hlb_F1 : FcLB F1 (N - 4) := by
    rcases hℓL_par with hℓL0 | hℓL_odd
    · have hH2_nu : H2.nu + 1 = G.nu := hnu_a1.1 hℓL0
      have hH2_phi : H2.phi + 7 = G.phi := by
        have := two_mul_nu_le_n H2; have hn2 : H2.n + 2 = G.n := by change G.n - 1 - 1 + 2 = G.n; omega
        unfold FinGraph.phi; omega
      have hN_ge9 : 9 ≤ N := by dsimp only [N]; unfold FinGraph.phi; omega
      have hlb_a1_true : FcLB (restrictFn F1 a1' true) (N - 5) :=
        fcLB_mono hlb_a1_raw (by rw [ha1'_deg, List.length_map]; change H2.phi - _ + _ ≥ N - 5; dsimp only [N]; omega)
      exact fcLB_mono (pin1_add (a := true) hdep_a1' (nonConst_of_fcLB_pos (by omega) hlb_a1_true) hlb_a1_true) (by omega)
    · have hH2_nu : H2.nu = G.nu := hnu_a1.2 hℓL_odd
      have hH2_phi : H2.phi + 8 = G.phi := by
        have := two_mul_nu_le_n H2; have hn2 : H2.n + 2 = G.n := by change G.n - 1 - 1 + 2 = G.n; omega
        unfold FinGraph.phi; omega
      have hGn_ge6 : 6 ≤ G.n := by
        rcases (hS.2 _ hL_S).2.2 with ⟨wL, hwL, hhL_wL, hwL_deg⟩
        have hwL_not : wL ∉ c' := fun hm' => by
          rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
        have hw_not : w ∉ c' := fun hm' => by
          rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩; have := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
        have hL_ne_h : c'[0]'(by omega) ≠ h := fun e => by
          have := nodup_getElem_inj hh'.2.1 (by omega : 0 < c'.length) (by omega : ℓL + 1 < c'.length) e; omega
        have hwL_ne_w : wL ≠ w := fun e => hL_ne_h (hw_only_h _ (adj_symm (e ▸ hhL_wL)))
        have hnd6 : (wL :: w :: c').Nodup := List.nodup_cons.mpr ⟨by simp [hwL_ne_w, hwL_not], List.nodup_cons.mpr ⟨hw_not, hh'.2.1⟩⟩
        have hle := nodup_length_le_of_subset hnd6 (fun v hv => by
          rw [List.mem_range]; simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hv'; exact hwL; exact hw; exact hairy_cyc_lt hh' v hv')
        rw [List.length_range] at hle; simp at hle; omega
      have hN_ge11 : 11 ≤ N := by dsimp only [N]; unfold FinGraph.phi; omega
      have hlb_a1_true : FcLB (restrictFn F1 a1' true) (N - 6) :=
        fcLB_mono hlb_a1_raw (by rw [ha1'_deg, List.length_map]; change H2.phi - _ + _ ≥ N - 6; dsimp only [N]; omega)
      have hc1_ne_w : c'[ℓL]'(by omega) ≠ w := fun e => by
        have h2 := (hairy_cyc_neighbors hh' (by omega : ℓL < c'.length)).2.2.2.1; rw [e] at h2; omega
      have hc1 : shiftDownVert w (c'[ℓL]'(by omega)) < H1.n :=
        shiftDownVert_lt hw (hairy_cyc_lt hh' _ (List.getElem_mem _)) hc1_ne_w
      have hlb_a1_false : FcLB (restrictFn F1 a1' false) (N - 6) :=
        hairy_subcase4b_branch0_lb hh' hS hS_deg3 hsum hℓL_odd hℓR_odd hL_S hh_S' hR_S hAL hAR hh_deg3'
          hw h_adj_w' hw_deg hc1 (fun H2' S2' hEq hS2' => by subst hEq; exact ih_del2 w hw _ hc1 S2' hS2')
      exact fcLB_mono (split2_add hdep_a1' (nonConst_of_fcLB_pos (by omega) hlb_a1_false)
        (nonConst_of_fcLB_pos (by omega) hlb_a1_true) hlb_a1_false hlb_a1_true) (by omega)
  rcases restrict_leaf_edge_false_leaf_true_equiv hw hw_deg hj he_hw' (fun s hs => (hS.2 s hs).1) hw_not_S with ⟨φ0, hφ0⟩
  have hlb_w_true : FcLB (restrictFn (restrictFn F (G.n + j) false) w true) (N - 4) :=
    fcLB_of_var_equiv φ0 hlb_F1 hφ0
  exact fcLB_mono (pin1_add (a := true) hdep_w (nonConst_of_fcLB_pos (by omega) hlb_w_true) hlb_w_true) (by omega)

/-! ## Section 2: Main Proof — Theorem 8 Lower Bound (`theorem_8_pinned_pseudoforest_lb`) -/

/-- **Theorem 8 Main Lower Bound (`theorem_8_pinned_pseudoforest_lb`):**
    For EVERY finite pseudoforest `G` (`1 ≤ G.n`, `IsPseudoforest G`) and EVERY valid leaf-adjacent
    hub set `S`, `FcLB (pinSwitches (protectedFn G) S) (G.phi - S.length)`. -/
theorem theorem_8_pinned_pseudoforest_lb :
    ∀ {G : FinGraph}, 1 ≤ G.n → IsPseudoforest G →
      ∀ {S : List Nat}, ValidPinnedSet G S →
        FcLB (pinSwitches (protectedFn G) S) (G.phi - S.length) := by
  -- Nested strong induction on `(cycleCount G, G.n + G.edges.length, hubCount G - S.length)`:
  suffices hmain : ∀ (c : Nat) (sz : Nat) (unp : Nat) (G : FinGraph),
      cycleCount G = c → G.n + G.edges.length = sz →
      1 ≤ G.n → IsPseudoforest G →
      ∀ (S : List Nat), ValidPinnedSet G S → hubCount G - S.length = unp →
        FcLB (pinSwitches (protectedFn G) S) (G.phi - S.length) by
    intro G hn hp S hS
    exact hmain (cycleCount G) (G.n + G.edges.length) (hubCount G - S.length) G rfl rfl hn hp S hS rfl
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih_c =>
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ih_sz =>
      intro unp
      induction unp using Nat.strongRecOn with
      | _ unp ih_unp =>
        intro G hcc hsz hn hp S hS hunp
        -- Unified IH helper: handles ANY pseudoforest `H` with strictly smaller `(cycleCount H, H.n + H.edges.length)`!
        have ih_lt : ∀ (H : FinGraph), 1 ≤ H.n → IsPseudoforest H →
            (cycleCount H < cycleCount G ∨ (cycleCount H = cycleCount G ∧ H.n + H.edges.length < G.n + G.edges.length)) →
            ∀ (SH : List Nat), ValidPinnedSet H SH →
              FcLB (pinSwitches (protectedFn H) SH) (H.phi - SH.length) := by
          intro H hHn hHp hord SH hSH
          rcases hord with hclt | ⟨hceq, hszlt⟩
          · exact ih_c (cycleCount H) (by omega) (H.n + H.edges.length) (hubCount H - SH.length) H rfl rfl hHn hHp SH hSH rfl
          · exact ih_sz (H.n + H.edges.length) (by omega) (hubCount H - SH.length) H (hceq.trans hcc) rfl hHn hHp SH hSH rfl
        -- **Base case `c = 0` (Forest → Theorem 7)!**
        by_cases hc0 : c = 0
        · have hf : IsForest G := (cycleCount_eq_zero_iff_isForest G).mp (by omega)
          exact (theorem_7_pinned_forest_exact hn hf hS).1
        -- **Step 1 (`pseudoforest_structure_dichotomy`): peel trees & stars!**
        rcases pseudoforest_structure_dichotomy hp hn with ⟨u0, hu0, hfC⟩ | ⟨p, u, hp_lt, hu_lt, hpu, hadj_pu, hW_pos, hW_leaf⟩ | hall
        · -- **Step 1a: Tree component `compGraph G u0`!**
          let V1 := compVerts G u0
          have hV1_nd : V1.Nodup := compVerts_nodup G u0
          have hV1_lt : ∀ v ∈ V1, v < G.n := compVerts_lt G u0
          have hV1_closed : ∀ v ∈ V1, ∀ w, G.adj v w → w ∈ V1 := compVerts_closed G u0
          have hu0_V1 : u0 ∈ V1 := (compVerts_mem_iff G u0 u0).mpr (reachable_refl hu0)
          have hV1_pos : 1 ≤ V1.length := by
            cases hV : V1 with | nil => rw [hV] at hu0_V1; simp at hu0_V1 | cons _ _ => simp
          have hV1_le : V1.length ≤ G.n := by
            have := nodup_length_le_of_subset hV1_nd (fun v hv => List.mem_range.mpr (hV1_lt v hv))
            rwa [List.length_range] at this
          have hV1_lt_n : V1.length < G.n := by
            apply Classical.byContradiction; intro hge
            rcases inducedSubgraph_full_iso hV1_nd hV1_lt (by omega) with ⟨iso, _⟩
            have hc1 : cycleCount (G.inducedSubgraph V1 hV1_nd hV1_lt) = 0 :=
              (cycleCount_eq_zero_iff_isForest _).mpr hfC
            have hce := cycleCount_of_graphIso iso; omega
          have hsp := disjoint_split_phi_and_equiv hV1_nd hV1_lt hV1_pos hV1_lt_n hV1_closed
          have hsp_p := disjoint_split_pseudo_and_cycleCount hV1_nd hV1_lt hV1_pos hV1_lt_n hV1_closed
          let V2 := (List.range G.n).filter (fun v => !V1.contains v)
          have hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
          have hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
          let G1 := G.inducedSubgraph V1 hV1_nd hV1_lt
          let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
          rcases hsp.2.2.2.2.2.2 hS with ⟨hS1, hS2, hSlen, φ, hφ⟩
          have hG1_n : 1 ≤ G1.n := hsp.1
          have hG2_n : 1 ≤ G2.n := hsp.2.1
          have hGn : G1.n + G2.n = G.n := hsp.2.2.1
          have hGe : G1.edges.length + G2.edges.length = G.edges.length := hsp.2.2.2.1
          have hGphi : G1.phi + G2.phi + 1 = G.phi := hsp.2.2.2.2.2.1
          have hp2 : IsPseudoforest G2 := (hsp_p.1 hp).2
          have hcc_add : cycleCount G1 + cycleCount G2 = cycleCount G := hsp_p.2.2
          have hlb2 : FcLB (pinSwitches (protectedFn G2) (List.map (findPosAux V2 0) (List.filter (fun v => !V1.contains v) S)))
              (G2.phi - (List.map (findPosAux V2 0) (List.filter (fun v => !V1.contains v) S)).length) :=
            ih_lt G2 hG2_n hp2 (by by_cases hlt : cycleCount G2 < cycleCount G; exact Or.inl hlt; exact Or.inr ⟨by omega, by omega⟩) _ hS2
          let S1 := List.map (findPosAux V1 0) (List.filter (fun v => V1.contains v) S)
          let S2 := List.map (findPosAux V2 0) (List.filter (fun v => !V1.contains v) S)
          have hSlen' : S1.length + S2.length = S.length := hSlen
          have hS1_le : S1.length ≤ G1.phi := validPinnedSet_le_phi hS1
          have hS2_le : S2.length ≤ G2.phi := validPinnedSet_le_phi hS2
          let h2 := shiftFn (G1.n + G1.edges.length) (pinSwitches (protectedFn G2) S2)
          have hlb_conj := theorem_7_pinned_forest_conj hG1_n hfC hS1 (h := h2) (B_h := G2.phi - S2.length)
            (fun x hx => shiftFn_not_dependsOn_lt _ _ hx)
            (shiftFn_nonConst (pinSwitches_nonConst_of_valid hG2_n hS2))
            (shiftFn_fcLB hlb2)
          exact fcLB_mono (fcLB_of_var_equiv φ hlb_conj hφ) (by change G2.phi - S2.length + 1 + G1.phi - S1.length ≥ G.phi - S.length; omega)
        · -- **Step 1b: Star witness `(p, u)` → `star_peel_conj_pin_step`!**
          have hstep := star_peel_conj_pin_step hp_lt hu_lt hpu hadj_pu hW_pos hW_leaf hS
            (h := fun _ => true) (M := G.n + G.edges.length) (beta := 0) (Nat.le_refl _)
            (fun _ _ ⟨_, hne⟩ => hne rfl) ⟨fun _ => true, rfl⟩ (fun G0 S0 hG0_eq hS0 => by
              rcases star_peel_iso hp_lt hu_lt hpu hadj_pu hW_leaf with ⟨hp0, hG0_len, _, iso, _, _, _⟩
              let r := ((G.neighbors u).erase p).length
              have hG0_pos : 1 ≤ G0.n := by rw [hG0_eq]; omega
              have hG0_n_lt : G0.n < G.n := by rw [hG0_eq]; omega
              have hG0_e_le : G0.edges.length ≤ G.edges.length := by
                have := iso.en; rw [starAttach_edges_length] at this; rw [hG0_eq]; omega
              have hp_sa : IsPseudoforest (starAttach (G.inducedSubgraph ((List.range G.n).filter (fun v => v != u && !((G.neighbors u).erase p).contains v))
                  (nodup_filter _ List.nodup_range) (fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1))
                  (findPosAux ((List.range G.n).filter (fun v => v != u && !((G.neighbors u).erase p).contains v)) 0 p) hp0 r) :=
                isPseudoforest_of_graphIso (graphIso_symm iso) hp
              have hcc_sa := cycleCount_and_pseudo_starAttach _ _ hp0 r
              have hp0_G0 : IsPseudoforest G0 := hG0_eq ▸ hcc_sa.1 hp_sa
              have hcc0_G0 : cycleCount G0 = cycleCount G := by
                rw [hG0_eq, ← hcc_sa.2, cycleCount_of_graphIso iso]
              have hlb0 := ih_lt G0 hG0_pos hp0_G0 (Or.inr ⟨hcc0_G0, by omega⟩) S0 hS0
              exact fcLB_of_eq (by simpa using hlb0) (fun env => by simp [conj]))
          exact fcLB_of_eq (by simpa using hstep) (fun env => by simp [conj])
        -- **Now EVERY component is a hairy cycle (`hall`)!**
        -- **Step 2: Pin all unpinned leaf-adjacent hubs!**
        by_cases hS_all : ∀ v < G.n, 2 ≤ G.deg v → (∃ w < G.n, G.adj v w ∧ G.deg w = 1) → v ∈ S
        · -- All leaf-adjacent hubs are pinned (`S = H(G)`)!
          -- Derive universal degree & hub properties of `(G, S)`:
          have hS_deg3 : ∀ s ∈ S, 3 ≤ G.deg s := by
            intro s hs
            rcases hS.2 s hs with ⟨hs_lt, hs_deg2, w, hw_lt, hsw, hw_deg⟩
            rcases hall s hs_lt with ⟨cyc, hh⟩
            have hs_cyc : s ∈ cyc := by
              apply Classical.byContradiction; intro hnot
              have hs_Vc : s ∈ compVerts G s := (compVerts_mem_iff G s s).mpr (reachable_refl hs_lt)
              have := (hh.2.2.2.2.2 s hs_Vc hnot).1; omega
            exact (hairy_isHub_iff hh hs_cyc).mpr ⟨w, hw_lt, hsw, hw_deg⟩
          have hS_cyc : ∀ {u0 cyc}, IsHairyCycle G (compVerts G u0) cyc → ∀ v ∈ cyc, v ∉ S → G.deg v = 2 := by
            intro u0 cyc hh v hv hv_notS
            rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
            have hd2 := (hairy_cyc_neighbors hh hi).2.2.2.1
            apply Classical.byContradiction; intro hne
            have hleaf := (hairy_isHub_iff hh hv).mp (by omega)
            exact hv_notS (hS_all _ (hairy_cyc_lt hh _ hv) hd2 hleaf)
          have hdeg1 : ∀ v < G.n, 1 ≤ G.deg v := by
            intro v hv; rcases hall v hv with ⟨cyc, hh⟩
            by_cases hvc : v ∈ cyc
            · rcases List.getElem_of_mem hvc with ⟨i, hi, rfl⟩
              have := (hairy_cyc_neighbors hh hi).2.2.2.1; omega
            · have hv_Vc : v ∈ compVerts G v := (compVerts_mem_iff G v v).mpr (reachable_refl hv)
              have := (hh.2.2.2.2.2 v hv_Vc hvc).1; omega
          have hleaf_hub : ∀ v < G.n, G.deg v = 1 → ∀ u, G.adj u v → u ∈ S := by
            intro v hv hvd1 u huv
            rcases hall v hv with ⟨cyc, hh⟩
            have hv_not_cyc : v ∉ cyc := fun hm => by
              rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
              have := (hairy_cyc_neighbors hh hi).2.2.2.1; omega
            have hv_Vc : v ∈ compVerts G v := (compVerts_mem_iff G v v).mpr (reachable_refl hv)
            rcases hh.2.2.2.2.2 v hv_Vc hv_not_cyc with ⟨_, c, hc_cyc, hcv⟩
            have huc : u = c := eq_of_adj_leaf hvd1 hcv huv
            subst huc
            rcases List.getElem_of_mem hc_cyc with ⟨i, hi, rfl⟩
            exact hS_all _ (hairy_cyc_lt hh _ hc_cyc) (hairy_cyc_neighbors hh hi).2.2.2.1 ⟨v, hv, hcv, hvd1⟩
          -- **Step 3.1: Multi-leaf hub (`∃ u < G.n, 4 ≤ G.deg u`) → `hairy_multi_leaf_iso` + `lemma_4C_pinned`!**
          by_cases h31 : ∃ u < G.n, 4 ≤ G.deg u
          · rcases h31 with ⟨u, hu, hdeg4⟩
            rcases hall u hu with ⟨cyc, hh⟩
            have hu_cyc : u ∈ cyc := by
              apply Classical.byContradiction; intro hnot
              have hu_Vc : u ∈ compVerts G u := (compVerts_mem_iff G u u).mpr (reachable_refl hu)
              have := (hh.2.2.2.2.2 u hu_Vc hnot).1; omega
            rcases List.getElem_of_mem hu_cyc with ⟨idx, hidx, rfl⟩
            rcases hairy_multi_leaf_iso hp hh hS hS_all hidx hdeg4 with
              ⟨G0, v0, hv0, S0, iso, hr2, hv0_deg2, hdel_n, hiso_v0, hS0_nd, hS0_prop, hS_iff, hS0_len,
               hp_H1, hcc_H1, hsz_H1, hp_del, hcc_del, hS0_H1, hv0S0_H1, hH1_phi, hG_phi⟩
            let Hdel := G0.deleteVertex v0 hv0
            let H1 := attachLeaves G0 v0 hv0 1
            let Hr := attachLeaves G0 v0 hv0 (G.deg (cyc[idx]'hidx) - 2)
            -- Every `s ∈ S0` has `3 ≤ G0.deg s` (since `iso.vfwd s ∈ S` and `iso.vfwd s ≠ cyc[idx]`, wait: `G0.deg s = G.deg (iso.vfwd s) ≥ 3`)!
            have hS0_deg3 : ∀ s ∈ S0, 3 ≤ G0.deg s := by
              intro s hs
              have hsp := hS0_prop s hs
              have his_S : iso.vfwd s ∈ S := (hS_iff (iso.vfwd s)).mpr (Or.inr ⟨s, hs, rfl⟩)
              have hdG := hS_deg3 _ his_S
              have hdHr : Hr.deg s = G.deg (iso.vfwd s) := by
                have h1 := graphIso_deg_eq iso s (by simp [attachLeaves]; omega)
                exact h1
              -- Every neighbor of `s` in `Hr` is a neighbor in `G0` (since `s ≠ v0` has no newly attached leaves!)
              have hd_eq : G0.deg s = Hr.deg s := by
                rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
                apply nodup_length_eq (neighbors_nodup G0 s) (neighbors_nodup Hr s)
                intro z; rw [mem_neighbors_iff, mem_neighbors_iff]
                simp only [FinGraph.adj, Hr, attachLeaves, List.mem_append, List.mem_map, List.mem_range]
                constructor
                · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)
                · rintro ((h | ⟨k, _, hpair⟩) | (h | ⟨k, _, hpair⟩))
                  · exact Or.inl h
                  · exfalso; exact hsp.2.1 (Prod.mk.inj hpair).1.symm
                  · exact Or.inr h
                  · exfalso; have := (Prod.mk.inj hpair).2; omega
              omega
            -- Prove `S0.length ≤ Hdel.phi` via `phi_ge_of_hubs`!
            have hS0_le_del : S0.length ≤ Hdel.phi := by
              let S0_shift := S0.map (shiftDownVert v0)
              have hnd_sh : S0_shift.Nodup := by
                have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ v0) → (L.map (shiftDownVert v0)).Nodup := by
                  intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
                    intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
                    refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
                    rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
                    exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
                exact haux S0 hS0_nd (fun s hs => (hS0_prop s hs).2.1)
              have hle := phi_ge_of_hubs hdel_n hnd_sh (fun x hx => by
                rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
                rcases hS0_prop s hs with ⟨hs_lt, hs_ne, _, ws, hws_lt, hsws, hws_deg⟩
                have hws_ne_v0 : ws ≠ v0 := fun e => by subst e; omega
                have hws_na_v0 : ¬ G0.adj v0 ws := fun ha => hs_ne (eq_of_adj_leaf hws_deg hsws ha).symm
                have hd_s : 2 ≤ Hdel.deg (shiftDownVert v0 s) := by
                  have h1 := deleteVertex_deg_eq hv0 hs_lt hs_ne
                  have h3 := hS0_deg3 s hs
                  change Hdel.deg (shiftDownVert v0 s) + (if G0.adj v0 s then 1 else 0) = G0.deg s at h1
                  by_cases ha : G0.adj v0 s <;> simp [ha] at h1 <;> omega
                have hd_ws : Hdel.deg (shiftDownVert v0 ws) = 1 := by
                  have h1 := deleteVertex_deg_eq hv0 hws_lt hws_ne_v0
                  change Hdel.deg (shiftDownVert v0 ws) + (if G0.adj v0 ws then 1 else 0) = G0.deg ws at h1
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hws_na_v0), Nat.add_zero] at h1; omega
                have hadj_del : Hdel.adj (shiftDownVert v0 s) (shiftDownVert v0 ws) := by
                  apply (deleteVertex_adj_iff hv0 _ _).mpr
                  refine ⟨shiftDownVert_lt hv0 hs_lt hs_ne, shiftDownVert_lt hv0 hws_lt hws_ne_v0, ?_⟩
                  rw [shiftUpVert_shiftDownVert hs_ne, shiftUpVert_shiftDownVert hws_ne_v0]; exact hsws
                exact ⟨shiftDownVert_lt hv0 hs_lt hs_ne, hd_s, shiftDownVert v0 ws,
                       shiftDownVert_lt hv0 hws_lt hws_ne_v0, hadj_del, hd_ws⟩)
              simpa [S0_shift] using hle
            let B_del := Hdel.phi - S0.length
            have hH1_phi' : H1.phi = Hdel.phi + 7 := hH1_phi
            have hG_phi' : G.phi = Hdel.phi + 3 * (G.deg (cyc[idx]'hidx) - 2) + 4 := hG_phi
            have hcc_del' : cycleCount Hdel < cycleCount G := hcc_del
            -- 1. `FcLB (restrictFn (pinSwitches (protectedFn G0) S0) v0 true) (B_del + 2)`:
            have hS0_del_valid := (validPinnedSet_deleteVertex_unpin hv0 hS0_nd (fun s hs => (hS0_prop s hs).1)
              (fun hm => (hS0_prop v0 hm).2.1 rfl) (fun s hs _ => ⟨(hS0_prop s hs).2.2.1, (hS0_prop s hs).2.2.2⟩)).1
            have hlb_Hdel := ih_lt Hdel hdel_n hp_del (Or.inl hcc_del') _ hS0_del_valid
            have hG0_true_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hv0 hdel_n hS0_nd
              (fun s hs => (hS0_prop s hs).1) (fun hm => (hS0_prop v0 hm).2.1 rfl)
              (fun s hs _ => ⟨(hS0_prop s hs).2.2.1, (hS0_prop s hs).2.2.2⟩) hlb_Hdel
            have hk_le2 : S0.length - (S0.filter (fun v => !decide (G0.adj v0 v))).length ≤ 2 := by
              have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun x => !q x)).length = L.length := by
                intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
              have hsp := haux S0 (fun v => decide (G0.adj v0 v))
              have hsub := nodup_length_le_of_subset (nodup_filter _ hS0_nd) (fun v hv =>
                (mem_neighbors_iff G0 v0 v).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
              rw [← deg_eq_neighbors_length, hv0_deg2] at hsub; omega
            have hfilt_le : (S0.filter (fun v => !decide (G0.adj v0 v))).length ≤ S0.length := List.length_filter_le _ _
            have hG0_true_lb : FcLB (restrictFn (pinSwitches (protectedFn G0) S0) v0 true) (B_del + 2) :=
              fcLB_mono hG0_true_raw (by rw [hv0_deg2, List.length_map]; change Hdel.phi - _ + _ ≥ Hdel.phi - S0.length + 2; omega)
            -- 2. Base bounds on `H1 = attachLeaves G0 v0 hv0 1` (`S0` and `v0 :: S0`) via `ih_lt`:
            have hH1_n : 1 ≤ H1.n := by simp [H1, attachLeaves]
            have hbase_full : FcLB (pinSwitches (protectedFn H1) S0) (B_del + 7) :=
              fcLB_mono (ih_lt H1 hH1_n hp_H1 (Or.inr ⟨hcc_H1, hsz_H1⟩) S0 hS0_H1) (by dsimp only [B_del]; omega)
            have hbase_pin : FcLB (restrictFn (pinSwitches (protectedFn H1) S0) v0 false) (B_del + 6) := by
              rw [← pinSwitches_cons_restrict]
              exact fcLB_mono (ih_lt H1 hH1_n hp_H1 (Or.inr ⟨hcc_H1, hsz_H1⟩) (v0 :: S0) hv0S0_H1)
                (by simp only [List.length_cons]; dsimp only [B_del]; omega)
            -- 3. Private edge property of `S0` in `G0` for `lemma_4C_pinned`:
            have hS0_priv : ∀ v ∈ S0, v < G0.n ∧ v ≠ v0 ∧
                ∃ (j : Nat) (hj : j < G0.edges.length),
                  edgeIncident (G0.edges[j]'hj) v = true ∧ edgeIncident (G0.edges[j]'hj) v0 = false := by
              intro v hv
              rcases hS0_prop v hv with ⟨hv_lt, hv_ne, _, wv, hwv_lt, hvwv, hwv_deg⟩
              have hwv_ne_v0 : wv ≠ v0 := fun e => by subst e; omega
              rcases adj_iff_exists_edge.mp hvwv with ⟨j, hj, he⟩
              refine ⟨hv_lt, hv_ne, j, hj, ?_, ?_⟩
              · rcases he with h' | h' <;> simp [edgeIncident, h']
              · rcases he with h' | h' <;> simp [edgeIncident, h', hv_ne, hwv_ne_v0]
            have h4C := (lemma_4C_pinned G0 v0 hv0 hv0_deg2 hdel_n S0 hS0_priv B_del hG0_true_lb hbase_full hbase_pin
              (G.deg (cyc[idx]'hidx) - 2) (by omega)).2
            rw [← pinSwitches_cons_restrict] at h4C
            -- 4. Transfer `Hr` (`v0 :: S0`) to `G` (`S`) via `fcLB_conj_pin_of_graphIso iso`!
            have h4C_conj : FcLB (conj (fun _ => true) (pinSwitches (protectedFn Hr) (v0 :: S0))) (G.phi - S.length) :=
              fcLB_of_eq (fcLB_mono h4C (by dsimp only [B_del]; omega)) (fun env => by simp [conj, Hr])
            have hS_iff_iso : ∀ w < G.n, w ∈ S ↔ iso.vbwd w ∈ (v0 :: S0) := by
              intro w hw; rw [hS_iff w, List.mem_cons]; constructor
              · rintro (rfl | ⟨s0, hs0, rfl⟩)
                · left
                  have h1 := iso.v_left v0 (by simp [attachLeaves]; omega)
                  rw [hiso_v0] at h1; exact h1
                · right; rw [iso.v_left s0 (by have := (hS0_prop s0 hs0).1; simp [attachLeaves]; omega)]; exact hs0
              · rintro (heq | hmem)
                · left
                  have h1 := congrArg iso.vfwd heq
                  rw [iso.v_right w hw, hiso_v0] at h1; exact h1
                · right; exact ⟨iso.vbwd w, hmem, iso.v_right w hw⟩
            have hG_conj := fcLB_conj_pin_of_graphIso iso (h := fun _ => true) (fun _ _ ⟨_, hne⟩ => hne rfl)
              (fun v hv => by
                rw [List.mem_cons] at hv; rcases hv with rfl | hv'
                · simp [attachLeaves]; omega
                · have := (hS0_prop v hv').1; simp [attachLeaves]; omega)
              hS_iff_iso (fun w hw => (hS.2 w hw).1) h4C_conj
            exact fcLB_of_eq hG_conj (fun env => by simp [conj])
          -- Now `∀ v < G.n, G.deg v ≤ 3`, so `∀ s ∈ S, G.deg s = 3`!
          have hdeg_le3 : ∀ v < G.n, G.deg v ≤ 3 := fun v hv =>
            Classical.byContradiction fun hgt => h31 ⟨v, hv, by omega⟩
          have hS_deg_eq3 : ∀ s ∈ S, G.deg s = 3 := fun s hs => by
            have := hS_deg3 s hs; have := hdeg_le3 s (hS.2 s hs).1; omega
          -- **Step 3.2: Single-hub even cycle component → `hairy_single_hub_even_iso` + `t6_disjoint_lemma_4B`!**
          by_cases h32 : ∃ u0 < G.n, ∃ cyc, IsHairyCycle G (compVerts G u0) cyc ∧ cyc.length % 2 = 0 ∧
              ∃ (i : Nat) (hi : i < cyc.length), G.deg (cyc[i]'hi) = 3 ∧
                (∀ j (hj : j < cyc.length), j ≠ i → G.deg (cyc[j]'hj) = 2)
          · rcases h32 with ⟨u0, hu0, cyc, hh, heven, i, hi, hdi3, hother⟩
            have hm := hh.1
            let c' := cycRot cyc i
            have hh' : IsHairyCycle G (compVerts G u0) c' := isHairyCycle_rot hh i
            have hc'_len : c'.length = cyc.length := cycRot_length cyc i
            let k := cyc.length / 2
            have hk : 2 ≤ k := by omega
            have hm_eq : c'.length = 2 * k := by omega
            have hc'0 : c'[0]'(by omega) = cyc[i]'hi := by
              dsimp only [c']; rw [cycRot_getElem (by omega) (by omega)]; simp [Nat.mod_eq_of_lt hi]
            have hdeg0 : G.deg (c'[0]'(by omega)) = 3 := by rw [hc'0]; exact hdi3
            have hother' : ∀ j (hj : j < c'.length), j ≠ 0 → G.deg (c'[j]'hj) = 2 := by
              intro j hj hj0
              have hj' : j < cyc.length := by omega
              dsimp only [c']; rw [cycRot_getElem (by omega) hj']
              apply hother ((i + j) % cyc.length) (Nat.mod_lt _ (by omega))
              intro heq
              have h1 := mod_add_cancel (by omega : 0 < cyc.length) hj' (by omega : 0 < cyc.length) (heq.trans (Nat.mod_eq_of_lt hi).symm)
              exact hj0 h1
            rcases hairy_single_hub_even_iso hh' hk hm_eq hdeg0 hother' with ⟨isoC, hiso0, hC_phi⟩
            let Vc := compVerts G u0
            have hVc_nd : Vc.Nodup := compVerts_nodup G u0
            have hVc_lt : ∀ v ∈ Vc, v < G.n := compVerts_lt G u0
            have hVc_closed : ∀ v ∈ Vc, ∀ w, G.adj v w → w ∈ Vc := compVerts_closed G u0
            have hu0_Vc : u0 ∈ Vc := (compVerts_mem_iff G u0 u0).mpr (reachable_refl hu0)
            have hVc_pos : 1 ≤ Vc.length := by cases hV : Vc with | nil => rw [hV] at hu0_Vc; simp at hu0_Vc | cons _ _ => simp
            have hVc_le : Vc.length ≤ G.n := by
              have := nodup_length_le_of_subset hVc_nd (fun v hv => List.mem_range.mpr (hVc_lt v hv))
              rwa [List.length_range] at this
            -- Unique hub in `Vc` is `h0 := c'[0]`!
            let h0 := c'[0]'(by omega)
            have hdeg0' : G.deg h0 = 3 := hdeg0
            have hh0_S : h0 ∈ S := hS_all h0 (hairy_cyc_lt hh' _ (List.getElem_mem _)) (by omega)
              ((hairy_isHub_iff hh' (List.getElem_mem _)).mp (by omega))
            have hS_in_Vc_iff : ∀ v ∈ Vc, v ∈ S ↔ v = h0 := by
              intro v hv; constructor
              · intro hvS
                have hd3 := hS_deg_eq3 v hvS
                have hvc : v ∈ c' := by
                  apply Classical.byContradiction; intro hnot
                  have := (hh'.2.2.2.2.2 v hv hnot).1; omega
                rcases List.getElem_of_mem hvc with ⟨j, hj, rfl⟩
                by_cases hj0 : j = 0
                · subst hj0; rfl
                · have := hother' j hj hj0; omega
              · rintro rfl; exact hh0_S
            have hpn_2k : (pendantCycleGraph (2 * k)).n = 2 * k + 1 := pendantCycleGraph_n (by omega)
            have hpe_2k : (pendantCycleGraph (2 * k)).edges.length = 2 * k + 1 := pendantCycleGraph_edges_length (by omega)
            have hvbwd0_lt : isoC.vbwd 0 < Vc.length := isoC.vbwd_lt 0 (by rw [hpn_2k]; omega)
            have hVc_vbwd0 : Vc[isoC.vbwd 0]'hvbwd0_lt = h0 := by
              have := getD_eq_getElem Vc (isoC.vbwd 0) 0 hvbwd0_lt; rw [← this]; exact hiso0
            have hfp_h0 : findPosAux Vc 0 h0 = isoC.vbwd 0 := by
              rw [← hVc_vbwd0]; simpa using findPosAux_get hVc_nd 0 (isoC.vbwd 0) hvbwd0_lt
            by_cases hfull_Vc : Vc.length = G.n
            · -- Single component (`G ≅ pendantCycleGraph (2 * k)`):
              rcases inducedSubgraph_full_iso hVc_nd hVc_lt hfull_Vc with ⟨isoFull, hisoFull⟩
              let isoG : GraphIso (pendantCycleGraph (2 * k)) G := graphIso_trans (graphIso_symm isoC) isoFull
              have hS_iff_G : ∀ w < G.n, w ∈ S ↔ isoG.vbwd w ∈ [0] := by
                intro w hw
                have hw_Vc : w ∈ Vc := by
                  have hlt_i := isoFull.vbwd_lt w hw
                  have hfeq := hisoFull (isoFull.vbwd w) hlt_i
                  rw [isoFull.v_right w hw] at hfeq; rw [hfeq]; exact List.getElem_mem hlt_i
                rw [hS_in_Vc_iff w hw_Vc, List.mem_singleton]
                constructor
                · rintro rfl
                  change isoC.vfwd (isoFull.vbwd h0) = 0
                  have hif : isoFull.vbwd h0 = isoC.vbwd 0 := by
                    have h1 := hisoFull (isoC.vbwd 0) hvbwd0_lt
                    rw [hVc_vbwd0] at h1; rw [← h1, isoFull.v_left _ hvbwd0_lt]
                  rw [hif, isoC.v_right 0 (by rw [hpn_2k]; omega)]
                · intro heq
                  change isoC.vfwd (isoFull.vbwd w) = 0 at heq
                  have h1 := congrArg isoC.vbwd heq
                  rw [isoC.v_left _ (isoFull.vbwd_lt w hw)] at h1
                  have h2 := hisoFull (isoFull.vbwd w) (isoFull.vbwd_lt w hw)
                  rw [isoFull.v_right w hw] at h2; simp only [h1, hVc_vbwd0] at h2; exact h2
              have hS_len1 : S.length = 1 := by
                have hiff : ∀ v, v ∈ S ↔ v ∈ [h0] := fun v => by
                  rw [List.mem_singleton]; constructor
                  · intro hvS; have hlt_i := isoFull.vbwd_lt v (hS.2 v hvS).1
                    have hv_Vc : v ∈ Vc := by
                      have hfeq := hisoFull (isoFull.vbwd v) hlt_i
                      rw [isoFull.v_right v (hS.2 v hvS).1] at hfeq; rw [hfeq]; exact List.getElem_mem hlt_i
                    exact (hS_in_Vc_iff v hv_Vc).mp hvS
                  · rintro rfl; exact hh0_S
                have := nodup_length_eq hS.1 (by simp) hiff; simpa using this
              have hG_phi : G.phi = 5 * k + 2 := by
                have h1 : (compGraph G u0).phi = G.phi := phi_eq_of_graphIso isoFull
                omega
              have h4B := t6_disjoint_lemma_4B hk (M := 4 * k + 2) (beta_h := 0) (h := fun _ => true)
                (Nat.le_refl _) (fun _ _ ⟨_, hne⟩ => hne rfl) (Or.inl ⟨rfl, rfl⟩)
              have h4B' : FcLB (conj (fun _ => true) (pinSwitches (protectedFn (pendantCycleGraph (2 * k))) [0])) (G.phi - S.length) := by
                have heq : pinSwitches (protectedFn (pendantCycleGraph (2 * k))) [0] =
                    restrictFn (protectedFn (pendantCycleGraph (2 * k))) 0 false := by
                  simp [pinSwitches, restrictFalseList]
                rw [heq]; exact fcLB_mono h4B (by omega)
              have hG_conj := fcLB_conj_pin_of_graphIso isoG (h := fun _ => true) (fun _ _ ⟨_, hne⟩ => hne rfl)
                (fun v hv => by simp at hv; subst hv; rw [hpn_2k]; omega)
                hS_iff_G (fun w hw => (hS.2 w hw).1) h4B'
              exact fcLB_of_eq hG_conj (fun env => by simp [conj])
            · -- Multiple components (`Vc.length < G.n`): split via `disjoint_split_phi_and_equiv` + `t6_disjoint_lemma_4B`!
              have hVc_lt_n : Vc.length < G.n := by omega
              have hsp := disjoint_split_phi_and_equiv hVc_nd hVc_lt hVc_pos hVc_lt_n hVc_closed
              have hsp_p := disjoint_split_pseudo_and_cycleCount hVc_nd hVc_lt hVc_pos hVc_lt_n hVc_closed
              let V2 := (List.range G.n).filter (fun v => !Vc.contains v)
              have hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
              have hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
              let G1 := G.inducedSubgraph Vc hVc_nd hVc_lt
              let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
              rcases hsp.2.2.2.2.2.2 hS with ⟨hS1, hS2, hSlen, φ, hφ⟩
              let S1 := List.map (findPosAux Vc 0) (List.filter (fun v => Vc.contains v) S)
              let S2 := List.map (findPosAux V2 0) (List.filter (fun v => !Vc.contains v) S)
              have hSlen' : S1.length + S2.length = S.length := hSlen
              have hG1_n : 1 ≤ G1.n := hsp.1
              have hG2_n : 1 ≤ G2.n := hsp.2.1
              have hGn : G1.n + G2.n = G.n := hsp.2.2.1
              have hGe : G1.edges.length + G2.edges.length = G.edges.length := hsp.2.2.2.1
              have hGphi : G1.phi + G2.phi + 1 = G.phi := hsp.2.2.2.2.2.1
              have hp2 : IsPseudoforest G2 := (hsp_p.1 hp).2
              have hcc_add : cycleCount G1 + cycleCount G2 = cycleCount G := hsp_p.2.2
              have hlb2 : FcLB (pinSwitches (protectedFn G2) S2) (G2.phi - S2.length) :=
                ih_lt G2 hG2_n hp2 (by by_cases hlt : cycleCount G2 < cycleCount G; exact Or.inl hlt; exact Or.inr ⟨by omega, by omega⟩) S2 hS2
              have hS1_len1 : S1.length = 1 := by
                have hiff : ∀ v, v ∈ S.filter (fun v => Vc.contains v) ↔ v ∈ [h0] := fun v => by
                  simp only [List.mem_filter, List.contains_iff_mem, List.mem_singleton]
                  exact ⟨fun ⟨hvS, hvVc⟩ => (hS_in_Vc_iff v hvVc).mp hvS,
                         fun hv => by subst hv; exact ⟨hh0_S, hh'.2.2.1 h0 (List.getElem_mem _)⟩⟩
                have := nodup_length_eq (nodup_filter _ hS.1) (by simp) hiff
                simp only [S1, List.length_map]; simpa using this
              have hS2_le : S2.length ≤ G2.phi := validPinnedSet_le_phi hS2
              have hG1_ne : G1.n + G1.edges.length = 4 * k + 2 := by
                have h1 : G1.n = (pendantCycleGraph (2 * k)).n := isoC.vn
                have h2 : G1.edges.length = (pendantCycleGraph (2 * k)).edges.length := isoC.en
                omega
              let h2 := shiftFn (G1.n + G1.edges.length) (pinSwitches (protectedFn G2) S2)
              have h4B := t6_disjoint_lemma_4B hk (M := 4 * k + 2) (beta_h := (G2.phi - S2.length) + 1) (h := h2)
                (Nat.le_refl _) (fun x hx => shiftFn_not_dependsOn_lt _ _ (by omega))
                (Or.inr ⟨G2.phi - S2.length, shiftFn_nonConst (pinSwitches_nonConst_of_valid hG2_n hS2), shiftFn_fcLB hlb2, rfl⟩)
              have h4B_pin : FcLB (conj h2 (pinSwitches (protectedFn (pendantCycleGraph (2 * k))) [0])) (G.phi - S.length) := by
                have heq : pinSwitches (protectedFn (pendantCycleGraph (2 * k))) [0] =
                    restrictFn (protectedFn (pendantCycleGraph (2 * k))) 0 false := by
                  simp [pinSwitches, restrictFalseList]
                rw [heq]; exact fcLB_mono h4B (by have h1 : G1.phi = 5 * k + 2 := hC_phi; omega)
              have hS1_iff : ∀ w < G1.n, w ∈ S1 ↔ isoC.vfwd w ∈ [0] := by
                intro w hw; rw [List.mem_singleton]
                have hwVc : w < Vc.length := hw
                constructor
                · intro hwS1
                  rcases List.mem_map.mp hwS1 with ⟨v, hvf, rfl⟩
                  rcases List.mem_filter.mp hvf with ⟨hvS, hvVc⟩
                  have hvh0 := (hS_in_Vc_iff v (List.contains_iff_mem.mp hvVc)).mp hvS
                  rw [hvh0, hfp_h0, isoC.v_right 0 (by rw [hpn_2k]; omega)]
                · intro heq
                  have h1 := congrArg isoC.vbwd heq
                  rw [isoC.v_left w hw] at h1
                  rw [h1, ← hfp_h0]
                  exact List.mem_map.mpr ⟨h0, List.mem_filter.mpr ⟨hh0_S, List.contains_iff_mem.mpr (hh'.2.2.1 h0 (List.getElem_mem _))⟩, rfl⟩
              have hG1_conj := fcLB_conj_pin_of_graphIso (graphIso_symm isoC) (h := h2)
                (fun x hx => shiftFn_not_dependsOn_lt _ _ hx)
                (fun v hv => by simp at hv; subst hv; rw [hpn_2k]; omega)
                hS1_iff (fun w hw => (hS1.2 w hw).1) h4B_pin
              exact fcLB_of_var_equiv φ hG1_conj hφ
          -- **Step 3.3: Even gap `ℓ ≥ 2` (covers single-hub odd cycles automatically!) → delete `(cyc[1], cyc[2])`!**
          by_cases h33 : ∃ u0 < G.n, ∃ cyc, IsHairyCycle G (compVerts G u0) cyc ∧
              ∃ (ℓ : Nat) (hℓ : ℓ + 1 ≤ cyc.length), 2 ≤ ℓ ∧ ℓ % 2 = 0 ∧
                cyc[0]'(by omega) ∈ S ∧
                cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S ∧
                (∀ t (ht : t < ℓ), G.deg (cyc[t + 1]'(by omega)) = 2)
          · rcases h33 with ⟨u0, hu0, cyc, hh, ℓ, hℓ, hℓ2, hℓ_even, h0_S, hR_S, hgap⟩
            have hm := hh.1
            have hadj12 : G.adj (cyc[1]'(by omega)) (cyc[(1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) :=
              hh.2.2.2.1 1 (by omega)
            rcases adj_iff_exists_edge.mp hadj12 with ⟨j, hj, he⟩
            rcases hairy_del_edge_in_gap_nu hh hS hℓ h0_S hR_S hgap (k := 1) (by omega) hj he with ⟨hS_del, _, hnu_del⟩
            have hnu_eq : (G.deleteEdge j).nu + 1 = G.nu := by
              have h1 := hnu_del ⟨Nat.le_refl 1, by omega⟩; omega
            have hcc_drop : cycleCount (G.deleteEdge j) + 1 = cycleCount G :=
              cycleCount_deleteEdge_of_on_cycle hj (hairy_cycle_edge_on_cycle hh (by omega : 1 < cyc.length) hj he)
            have hde_len : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
            have hphi_del : (G.deleteEdge j).phi + 1 = G.phi := by
              have hnu_le := two_mul_nu_le_n (G.deleteEdge j)
              have hne : (G.deleteEdge j).n = G.n := rfl
              unfold FinGraph.phi; omega
            have hlb_del := ih_lt (G.deleteEdge j) hn (isPseudoforest_deleteEdge hp hj) (Or.inl (by omega)) S hS_del
            have hS_le_del : S.length ≤ (G.deleteEdge j).phi := validPinnedSet_le_phi hS_del
            have hlb_r := fcLB_restrict_edge_false_pin hj (fun s hs => (hS.2 s hs).1) hlb_del
            have hnc_r := nonConst_restrict_edge_false_pin hj (fun s hs => (hS.2 s hs).1) (pinSwitches_nonConst_of_valid (G := G.deleteEdge j) hn hS_del)
            have hdep := pinSwitches_dependsOn_edge_of_deg3 (fun s hs => (hS.2 s hs).1) hS_deg3 hj
            exact fcLB_mono (pin1_add (a := false) hdep hnc_r hlb_r) (by omega)
          -- **Step 3.4: Double `0`-gap hub (`cyc[0], cyc[1], cyc[2] ∈ S`) → `PIN_1(p_i = 1)`!**
          by_cases h34' : ∃ u0 < G.n, ∃ cyc, ∃ (hh : IsHairyCycle G (compVerts G u0) cyc),
              cyc[0]'(by have := hh.1; omega) ∈ S ∧
              cyc[1]'(by have := hh.1; omega) ∈ S ∧
              cyc[2]'(by have := hh.1; omega) ∈ S
          · rcases h34' with ⟨u0, hu0, cyc, hh, h0_S, h1_S, h2_S⟩
            have hm := hh.1
            have h1_deg3 : G.deg (cyc[1]'(by omega)) = 3 := hS_deg_eq3 _ h1_S
            rcases (hS.2 _ h1_S).2.2 with ⟨w, hw, h_adj_w, hw_deg⟩
            have h2_mod : cyc[(0 + 0 + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
              simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < cyc.length)]; exact h2_S
            rcases hairy_del_leaf_nu hh hS (ℓL := 0) (ℓR := 0) (by omega) h0_S h1_S h2_mod
              (fun _ ht => by omega) (fun _ ht => by omega) h1_deg3 hw h_adj_w hw_deg with ⟨hSw_valid, hSw_len, hnu_del⟩
            let H := G.deleteVertex w hw
            let S_w := (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w)
            have hSw_len' : S_w.length + 1 = S.length := hSw_len
            have hGn3 : 3 ≤ G.n := by
              have := nodup_length_le_of_subset hh.2.1 (fun v hv => List.mem_range.mpr (hairy_cyc_lt hh v hv))
              rw [List.length_range] at this; omega
            have hH_n : 1 ≤ H.n := by change 1 ≤ G.n - 1; omega
            have hH_e : H.edges.length + 1 = G.edges.length := by
              have := deleteVertex_edges_length G w hw; change H.edges.length + G.deg w = G.edges.length at this; omega
            have hH_nu : H.nu + 1 = G.nu := by omega
            have hH_phi : H.phi + 2 = G.phi := by
              have hnu_le := two_mul_nu_le_n H
              have hHn_eq : H.n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
              unfold FinGraph.phi; omega
            have hcc_H : cycleCount H = cycleCount G := deleteVertex_of_deg_one_cycleCount hw hw_deg
            have hlb_H := ih_lt H hH_n (isPseudoforest_deleteVertex hp hw) (Or.inr ⟨hcc_H, by change G.n - 1 + H.edges.length < _; omega⟩) S_w hSw_valid
            have hlb_r : FcLB (restrictFn (pinSwitches (protectedFn G) S) w true) (H.phi - S_w.length) :=
              fcLB_restrict_leaf_switch_true_pin hw hw_deg h_adj_w hS h1_S hH_n hlb_H
            have hSw_le : S_w.length ≤ H.phi := validPinnedSet_le_phi hSw_valid
            have hdep_w := pinSwitches_dependsOn_leaf_switch hS hw h_adj_w hw_deg (by omega)
            -- `1 ≤ H.phi - S_w.length`: since `G.edges.length = G.n ≥ 3`, `5 ≤ G.phi - S.length`, so `4 ≤ H.phi - S_w.length`!
            have hGe_n : G.edges.length = G.n := hairy_all_edges_eq_n hall
            have hS_le_nu : S.length ≤ G.nu := by have := nu_eq_hubs_add_rem hS; omega
            have hnu2 := two_mul_nu_le_n G
            have hN5 : 5 ≤ G.phi - S.length := by unfold FinGraph.phi; omega
            have hnc_r := nonConst_of_fcLB_pos (by omega) hlb_r
            exact fcLB_mono (pin1_add (a := true) hdep_w hnc_r hlb_r) (by omega)
          -- =========================================================================
          -- **Step 4: Reduced Pseudoforest! Universal First-Gate Kill (`first_gate_kill_of_bounds`)!**
          -- =========================================================================
          let F := pinSwitches (protectedFn G) S
          let N := G.phi - S.length
          have hGe_n : G.edges.length = G.n := hairy_all_edges_eq_n hall
          have hGn3 : 3 ≤ G.n := by
            rcases hall 0 (by omega) with ⟨cyc, hh⟩
            have := nodup_length_le_of_subset hh.2.1 (fun v hv => List.mem_range.mpr (hairy_cyc_lt hh v hv))
            rw [List.length_range] at this; have := hh.1; omega
          have hS_le_nu : S.length ≤ G.nu := by have := nu_eq_hubs_add_rem hS; omega
          have hnu2 := two_mul_nu_le_n G
          have hN5 : 5 ≤ N := by dsimp only [N]; unfold FinGraph.phi; omega
          -- Helper: in a reduced pseudoforest, any cycle with one hub has ANOTHER hub!
          have hmulti_hub : ∀ {u0 cyc}, IsHairyCycle G (compVerts G u0) cyc →
              ∀ i (hi : i < cyc.length), cyc[i]'hi ∈ S →
              ∃ (j : Nat) (hj : j < cyc.length), j ≠ i ∧ cyc[j]'hj ∈ S := by
            intro u0 cyc hh i hi hiS
            apply Classical.byContradiction; intro hnone
            have hother_deg2 : ∀ j (hj : j < cyc.length), j ≠ i → G.deg (cyc[j]'hj) = 2 := by
              intro j hj hji
              exact hS_cyc hh _ (List.getElem_mem hj) (fun hm => hnone ⟨j, hj, hji, hm⟩)
            have hm := hh.1
            by_cases hev : cyc.length % 2 = 0
            · exact h32 ⟨u0, hairy_cyc_lt hh _ (List.getElem_mem hi) |> fun _ => by
                have := (compVerts_mem_iff G u0 (cyc[i]'hi)).mp (hh.2.2.1 _ (List.getElem_mem hi)); exact this.1,
                cyc, hh, hev, i, hi, hS_deg_eq3 _ hiS, hother_deg2⟩
            · -- Odd single-hub cycle → even gap `ℓ = m - 1 ≥ 2`!
              let c' := cycRot cyc i
              have hh' : IsHairyCycle G (compVerts G u0) c' := isHairyCycle_rot hh i
              have hc'_len : c'.length = cyc.length := cycRot_length cyc i
              have hu0_lt : u0 < G.n := ((compVerts_mem_iff G u0 (cyc[i]'hi)).mp (hh.2.2.1 _ (List.getElem_mem hi))).1
              apply h33
              refine ⟨u0, hu0_lt, c', hh', c'.length - 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
              · dsimp only [c']; rw [cycRot_getElem (by omega) (by omega)]; simp [Nat.mod_eq_of_lt hi]; exact hiS
              · have hmod0 : (c'.length - 1 + 1) % c'.length = 0 := by rw [show c'.length - 1 + 1 = c'.length by omega, Nat.mod_self]
                simp only [hmod0]; dsimp only [c']; rw [cycRot_getElem (by omega) (by omega)]; simp [Nat.mod_eq_of_lt hi]; exact hiS
              · intro t ht
                dsimp only [c']; rw [cycRot_getElem (by omega) (by omega)]
                apply hother_deg2 ((i + (t + 1)) % cyc.length) (Nat.mod_lt _ (by omega))
                intro heq
                have := mod_add_cancel (by omega : 0 < cyc.length) (by omega : t + 1 < cyc.length) (by omega : 0 < cyc.length)
                  (heq.trans (Nat.mod_eq_of_lt hi).symm)
                omega
          -- Helper: in a reduced pseudoforest, no gap has even length `≥ 2`!
          have hgap_par : ∀ {u0 cyc}, IsHairyCycle G (compVerts G u0) cyc →
              ∀ (ℓ : Nat) (hℓ : ℓ + 1 ≤ cyc.length),
                cyc[0]'(by omega) ∈ S → cyc[(ℓ + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S →
                (∀ t (ht : t < ℓ), G.deg (cyc[t + 1]'(by omega)) = 2) →
                ℓ = 0 ∨ ℓ % 2 = 1 := by
            intro u0 cyc hh ℓ hℓ h0S hRS hgap
            by_cases h0 : ℓ = 0
            · exact Or.inl h0
            · by_cases hev : ℓ % 2 = 0
              · exfalso
                have hu0_lt : u0 < G.n := ((compVerts_mem_iff G u0 (cyc[0]'(by omega))).mp (hh.2.2.1 _ (List.getElem_mem _))).1
                exact h33 ⟨u0, hu0_lt, cyc, hh, ℓ, hℓ, by omega, hev, h0S, hRS, hgap⟩
              · exact Or.inr (by omega)
          -- Helper: in a reduced pseudoforest, no hub has `ℓL = 0 ∧ ℓR = 0`!
          have hno_00 : ∀ {u0 cyc}, IsHairyCycle G (compVerts G u0) cyc →
              ∀ (ℓL ℓR : Nat) (hsum : ℓL + ℓR + 2 ≤ cyc.length),
                cyc[0]'(by omega) ∈ S → cyc[ℓL + 1]'(by omega) ∈ S →
                cyc[(ℓL + ℓR + 2) % cyc.length]'(Nat.mod_lt _ (by omega)) ∈ S →
                ¬ (ℓL = 0 ∧ ℓR = 0) := by
            rintro u0 cyc hh ℓL ℓR hsum h0S h1S h2S ⟨rfl, rfl⟩
            have hm := hh.1
            have hu0_lt : u0 < G.n := ((compVerts_mem_iff G u0 (cyc[0]'(by omega))).mp (hh.2.2.1 _ (List.getElem_mem _))).1
            have h2S' : cyc[2]'(by omega) ∈ S := by
              simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < cyc.length)] at h2S; exact h2S
            exact h34' ⟨u0, hu0_lt, cyc, hh, h0S, h1S, h2S'⟩
          -- Helper: deleting any single vertex `u` gives `ih_lt` on `(G.deleteVertex u hu, S_del)`!
          have ih_del1 : ∀ (u : Nat) (hu : u < G.n) (S_del : List Nat),
              ValidPinnedSet (G.deleteVertex u hu) S_del →
              FcLB (pinSwitches (protectedFn (G.deleteVertex u hu)) S_del) ((G.deleteVertex u hu).phi - S_del.length) := by
            intro u hu S_del hSd
            have hHn : 1 ≤ (G.deleteVertex u hu).n := by change 1 ≤ G.n - 1; omega
            have hHe : (G.deleteVertex u hu).edges.length ≤ G.edges.length := by have := deleteVertex_edges_length G u hu; omega
            have hcc_le := cycleCount_deleteVertex_le hu
            exact ih_lt (G.deleteVertex u hu) hHn (isPseudoforest_deleteVertex hp hu)
              (by by_cases hlt : cycleCount (G.deleteVertex u hu) < cycleCount G; exact Or.inl hlt
                  exact Or.inr ⟨by omega, by change G.n - 1 + _ < _; omega⟩) S_del hSd
          -- Helper: deleting 2 vertices `u1, u2` gives `ih_lt` on `(H2, S2)`!
          have ih_del2 : ∀ (u1 : Nat) (hu1 : u1 < G.n) (u2 : Nat) (hu2 : u2 < (G.deleteVertex u1 hu1).n) (S2 : List Nat),
              ValidPinnedSet ((G.deleteVertex u1 hu1).deleteVertex u2 hu2) S2 →
              FcLB (pinSwitches (protectedFn ((G.deleteVertex u1 hu1).deleteVertex u2 hu2)) S2)
                   (((G.deleteVertex u1 hu1).deleteVertex u2 hu2).phi - S2.length) := by
            intro u1 hu1 u2 hu2 S2 hS2
            let H1 := G.deleteVertex u1 hu1; let H2 := H1.deleteVertex u2 hu2
            have hH2n : 1 ≤ H2.n := by change 1 ≤ G.n - 1 - 1; omega
            have hH2e : H2.edges.length ≤ G.edges.length := by
              have h1 : H1.edges.length + G.deg u1 = G.edges.length := deleteVertex_edges_length G u1 hu1
              have h2 : H2.edges.length + H1.deg u2 = H1.edges.length := deleteVertex_edges_length H1 u2 hu2
              omega
            have hcc2 : cycleCount H2 ≤ cycleCount G :=
              Nat.le_trans (cycleCount_deleteVertex_le hu2) (cycleCount_deleteVertex_le hu1)
            exact ih_lt H2 hH2n (isPseudoforest_deleteVertex (isPseudoforest_deleteVertex hp hu1) hu2)
              (by by_cases hlt : cycleCount H2 < cycleCount G; exact Or.inl hlt
                  exact Or.inr ⟨by omega, by change G.n - 1 - 1 + _ < _; omega⟩) S2 hS2
          -- Helper: `S.length ≤ (G.deleteVertex u hu).phi` whenever `u ∉ S` and `G.deg u = 2`!
          have hS_le_del_phi : ∀ (u : Nat) (hu : u < G.n), u ∉ S → G.deg u = 2 →
              S.length ≤ (G.deleteVertex u hu).phi := by
            intro u hu hu_notS hu_deg2
            let H := G.deleteVertex u hu
            have hHn : 1 ≤ H.n := by change 1 ≤ G.n - 1; omega
            have hS_ne_u : ∀ s ∈ S, s ≠ u := fun s hs e => hu_notS (e ▸ hs)
            let S_sh := S.map (shiftDownVert u)
            have hnd : S_sh.Nodup := by
              have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ≠ u) → (L.map (shiftDownVert u)).Nodup := by
                intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
                  intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
                  refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
                  rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
                  exact hL.1 ((shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba) ▸ hb)
              exact haux S hS.1 hS_ne_u
            have hle := phi_ge_of_hubs hHn hnd (fun x hx => by
              rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
              rcases hS.2 s hs with ⟨hs_lt, _, ws, hws_lt, hsws, hws_deg⟩
              have hws_ne_u : ws ≠ u := fun e => by subst e; omega
              have hws_na_u : ¬ G.adj u ws := fun ha => hS_ne_u s hs (eq_of_adj_leaf hws_deg hsws ha).symm
              have hd_s : 2 ≤ H.deg (shiftDownVert u s) := by
                have h1 : H.deg (shiftDownVert u s) + (if G.adj u s then 1 else 0) = G.deg s := deleteVertex_deg_eq hu hs_lt (hS_ne_u s hs)
                have h3 := hS_deg_eq3 s hs
                by_cases ha : G.adj u s <;> simp [ha] at h1 <;> omega
              have hd_ws : H.deg (shiftDownVert u ws) = 1 := by
                have h1 : H.deg (shiftDownVert u ws) + (if G.adj u ws then 1 else 0) = G.deg ws := deleteVertex_deg_eq hu hws_lt hws_ne_u
                rw [ite_eq_right_of_eq_false _ _ (eq_false hws_na_u), Nat.add_zero] at h1; omega
              have hadj : H.adj (shiftDownVert u s) (shiftDownVert u ws) := by
                apply (deleteVertex_adj_iff hu _ _).mpr
                refine ⟨shiftDownVert_lt hu hs_lt (hS_ne_u s hs), shiftDownVert_lt hu hws_lt hws_ne_u, ?_⟩
                rw [shiftUpVert_shiftDownVert (hS_ne_u s hs), shiftUpVert_shiftDownVert hws_ne_u]; exact hsws
              exact ⟨shiftDownVert_lt hu hs_lt (hS_ne_u s hs), hd_s, shiftDownVert u ws,
                     shiftDownVert_lt hu hws_lt hws_ne_u, hadj, hd_ws⟩)
            simpa [S_sh] using hle
          -- Apply `first_gate_kill_of_bounds`!
          apply first_gate_kill_of_bounds (f := F) (N := N)
          · -- Two distinct essential variables (`G.n + 0` and `G.n + 1`):
            exact ⟨G.n + 0, G.n + 1, by omega,
              pinSwitches_dependsOn_edge_of_deg3 (fun s hs => (hS.2 s hs).1) hS_deg3 (by omega),
              pinSwitches_dependsOn_edge_of_deg3 (fun s hs => (hS.2 s hs).1) hS_deg3 (by omega)⟩
          · -- Lemma P2 (`pinSwitches_no_three_cof`):
            exact pinSwitches_no_three_cof (fun v hv => (hS.2 v hv).1) hdeg1 hS_deg3 hleaf_hub
          · -- Kill EVERY essential variable `x`:
            intro x hdx
            -- Classify `x`: either `x < G.n ∧ x ∉ S` or `x = G.n + j` (`j < G.edges.length`)!
            have hnot_ge : x < G.n + G.edges.length :=
              Classical.byContradiction fun hge =>
                pinSwitches_not_dependsOn_ge G (fun v hv => (hS.2 v hv).1) (by omega) hdx
            by_cases hx_lt : x < G.n
            · -- **Switch variable `x < G.n` (`x ∉ S`)!**
              have hx_notS : x ∉ S := fun hxS => by
                rcases hdx with ⟨env, hne⟩; apply hne
                simp only [F, pinSwitches_eval]; congr 1; funext y
                by_cases hyx : y = x
                · subst hyx; simp [hxS]
                · by_cases hyS : y ∈ S <;> simp [hyS, update, hyx]
              rcases hall x hx_lt with ⟨cyc, hh⟩
              have hm := hh.1
              by_cases hx_cyc : x ∈ cyc
              · -- `x` is a non-hub cycle vertex (`G.deg x = 2`)!
                rcases List.getElem_of_mem hx_cyc with ⟨idx, hidx, rfl⟩
                have hx_deg2 : G.deg (cyc[idx]'hidx) = 2 := hS_cyc hh _ hx_cyc hx_notS
                by_cases hhas_hub : ∃ (j : Nat) (hj : j < cyc.length), cyc[j]'hj ∈ S
                · -- **Step 4 Type 3: Multi-hub cycle non-hub switch `x_u`!**
                  rcases hairy_classify_vertex hh (hS_cyc hh) hidx hx_notS hhas_hub with
                    ⟨rot, ℓ, s, hℓ_le, hs1, hsℓ, _, hh', h0S, hRS, hgap, hcs⟩
                  let c' := cycRot cyc rot
                  have hc'_len : c'.length = cyc.length := cycRot_length cyc rot
                  have hℓ_le' : ℓ + 1 ≤ c'.length := hℓ_le
                  have hℓ_odd : ℓ % 2 = 1 := (hgap_par hh' ℓ hℓ_le h0S hRS hgap).resolve_left (by omega)
                  have hnu_x := hairy_del_gap_vertex_nu hh' hS hℓ_le hs1 hsℓ h0S hRS hgap (hcs.symm ▸ hx_lt)
                  have hnu_x' : (G.deleteVertex (cyc[idx]'hidx) hx_lt).nu + ℓ / 2 = G.nu + (s - 1) / 2 + (ℓ - s) / 2 := by
                    simpa [hcs] using hnu_x
                  have hx_del_n : 1 ≤ (G.deleteVertex (cyc[idx]'hidx) hx_lt).n := by change 1 ≤ G.n - 1; omega
                  have hx_del_e : (G.deleteVertex (cyc[idx]'hidx) hx_lt).edges.length + 2 = G.edges.length := by
                    have := deleteVertex_edges_length G (cyc[idx]'hidx) hx_lt; omega
                  have hS_del_x_valid := (validPinnedSet_deleteVertex_unpin hx_lt hS.1 (fun v hv => (hS.2 v hv).1) hx_notS
                    (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩)).1
                  have hlb_x_true_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hx_lt hx_del_n hS.1
                    (fun v hv => (hS.2 v hv).1) hx_notS (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩)
                    (ih_del1 (cyc[idx]'hidx) hx_lt _ hS_del_x_valid)
                  have hfilt_x_le : (S.filter (fun v => !decide (G.adj (cyc[idx]'hidx) v))).length ≤ S.length := List.length_filter_le _ _
                  have hkx_le2 : S.length - (S.filter (fun v => !decide (G.adj (cyc[idx]'hidx) v))).length ≤ 2 := by
                    have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
                      intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
                    have hsp := haux S (fun v => decide (G.adj (cyc[idx]'hidx) v))
                    have hsub := nodup_length_le_of_subset (nodup_filter _ hS.1) (fun v hv =>
                      (mem_neighbors_iff G (cyc[idx]'hidx) v).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
                    rw [← deg_eq_neighbors_length, hx_deg2] at hsub; omega
                  have hS_le_x := hS_le_del_phi (cyc[idx]'hidx) hx_lt hx_notS hx_deg2
                  by_cases hs_ev : s % 2 = 0
                  · -- `s` even: `Δν = -1`, `x_u = 1` gives `N - 2`!
                    have hnu_m1 : (G.deleteVertex (cyc[idx]'hidx) hx_lt).nu + 1 = G.nu := by omega
                    have hphi_x : (G.deleteVertex (cyc[idx]'hidx) hx_lt).phi + 4 = G.phi := by
                      have := two_mul_nu_le_n (G.deleteVertex (cyc[idx]'hidx) hx_lt)
                      have hne : (G.deleteVertex (cyc[idx]'hidx) hx_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                      unfold FinGraph.phi; omega
                    have hlb1 : FcLB (restrictFn F (cyc[idx]'hidx) true) (N - 2) :=
                      fcLB_mono hlb_x_true_raw (by rw [hx_deg2, List.length_map]; dsimp only [N]; omega)
                    exact Or.inl ⟨true, nonConst_of_fcLB_pos (by omega) hlb1, hlb1⟩
                  · -- `s` odd: `Δν = 0`, `x_u = 1` gives `N - 3`!
                    have hnu_0 : (G.deleteVertex (cyc[idx]'hidx) hx_lt).nu = G.nu := by omega
                    have hphi_x : (G.deleteVertex (cyc[idx]'hidx) hx_lt).phi + 5 = G.phi := by
                      have := two_mul_nu_le_n (G.deleteVertex (cyc[idx]'hidx) hx_lt)
                      have hne : (G.deleteVertex (cyc[idx]'hidx) hx_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                      unfold FinGraph.phi; omega
                    have hlb1 : FcLB (restrictFn F (cyc[idx]'hidx) true) (N - 3) :=
                      fcLB_mono hlb_x_true_raw (by rw [hx_deg2, List.length_map]; dsimp only [N]; omega)
                    by_cases hℓ3 : 3 ≤ ℓ
                    · -- `ℓ ≥ 3, s` odd: adjacent even-index neighbor `v = c'[s']` gives `x_u = 0` → `N - 2`!
                      let s' := if s < ℓ then s + 1 else s - 1
                      have hs'_bounds : 1 ≤ s' ∧ s' ≤ ℓ ∧ s' % 2 = 0 := by dsimp only [s']; split <;> omega
                      let v := c'[s']'(by omega)
                      have hv_lt : v < G.n := hairy_cyc_lt hh' v (List.getElem_mem _)
                      have hv_deg2 : G.deg v = 2 := by
                        have := hgap (s' - 1) (by omega)
                        have heq : c'[s' - 1 + 1]'(by omega) = v := by dsimp only [v]; congr 1; omega
                        rwa [heq] at this
                      have hv_notS : v ∉ S := fun hm => by have := hS_deg_eq3 v hm; omega
                      have hxv_adj : G.adj (cyc[idx]'hidx) v := by
                        have hh'_c' : IsHairyCycle G (compVerts G (cyc[idx]'hidx)) c' := hh'
                        rw [← hcs]; dsimp only [v, s']; split
                        · have h1 := hh'_c'.2.2.2.1 s (by omega)
                          have hmod : (s + 1) % c'.length = s + 1 := Nat.mod_eq_of_lt (by omega)
                          simp only [hmod] at h1; exact h1
                        · have h1 := hh'_c'.2.2.2.1 (s - 1) (by omega)
                          have hmod : (s - 1 + 1) % c'.length = s := by rw [show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt (by omega)]
                          simp only [hmod] at h1; exact adj_symm h1
                      have hv_ne_x : v ≠ cyc[idx]'hidx := (adj_ne hxv_adj).symm
                      let Sx := (cyc[idx]'hidx) :: S
                      have hSx_nd : Sx.Nodup := List.nodup_cons.mpr ⟨hx_notS, hS.1⟩
                      have hSx_lt : ∀ z ∈ Sx, z < G.n := fun z hz => by
                        rw [List.mem_cons] at hz; rcases hz with rfl | hz'; exact hx_lt; exact (hS.2 z hz').1
                      have hv_notSx : v ∉ Sx := fun hm => by rw [List.mem_cons] at hm; rcases hm with h | h; exact hv_ne_x h; exact hv_notS h
                      have hSx_leaf : ∀ z ∈ Sx, ¬ G.adj v z → 2 ≤ G.deg z ∧ ∃ w < G.n, G.adj z w ∧ G.deg w = 1 := by
                        intro z hz hna; rw [List.mem_cons] at hz; rcases hz with rfl | hz'
                        · exact (hna (adj_symm hxv_adj)).elim
                        · exact ⟨(hS.2 z hz').2.1, (hS.2 z hz').2.2⟩
                      -- `DependsOn (pinSwitches (protectedFn G) Sx) v`!
                      have hdep_v : DependsOn (pinSwitches (protectedFn G) Sx) v := by
                        -- `cyc[idx]` has an incident edge NOT incident to `v` (since `G.deg (cyc[idx]) = 2`),
                        -- and every `z ∈ S` has its leaf edge `(z, wz)` NOT incident to `v`!
                        have hex_x_other : ∃ (k : Nat) (hk : k < G.edges.length),
                            edgeIncident (G.edges[k]'hk) (cyc[idx]'hidx) = true ∧ edgeIncident (G.edges[k]'hk) v = false := by
                          rcases adj_iff_exists_edge.mp hxv_adj with ⟨jv, hjv, hev⟩
                          cases hL : incidentEdgeIdxs G.edges (cyc[idx]'hidx) with
                          | nil => unfold FinGraph.deg at hx_deg2; rw [hL] at hx_deg2; simp at hx_deg2
                          | cons j1 r =>
                            cases r with
                            | nil => unfold FinGraph.deg at hx_deg2; rw [hL] at hx_deg2; simp at hx_deg2
                            | cons j2 t =>
                              have hnd := incidentEdgeIdxs_nodup G.edges (cyc[idx]'hidx); rw [hL] at hnd
                              have hj12 : j1 ≠ j2 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
                              have hne_inc : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) (cyc[idx]'hidx) = true →
                                  k ≠ jv → edgeIncident (G.edges[k]'hk) v = false := by
                                intro k hk hinc_x hkjv; cases hc : edgeIncident (G.edges[k]'hk) v; · rfl
                                · exfalso; rw [edgeIncident_iff] at hinc_x hc
                                  have hek : G.edges[k]'hk = (cyc[idx]'hidx, v) ∨ G.edges[k]'hk = (v, cyc[idx]'hidx) := by
                                    rcases hinc_x with a | a <;> rcases hc with b | b
                                    · exact (hv_ne_x (b.symm.trans a)).elim
                                    · exact Or.inl (Prod.ext a b)
                                    · exact Or.inr (Prod.ext b a)
                                    · exact (hv_ne_x (b.symm.trans a)).elim
                                  exact hkjv (unique_edge_of_endpoints hk hjv hek hev)
                              by_cases h1 : j1 = jv
                              · have hm2 : j2 ∈ incidentEdgeIdxs G.edges (cyc[idx]'hidx) := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                                rcases (mem_incidentEdgeIdxs_iff G.edges _ j2).mp hm2 with ⟨hj2, hinc2⟩
                                exact ⟨j2, hj2, hinc2, hne_inc j2 hj2 hinc2 (by omega)⟩
                              · have hm1 : j1 ∈ incidentEdgeIdxs G.edges (cyc[idx]'hidx) := by rw [hL]; exact List.mem_cons_self ..
                                rcases (mem_incidentEdgeIdxs_iff G.edges _ j1).mp hm1 with ⟨hj1, hinc1⟩
                                exact ⟨j1, hj1, hinc1, hne_inc j1 hj1 hinc1 h1⟩
                        let env : Nat → Bool := fun y =>
                          if y < G.n then true
                          else if h' : y - G.n < G.edges.length then !edgeIncident (G.edges[y - G.n]'h') v else true
                        have hge_notSx : ∀ y, G.n ≤ y → y ∉ Sx := fun y hy hm => by have := hSx_lt y hm; omega
                        refine ⟨env, ?_⟩
                        have hf : pinSwitches (protectedFn G) Sx (update env v false) = false := by
                          cases hc : pinSwitches (protectedFn G) Sx (update env v false); · rfl
                          · exfalso; simp only [pinSwitches_eval] at hc
                            rcases (protectedFn_iff G _).mp hc v hv_lt with hsw | ⟨k, hk, hinc, hEk⟩
                            · simp [hv_notSx, update] at hsw
                            · simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                    env, show ¬ (G.n + k < G.n) by omega, hk, hinc] at hEk
                        have ht : pinSwitches (protectedFn G) Sx (update env v true) = true := by
                          simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro z hz
                          by_cases hzv : z = v
                          · rw [hzv]; left; simp [hv_notSx, update]
                          · by_cases hzSx : z ∈ Sx
                            · rw [List.mem_cons] at hzSx; rcases hzSx with rfl | hzS
                              · rcases hex_x_other with ⟨k, hk, hinc_x, hnot_v⟩
                                right; refine ⟨k, hk, hinc_x, ?_⟩
                                simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                      env, show ¬ (G.n + k < G.n) by omega, hk, hnot_v]
                              · rcases (hS.2 z hzS).2.2 with ⟨wz, _, hzwz, hwz_deg⟩
                                have hwz_ne_v : wz ≠ v := fun e => by subst e; omega
                                rcases adj_iff_exists_edge.mp hzwz with ⟨k, hk, hek⟩
                                have hnot_v : edgeIncident (G.edges[k]'hk) v = false := by
                                  rcases hek with h' | h' <;> simp [edgeIncident, h', hzv, hwz_ne_v]
                                have hinc_z : edgeIncident (G.edges[k]'hk) z = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
                                right; refine ⟨k, hk, hinc_z, ?_⟩
                                simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                      env, show ¬ (G.n + k < G.n) by omega, hk, hnot_v]
                            · left; simp [hzSx, update, hzv, env, hz]
                        rw [hf, ht]; simp
                      have hv_del_n : 1 ≤ (G.deleteVertex v hv_lt).n := by change 1 ≤ G.n - 1; omega
                      have hS_del_v_valid := (validPinnedSet_deleteVertex_unpin hv_lt hSx_nd hSx_lt hv_notSx hSx_leaf).1
                      have hlb_v_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hv_lt hv_del_n hSx_nd hSx_lt hv_notSx hSx_leaf
                        (ih_del1 v hv_lt _ hS_del_v_valid)
                      have hnu_v : (G.deleteVertex v hv_lt).nu + ℓ / 2 = G.nu + (s' - 1) / 2 + (ℓ - s') / 2 :=
                        hairy_del_gap_vertex_nu hh' hS hℓ_le hs'_bounds.1 hs'_bounds.2.1 h0S hRS hgap hv_lt
                      have hnu_v_m1 : (G.deleteVertex v hv_lt).nu + 1 = G.nu := by omega
                      have hv_del_e : (G.deleteVertex v hv_lt).edges.length + 2 = G.edges.length := by
                        have := deleteVertex_edges_length G v hv_lt; omega
                      have hphi_v : (G.deleteVertex v hv_lt).phi + 4 = G.phi := by
                        have := two_mul_nu_le_n (G.deleteVertex v hv_lt)
                        have hne : (G.deleteVertex v hv_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                        unfold FinGraph.phi; omega
                      have hfilt_v_le : (Sx.filter (fun z => !decide (G.adj v z))).length ≤ Sx.length := List.length_filter_le _ _
                      have hkv_le2 : Sx.length - (Sx.filter (fun z => !decide (G.adj v z))).length ≤ 2 := by
                        have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
                          intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
                        have hsp := haux Sx (fun z => decide (G.adj v z))
                        have hsub := nodup_length_le_of_subset (nodup_filter _ hSx_nd) (fun z hz =>
                          (mem_neighbors_iff G v z).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hz).2))
                        rw [← deg_eq_neighbors_length, hv_deg2] at hsub; omega
                      -- `Sx.filter (!G.adj v ·)` drops `cyc[idx]` (`G.adj v cyc[idx]`), so its length ≤ `S.length`!
                      have hfilt_le_S : (Sx.filter (fun z => !decide (G.adj v z))).length ≤ S.length := by
                        have heq : Sx.filter (fun z => !decide (G.adj v z)) = S.filter (fun z => !decide (G.adj v z)) := by
                          simp [Sx, adj_symm hxv_adj]
                        rw [heq]; exact List.length_filter_le _ _
                      have hS_le_v := hS_le_del_phi v hv_lt hv_notS hv_deg2
                      have hlb_v_true : FcLB (restrictFn (pinSwitches (protectedFn G) Sx) v true) (N - 3) :=
                        fcLB_mono hlb_v_raw (by rw [hv_deg2, List.length_map]; simp only [Sx, List.length_cons] at hfilt_v_le hkv_le2 ⊢; dsimp only [N]; omega)
                      have hlb0_Sx := pin1_add (a := true) hdep_v (nonConst_of_fcLB_pos (by omega) hlb_v_true) hlb_v_true
                      have hlb0 : FcLB (restrictFn F (cyc[idx]'hidx) false) (N - 2) := by
                        dsimp only [F]; rw [← pinSwitches_cons_restrict]; exact fcLB_mono hlb0_Sx (by omega)
                      exact Or.inl ⟨false, nonConst_of_fcLB_pos (by omega) hlb0, hlb0⟩
                    · -- `ℓ = 1, s = 1`: `hairy_ell1_pin_lb` gives `x_u = 0` → `N - 4`!
                      have hℓ1 : ℓ = 1 := by omega
                      have hs1' : s = 1 := by omega
                      have hm3 : 3 ≤ c'.length := hh'.1
                      let hL := c'[0]'(by omega)
                      let hR := c'[2]'(by omega)
                      have hhR_S : hR ∈ S := by
                        have hRS' : c'[(ℓ + 1) % c'.length]'(Nat.mod_lt _ (by omega)) ∈ S := hRS
                        have hmod : (ℓ + 1) % c'.length = 2 := by rw [hℓ1, Nat.mod_eq_of_lt (by omega : 2 < c'.length)]
                        simp only [hmod] at hRS'; exact hRS'
                      have hhL_ne_hR : hL ≠ hR := fun e => by
                        have := nodup_getElem_inj hh'.2.1 (by omega : 0 < c'.length) (by omega : 2 < c'.length) e; omega
                      have hhR_deg3 : G.deg hR = 3 := hS_deg_eq3 hR hhR_S
                      rcases (hS.2 hR hhR_S).2.2 with ⟨wR, hwR, h_adj_wR, hwR_deg⟩
                      have hno_other_leaf_hR : ∀ z, G.adj hR z → G.deg z = 1 → z = wR := by
                        intro z hz hzd1
                        have hh'_c' : IsHairyCycle G (compVerts G (cyc[idx]'hidx)) c' := hh'
                        rcases hairy_cyc_neighbors hh'_c' (by omega : 2 < c'.length) with ⟨hneNP, hadjN, hadjP, _, _⟩
                        have hne_N : z ≠ c'[(2 + 1) % c'.length]'(Nat.mod_lt _ (by omega)) := fun e => by
                          have h2 := (hairy_cyc_neighbors hh'_c' (Nat.mod_lt (2 + 1) (by omega))).2.2.2.1; rw [e] at hzd1; omega
                        have hne_P : z ≠ c'[(2 + c'.length - 1) % c'.length]'(Nat.mod_lt _ (by omega)) := fun e => by
                          have h2 := (hairy_cyc_neighbors hh'_c' (Nat.mod_lt (2 + c'.length - 1) (by omega))).2.2.2.1; rw [e] at hzd1; omega
                        have hwR_ne_N : wR ≠ c'[(2 + 1) % c'.length]'(Nat.mod_lt _ (by omega)) := fun e => by
                          have h2 := (hairy_cyc_neighbors hh'_c' (Nat.mod_lt (2 + 1) (by omega))).2.2.2.1; rw [e] at hwR_deg; omega
                        have hwR_ne_P : wR ≠ c'[(2 + c'.length - 1) % c'.length]'(Nat.mod_lt _ (by omega)) := fun e => by
                          have h2 := (hairy_cyc_neighbors hh'_c' (Nat.mod_lt (2 + c'.length - 1) (by omega))).2.2.2.1; rw [e] at hwR_deg; omega
                        apply Classical.byContradiction; intro hzwR
                        have h4 : [c'[(2 + 1) % c'.length]'(Nat.mod_lt _ (by omega)),
                                   c'[(2 + c'.length - 1) % c'.length]'(Nat.mod_lt _ (by omega)), z, wR].Nodup := by
                          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨⟨hneNP, hne_N.symm, hwR_ne_N.symm⟩, ⟨hne_P.symm, hwR_ne_P.symm⟩, hzwR, not_false, List.nodup_nil⟩
                        have hle := nodup_length_le_of_subset h4 (fun v hv => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                          rw [mem_neighbors_iff]; rcases hv with rfl | rfl | rfl | rfl
                          exact hadjN; exact hadjP; exact hz; exact h_adj_wR)
                        rw [← deg_eq_neighbors_length, hhR_deg3] at hle; simp at hle
                      have hu_eq : cyc[idx]'hidx = c'[1]'(by omega) := by rw [← hcs]; congr 1
                      have hu_adj_L : G.adj (cyc[idx]'hidx) hL := by
                        rw [hu_eq]; apply adj_symm
                        have h1 : G.adj hL (c'[(0 + 1) % c'.length]'(Nat.mod_lt _ (by omega))) := hh'.2.2.2.1 0 (by omega)
                        have hmod : (0 + 1) % c'.length = 1 := Nat.mod_eq_of_lt (by omega)
                        simp only [hmod] at h1; exact h1
                      have hu_adj_R : G.adj (cyc[idx]'hidx) hR := by
                        rw [hu_eq]
                        have h1 : G.adj (c'[1]'(by omega)) (c'[(1 + 1) % c'.length]'(Nat.mod_lt _ (by omega))) := hh'.2.2.2.1 1 (by omega)
                        have hmod : (1 + 1) % c'.length = 2 := Nat.mod_eq_of_lt (by omega)
                        simp only [hmod] at h1; exact h1
                      have hwR_ne_u : wR ≠ cyc[idx]'hidx := fun e => by subst e; omega
                      have hhR_ne_u : hR ≠ cyc[idx]'hidx := (adj_ne hu_adj_R).symm
                      have hhR_ne_wR : hR ≠ wR := adj_ne h_adj_wR
                      have hw1 : shiftDownVert (cyc[idx]'hidx) wR < (G.deleteVertex (cyc[idx]'hidx) hx_lt).n :=
                        shiftDownVert_lt hx_lt hwR hwR_ne_u
                      have hhR1_ne_w1 : shiftDownVert (cyc[idx]'hidx) hR ≠ shiftDownVert (cyc[idx]'hidx) wR :=
                        fun e => hhR_ne_wR (shiftDown_inj hhR_ne_u hwR_ne_u e)
                      have hhR2 : shiftDownVert (shiftDownVert (cyc[idx]'hidx) wR) (shiftDownVert (cyc[idx]'hidx) hR) <
                          ((G.deleteVertex (cyc[idx]'hidx) hx_lt).deleteVertex (shiftDownVert (cyc[idx]'hidx) wR) hw1).n :=
                        shiftDownVert_lt hw1 (shiftDownVert_lt hx_lt (hS.2 hR hhR_S).1 hhR_ne_u) hhR1_ne_w1
                      -- `hL` and its leaf `wL` survive in `H3`, so `1 ≤ H3.n` (`5 ≤ G.n`)!
                      rcases (hS.2 hL h0S).2.2 with ⟨wL, hwL, hhL_wL, hwL_deg⟩
                      have hGn5 : 5 ≤ G.n := by
                        have hwL_not : wL ∉ c' := fun hm' => by
                          rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩
                          have h2 : 2 ≤ G.deg (c'[t]'ht) := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
                        have hwR_not : wR ∉ c' := fun hm' => by
                          rcases List.getElem_of_mem hm' with ⟨t, ht, rfl⟩
                          have h2 : 2 ≤ G.deg (c'[t]'ht) := (hairy_cyc_neighbors hh' ht).2.2.2.1; omega
                        have hwLR : wL ≠ wR := fun e => hhL_ne_hR (eq_of_adj_leaf hwR_deg h_adj_wR (e ▸ hhL_wL))
                        have hnd5 : (wL :: wR :: c').Nodup := List.nodup_cons.mpr ⟨by simp [hwLR, hwL_not], List.nodup_cons.mpr ⟨hwR_not, hh'.2.1⟩⟩
                        have hle := nodup_length_le_of_subset hnd5 (fun v hv => by
                          rw [List.mem_range]; simp only [List.mem_cons] at hv
                          rcases hv with rfl | rfl | hv'; exact hwL; exact hwR; exact hairy_cyc_lt hh' v hv')
                        rw [List.length_range] at hle; simp at hle; omega
                      let H_u := G.deleteVertex (cyc[idx]'hidx) hx_lt
                      let w1 := shiftDownVert (cyc[idx]'hidx) wR
                      let H_uw := H_u.deleteVertex w1 hw1
                      let hR2 := shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) hR)
                      let H3 := H_uw.deleteVertex hR2 hhR2
                      let S_uw := (S.erase hR).map (fun z => shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) z))
                      let S3 := (S_uw.filter (fun z => !decide (H_uw.adj hR2 z))).map (shiftDownVert hR2)
                      have hH3_n : 1 ≤ H3.n := by change 1 ≤ G.n - 1 - 1 - 1; omega
                      have hH3_e : H3.edges.length + 4 = G.edges.length := by
                        have h1 : H_u.edges.length + G.deg (cyc[idx]'hidx) = G.edges.length := deleteVertex_edges_length G _ hx_lt
                        have hdw1 : H_u.deg w1 = 1 := by
                          have hna : ¬ G.adj (cyc[idx]'hidx) wR := fun ha => hhR_ne_u (eq_of_adj_leaf hwR_deg h_adj_wR ha).symm
                          have hd : H_u.deg w1 + (if G.adj (cyc[idx]'hidx) wR then 1 else 0) = G.deg wR := deleteVertex_deg_eq hx_lt hwR hwR_ne_u
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hna), Nat.add_zero] at hd; omega
                        have h2 : H_uw.edges.length + H_u.deg w1 = H_u.edges.length := deleteVertex_edges_length H_u w1 hw1
                        have hdhR2 : H_uw.deg hR2 = 1 := by
                          have hd1 : H_u.deg (shiftDownVert (cyc[idx]'hidx) hR) + (if G.adj (cyc[idx]'hidx) hR then 1 else 0) = G.deg hR :=
                            deleteVertex_deg_eq hx_lt (hS.2 hR hhR_S).1 hhR_ne_u
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hu_adj_R)] at hd1
                          have hadj1 : H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) hR) := by
                            apply (deleteVertex_adj_iff hx_lt _ _).mpr
                            refine ⟨hw1, shiftDownVert_lt hx_lt (hS.2 hR hhR_S).1 hhR_ne_u, ?_⟩
                            rw [shiftUpVert_shiftDownVert hwR_ne_u, shiftUpVert_shiftDownVert hhR_ne_u]; exact adj_symm h_adj_wR
                          have hd2 : H_uw.deg hR2 + (if H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) hR) then 1 else 0) = H_u.deg (shiftDownVert (cyc[idx]'hidx) hR) :=
                            deleteVertex_deg_eq hw1 (shiftDownVert_lt hx_lt (hS.2 hR hhR_S).1 hhR_ne_u) hhR1_ne_w1
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hadj1)] at hd2; omega
                        have h3 : H3.edges.length + H_uw.deg hR2 = H_uw.edges.length := deleteVertex_edges_length H_uw hR2 hhR2
                        omega
                      have hH3_nu : H3.nu + 1 = G.nu :=
                        hairy_del_three_ell1_nu hh' hS (i := 2) (by change 2 < c'.length; omega) hhR_S hhR_deg3 hwR h_adj_wR hwR_deg
                          hx_lt hx_deg2 h0S hhL_ne_hR hu_adj_L hu_adj_R hw1 hhR2
                      have hH3_phi : H3.phi + 10 = G.phi := by
                        have := two_mul_nu_le_n H3
                        have hn3 : H3.n + 3 = G.n := by change G.n - 1 - 1 - 1 + 3 = G.n; omega
                        unfold FinGraph.phi; omega
                      -- Verify `ValidPinnedSet H3 S3` via `validPinnedSet_deleteVertex_unpin` on `(H_uw, hR2, S_uw)`!
                      have hSuw_nd : S_uw.Nodup := by
                        have haux : ∀ L : List Nat, L.Nodup → (∀ z ∈ L, z ≠ cyc[idx]'hidx ∧ z ≠ wR) →
                            (L.map (fun z => shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) z))).Nodup := by
                          intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r' ih =>
                            intro hL hne; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
                            refine ⟨fun hm' => ?_, ih hL.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
                            rcases List.mem_map.mp hm' with ⟨b, hb, hba⟩
                            have ha := hne a (List.mem_cons_self ..); have hb' := hne b (List.mem_cons_of_mem _ hb)
                            have hba1 := shiftDown_inj (fun e => hb'.2 (shiftDown_inj hb'.1 hwR_ne_u e))
                              (fun e => ha.2 (shiftDown_inj ha.1 hwR_ne_u e)) hba
                            exact hL.1 ((shiftDown_inj hb'.1 ha.1 hba1) ▸ hb)
                        exact haux (S.erase hR) (list_nodup_erase hS.1) (fun z hz => by
                          have hzS := ((mem_erase_iff_of_nodup S hR z hS.1).mp hz).1
                          exact ⟨fun e => hx_notS (e ▸ hzS), fun e => by subst e; have := hS_deg_eq3 z hzS; omega⟩)
                      have hSuw_lt : ∀ z ∈ S_uw, z < H_uw.n := fun z hz => by
                        rcases List.mem_map.mp hz with ⟨s0, hs0e, rfl⟩
                        have hs0S := ((mem_erase_iff_of_nodup S hR s0 hS.1).mp hs0e).1
                        have hne1 : s0 ≠ cyc[idx]'hidx := fun e => hx_notS (e ▸ hs0S)
                        have hne2 : s0 ≠ wR := fun e => by subst e; have := hS_deg_eq3 s0 hs0S; omega
                        exact shiftDownVert_lt hw1 (shiftDownVert_lt hx_lt (hS.2 s0 hs0S).1 hne1) (fun e => hne2 (shiftDown_inj hne1 hwR_ne_u e))
                      have hhR2_not_Suw : hR2 ∉ S_uw := fun hm => by
                        rcases List.mem_map.mp hm with ⟨s0, hs0e, hEq⟩
                        rcases (mem_erase_iff_of_nodup S hR s0 hS.1).mp hs0e with ⟨hs0S, hs0_ne⟩
                        have hne1 : s0 ≠ cyc[idx]'hidx := fun e => hx_notS (e ▸ hs0S)
                        have hne2 : s0 ≠ wR := fun e => by subst e; have := hS_deg_eq3 s0 hs0S; omega
                        have h1 := shiftDown_inj (fun e => hne2 (shiftDown_inj hne1 hwR_ne_u e)) hhR1_ne_w1 hEq
                        exact hs0_ne (shiftDown_inj hne1 hhR_ne_u h1)
                      have hSuw_leaf : ∀ z ∈ S_uw, ¬ H_uw.adj hR2 z → 2 ≤ H_uw.deg z ∧ ∃ wz < H_uw.n, H_uw.adj z wz ∧ H_uw.deg wz = 1 := by
                        intro z hz hna
                        rcases List.mem_map.mp hz with ⟨s0, hs0e, rfl⟩
                        rcases (mem_erase_iff_of_nodup S hR s0 hS.1).mp hs0e with ⟨hs0S, hs0_ne⟩
                        have hne1 : s0 ≠ cyc[idx]'hidx := fun e => hx_notS (e ▸ hs0S)
                        have hne2 : s0 ≠ wR := fun e => by subst e; have := hS_deg_eq3 s0 hs0S; omega
                        rcases hS.2 s0 hs0S with ⟨hs0_lt, _, ws, hws_lt, hs0ws, hws_deg⟩
                        have hws_ne1 : ws ≠ cyc[idx]'hidx := fun e => by subst e; omega
                        have hws_ne2 : ws ≠ wR := fun e => hs0_ne (eq_of_adj_leaf hwR_deg h_adj_wR (e ▸ hs0ws))
                        have hws_na_u : ¬ G.adj (cyc[idx]'hidx) ws := fun ha => hne1 (eq_of_adj_leaf hws_deg hs0ws ha).symm
                        have hws_na_wR : ¬ G.adj wR ws := fun ha => by
                          have : ws = hR := eq_of_adj_leaf hwR_deg h_adj_wR (adj_symm ha); subst this; omega
                        have hs0_na_wR : ¬ G.adj wR s0 := fun ha => hs0_ne (eq_of_adj_leaf hwR_deg h_adj_wR (adj_symm ha))
                        have hd_s0 : 2 ≤ H_uw.deg (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) s0)) := by
                          have h1 : H_u.deg (shiftDownVert (cyc[idx]'hidx) s0) + (if G.adj (cyc[idx]'hidx) s0 then 1 else 0) = G.deg s0 :=
                            deleteVertex_deg_eq hx_lt hs0_lt hne1
                          have h2 : H_uw.deg (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) s0)) +
                              (if H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) s0) then 1 else 0) = H_u.deg (shiftDownVert (cyc[idx]'hidx) s0) :=
                            deleteVertex_deg_eq hw1 (shiftDownVert_lt hx_lt hs0_lt hne1) (fun e => hne2 (shiftDown_inj hne1 hwR_ne_u e))
                          have hna1 : ¬ H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) s0) := fun ha =>
                            hs0_na_wR (by have := ((deleteVertex_adj_iff hx_lt _ _).mp ha).2.2; rwa [shiftUpVert_shiftDownVert hwR_ne_u, shiftUpVert_shiftDownVert hne1] at this)
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hna1), Nat.add_zero] at h2
                          have h3 := hS_deg_eq3 s0 hs0S
                          by_cases ha : G.adj (cyc[idx]'hidx) s0 <;> simp [ha] at h1 <;> omega
                        have hd_ws : H_uw.deg (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) ws)) = 1 := by
                          have h1 : H_u.deg (shiftDownVert (cyc[idx]'hidx) ws) + (if G.adj (cyc[idx]'hidx) ws then 1 else 0) = G.deg ws :=
                            deleteVertex_deg_eq hx_lt hws_lt hws_ne1
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hws_na_u), Nat.add_zero] at h1
                          have h2 : H_uw.deg (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) ws)) +
                              (if H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) ws) then 1 else 0) = H_u.deg (shiftDownVert (cyc[idx]'hidx) ws) :=
                            deleteVertex_deg_eq hw1 (shiftDownVert_lt hx_lt hws_lt hws_ne1) (fun e => hws_ne2 (shiftDown_inj hws_ne1 hwR_ne_u e))
                          have hna1 : ¬ H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) ws) := fun ha =>
                            hws_na_wR (by have := ((deleteVertex_adj_iff hx_lt _ _).mp ha).2.2; rwa [shiftUpVert_shiftDownVert hwR_ne_u, shiftUpVert_shiftDownVert hws_ne1] at this)
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hna1), Nat.add_zero] at h2; omega
                        have hadj_uw : H_uw.adj (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) s0)) (shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) ws)) := by
                          apply (deleteVertex_adj_iff hw1 _ _).mpr
                          refine ⟨shiftDownVert_lt hw1 (shiftDownVert_lt hx_lt hs0_lt hne1) (fun e => hne2 (shiftDown_inj hne1 hwR_ne_u e)),
                                  shiftDownVert_lt hw1 (shiftDownVert_lt hx_lt hws_lt hws_ne1) (fun e => hws_ne2 (shiftDown_inj hws_ne1 hwR_ne_u e)), ?_⟩
                          rw [shiftUpVert_shiftDownVert (fun e => hne2 (shiftDown_inj hne1 hwR_ne_u e)),
                              shiftUpVert_shiftDownVert (fun e => hws_ne2 (shiftDown_inj hws_ne1 hwR_ne_u e))]
                          apply (deleteVertex_adj_iff hx_lt _ _).mpr
                          refine ⟨shiftDownVert_lt hx_lt hs0_lt hne1, shiftDownVert_lt hx_lt hws_lt hws_ne1, ?_⟩
                          rw [shiftUpVert_shiftDownVert hne1, shiftUpVert_shiftDownVert hws_ne1]; exact hs0ws
                        exact ⟨hd_s0, shiftDownVert w1 (shiftDownVert (cyc[idx]'hidx) ws),
                               shiftDownVert_lt hw1 (shiftDownVert_lt hx_lt hws_lt hws_ne1) (fun e => hws_ne2 (shiftDown_inj hws_ne1 hwR_ne_u e)),
                               hadj_uw, hd_ws⟩
                      have hS3_valid : ValidPinnedSet H3 S3 :=
                        (validPinnedSet_deleteVertex_unpin hhR2 hSuw_nd hSuw_lt hhR2_not_Suw hSuw_leaf).1
                      have hcc3 : cycleCount H3 ≤ cycleCount G :=
                        Nat.le_trans (cycleCount_deleteVertex_le hhR2)
                          (Nat.le_trans (cycleCount_deleteVertex_le hw1) (cycleCount_deleteVertex_le hx_lt))
                      have hH3_e_le : H3.edges.length ≤ G.edges.length := by omega
                      have hlb_H3 : FcLB (pinSwitches (protectedFn H3) S3) (H3.phi - S3.length) :=
                        ih_lt H3 hH3_n (isPseudoforest_deleteVertex (isPseudoforest_deleteVertex (isPseudoforest_deleteVertex hp hx_lt) hw1) hhR2)
                          (by by_cases hlt : cycleCount H3 < cycleCount G; exact Or.inl hlt
                              exact Or.inr ⟨by omega, by change G.n - 1 - 1 - 1 + _ < _; omega⟩) S3 hS3_valid
                      have hlb0_raw := hairy_ell1_pin_lb hS hx_lt hx_deg2 h0S hhR_S hhL_ne_hR hhR_deg3 hwR h_adj_wR hwR_deg
                        hu_adj_L hu_adj_R hS_deg3 hno_other_leaf_hR hw1 hhR2 hH3_n hlb_H3
                      have hSuw_len : S_uw.length + 1 = S.length := by
                        simp only [S_uw, List.length_map]; exact list_length_erase_of_mem hhR_S
                      have hS3_len : S3.length = (S_uw.filter (fun z => !decide (H_uw.adj hR2 z))).length := List.length_map _
                      have hS3_le_phi : S3.length ≤ H3.phi := validPinnedSet_le_phi hS3_valid
                      have hfilt3_le : S3.length ≤ S_uw.length := by rw [hS3_len]; exact List.length_filter_le _ _
                      have hk3_le1 : S_uw.length - (S_uw.filter (fun z => !decide (H_uw.adj hR2 z))).length ≤ 1 := by
                        have haux : ∀ (L : List Nat) (q : Nat → Bool), (L.filter q).length + (L.filter (fun z => !q z)).length = L.length := by
                          intro L q; induction L with | nil => rfl | cons a r' ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega
                        have hsp := haux S_uw (fun z => decide (H_uw.adj hR2 z))
                        have hsub := nodup_length_le_of_subset (nodup_filter _ hSuw_nd) (fun z hz =>
                          (mem_neighbors_iff H_uw hR2 z).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hz).2))
                        have hdhR2 : H_uw.deg hR2 = 1 := by
                          have hd1 : H_u.deg (shiftDownVert (cyc[idx]'hidx) hR) + (if G.adj (cyc[idx]'hidx) hR then 1 else 0) = G.deg hR :=
                            deleteVertex_deg_eq hx_lt (hS.2 hR hhR_S).1 hhR_ne_u
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hu_adj_R)] at hd1
                          have hadj1 : H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) hR) := by
                            apply (deleteVertex_adj_iff hx_lt _ _).mpr
                            refine ⟨hw1, shiftDownVert_lt hx_lt (hS.2 hR hhR_S).1 hhR_ne_u, ?_⟩
                            rw [shiftUpVert_shiftDownVert hwR_ne_u, shiftUpVert_shiftDownVert hhR_ne_u]; exact adj_symm h_adj_wR
                          have hd2 : H_uw.deg hR2 + (if H_u.adj w1 (shiftDownVert (cyc[idx]'hidx) hR) then 1 else 0) = H_u.deg (shiftDownVert (cyc[idx]'hidx) hR) :=
                            deleteVertex_deg_eq hw1 (shiftDownVert_lt hx_lt (hS.2 hR hhR_S).1 hhR_ne_u) hhR1_ne_w1
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hadj1)] at hd2; omega
                        rw [← deg_eq_neighbors_length, hdhR2] at hsub; omega
                      have hlb0 : FcLB (restrictFn F (cyc[idx]'hidx) false) (N - 4) :=
                        fcLB_mono hlb0_raw (by change H3.phi - S3.length + (1 - (S_uw.length - (S_uw.filter (fun z => !decide (H_uw.adj hR2 z))).length)) + 4 ≥ N - 4; dsimp only [N]; omega)
                      exact Or.inr ⟨nonConst_of_fcLB_pos (by omega) hlb0, nonConst_of_fcLB_pos (by omega) hlb1, Or.inr ⟨hlb1, hlb0⟩⟩
                · -- **Bare cycle switch `x_u` (`∀ v ∈ cyc, v ∉ S ∧ G.deg v = 2`)!**
                  have hbare : ∀ v ∈ cyc, G.deg v = 2 := fun v hv =>
                    hS_cyc hh v hv (fun hm => by rcases List.getElem_of_mem hv with ⟨j, hj, rfl⟩; exact hhas_hub ⟨j, hj, hm⟩)
                  have hbd := hairy_bare_cycle_dels hh hbare hS
                  have hx_del_n : 1 ≤ (G.deleteVertex (cyc[idx]'hidx) hx_lt).n := by change 1 ≤ G.n - 1; omega
                  have hx_del_e : (G.deleteVertex (cyc[idx]'hidx) hx_lt).edges.length + 2 = G.edges.length := by
                    have := deleteVertex_edges_length G (cyc[idx]'hidx) hx_lt; omega
                  have hS_na_x : ∀ s ∈ S, ¬ G.adj (cyc[idx]'hidx) s := fun s hs hadj =>
                    (hbd.1 s (compVerts_closed G _ _ (hh.2.2.1 _ (List.getElem_mem hidx)) s hadj)).2 hs
                  have hfilt_eq_S : S.filter (fun v => !decide (G.adj (cyc[idx]'hidx) v)) = S :=
                    List.filter_eq_self.mpr (fun s hs => by simp [hS_na_x s hs])
                  have hS_del_valid := (validPinnedSet_deleteVertex_unpin hx_lt hS.1 (fun v hv => (hS.2 v hv).1) hx_notS
                    (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩)).1
                  have hlb_x_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hx_lt hx_del_n hS.1
                    (fun v hv => (hS.2 v hv).1) hx_notS (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩)
                    (ih_del1 (cyc[idx]'hidx) hx_lt _ hS_del_valid)
                  have hS_le_x := hS_le_del_phi (cyc[idx]'hidx) hx_lt hx_notS hx_deg2
                  by_cases hev : cyc.length % 2 = 0
                  · have hnu_m1 := (hbd.2.2 idx hidx hx_lt).2 hev
                    have hphi_x : (G.deleteVertex (cyc[idx]'hidx) hx_lt).phi + 4 = G.phi := by
                      have := two_mul_nu_le_n (G.deleteVertex (cyc[idx]'hidx) hx_lt)
                      have hne : (G.deleteVertex (cyc[idx]'hidx) hx_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                      unfold FinGraph.phi; omega
                    have hlb1 : FcLB (restrictFn F (cyc[idx]'hidx) true) (N - 2) :=
                      fcLB_mono hlb_x_raw (by rw [hx_deg2, hfilt_eq_S, List.length_map]; dsimp only [N]; omega)
                    exact Or.inl ⟨true, nonConst_of_fcLB_pos (by omega) hlb1, hlb1⟩
                  · have hodd : cyc.length % 2 = 1 := by omega
                    have hnu_0 := (hbd.2.2 idx hidx hx_lt).1 hodd
                    have hphi_x : (G.deleteVertex (cyc[idx]'hidx) hx_lt).phi + 5 = G.phi := by
                      have := two_mul_nu_le_n (G.deleteVertex (cyc[idx]'hidx) hx_lt)
                      have hne : (G.deleteVertex (cyc[idx]'hidx) hx_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                      unfold FinGraph.phi; omega
                    have hlb1 : FcLB (restrictFn F (cyc[idx]'hidx) true) (N - 3) :=
                      fcLB_mono hlb_x_raw (by rw [hx_deg2, hfilt_eq_S, List.length_map]; dsimp only [N]; omega)
                    -- Branch `x_u = 0`: `PIN_1(x_v = 1)` at neighbor `v := cyc[(idx + 1) % m]` gives `N - 3`!
                    let idx1 := (idx + 1) % cyc.length
                    have hidx1 : idx1 < cyc.length := Nat.mod_lt _ (by omega)
                    let v := cyc[idx1]'hidx1
                    have hv_lt : v < G.n := hairy_cyc_lt hh v (List.getElem_mem hidx1)
                    have hv_deg2 : G.deg v = 2 := hbare v (List.getElem_mem hidx1)
                    have hv_notS : v ∉ S := (hbd.1 v (hh.2.2.1 v (List.getElem_mem hidx1))).2
                    have hxv_adj : G.adj (cyc[idx]'hidx) v := hh.2.2.2.1 idx hidx
                    have hv_ne_x : v ≠ cyc[idx]'hidx := (adj_ne hxv_adj).symm
                    let Sx := (cyc[idx]'hidx) :: S
                    have hSx_nd : Sx.Nodup := List.nodup_cons.mpr ⟨hx_notS, hS.1⟩
                    have hSx_lt : ∀ z ∈ Sx, z < G.n := fun z hz => by
                      rw [List.mem_cons] at hz; rcases hz with rfl | hz'; exact hx_lt; exact (hS.2 z hz').1
                    have hv_notSx : v ∉ Sx := fun hm => by rw [List.mem_cons] at hm; rcases hm with h | h; exact hv_ne_x h; exact hv_notS h
                    have hSx_leaf : ∀ z ∈ Sx, ¬ G.adj v z → 2 ≤ G.deg z ∧ ∃ w < G.n, G.adj z w ∧ G.deg w = 1 := by
                      intro z hz hna; rw [List.mem_cons] at hz; rcases hz with rfl | hz'
                      · exact (hna (adj_symm hxv_adj)).elim
                      · exact ⟨(hS.2 z hz').2.1, (hS.2 z hz').2.2⟩
                    have hS_na_v : ∀ s ∈ S, ¬ G.adj v s := fun s hs hadj =>
                      (hbd.1 s (compVerts_closed G _ _ (hh.2.2.1 v (List.getElem_mem hidx1)) s hadj)).2 hs
                    have hfilt_v_eq : Sx.filter (fun z => !decide (G.adj v z)) = S := by
                      simp only [Sx, List.filter_cons, adj_symm hxv_adj, decide_true, Bool.not_true]
                      exact List.filter_eq_self.mpr (fun s hs => by simp [hS_na_v s hs])
                    have hv_del_n : 1 ≤ (G.deleteVertex v hv_lt).n := by change 1 ≤ G.n - 1; omega
                    have hS_del_v_valid := (validPinnedSet_deleteVertex_unpin hv_lt hSx_nd hSx_lt hv_notSx hSx_leaf).1
                    have hlb_v_raw := fcLB_restrict_switch_true_pin_unpin_of_leaf hv_lt hv_del_n hSx_nd hSx_lt hv_notSx hSx_leaf
                      (ih_del1 v hv_lt _ hS_del_v_valid)
                    have hnu_v0 : (G.deleteVertex v hv_lt).nu = G.nu := (hbd.2.2 idx1 hidx1 hv_lt).1 hodd
                    have hv_del_e : (G.deleteVertex v hv_lt).edges.length + 2 = G.edges.length := by
                      have := deleteVertex_edges_length G v hv_lt; omega
                    have hphi_v : (G.deleteVertex v hv_lt).phi + 5 = G.phi := by
                      have := two_mul_nu_le_n (G.deleteVertex v hv_lt)
                      have hne : (G.deleteVertex v hv_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                      unfold FinGraph.phi; omega
                    have hS_le_v := hS_le_del_phi v hv_lt hv_notS hv_deg2
                    have hlb_v_true : FcLB (restrictFn (pinSwitches (protectedFn G) Sx) v true) (N - 4) :=
                      fcLB_mono hlb_v_raw (by rw [hv_deg2, hfilt_v_eq, List.length_map]; simp only [Sx, List.length_cons]; dsimp only [N]; omega)
                    -- `DependsOn (pinSwitches (protectedFn G) Sx) v`:
                    have hdep_v : DependsOn (pinSwitches (protectedFn G) Sx) v := by
                      have hex_x_other : ∃ (k : Nat) (hk : k < G.edges.length),
                          edgeIncident (G.edges[k]'hk) (cyc[idx]'hidx) = true ∧ edgeIncident (G.edges[k]'hk) v = false := by
                        rcases hairy_cyc_neighbors hh hidx with ⟨hneNP, _, hadjP, _, _⟩
                        have hneNP' : v ≠ cyc[(idx + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := hneNP
                        rcases adj_iff_exists_edge.mp hadjP with ⟨k, hk, hek⟩
                        have hnot_v : edgeIncident (G.edges[k]'hk) v = false := by
                          rcases hek with h' | h' <;> simp [edgeIncident, h', hv_ne_x.symm, hneNP'.symm]
                        exact ⟨k, hk, by rcases hek with h' | h' <;> simp [edgeIncident, h'], hnot_v⟩
                      let env : Nat → Bool := fun y =>
                        if y < G.n then true
                        else if h' : y - G.n < G.edges.length then !edgeIncident (G.edges[y - G.n]'h') v else true
                      have hge_notSx : ∀ y, G.n ≤ y → y ∉ Sx := fun y hy hm => by have := hSx_lt y hm; omega
                      refine ⟨env, ?_⟩
                      have hf : pinSwitches (protectedFn G) Sx (update env v false) = false := by
                        cases hc : pinSwitches (protectedFn G) Sx (update env v false); · rfl
                        · exfalso; simp only [pinSwitches_eval] at hc
                          rcases (protectedFn_iff G _).mp hc v hv_lt with hsw | ⟨k, hk, hinc, hEk⟩
                          · simp [hv_notSx, update] at hsw
                          · simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                  env, show ¬ (G.n + k < G.n) by omega, hk, hinc] at hEk
                      have ht : pinSwitches (protectedFn G) Sx (update env v true) = true := by
                        simp only [pinSwitches_eval]; apply (protectedFn_iff G _).mpr; intro z hz
                        by_cases hzv : z = v
                        · rw [hzv]; left; simp [hv_notSx, update]
                        · by_cases hzSx : z ∈ Sx
                          · rw [List.mem_cons] at hzSx; rcases hzSx with rfl | hzS
                            · rcases hex_x_other with ⟨k, hk, hinc_x, hnot_v⟩
                              right; refine ⟨k, hk, hinc_x, ?_⟩
                              simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                    env, show ¬ (G.n + k < G.n) by omega, hk, hnot_v]
                            · rcases (hS.2 z hzS).2.2 with ⟨wz, _, hzwz, hwz_deg⟩
                              have hwz_ne_v : wz ≠ v := fun e => by subst e; omega
                              rcases adj_iff_exists_edge.mp hzwz with ⟨k, hk, hek⟩
                              have hnot_v : edgeIncident (G.edges[k]'hk) v = false := by
                                rcases hek with h' | h' <;> simp [edgeIncident, h', hzv, hwz_ne_v]
                              have hinc_z : edgeIncident (G.edges[k]'hk) z = true := by rcases hek with h' | h' <;> simp [edgeIncident, h']
                              right; refine ⟨k, hk, hinc_z, ?_⟩
                              simp [hge_notSx (G.n + k) (by omega), update, show G.n + k ≠ v by omega,
                                    env, show ¬ (G.n + k < G.n) by omega, hk, hnot_v]
                          · left; simp [hzSx, update, hzv, env, hz]
                      rw [hf, ht]; simp
                    have hlb0 : FcLB (restrictFn F (cyc[idx]'hidx) false) (N - 3) := by
                      dsimp only [F]; rw [← pinSwitches_cons_restrict]
                      exact fcLB_mono (pin1_add (a := true) hdep_v (nonConst_of_fcLB_pos (by omega) hlb_v_true) hlb_v_true) (by omega)
                    exact Or.inr ⟨nonConst_of_fcLB_pos (by omega) hlb0, nonConst_of_fcLB_pos (by omega) hlb1,
                                  Or.inl ⟨hlb0, fcLB_mono hlb1 (by omega)⟩⟩
              · -- **Step 4 Type 2: Leaf switch `p_i` (`x ∉ cyc`, `G.deg x = 1`)!**
                have hx_Vc : x ∈ compVerts G x := (compVerts_mem_iff G x x).mpr (reachable_refl hx_lt)
                rcases hh.2.2.2.2.2 x hx_Vc hx_cyc with ⟨hx_deg1, h, hh_cyc, h_adj_x⟩
                rcases List.getElem_of_mem hh_cyc with ⟨idx, hidx, rfl⟩
                have hh_S : cyc[idx]'hidx ∈ S := hleaf_hub x hx_lt hx_deg1 _ h_adj_x
                have hother := hmulti_hub hh idx hidx hh_S
                rcases hairy_classify_hub hh (hS_cyc hh) hidx hh_S hother with
                  ⟨rot, ℓL, ℓR, hsum, _, hh', h0S, hmid, hRS, hAL, hAR⟩
                have hL_par : ℓL = 0 ∨ ℓL % 2 = 1 := hgap_par hh' ℓL (by omega) h0S
                  (by have hmod : (ℓL + 1) % (cycRot cyc rot).length = ℓL + 1 := Nat.mod_eq_of_lt (by omega)
                      simp only [hmod]; rw [hmid]; exact hh_S) hAL
                have hR_par : ℓR = 0 ∨ ℓR % 2 = 1 := by
                  let c2 := cycRot (cycRot cyc rot) (ℓL + 1)
                  have hh2 : IsHairyCycle G (compVerts G x) c2 := isHairyCycle_rot hh' (ℓL + 1)
                  have hm2 : c2.length = (cycRot cyc rot).length := cycRot_length _ _
                  have h20 : c2[0]'(by omega) ∈ S := by
                    dsimp only [c2]; rw [cycRot_getElem (by omega) (by omega)]
                    simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : ℓL + 1 < (cycRot cyc rot).length), hmid]; exact hh_S
                  have h2R : c2[(ℓR + 1) % c2.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
                    have hmod : (ℓL + 1 + (ℓR + 1) % c2.length) % (cycRot cyc rot).length = (ℓL + ℓR + 2) % (cycRot cyc rot).length := by
                      rw [hm2, mod_add_mod_right]; congr 1; omega
                    have hlt_mod : (ℓR + 1) % c2.length < (cycRot cyc rot).length := by
                      rw [← hm2]; exact Nat.mod_lt _ (by have := hh'.1; omega)
                    dsimp only [c2] at hmod hlt_mod ⊢
                    rw [cycRot_getElem (by omega) hlt_mod]
                    simp only [hmod]; exact hRS
                  have h2gap : ∀ t (ht : t < ℓR), G.deg (c2[t + 1]'(by omega)) = 2 := fun t ht => by
                    dsimp only [c2]; rw [cycRot_getElem (by omega) (by omega)]
                    have hmod : (ℓL + 1 + (t + 1)) % (cycRot cyc rot).length = ℓL + 2 + t := by
                      rw [show ℓL + 1 + (t + 1) = ℓL + 2 + t by omega, Nat.mod_eq_of_lt (by omega)]
                    simp only [hmod]; exact hAR t ht
                  exact hgap_par hh2 ℓR (by omega) h20 h2R h2gap
                have hnot00 := hno_00 hh' ℓL ℓR hsum h0S (hmid.symm ▸ hh_S) hRS
                rcases hairy_del_leaf_nu hh' hS hsum h0S (hmid.symm ▸ hh_S) hRS hAL hAR
                  (hmid.symm ▸ hS_deg_eq3 _ hh_S) hx_lt (hmid.symm ▸ h_adj_x) hx_deg1 with ⟨hSx_valid, hSx_len, hnu_del⟩
                have hnu_0 : (G.deleteVertex x hx_lt).nu = G.nu := by rcases hL_par with rfl | h1 <;> rcases hR_par with rfl | h2 <;> omega
                have hH_n : 1 ≤ (G.deleteVertex x hx_lt).n := by change 1 ≤ G.n - 1; omega
                have hH_e : (G.deleteVertex x hx_lt).edges.length + 1 = G.edges.length := by
                  have := deleteVertex_edges_length G x hx_lt; omega
                have hH_phi : (G.deleteVertex x hx_lt).phi + 3 = G.phi := by
                  have := two_mul_nu_le_n (G.deleteVertex x hx_lt)
                  have hne : (G.deleteVertex x hx_lt).n + 1 = G.n := by change G.n - 1 + 1 = G.n; omega
                  unfold FinGraph.phi; omega
                have hlb_H := ih_del1 x hx_lt _ hSx_valid
                have hlb1_raw := fcLB_restrict_leaf_switch_true_pin hx_lt hx_deg1 h_adj_x hS hh_S hH_n hlb_H
                have hlb1 : FcLB (restrictFn F x true) (N - 2) := fcLB_mono hlb1_raw (by dsimp only [N]; omega)
                exact Or.inl ⟨true, nonConst_of_fcLB_pos (by omega) hlb1, hlb1⟩
            · -- **Edge variable `x = G.n + j` (`j < G.edges.length`)!**
              let j := x - G.n
              have hj : j < G.edges.length := by omega
              have hx_eq : x = G.n + j := by omega
              rw [hx_eq]
              let a := (G.edges[j]'hj).1; let b := (G.edges[j]'hj).2
              have hwf := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
              have hadj_ab : G.adj a b := adj_iff_exists_edge.mpr ⟨j, hj, Or.inl rfl⟩
              rcases hall a hwf.1 with ⟨cyc, hh⟩
              have ha_Vc : a ∈ compVerts G a := (compVerts_mem_iff G a a).mpr (reachable_refl hwf.1)
              have hb_Vc : b ∈ compVerts G a := compVerts_closed G a a ha_Vc b hadj_ab
              have hm := hh.1
              by_cases hab_cyc : a ∈ cyc ∧ b ∈ cyc
              · -- **Cycle edge (`a ∈ cyc ∧ b ∈ cyc`) — bare cycle or Step 4 Type 1!**
                rcases List.getElem_of_mem hab_cyc.1 with ⟨ia, hia, hga⟩
                rcases List.getElem_of_mem hab_cyc.2 with ⟨ib, hib, hgb⟩
                have hadj_cyc : G.adj (cyc[ia]'hia) (cyc[ib]'hib) := by rw [hga, hgb]; exact hadj_ab
                -- Normalize orientation: `∃ i < m, G.edges[j] = (cyc[i], cyc[(i+1)%m]) ∨ G.edges[j] = (cyc[(i+1)%m], cyc[i])`!
                have hex_i : ∃ (i : Nat) (hi : i < cyc.length),
                    G.edges[j]'hj = (cyc[i]'hi, cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ∨
                    G.edges[j]'hj = (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)), cyc[i]'hi) := by
                  rcases hh.2.2.2.2.1 ia hia ib hib hadj_cyc with h1 | h2
                  · refine ⟨ia, hia, Or.inl ?_⟩
                    have hb_eq : cyc[(ia + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = b := by rw [← hgb]; congr 1; exact h1.symm
                    rw [hga, hb_eq]
                  · refine ⟨ib, hib, Or.inr ?_⟩
                    have ha_eq : cyc[(ib + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = a := by rw [← hga]; congr 1; exact h2.symm
                    rw [hgb, ha_eq]
                rcases hex_i with ⟨i, hi, he_i⟩
                have hcc_drop : cycleCount (G.deleteEdge j) + 1 = cycleCount G :=
                  cycleCount_deleteEdge_of_on_cycle hj (hairy_cycle_edge_on_cycle hh hi hj he_i)
                have hde_len : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
                by_cases hhas_hub : ∃ (j0 : Nat) (hj0 : j0 < cyc.length), cyc[j0]'hj0 ∈ S
                · -- **Step 4 Type 1: Multi-hub cycle edge!**
                  rcases hairy_classify_edge hh (hS_cyc hh) (fun v _ hvS => hS_deg3 v hvS) hhas_hub hi with
                    ⟨rot, ℓ, k, hℓ_le, hk_le, _, hh', h0S, hRS, hgap, hck, hck1⟩
                  have he_rot : G.edges[j]'hj = ((cycRot cyc rot)[k]'(by omega), (cycRot cyc rot)[(k + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by omega))) ∨
                                G.edges[j]'hj = ((cycRot cyc rot)[(k + 1) % (cycRot cyc rot).length]'(Nat.mod_lt _ (by omega)), (cycRot cyc rot)[k]'(by omega)) := by
                    rw [hck, hck1]; exact he_i
                  rcases hairy_del_edge_in_gap_nu hh' hS hℓ_le h0S hRS hgap hk_le hj he_rot with ⟨hS_del, hnu_end, hnu_int⟩
                  have hℓ_par := hgap_par hh' ℓ hℓ_le h0S hRS hgap
                  have hnu_eq : (G.deleteEdge j).nu = G.nu := by
                    by_cases hend : k = 0 ∨ k = ℓ
                    · exact hnu_end hend
                    · have h1 := hnu_int ⟨by omega, by omega⟩; rcases hℓ_par with rfl | hodd <;> omega
                  have hphi_del : (G.deleteEdge j).phi + 2 = G.phi := by
                    have := two_mul_nu_le_n (G.deleteEdge j)
                    have hne : (G.deleteEdge j).n = G.n := rfl
                    unfold FinGraph.phi; omega
                  have hlb_del := ih_lt (G.deleteEdge j) hn (isPseudoforest_deleteEdge hp hj) (Or.inl (by omega)) S hS_del
                  have hlb0 : FcLB (restrictFn F (G.n + j) false) (N - 2) :=
                    fcLB_mono (fcLB_restrict_edge_false_pin hj (fun s hs => (hS.2 s hs).1) hlb_del) (by dsimp only [N]; omega)
                  exact Or.inl ⟨false, nonConst_of_fcLB_pos (by omega) hlb0, hlb0⟩
                · -- **Bare cycle edge!**
                  have hbare : ∀ v ∈ cyc, G.deg v = 2 := fun v hv =>
                    hS_cyc hh v hv (fun hm => by rcases List.getElem_of_mem hv with ⟨j0, hj0, rfl⟩; exact hhas_hub ⟨j0, hj0, hm⟩)
                  have hbd := hairy_bare_cycle_dels hh hbare hS
                  have hnu_eq : (G.deleteEdge j).nu = G.nu := hbd.2.1 i hi j hj he_i
                  have hS_del : ValidPinnedSet (G.deleteEdge j) S := by
                    refine ⟨hS.1, fun s hs => ?_⟩
                    rcases hS.2 s hs with ⟨hs_lt, hs_deg, ws, hws_lt, hsws, hws_deg⟩
                    have hs_not_Vc : s ∉ compVerts G a := fun hm => (hbd.1 s hm).2 hs
                    have hws_not_Vc : ws ∉ compVerts G a := fun hm =>
                      hs_not_Vc (compVerts_closed G a ws hm s (adj_symm hsws))
                    have hs_not_inc : edgeIncident (G.edges[j]'hj) s = false := by
                      have h1 : a ≠ s := fun e => hs_not_Vc (e ▸ ha_Vc)
                      have h2 : b ≠ s := fun e => hs_not_Vc (e ▸ hb_Vc)
                      simp [edgeIncident, a, b, h1, h2]
                    have hws_not_inc : edgeIncident (G.edges[j]'hj) ws = false := by
                      have h1 : a ≠ ws := fun e => hws_not_Vc (e ▸ ha_Vc)
                      have h2 : b ≠ ws := fun e => hws_not_Vc (e ▸ hb_Vc)
                      simp [edgeIncident, a, b, h1, h2]
                    have hd_s := deleteEdge_deg_eq hj s; rw [hs_not_inc] at hd_s; simp at hd_s
                    have hd_ws := deleteEdge_deg_eq hj ws; rw [hws_not_inc] at hd_ws; simp at hd_ws
                    have hadj_del : (G.deleteEdge j).adj s ws := by
                      apply (deleteEdge_adj_iff hj s ws).mpr
                      refine ⟨hsws, fun e => hs_not_Vc (by have h1 : a = s := congrArg Prod.fst e; exact h1 ▸ ha_Vc),
                                    fun e => hws_not_Vc (by have h1 : a = ws := congrArg Prod.fst e; exact h1 ▸ ha_Vc)⟩
                    exact ⟨hs_lt, by omega, ws, hws_lt, hadj_del, by omega⟩
                  have hphi_del : (G.deleteEdge j).phi + 2 = G.phi := by
                    have := two_mul_nu_le_n (G.deleteEdge j)
                    have hne : (G.deleteEdge j).n = G.n := rfl
                    unfold FinGraph.phi; omega
                  have hlb_del := ih_lt (G.deleteEdge j) hn (isPseudoforest_deleteEdge hp hj) (Or.inl (by omega)) S hS_del
                  have hlb0 : FcLB (restrictFn F (G.n + j) false) (N - 2) :=
                    fcLB_mono (fcLB_restrict_edge_false_pin hj (fun s hs => (hS.2 s hs).1) hlb_del) (by dsimp only [N]; omega)
                  exact Or.inl ⟨false, nonConst_of_fcLB_pos (by omega) hlb0, hlb0⟩
              · -- **Step 4 Type 4: Leaf edge `b_i` (`¬ (a ∈ cyc ∧ b ∈ cyc)`)!**
                -- Extract `(h, w)` with `h ∈ cyc, h ∈ S, G.deg h = 3, w < G.n, G.deg w = 1, G.edges[j] = (h, w) ∨ (w, h)`:
                have hex_hw : ∃ (idx : Nat) (hidx : idx < cyc.length) (w : Nat) (hw : w < G.n),
                    G.deg w = 1 ∧ (G.edges[j]'hj = (cyc[idx]'hidx, w) ∨ G.edges[j]'hj = (w, cyc[idx]'hidx)) := by
                  by_cases ha_c : a ∈ cyc
                  · have hb_nc : b ∉ cyc := fun hm => hab_cyc ⟨ha_c, hm⟩
                    rcases hh.2.2.2.2.2 b hb_Vc hb_nc with ⟨hb_deg1, _, _, _⟩
                    rcases List.getElem_of_mem ha_c with ⟨idx, hidx, hga⟩
                    exact ⟨idx, hidx, b, hwf.2.1, hb_deg1, Or.inl (by rw [hga])⟩
                  · rcases hh.2.2.2.2.2 a ha_Vc ha_c with ⟨ha_deg1, c, hc_cyc, hca⟩
                    have hbc : b = c := eq_of_adj_leaf ha_deg1 hca (adj_symm hadj_ab)
                    rcases List.getElem_of_mem (hbc ▸ hc_cyc) with ⟨idx, hidx, hgb⟩
                    exact ⟨idx, hidx, a, hwf.1, ha_deg1, Or.inr (by rw [hgb])⟩
                rcases hex_hw with ⟨idx, hidx, w, hw, hw_deg, he_hw⟩
                have h_adj_w : G.adj (cyc[idx]'hidx) w := adj_iff_exists_edge.mpr ⟨j, hj, he_hw⟩
                have hh_S : cyc[idx]'hidx ∈ S := hleaf_hub w hw hw_deg _ h_adj_w
                have hh_deg3 : G.deg (cyc[idx]'hidx) = 3 := hS_deg_eq3 _ hh_S
                have hother := hmulti_hub hh idx hidx hh_S
                rcases hairy_classify_hub hh (hS_cyc hh) hidx hh_S hother with
                  ⟨rot, ℓL0, ℓR0, hsum0, _, hh0, h0S0, hmid0, hRS0, hAL0, hAR0⟩
                have hL0_par : ℓL0 = 0 ∨ ℓL0 % 2 = 1 := hgap_par hh0 ℓL0 (by omega) h0S0
                  (by have hmod : (ℓL0 + 1) % (cycRot cyc rot).length = ℓL0 + 1 := Nat.mod_eq_of_lt (by omega)
                      simp only [hmod]; rw [hmid0]; exact hh_S) hAL0
                have hR0_par : ℓR0 = 0 ∨ ℓR0 % 2 = 1 := by
                  let c2 := cycRot (cycRot cyc rot) (ℓL0 + 1)
                  have hh2 : IsHairyCycle G (compVerts G a) c2 := isHairyCycle_rot hh0 (ℓL0 + 1)
                  have hm2 : c2.length = (cycRot cyc rot).length := cycRot_length _ _
                  have h20 : c2[0]'(by omega) ∈ S := by
                    dsimp only [c2]; rw [cycRot_getElem (by omega) (by omega)]
                    simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : ℓL0 + 1 < (cycRot cyc rot).length), hmid0]; exact hh_S
                  have h2R : c2[(ℓR0 + 1) % c2.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
                    have hmod : (ℓL0 + 1 + (ℓR0 + 1) % c2.length) % (cycRot cyc rot).length = (ℓL0 + ℓR0 + 2) % (cycRot cyc rot).length := by
                      rw [hm2, mod_add_mod_right]; congr 1; omega
                    have hlt_mod : (ℓR0 + 1) % c2.length < (cycRot cyc rot).length := by
                      rw [← hm2]; exact Nat.mod_lt _ (by have := hh0.1; omega)
                    dsimp only [c2] at hmod hlt_mod ⊢
                    rw [cycRot_getElem (by omega) hlt_mod]
                    simp only [hmod]; exact hRS0
                  have h2gap : ∀ t (ht : t < ℓR0), G.deg (c2[t + 1]'(by omega)) = 2 := fun t ht => by
                    dsimp only [c2]; rw [cycRot_getElem (by omega) (by omega)]
                    have hmod : (ℓL0 + 1 + (t + 1)) % (cycRot cyc rot).length = ℓL0 + 2 + t := by
                      rw [show ℓL0 + 1 + (t + 1) = ℓL0 + 2 + t by omega, Nat.mod_eq_of_lt (by omega)]
                    simp only [hmod]; exact hAR0 t ht
                  exact hgap_par hh2 ℓR0 (by omega) h20 h2R h2gap
                have hnot00 := hno_00 hh0 ℓL0 ℓR0 hsum0 h0S0 (hmid0.symm ▸ hh_S) hRS0
                -- Orient WLOG so `ℓR % 2 = 1`!
                rcases hairy_hub_wlog_odd_right hh0 hsum0 hL0_par hR0_par hnot00 h0S0 (hmid0.symm ▸ hh_S) hRS0 hAL0 hAR0 with
                  ⟨c', ℓL, ℓR, hsum, hh', hℓR_odd, hℓL_par, hL_S, hmid, hR_S, hAL, hAR⟩
                have hmid' : c'[ℓL + 1]'(by omega) = cyc[idx]'hidx := hmid.trans hmid0
                have hh_S' : c'[ℓL + 1]'(by omega) ∈ S := by rw [hmid']; exact hh_S
                have he_hw' : G.edges[j]'hj = (c'[ℓL + 1]'(by omega), w) ∨ G.edges[j]'hj = (w, c'[ℓL + 1]'(by omega)) := by
                  rw [hmid']; exact he_hw
                have hlb1 : FcLB (restrictFn F (G.n + j) true) (N - 4) :=
                  hairy_step4_type4_branch1 hS hS_deg_eq3 ih_del2 hsum hh' hL_S hh_S' hj hw hw_deg he_hw'
                have hlb0 : FcLB (restrictFn F (G.n + j) false) (N - 3) :=
                  hairy_step4_type4_branch0 hS hS_deg3 hS_deg_eq3 hGe_n hS_le_nu ih_del2 hsum hh' hℓR_odd hℓL_par hL_S hh_S' hR_S hAL hAR hj hw hw_deg he_hw'
                exact Or.inr ⟨nonConst_of_fcLB_pos (by omega) hlb0, nonConst_of_fcLB_pos (by omega) hlb1, Or.inl ⟨hlb0, hlb1⟩⟩
        · -- **Step 2 (`¬ hS_all`): pin an unpinned leaf-adjacent hub `v` via `PIN_1(x_v = 0)`!**
          have hex_v : ∃ v < G.n, 2 ≤ G.deg v ∧ (∃ w < G.n, G.adj v w ∧ G.deg w = 1) ∧ v ∉ S := by
            apply Classical.byContradiction; intro hnone
            exact hS_all (fun v hv hd2 hlf => Classical.byContradiction fun hnot => hnone ⟨v, hv, hd2, hlf, hnot⟩)
          rcases hex_v with ⟨v, hv, hv_deg2, hlf, hv_notS⟩
          let S' := v :: S
          have hS' : ValidPinnedSet G S' :=
            ⟨List.nodup_cons.mpr ⟨hv_notS, hS.1⟩, fun x hx => by
              rw [List.mem_cons] at hx; rcases hx with rfl | hx'; exact ⟨hv, hv_deg2, hlf⟩; exact hS.2 x hx'⟩
          have hS'_le_hubs : S'.length ≤ hubCount G := by
            apply nodup_length_le_of_subset hS'.1
            intro x hx; rcases hS'.2 x hx with ⟨hx_lt, hx_d2, hx_lf⟩
            exact List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, decide_eq_true ⟨hx_d2, hx_lf⟩⟩
          have hunp_lt : hubCount G - S'.length < unp := by simp only [S', List.length_cons] at hS'_le_hubs ⊢; omega
          have hlb_S' := ih_unp (hubCount G - S'.length) hunp_lt G hcc hsz hn hp S' hS' rfl
          have hS'_le_phi : S'.length ≤ G.phi := validPinnedSet_le_phi hS'
          have hdep_v := pinSwitches_dependsOn_switch_of_leaf hS hv hv_notS hv_deg2
          have hnc_S' := pinSwitches_nonConst_of_valid hn hS'
          rw [pinSwitches_cons_restrict] at hlb_S' hnc_S'
          exact fcLB_mono (pin1_add (a := false) hdep_v hnc_S' hlb_S') (by simp only [S', List.length_cons] at hS'_le_phi ⊢; omega)

/-! ## Section 3: Theorem 8 Headline Results -/

/-- **Theorem 8 (Pinned Pseudoforest Exact Complexity):**
    For every finite pseudoforest `G` (`1 ≤ G.n`, `IsPseudoforest G`) and every valid leaf-adjacent
    hub set `S`:
      `ExactComplexity (pinSwitches (protectedFn G) S) (G.phi - S.length)`. -/
theorem theorem_8_pinned_pseudoforest_exact {G : FinGraph} (hn : 1 ≤ G.n) (hp : IsPseudoforest G)
    {S : List Nat} (hS : ValidPinnedSet G S) :
    ExactComplexity (pinSwitches (protectedFn G) S) (G.phi - S.length) :=
  exactComplexity_of_bounds (theorem_8_pinned_pseudoforest_lb hn hp hS) (pinSwitches_protectedFn_monUB hn hS)

/-- **Theorem 8 (ALL Protected Pseudoforests — Exact Complexity):**
    For EVERY finite pseudoforest `G` (`1 ≤ G.n`, every connected component satisfies `|E_C| ≤ |V_C|`):
      `ExactComplexity (protectedFn G) G.phi`. -/
theorem theorem_8_pseudoforest_exact {G : FinGraph} (hn : 1 ≤ G.n) (hp : IsPseudoforest G) :
    ExactComplexity (protectedFn G) G.phi := by
  have h := theorem_8_pinned_pseudoforest_exact hn hp (validPinnedSet_nil G)
  simpa [pinSwitches, restrictFalseList] using h

/-- **Theorem 8 (ALL Protected Unicyclic Graphs — `numComponents = 1` Form):**
    For EVERY finite connected unicyclic graph `G` (`1 ≤ G.n`, `numComponents G = 1`, `G.edges.length = G.n`):
      `ExactComplexity (protectedFn G) G.phi`. -/
theorem theorem_8_unicyclic_exact {G : FinGraph} (hn : 1 ≤ G.n)
    (hconn : numComponents G = 1) (he : G.edges.length = G.n) :
    ExactComplexity (protectedFn G) G.phi := by
  apply theorem_8_pseudoforest_exact hn
  intro u hu
  -- Since `numComponents G = 1`, every vertex `v < G.n` is reachable from `u`, so `compVerts G u` has length `G.n`!
  have hall_reach : ∀ v < G.n, Reachable G u v := by
    intro v hv
    -- Minimal vertex in `compVerts G u` and `compVerts G v` both lie in `reps` (which has length 1), hence equal!
    rcases exists_min_nat (⟨u, reachable_refl hu⟩ : ∃ m, Reachable G u m) with ⟨mu, hmu, hmu_min⟩
    rcases exists_min_nat (⟨v, reachable_refl hv⟩ : ∃ m, Reachable G v m) with ⟨mv, hmv, hmv_min⟩
    let reps := (List.range G.n).filter (fun x => decide (∀ y < x, ¬ Reachable G x y))
    have hmu_in : mu ∈ reps := List.mem_filter.mpr ⟨List.mem_range.mpr hmu.2.1,
      decide_eq_true (fun y hy hmy => by have := hmu_min y (reachable_trans hmu hmy); omega)⟩
    have hmv_in : mv ∈ reps := List.mem_filter.mpr ⟨List.mem_range.mpr hmv.2.1,
      decide_eq_true (fun y hy hmy => by have := hmv_min y (reachable_trans hmv hmy); omega)⟩
    have hlen1 : reps.length = 1 := hconn
    have hmuv : mu = mv := by
      cases hR : reps with
      | nil => rw [hR] at hlen1; simp at hlen1
      | cons a r =>
        cases r with
        | nil =>
          rw [hR, List.mem_singleton] at hmu_in hmv_in; rw [hmu_in, hmv_in]
        | cons _ _ => rw [hR] at hlen1; simp at hlen1
    exact reachable_trans hmu (hmuv ▸ reachable_symm hmv)
  have hlen_Vc : (compVerts G u).length = G.n := by
    have hiff : ∀ v, v ∈ compVerts G u ↔ v ∈ List.range G.n := fun v => by
      rw [compVerts_mem_iff, List.mem_range]
      exact ⟨fun h => h.2.1, fun hv => hall_reach v hv⟩
    have := nodup_length_eq (compVerts_nodup G u) List.nodup_range hiff
    rwa [List.length_range] at this
  rcases inducedSubgraph_full_iso (compVerts_nodup G u) (compVerts_lt G u) hlen_Vc with ⟨iso, _⟩
  change (compGraph G u).edges.length ≤ (compGraph G u).n
  have h1 := iso.vn; have h2 := iso.en
  change (compGraph G u).n = G.n at h1
  change (compGraph G u).edges.length = G.edges.length at h2
  omega

/-- **Theorem 8 (ALL Protected Unicyclic Graphs — Direct Reachability Form):**
    For EVERY connected unicyclic graph `G` (`1 ≤ G.n`, `∀ u v < G.n, Reachable G u v`, `G.edges.length = G.n`):
      `ExactComplexity (protectedFn G) G.phi`. -/
theorem theorem_8_unicyclic_connected_exact {G : FinGraph} (hn : 1 ≤ G.n)
    (hconn : ∀ u < G.n, ∀ v < G.n, Reachable G u v) (he : G.edges.length = G.n) :
    ExactComplexity (protectedFn G) G.phi := by
  apply theorem_8_unicyclic_exact hn _ he
  -- `numComponents G = 1`: `0` is the UNIQUE minimum representative!
  unfold numComponents
  have hiff : ∀ x, x ∈ (List.range G.n).filter (fun u => decide (∀ v < u, ¬ Reachable G u v)) ↔ x ∈ [0] := by
    intro x; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨hx, hmin⟩
      apply Classical.byContradiction; intro hne
      exact hmin 0 (by omega) (hconn x hx 0 (by omega))
    · rintro rfl; exact ⟨by omega, fun v hv => by omega⟩
  have := nodup_length_eq (nodup_filter _ List.nodup_range) (by simp) hiff
  simpa using this

end FcKernel
