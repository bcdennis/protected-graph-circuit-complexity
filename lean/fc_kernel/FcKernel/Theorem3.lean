/-
  FcKernel/Theorem3.lean
  Formalization of **Theorem 3** (`theorem_3_delta_le_2`):
    For EVERY simple graph `G : FinGraph` with `1 ≤ G.n` and `∀ v < G.n, G.deg v ≤ 2`,
    `ExactComplexity (protectedFn G) G.phi` (i.e. `B = C = B_mon = 2|E| + |V| - 1 - ν(G)`).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.StarAttach

namespace FcKernel

open Classical

/-! ## Section 1: Degree Monotonicity & Small-Degree Structural Helpers -/

theorem shiftUpVert_lt {u n w : Nat} (hw : w < n - 1) : shiftUpVert u w < n := by
  unfold shiftUpVert; split <;> omega

theorem shiftUpVert_ne (u w : Nat) : shiftUpVert u w ≠ u := by
  unfold shiftUpVert; split <;> omega

theorem shiftDownVert_lt {u n z : Nat} (hu : u < n) (hz : z < n) (hne : z ≠ u) : shiftDownVert u z < n - 1 := by
  unfold shiftDownVert; split <;> omega

theorem deleteEdge_deg_le (G : FinGraph) (j v : Nat) :
    (G.deleteEdge j).deg v ≤ G.deg v := by
  simp only [FinGraph.deg, FinGraph.deleteEdge, incidentEdgeIdxs]
  have haux : ∀ (es : List (Nat × Nat)) (k idx1 idx2 : Nat),
      (incidentEdgeIdxsAux (removeAt es k) idx1 v).length ≤
      (incidentEdgeIdxsAux es idx2 v).length := by
    intro es
    induction es with
    | nil => intro _ _ _; simp [removeAt, incidentEdgeIdxsAux]
    | cons e rest ih =>
      intro k idx1 idx2
      cases k with
      | zero =>
        simp only [removeAt, incidentEdgeIdxsAux]
        cases edgeIncident e v
        · rw [incidentEdgeIdxsAux_length_indep rest idx1 (idx2 + 1) v]; exact Nat.le_refl _
        · rw [incidentEdgeIdxsAux_length_indep rest idx1 (idx2 + 1) v]; simp
      | succ k' =>
        simp only [removeAt, incidentEdgeIdxsAux]
        cases edgeIncident e v
        · exact ih k' (idx1 + 1) (idx2 + 1)
        · simp only [ite_true, List.length_cons]
          have := ih k' (idx1 + 1) (idx2 + 1); omega
  exact haux G.edges j 0 0

theorem edgeIncident_shiftDown_iff {u w : Nat} {e : Nat × Nat}
    (h1 : e.1 ≠ u) (h2 : e.2 ≠ u) :
    edgeIncident (shiftDownVert u e.1, shiftDownVert u e.2) w =
    edgeIncident e (shiftUpVert u w) := by
  apply Bool.eq_iff_iff.mpr
  rw [edgeIncident_iff, edgeIncident_iff]
  constructor
  · rintro (h | h)
    · left; have := congrArg (shiftUpVert u) h; rw [shiftUpVert_shiftDownVert h1] at this; exact this
    · right; have := congrArg (shiftUpVert u) h; rw [shiftUpVert_shiftDownVert h2] at this; exact this
  · rintro (h | h)
    · left; rw [h, shiftDownVert_shiftUpVert]
    · right; rw [h, shiftDownVert_shiftUpVert]

theorem deleteVertex_deg_le (G : FinGraph) (u : Nat) (hu : u < G.n) (w : Nat) :
    (G.deleteVertex u hu).deg w ≤ G.deg (shiftUpVert u w) := by
  simp only [FinGraph.deg, FinGraph.deleteVertex, deleteVertexEdges, incidentEdgeIdxs]
  have haux : ∀ (es : List (Nat × Nat)) (idx1 idx2 : Nat),
      (incidentEdgeIdxsAux
        ((es.filter (fun e => !edgeIncident e u)).map (fun e => (shiftDownVert u e.1, shiftDownVert u e.2)))
        idx1 w).length ≤
      (incidentEdgeIdxsAux es idx2 (shiftUpVert u w)).length := by
    intro es
    induction es with
    | nil => intro _ _; simp [incidentEdgeIdxsAux]
    | cons e rest ih =>
      intro idx1 idx2
      simp only [List.filter]
      cases heu : edgeIncident e u
      · have h1 : e.1 ≠ u := fun h => by simp [edgeIncident, h] at heu
        have h2 : e.2 ≠ u := fun h => by simp [edgeIncident, h] at heu
        simp only [Bool.not_false, List.map_cons, incidentEdgeIdxsAux]
        rw [edgeIncident_shiftDown_iff h1 h2]
        cases edgeIncident e (shiftUpVert u w)
        · exact ih (idx1 + 1) (idx2 + 1)
        · simp only [ite_true, List.length_cons]
          have := ih (idx1 + 1) (idx2 + 1); omega
      · simp only [Bool.not_true, incidentEdgeIdxsAux]
        cases edgeIncident e (shiftUpVert u w)
        · exact ih idx1 (idx2 + 1)
        · simp only [ite_true, List.length_cons]
          have := ih idx1 (idx2 + 1); omega
  exact haux G.edges 0 0

theorem deg_eq_zero_iff (G : FinGraph) (v : Nat) :
    G.deg v = 0 ↔ ∀ (j : Nat) (hj : j < G.edges.length), edgeIncident G.edges[j] v = false := by
  unfold FinGraph.deg
  constructor
  · intro h0 j hj
    cases hinc : edgeIncident G.edges[j] v
    · rfl
    · exfalso
      have hmem : j ∈ incidentEdgeIdxs G.edges v := (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩
      have hnil : incidentEdgeIdxs G.edges v = [] := List.eq_nil_of_length_eq_zero h0
      rw [hnil] at hmem; simp at hmem
  · intro hall
    cases hinc : incidentEdgeIdxs G.edges v with
    | nil => rfl
    | cons j _ =>
      exfalso
      rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨hj, hi⟩
      rw [hall j hj] at hi; cases hi

theorem deg_eq_one_elim {G : FinGraph} {v : Nat} (hdeg : G.deg v = 1) :
    ∃ (j : Nat) (hj : j < G.edges.length),
      edgeIncident G.edges[j] v = true ∧
      ∀ (k : Nat) (hk : k < G.edges.length), edgeIncident G.edges[k] v = true → k = j := by
  unfold FinGraph.deg at hdeg
  cases hinc : incidentEdgeIdxs G.edges v with
  | nil => rw [hinc] at hdeg; simp at hdeg
  | cons j rest =>
    cases rest with
    | cons _ _ => rw [hinc] at hdeg; simp at hdeg
    | nil =>
      rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨hj, hi⟩
      refine ⟨j, hj, hi, fun k hk hki => ?_⟩
      have hm := (mem_incidentEdgeIdxs_iff G.edges v k).mpr ⟨hk, hki⟩
      rw [hinc, List.mem_singleton] at hm
      exact hm

theorem deg_eq_two_elim {G : FinGraph} {v : Nat} (hdeg : G.deg v = 2) :
    ∃ (j1 j2 : Nat) (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length),
      j1 ≠ j2 ∧
      edgeIncident G.edges[j1] v = true ∧
      edgeIncident G.edges[j2] v = true ∧
      ∀ (k : Nat) (hk : k < G.edges.length), edgeIncident G.edges[k] v = true → k = j1 ∨ k = j2 := by
  have hnd := incidentEdgeIdxs_nodup G.edges v
  unfold FinGraph.deg at hdeg
  cases hinc : incidentEdgeIdxs G.edges v with
  | nil => rw [hinc] at hdeg; simp at hdeg
  | cons j1 rest =>
    cases rest with
    | nil => rw [hinc] at hdeg; simp at hdeg
    | cons j2 tail =>
      cases tail with
      | cons _ _ => rw [hinc] at hdeg; simp at hdeg
      | nil =>
        rw [hinc, List.nodup_cons] at hnd
        have hjne : j1 ≠ j2 := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
        rcases (mem_incidentEdgeIdxs_iff G.edges v j1).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨h1, hi1⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges v j2).mp (by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨h2, hi2⟩
        refine ⟨j1, j2, h1, h2, hjne, hi1, hi2, fun k hk hki => ?_⟩
        have hm := (mem_incidentEdgeIdxs_iff G.edges v k).mpr ⟨hk, hki⟩
        rw [hinc] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm

theorem otherEndpoint_spec {G : FinGraph} {j v : Nat} (hj : j < G.edges.length)
    (hinc : edgeIncident G.edges[j] v = true) :
    let w := if G.edges[j].1 = v then G.edges[j].2 else G.edges[j].1
    w < G.n ∧ w ≠ v ∧ edgeIncident G.edges[j] w = true ∧
    (G.edges[j] = (v, w) ∨ G.edges[j] = (w, v)) := by
  intro w
  have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
  rw [edgeIncident_iff] at hinc
  by_cases h1 : G.edges[j].1 = v
  · have hw : w = G.edges[j].2 := by simp [w, h1]
    rw [hw]
    refine ⟨hlt.2.1, fun e => hlt.2.2 (h1.trans e.symm), by simp [edgeIncident],
            Or.inl (Prod.ext h1 rfl)⟩
  · have h2 : G.edges[j].2 = v := hinc.resolve_left h1
    have hw : w = G.edges[j].1 := by simp [w, h1]
    rw [hw]
    refine ⟨hlt.1, h1, by simp [edgeIncident], Or.inr (Prod.ext rfl h2)⟩

/-- Deleting an isolated vertex preserves `ν(G)`. -/
theorem deleteVertex_nu_of_deg_zero (G : FinGraph) {v : Nat} (hv : v < G.n) (hdeg : G.deg v = 0) :
    (G.deleteVertex v hv).nu = G.nu := by
  have hle1 := deleteVertex_nu_le G v hv
  have hno_inc : ∀ e ∈ G.edges, edgeIncident e v = false := by
    intro e he
    rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
    exact (deg_eq_zero_iff G v).mp hdeg j hj
  have hfilt : G.edges.filter (fun e => !edgeIncident e v) = G.edges :=
    List.filter_eq_self.mpr (fun e he => by simp [hno_inc e he])
  have hdel_edges : (G.deleteVertex v hv).edges =
      G.edges.map (fun e => (shiftDownVert v e.1, shiftDownVert v e.2)) := by
    simp only [FinGraph.deleteVertex, deleteVertexEdges, hfilt]
  have hle2 : G.nu ≤ (G.deleteVertex v hv).nu := by
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    have hM' : (G.deleteVertex v hv).IsMatching M := by
      refine ⟨hM.1, ?_, ?_⟩
      · intro j hj; rw [hdel_edges, List.length_map]; exact hM.2.1 j hj
      · intro j1 hj1 j2 hj2 hne h1 h2
        have h1G := hM.2.1 j1 hj1
        have h2G := hM.2.1 j2 hj2
        have hd := hM.2.2 j1 hj1 j2 hj2 hne h1G h2G
        have hn1 := hno_inc _ (List.getElem_mem h1G)
        have hn2 := hno_inc _ (List.getElem_mem h2G)
        have hu11 : (G.edges[j1]'h1G).1 ≠ v := fun h => by simp [edgeIncident, h] at hn1
        have hu12 : (G.edges[j1]'h1G).2 ≠ v := fun h => by simp [edgeIncident, h] at hn1
        have hu21 : (G.edges[j2]'h2G).1 ≠ v := fun h => by simp [edgeIncident, h] at hn2
        have hu22 : (G.edges[j2]'h2G).2 ≠ v := fun h => by simp [edgeIncident, h] at hn2
        have he1 : (G.deleteVertex v hv).edges[j1]'h1 =
            (shiftDownVert v (G.edges[j1]'h1G).1, shiftDownVert v (G.edges[j1]'h1G).2) := by
          simp only [hdel_edges, List.getElem_map]
        have he2 : (G.deleteVertex v hv).edges[j2]'h2 =
            (shiftDownVert v (G.edges[j2]'h2G).1, shiftDownVert v (G.edges[j2]'h2G).2) := by
          simp only [hdel_edges, List.getElem_map]
        rw [he1, he2]
        exact ⟨fun e => hd.1 (shiftDown_inj hu11 hu21 e),
               fun e => hd.2.1 (shiftDown_inj hu11 hu22 e),
               fun e => hd.2.2.1 (shiftDown_inj hu12 hu21 e),
               fun e => hd.2.2.2 (shiftDown_inj hu12 hu22 e)⟩
    have := matching_le_nu hM'; omega
  omega

/-- Helper: if `G` is 2-regular (`∀ v < G.n, G.deg v = 2`) with `1 ≤ G.n`, then `G.edges.length = G.n` and `3 ≤ G.n`. -/
theorem two_regular_counts {G : FinGraph} (hn : 1 ≤ G.n) (hreg : ∀ v < G.n, G.deg v = 2) :
    G.edges.length = G.n ∧ 3 ≤ G.n := by
  have hsum := sum_deg_eq_two_edges G
  have h2n : ((List.range G.n).map G.deg).sum = 2 * G.n := by
    have haux : ∀ m, m ≤ G.n → ((List.range m).map G.deg).sum = 2 * m := by
      intro m; induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [hreg k (by omega)]; omega
    exact haux G.n (Nat.le_refl _)
  have h3 : 3 ≤ G.n := by
    rcases deg_eq_two_elim (hreg 0 (by omega)) with ⟨j1, j2, h1, h2, hjne, hi1, hi2, _⟩
    have hs1 := otherEndpoint_spec h1 hi1
    have hs2 := otherEndpoint_spec h2 hi2
    let v1 := if G.edges[j1].1 = 0 then G.edges[j1].2 else G.edges[j1].1
    let v2 := if G.edges[j2].1 = 0 then G.edges[j2].2 else G.edges[j2].1
    have hv12 : v1 ≠ v2 := fun heq => by
      have hi2_v1 : edgeIncident G.edges[j2] v1 = true := by rw [heq]; exact hs2.2.2.1
      exact edges_diff_endpoints h1 h2 hjne hi1 hs1.2.2.1 hi2 hi2_v1 (Ne.symm hs1.2.1)
    have h1lt : v1 < G.n := hs1.1
    have h2lt : v2 < G.n := hs2.1
    have h1ne : v1 ≠ 0 := hs1.2.1
    have h2ne : v2 ≠ 0 := hs2.2.1
    omega
  omega

/-- Helper: in a 2-regular graph, pinning `x_u = false`, `x_{v1} = true`, and `e_{j3} = false`
    (where `j1 = (u, v1)` and `j3 = (v1, w)` are the two edges at `v1`) leaves `protectedFn (G - v1)`! -/
theorem two_regular_switch_false_lb {G : FinGraph} (hreg : ∀ v < G.n, G.deg v = 2)
    {u : Nat} (hu : u < G.n)
    (hdel_all : ∀ (v : Nat) (hv : v < G.n), FcLB (protectedFn (G.deleteVertex v hv)) (G.deleteVertex v hv).phi) :
    FcLB (restrictFn (protectedFn G) u false) (G.phi - 3) := by
  have hcnt := two_regular_counts (by omega) hreg
  -- Two edges at `u`: `j1 = (u, v1)` and `j2 = (u, v2)`
  rcases deg_eq_two_elim (hreg u hu) with ⟨j1, j2, hj1, hj2, hj12, hiu1, hiu2, _⟩
  let v1 := if G.edges[j1].1 = u then G.edges[j1].2 else G.edges[j1].1
  have hs1 := otherEndpoint_spec hj1 hiu1
  have hv1_lt : v1 < G.n := hs1.1
  have hv1_ne : v1 ≠ u := hs1.2.1
  have hiv1_j1 : edgeIncident G.edges[j1] v1 = true := hs1.2.2.1
  -- `j2` is NOT incident to `v1` (since `j1 ≠ j2` and `G` is simple)
  have hnot_v1_j2 : edgeIncident G.edges[j2] v1 = false := by
    cases hc : edgeIncident G.edges[j2] v1
    · rfl
    · exact (edges_diff_endpoints hj1 hj2 hj12 hiu1 hiv1_j1 hiu2 hc (Ne.symm hv1_ne)).elim
  -- Two edges at `v1`: one is `j1`, let the other be `j3 = (v1, w)`!
  rcases deg_eq_two_elim (hreg v1 hv1_lt) with ⟨ja, jb, hja, hjb, hjab, hiv1_a, hiv1_b, hall_v1⟩
  have hj1_or := hall_v1 j1 hj1 hiv1_j1
  have hex_j3 : ∃ (j3 : Nat) (hj3 : j3 < G.edges.length),
      j3 ≠ j1 ∧ edgeIncident G.edges[j3] v1 = true ∧
      ∀ (k : Nat) (hk : k < G.edges.length), edgeIncident G.edges[k] v1 = true → k = j1 ∨ k = j3 := by
    rcases hj1_or with rfl | rfl
    · exact ⟨jb, hjb, Ne.symm hjab, hiv1_b, hall_v1⟩
    · exact ⟨ja, hja, hjab, hiv1_a, fun k hk hki => (hall_v1 k hk hki).symm⟩
  rcases hex_j3 with ⟨j3, hj3, hj31, hiv1_j3, hall_v1'⟩
  -- `j3` is NOT incident to `u` (since `j3 ≠ j1` and both touch `v1`)
  have hnot_u_j3 : edgeIncident G.edges[j3] u = false := by
    cases hc : edgeIncident G.edges[j3] u
    · rfl
    · exact (edges_diff_endpoints hj1 hj3 (Ne.symm hj31) hiv1_j1 hiu1 hiv1_j3 hc hv1_ne).elim
  let w := if G.edges[j3].1 = v1 then G.edges[j3].2 else G.edges[j3].1
  have hsw := otherEndpoint_spec hj3 hiv1_j3
  have hw_lt : w < G.n := hsw.1
  have hw_ne_v1 : w ≠ v1 := hsw.2.1
  have hiw_j3 : edgeIncident G.edges[j3] w = true := hsw.2.2.1
  have hw_ne_u : w ≠ u := fun e => by rw [e] at hiw_j3; rw [hnot_u_j3] at hiw_j3; cases hiw_j3
  have hs1_pair : G.edges[j1] = (u, v1) ∨ G.edges[j1] = (v1, u) := hs1.2.2.2
  -- `j1` is NOT incident to `w` (since `j1` has endpoints `u, v1`, and `w ∉ {u, v1}`)
  have hnot_w_j1 : edgeIncident G.edges[j1] w = false := by
    cases hc : edgeIncident G.edges[j1] w
    · rfl
    · exfalso
      rw [edgeIncident_iff] at hc
      rcases hs1_pair with hp | hp <;> rw [hp] at hc
      · rcases hc with h | h; exact hw_ne_u h.symm; exact hw_ne_v1 h.symm
      · rcases hc with h | h; exact hw_ne_v1 h.symm; exact hw_ne_u h.symm
  -- Step 1: `restrictFn (protectedFn G) u false` depends on `v1`!
  have hdep_v1 : DependsOn (restrictFn (protectedFn G) u false) v1 := by
    let env : Nat → Bool := fun y =>
      (y < G.n && y != v1) || (y == G.n + j2)
    refine ⟨env, ?_⟩
    simp only [restrictFn]
    have hf : protectedFn G (update (update env v1 false) u false) = false := by
      cases hc : protectedFn G (update (update env v1 false) u false)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp hc v1 hv1_lt with h1 | ⟨k, hk, hinc, h2⟩
        · simp [update, hv1_ne] at h1
        · by_cases hkj2 : k = j2
          · subst k; rw [hnot_v1_j2] at hinc; cases hinc
          · simp [update, env, show G.n + k ≠ u by omega, show G.n + k ≠ v1 by omega,
                  show ¬ (G.n + k < G.n) by omega, hkj2] at h2
    have ht : protectedFn G (update (update env v1 true) u false) = true := by
      apply (protectedFn_iff G _).mpr
      intro z hz
      by_cases hzu : z = u
      · subst z; right
        exact ⟨j2, hj2, hiu2, by simp [update, env, show G.n + j2 ≠ u by omega, show G.n + j2 ≠ v1 by omega]⟩
      · by_cases hzv : z = v1
        · subst z; left; simp [update, hv1_ne]
        · left; simp [update, env, hzu, hzv, hz]
    rw [hf, ht]; simp
  -- Step 2: `restrictFn (restrictFn (protectedFn G) u false) v1 true` depends on `G.n + j3`!
  have hdep_j3 : DependsOn (restrictFn (restrictFn (protectedFn G) u false) v1 true) (G.n + j3) := by
    let env : Nat → Bool := fun y =>
      (y < G.n && y != w) || (y == G.n + j1)
    refine ⟨env, ?_⟩
    simp only [restrictFn]
    have hf : protectedFn G (update (update (update env (G.n + j3) false) v1 true) u false) = false := by
      cases hc : protectedFn G (update (update (update env (G.n + j3) false) v1 true) u false)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp hc w hw_lt with h1 | ⟨k, hk, hinc, h2⟩
        · simp [update, env, hw_ne_u, hw_ne_v1, show w ≠ G.n + j3 by omega, show w ≠ G.n + j1 by omega] at h1
        · by_cases hkj3 : k = j3
          · subst k; simp [update, show G.n + j3 ≠ u by omega, show G.n + j3 ≠ v1 by omega] at h2
          · by_cases hkj1 : k = j1
            · subst k; rw [hnot_w_j1] at hinc; cases hinc
            · simp [update, env, show G.n + k ≠ u by omega, show G.n + k ≠ v1 by omega,
                    hkj3, show ¬ (G.n + k < G.n) by omega, hkj1] at h2
    have ht : protectedFn G (update (update (update env (G.n + j3) true) v1 true) u false) = true := by
      apply (protectedFn_iff G _).mpr
      intro z hz
      by_cases hzu : z = u
      · subst z; right
        exact ⟨j1, hj1, hiu1, by simp [update, env, show G.n + j1 ≠ u by omega,
                                      show G.n + j1 ≠ v1 by omega, Ne.symm hj31]⟩
      · by_cases hzv : z = v1
        · subst z; left; simp [update, hv1_ne]
        · by_cases hzw : z = w
          · subst z; right
            exact ⟨j3, hj3, hiw_j3, by simp [update, show G.n + j3 ≠ u by omega, show G.n + j3 ≠ v1 by omega]⟩
          · left; simp [update, env, hzu, hzv, hzw, hz, show z ≠ G.n + j3 by omega]
    rw [hf, ht]; simp
  -- Step 3: After `u = false, v1 = true, j3 = false`, `j1` plays the role of switch `u` in `G.deleteVertex v1 hv1_lt`!
  let Gdel := G.deleteVertex v1 hv1_lt
  let nonInc := nonIncidentIdxsAux G.edges 0 v1
  have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 v1
  have hni_len : nonInc.length = Gdel.edges.length := by
    simp only [nonInc, Gdel, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G.edges 0 v1
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert v1 y
    else if y = G.n + j1 then shiftDownVert v1 u
    else Gdel.n + findPosAux nonInc 0 (y - G.n)
  have heq_del : ∀ env : Nat → Bool,
      restrictFn (restrictFn (restrictFn (protectedFn G) u false) v1 true) (G.n + j3) false
        (fun y => env (φ y)) =
      protectedFn Gdel env := by
    intro env
    apply Bool.eq_iff_iff.mpr
    simp only [restrictFn]
    rw [protectedFn_iff, protectedFn_iff]
    constructor
    · intro h v hv
      have hv_up_lt : shiftUpVert v1 v < G.n := by
        simp only [Gdel, FinGraph.deleteVertex] at hv
        unfold shiftUpVert; split <;> omega
      have hv_up_ne : shiftUpVert v1 v ≠ v1 := by
        unfold shiftUpVert; split <;> omega
      rcases h (shiftUpVert v1 v) hv_up_lt with hsw | ⟨k, hk, hinc, henv⟩
      · left
        by_cases hvu : shiftUpVert v1 v = u
        · rw [hvu] at hsw; simp [update] at hsw
        · simp only [update, hvu, ite_false, hv_up_ne, show shiftUpVert v1 v ≠ G.n + j3 by omega,
                     φ, hv_up_lt, ite_true, shiftDownVert_shiftUpVert] at hsw
          exact hsw
      · by_cases hkv1 : edgeIncident G.edges[k] v1 = true
        · rcases hall_v1' k hk hkv1 with hkj1 | hkj3
          · -- `k = j1`: since `shiftUpVert v1 v ≠ v1`, `shiftUpVert v1 v = u`!
            subst k
            have hvu : shiftUpVert v1 v = u := by
              rw [edgeIncident_iff] at hinc
              rcases hs1_pair with hp | hp <;> rw [hp] at hinc
              · rcases hinc with h1 | h2; exact h1.symm; exact (hv_up_ne h2.symm).elim
              · rcases hinc with h1 | h2; exact (hv_up_ne h1.symm).elim; exact h2.symm
            left
            have hv_eq : v = shiftDownVert v1 u := by rw [← hvu, shiftDownVert_shiftUpVert]
            simp only [update, show G.n + j1 ≠ u by omega, show G.n + j1 ≠ v1 by omega,
                       show G.n + j1 ≠ G.n + j3 by omega, ite_false,
                       φ, show ¬ (G.n + j1 < G.n) by omega, ite_true] at henv
            rw [hv_eq]; exact henv
          · -- `k = j3`: pinned to `false`!
            subst k
            simp [update, show G.n + j3 ≠ u by omega, show G.n + j3 ≠ v1 by omega] at henv
        · -- `k` is not incident to `v1`, hence in `nonInc`!
          have hkv1_f : edgeIncident G.edges[k] v1 = false := by
            cases hc : edgeIncident G.edges[k] v1; rfl; exact (hkv1 hc).elim
          have hk_ne_j1 : k ≠ j1 := fun e => by subst k; rw [hiv1_j1] at hkv1_f; cases hkv1_f
          have hk_ne_j3 : k ≠ j3 := fun e => by subst k; rw [hiv1_j3] at hkv1_f; cases hkv1_f
          have hk_mem : k ∈ nonInc :=
            (nonIncidentIdxsAux_mem_iff G.edges 0 v1 k).mpr ⟨Nat.zero_le _, by simpa using hk, by simpa using hkv1_f⟩
          rcases List.getElem_of_mem hk_mem with ⟨i, hi_ni, hik⟩
          have hi : i < Gdel.edges.length := hni_len ▸ hi_ni
          have hi_f : i < (G.edges.filter (fun e => !edgeIncident e v1)).length := by
            simpa [Gdel, FinGraph.deleteVertex, deleteVertexEdges] using hi
          rcases nonIncidentIdxsAux_get G.edges 0 v1 i hi_ni hi_f with ⟨_, _, heq_e, _⟩
          have hdel_e : Gdel.edges[i]'hi = (shiftDownVert v1 (G.edges[k]'hk).1, shiftDownVert v1 (G.edges[k]'hk).2) := by
            simp only [Gdel, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have : (G.edges.filter (fun e => !edgeIncident e v1))[i]'hi_f = G.edges[k]'hk := by
              simpa [nonInc, hik] using heq_e.symm
            rw [this]
          have hinc' : edgeIncident (Gdel.edges[i]'hi) v = true := by
            rw [hdel_e, edgeIncident_iff]; rw [edgeIncident_iff] at hinc
            rcases hinc with h1 | h2
            · exact Or.inl (by rw [h1, shiftDownVert_shiftUpVert])
            · exact Or.inr (by rw [h2, shiftDownVert_shiftUpVert])
          have hpos : findPosAux nonInc 0 k = i := by
            rw [← hik]; simpa using findPosAux_get hni_nd 0 i hi_ni
          have hφ : φ (G.n + k) = Gdel.n + i := by
            simp [φ, show ¬ (G.n + k < G.n) by omega, hk_ne_j1,
                  Nat.add_sub_cancel_left, hpos]
          simp only [update, show G.n + k ≠ u by omega, show G.n + k ≠ v1 by omega,
                     show G.n + k ≠ G.n + j3 by omega, ite_false, hφ] at henv
          exact Or.inr ⟨i, hi, hinc', henv⟩
    · intro h z hz
      by_cases hzv1 : z = v1
      · subst z; left; simp [update, hv1_ne]
      · have hz' : shiftDownVert v1 z < Gdel.n := by
          simp only [Gdel, FinGraph.deleteVertex]; exact shiftDownVert_lt hv1_lt hz hzv1
        rcases h (shiftDownVert v1 z) hz' with hsw | ⟨i, hi, hinc, henv⟩
        · by_cases hzu : z = u
          · subst z; right
            refine ⟨j1, hj1, hiu1, ?_⟩
            simp [update, show G.n + j1 ≠ u by omega, show G.n + j1 ≠ v1 by omega,
                  Ne.symm hj31, φ, show ¬ (G.n + j1 < G.n) by omega, hsw]
          · left
            simp [update, hzu, hzv1, show z ≠ G.n + j3 by omega, φ, hz, hsw]
        · right
          have hi_ni : i < nonInc.length := hni_len ▸ hi
          have hi_f : i < (G.edges.filter (fun e => !edgeIncident e v1)).length := by
            simpa [Gdel, FinGraph.deleteVertex, deleteVertexEdges] using hi
          rcases nonIncidentIdxsAux_get G.edges 0 v1 i hi_ni hi_f with ⟨_, hkG, heq_e, hnot_v1⟩
          let k := nonInc[i]'hi_ni
          have hk_lt : k < G.edges.length := by simpa [k, nonInc] using hkG
          have hk_not : edgeIncident (G.edges[k]'hk_lt) v1 = false := by simpa [k, nonInc] using hnot_v1
          have hk_ne_j1 : k ≠ j1 := fun e => by
            have h' : edgeIncident G.edges[j1] v1 = false := by rw [← hk_not]; congr 2; exact e.symm
            rw [hiv1_j1] at h'; cases h'
          have hk_ne_j3 : k ≠ j3 := fun e => by
            have h' : edgeIncident G.edges[j3] v1 = false := by rw [← hk_not]; congr 2; exact e.symm
            rw [hiv1_j3] at h'; cases h'
          have hpos : findPosAux nonInc 0 k = i := by simpa [k] using findPosAux_get hni_nd 0 i hi_ni
          have hφ : φ (G.n + k) = Gdel.n + i := by
            simp [φ, show ¬ (G.n + k < G.n) by omega, hk_ne_j1,
                  Nat.add_sub_cancel_left, hpos]
          have hdel_e : Gdel.edges[i]'hi = (shiftDownVert v1 (G.edges[k]'hk_lt).1, shiftDownVert v1 (G.edges[k]'hk_lt).2) := by
            simp only [Gdel, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have : (G.edges.filter (fun e => !edgeIncident e v1))[i]'hi_f = G.edges[k]'hk_lt := by
              simpa [k, nonInc] using heq_e.symm
            rw [this]
          have hinc_z : edgeIncident (G.edges[k]'hk_lt) z = true := by
            rw [hdel_e, edgeIncident_iff] at hinc
            rw [edgeIncident_iff]
            have hne1 : (G.edges[k]'hk_lt).1 ≠ v1 := fun h => by simp [edgeIncident, h] at hk_not
            have hne2 : (G.edges[k]'hk_lt).2 ≠ v1 := fun h => by simp [edgeIncident, h] at hk_not
            rcases hinc with h1 | h2
            · exact Or.inl (shiftDown_inj hne1 hzv1 h1)
            · exact Or.inr (shiftDown_inj hne2 hzv1 h2)
          exact ⟨k, hk_lt, hinc_z, by
            simp [update, show G.n + k ≠ u by omega, show G.n + k ≠ v1 by omega,
                  hk_ne_j3, hφ, henv]⟩
  -- Combine via two `pin1_add`s and `Gdel.phi ≥ G.phi - 5`!
  have hnc_del : NonConst (protectedFn Gdel) :=
    protectedFn_nonConst (by simp only [Gdel, FinGraph.deleteVertex]; omega)
  have hnc_3 : NonConst (restrictFn (restrictFn (restrictFn (protectedFn G) u false) v1 true) (G.n + j3) false) :=
    nonConst_of_var_equiv φ hnc_del heq_del
  have hlb_3 : FcLB (restrictFn (restrictFn (restrictFn (protectedFn G) u false) v1 true) (G.n + j3) false) Gdel.phi :=
    fcLB_of_var_equiv φ (hdel_all v1 hv1_lt) heq_del
  have hlb_u0 : FcLB (restrictFn (protectedFn G) u false) (Gdel.phi + 1 + 1) :=
    pin1_add hdep_v1 (dependsOn_nonConst hdep_j3) (pin1_add hdep_j3 hnc_3 hlb_3)
  have hdel_phi : G.phi - 3 ≤ Gdel.phi + 1 + 1 := by
    have hde : Gdel.edges.length + G.deg v1 = G.edges.length := deleteVertex_edges_length G v1 hv1_lt
    have hd2 := hreg v1 hv1_lt
    have hnu_le : Gdel.nu ≤ G.nu := deleteVertex_nu_le G v1 hv1_lt
    have hnu_ub := two_mul_nu_le_n G
    unfold FinGraph.phi
    have hdn : Gdel.n = G.n - 1 := rfl
    omega
  exact fcLB_mono hlb_u0 hdel_phi

/-! ## Section 2: Main Proof of Theorem 3 (`Δ(G) ≤ 2`) -/

/-- **Theorem 3 (All Protected `Δ(G) ≤ 2` Graphs, Full `FC`):**
    For EVERY finite simple graph `G` with `1 ≤ G.n` and `∀ v < G.n, G.deg v ≤ 2`,
    `ExactComplexity (protectedFn G) G.phi` (`B = C = B_mon = 2|E| + |V| - 1 - ν(G)`). -/
theorem theorem_3_delta_le_2 (G : FinGraph) (hn : 1 ≤ G.n)
    (hDelta : ∀ v < G.n, G.deg v ≤ 2) :
    ExactComplexity (protectedFn G) G.phi := by
  have hlb : FcLB (protectedFn G) G.phi := by
    suffices ∀ M, ∀ G : FinGraph, G.n + G.edges.length = M → 1 ≤ G.n →
        (∀ v < G.n, G.deg v ≤ 2) → FcLB (protectedFn G) G.phi from
      this (G.n + G.edges.length) G rfl hn hDelta
    intro M
    induction M using Nat.strongRecOn with
    | _ M ih =>
      intro G hM hn hDelta
      -- Case 1: Isolated vertex (`deg v = 0`)
      by_cases hiso : ∃ v < G.n, G.deg v = 0
      · rcases hiso with ⟨v, hv, hdeg0⟩
        by_cases hn1 : G.n = 1
        · have he0 : G.edges = [] := by
            cases he : G.edges with
            | nil => rfl
            | cons e _ =>
              have ⟨a, b, c⟩ := G.wf_lt e (by rw [he]; exact List.mem_cons_self ..)
              omega
          have hphi0 : G.phi = 0 := by
            unfold FinGraph.phi; rw [he0, hn1]; simp
          rw [hphi0]; exact fcLB_zero _
        · let G' := G.deleteVertex v hv
          have hG'n_eq : G'.n = G.n - 1 := rfl
          have hG'n : 1 ≤ G'.n := by omega
          have hG'e : G'.edges.length = G.edges.length := by
            have hde : G'.edges.length + G.deg v = G.edges.length := deleteVertex_edges_length G v hv
            omega
          have hG'Delta : ∀ w < G'.n, G'.deg w ≤ 2 := by
            intro w hw
            have hle := deleteVertex_deg_le G v hv w
            have hup_lt : shiftUpVert v w < G.n := by
              unfold shiftUpVert; split <;> omega
            exact Nat.le_trans hle (hDelta _ hup_lt)
          have hih := ih (G'.n + G'.edges.length) (by omega)
            G' rfl hG'n hG'Delta
          have hpin := fcLB_restrict_switch_true_of_deleteVertex hv hih
          rw [hdeg0, Nat.add_zero] at hpin
          have hnc_v1 : NonConst (restrictFn (protectedFn G) v true) := by
            let w := if v = 0 then 1 else 0
            have hw_lt : w < G.n := by unfold w; split <;> omega
            have hw_ne : w ≠ v := by unfold w; split <;> omega
            refine ⟨fun _ => false, fun _ => true, ?_⟩
            simp only [restrictFn]
            have hf : protectedFn G (update (fun _ => false) v true) = false := by
              cases hc : protectedFn G (update (fun _ => false) v true)
              · rfl
              · exfalso
                rcases (protectedFn_iff G _).mp hc w hw_lt with h1 | ⟨k, _, _, h2⟩
                · simp [update, hw_ne] at h1
                · simp [update, show G.n + k ≠ v by omega] at h2
            have ht : protectedFn G (update (fun _ => true) v true) = true := by
              apply (protectedFn_iff G _).mpr
              intro z _; left; by_cases h : z = v <;> simp [update, h]
            rw [hf, ht]; simp
          have hres := pin1_add (protectedFn_dependsOn_switch hv) hnc_v1 hpin
          have hphi_eq : G.phi = G'.phi + 1 := by
            have hnu : G'.nu = G.nu := deleteVertex_nu_of_deg_zero G hv hdeg0
            have hnu_ub := two_mul_nu_le_n G'
            unfold FinGraph.phi
            omega
          rw [hphi_eq]; exact hres
      · have hmin1 : ∀ v < G.n, 1 ≤ G.deg v := by
          intro v hv
          apply Classical.byContradiction
          intro hnot; exact hiso ⟨v, hv, by omega⟩
        -- Case 2: Leaf vertex (`deg w = 1`)
        by_cases hleaf : ∃ w < G.n, G.deg w = 1
        · rcases hleaf with ⟨w, hw, hdegw⟩
          rcases deg_eq_one_elim hdegw with ⟨j_uw, hj_uw, hiw, hall_w⟩
          let u := if G.edges[j_uw].1 = w then G.edges[j_uw].2 else G.edges[j_uw].1
          have hsu := otherEndpoint_spec hj_uw hiw
          have hu_lt : u < G.n := hsu.1
          have hu_ne_w : u ≠ w := hsu.2.1
          have hiu : edgeIncident G.edges[j_uw] u = true := hsu.2.2.1
          have hsu_pair : G.edges[j_uw] = (w, u) ∨ G.edges[j_uw] = (u, w) := hsu.2.2.2
          have hdu_ge : 1 ≤ G.deg u := hmin1 u hu_lt
          have hdu_le : G.deg u ≤ 2 := hDelta u hu_lt
          by_cases hdu1 : G.deg u = 1
          · -- Subcase 2a: Isolated `K_2` component `{u, w}`!
            rcases deg_eq_one_elim hdu1 with ⟨j_u', hj_u', hiu', hall_u⟩
            have hjeq_u : j_uw = j_u' := hall_u j_uw hj_uw hiu
            subst j_u'
            by_cases hn2 : G.n = 2
            · -- `G` is literally `K_2` (2 vertices, 1 edge, `Φ = 2`): `ESS` on 3 vars!
              have hsum := sum_deg_eq_two_edges G
              have hdeg_all : ∀ z < 2, G.deg z = 1 := by
                intro z hz
                by_cases hzw : z = w
                · subst z; exact hdegw
                · have hzu : z = u := by omega
                  subst z; exact hdu1
              have hsum2 : ((List.range G.n).map G.deg).sum = 2 := by
                rw [hn2]
                simp [List.range_succ, hdeg_all 0 (by omega), hdeg_all 1 (by omega)]
              have he1 : G.edges.length = 1 := by omega
              have hnu1 : G.nu = 1 := by
                have hM : G.IsMatching [0] := ⟨by simp, fun j hj => by simp at hj; subst j; omega,
                  fun j1 h1 j2 h2 hne => by simp at h1 h2; omega⟩
                exact nu_eq_of_half hM (by simp; omega)
              have hphi2 : G.phi = 2 := by unfold FinGraph.phi; rw [hn2, he1, hnu1]
              rw [hphi2]
              have hess := ess_rule (f := protectedFn G) (vars := [0, 1, 2]) (by decide) (by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl
                · exact protectedFn_dependsOn_switch (by omega)
                · exact protectedFn_dependsOn_switch (by omega)
                · have hed : DependsOn (protectedFn G) (G.n + 0) := protectedFn_dependsOn_edge (j := 0) (by omega)
                  simpa [hn2] using hed)
              simpa using hess
            · -- `3 ≤ G.n`: peel `{u, w}` using `lemma_P1_K2`!
              let G1 := G.deleteVertex u hu_lt
              have hG1n_eq : G1.n = G.n - 1 := rfl
              let w1 := shiftDownVert u w
              have hw1_lt : w1 < G1.n := by
                simp only [w1, shiftDownVert]; split <;> omega
              have hG1_degw1 : G1.deg w1 = 0 := by
                rw [deg_eq_zero_iff]
                intro i hi
                have hni_len : (nonIncidentIdxsAux G.edges 0 u).length = G1.edges.length := by
                  simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
                  exact nonIncidentIdxsAux_length G.edges 0 u
                have hi_ni : i < (nonIncidentIdxsAux G.edges 0 u).length := hni_len ▸ hi
                have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                  simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi
                rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hkG, heq_e, hnot_u⟩
                let k := (nonIncidentIdxsAux G.edges 0 u)[i]'hi_ni
                have hk_lt : k < G.edges.length := by simpa [k] using hkG
                have hk_not_u : edgeIncident (G.edges[k]'hk_lt) u = false := by simpa [k] using hnot_u
                have hk_ne : k ≠ j_uw := fun e => by
                  have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hk_not_u]; congr 2; exact e.symm
                  rw [hiu] at h'; cases h'
                have hk_not_w : edgeIncident (G.edges[k]'hk_lt) w = false := by
                  cases hc : edgeIncident (G.edges[k]'hk_lt) w
                  · rfl
                  · exact (hk_ne (hall_w k hk_lt hc)).elim
                have hdel_e : G1.edges[i]'hi =
                    (shiftDownVert u (G.edges[k]'hk_lt).1, shiftDownVert u (G.edges[k]'hk_lt).2) := by
                  simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                  have : (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f = G.edges[k]'hk_lt := by
                    simpa [k] using heq_e.symm
                  rw [this]
                have hne1 : (G.edges[k]'hk_lt).1 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
                have hne2 : (G.edges[k]'hk_lt).2 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
                rw [hdel_e, edgeIncident_shiftDown_iff hne1 hne2, shiftUpVert_shiftDownVert (Ne.symm hu_ne_w)]
                exact hk_not_w
              let G0 := G1.deleteVertex w1 hw1_lt
              have hG0n_eq : G0.n = G1.n - 1 := rfl
              have hG0n : 1 ≤ G0.n := by omega
              have hG1e : G1.edges.length + 1 = G.edges.length := by
                have hde : G1.edges.length + G.deg u = G.edges.length := deleteVertex_edges_length G u hu_lt
                omega
              have hG0e : G0.edges.length = G1.edges.length := by
                have hde : G0.edges.length + G1.deg w1 = G1.edges.length := deleteVertex_edges_length G1 w1 hw1_lt
                omega
              have hG0Delta : ∀ z < G0.n, G0.deg z ≤ 2 := by
                intro z hz
                have h1 := deleteVertex_deg_le G1 w1 hw1_lt z
                have h2 := deleteVertex_deg_le G u hu_lt (shiftUpVert w1 z)
                have hup1 : shiftUpVert w1 z < G1.n := shiftUpVert_lt (by omega)
                have hup2 : shiftUpVert u (shiftUpVert w1 z) < G.n := shiftUpVert_lt (by omega)
                exact Nat.le_trans (Nat.le_trans h1 h2) (hDelta _ hup2)
              have hih := ih (G0.n + G0.edges.length)
                (by omega) G0 rfl hG0n hG0Delta
              -- Show `G.nu = G0.nu + 1`:
              -- `G1.nu = G0.nu` by `deleteVertex_nu_of_deg_zero`, and `G.nu = G1.nu + 1`!
              have hG0_nu : G0.nu = G1.nu := deleteVertex_nu_of_deg_zero G1 hw1_lt hG1_degw1
              have hG_nu : G.nu = G1.nu + 1 := by
                -- `G1.nu + 1 ≤ G.nu`: lift max matching of `G1`, prepend `j_uw`!
                let nonInc := nonIncidentIdxsAux G.edges 0 u
                have hni_len : nonInc.length = G1.edges.length := by
                  simp only [nonInc, G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
                  exact nonIncidentIdxsAux_length G.edges 0 u
                have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
                have hlb_nu : G1.nu + 1 ≤ G.nu := by
                  rcases exists_max_matching G1 with ⟨M1, hM1, hlen1⟩
                  let M' := j_uw :: M1.map (fun i => nonInc.getD i 0)
                  have hmap_lt : ∀ i ∈ M1, nonInc.getD i 0 < G.edges.length := by
                    intro i hi
                    have hi_del := hM1.2.1 i hi
                    have hi_ni : i < nonInc.length := hni_len ▸ hi_del
                    have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                      simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi_del
                    rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hjG, _, _⟩
                    rw [getD_eq_getElem nonInc i 0 hi_ni]; simpa [nonInc] using hjG
                  have hmap_not_u : ∀ i ∈ M1, ∀ (h : nonInc.getD i 0 < G.edges.length),
                      edgeIncident (G.edges[nonInc.getD i 0]'h) u = false := by
                    intro i hi h
                    have hi_del := hM1.2.1 i hi
                    have hi_ni : i < nonInc.length := hni_len ▸ hi_del
                    have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                      simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi_del
                    rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, _, _, hnot⟩
                    have hg := getD_eq_getElem nonInc i 0 hi_ni
                    have hidx_eq : nonInc.getD i 0 = (nonIncidentIdxsAux G.edges 0 u)[i]'hi_ni - 0 := by
                      simpa [nonInc] using hg
                    rw [← hnot]; congr 2
                  have hmap_not_w : ∀ i ∈ M1, ∀ (h : nonInc.getD i 0 < G.edges.length),
                      edgeIncident (G.edges[nonInc.getD i 0]'h) w = false := by
                    intro i hi h
                    have hnu := hmap_not_u i hi h
                    have hne : nonInc.getD i 0 ≠ j_uw := fun e => by
                      have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hnu]; congr 2; exact e.symm
                      rw [hiu] at h'; cases h'
                    cases hc : edgeIncident (G.edges[nonInc.getD i 0]'h) w
                    · rfl
                    · exact (hne (hall_w _ h hc)).elim
                  have hM' : G.IsMatching M' := by
                    refine ⟨?_, ?_, ?_⟩
                    · rw [List.nodup_cons]
                      refine ⟨fun hm => ?_, ?_⟩
                      · rcases List.mem_map.mp hm with ⟨i, hi, heq⟩
                        have hnu := hmap_not_u i hi (hmap_lt i hi)
                        have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hnu]; congr 2; exact heq.symm
                        rw [hiu] at h'; cases h'
                      · have hinj : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < nonInc.length) →
                            (L.map (fun i => nonInc.getD i 0)).Nodup := by
                          intro L; induction L with
                          | nil => intro _ _; exact List.nodup_nil
                          | cons a rest ihr =>
                            intro hnd hlt; rw [List.nodup_cons] at hnd
                            simp only [List.map_cons, List.nodup_cons]
                            refine ⟨fun hm => ?_, ihr hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
                            rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
                            have ha_lt := hlt a (List.mem_cons_self ..)
                            have hb_lt := hlt b (List.mem_cons_of_mem _ hb)
                            rw [getD_eq_getElem nonInc b 0 hb_lt, getD_eq_getElem nonInc a 0 ha_lt] at hab
                            have hpa := findPosAux_get hni_nd 0 a ha_lt
                            have hpb := findPosAux_get hni_nd 0 b hb_lt
                            rw [hab] at hpb
                            have hba : b = a := by omega
                            exact hnd.1 (hba ▸ hb)
                        exact hinj M1 hM1.1 (fun i hi => hni_len ▸ hM1.2.1 i hi)
                    · intro j hj; rw [List.mem_cons] at hj
                      rcases hj with rfl | hj'
                      · exact hj_uw
                      · rcases List.mem_map.mp hj' with ⟨i, hi, rfl⟩; exact hmap_lt i hi
                    · intro k1 hk1 k2 hk2 hne h1 h2
                      rw [List.mem_cons] at hk1 hk2
                      rcases hk1 with rfl | hk1' <;> rcases hk2 with rfl | hk2'
                      · exact (hne rfl).elim
                      · rcases List.mem_map.mp hk2' with ⟨i2, hi2, rfl⟩
                        have hnu2 := hmap_not_u i2 hi2 h2
                        have hnw2 := hmap_not_w i2 hi2 h2
                        have hdisj_uw : ∀ a b, (a = u ∨ a = w) →
                            (b = (G.edges[nonInc.getD i2 0]'h2).1 ∨ b = (G.edges[nonInc.getD i2 0]'h2).2) → a ≠ b := by
                          intro a b ha hb heq; subst b
                          rcases ha with hau | haw
                          · subst a
                            have := (edgeIncident_iff (G.edges[nonInc.getD i2 0]'h2) u).mpr (by rcases hb with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
                            rw [this] at hnu2; cases hnu2
                          · subst a
                            have := (edgeIncident_iff (G.edges[nonInc.getD i2 0]'h2) w).mpr (by rcases hb with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
                            rw [this] at hnw2; cases hnw2
                        rcases hsu_pair with hp | hp
                        · rw [hp]; exact ⟨hdisj_uw _ _ (Or.inr rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inr rfl) (Or.inr rfl),
                                          hdisj_uw _ _ (Or.inl rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inl rfl) (Or.inr rfl)⟩
                        · rw [hp]; exact ⟨hdisj_uw _ _ (Or.inl rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inl rfl) (Or.inr rfl),
                                          hdisj_uw _ _ (Or.inr rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inr rfl) (Or.inr rfl)⟩
                      · rcases List.mem_map.mp hk1' with ⟨i1, hi1, rfl⟩
                        have hnu1 := hmap_not_u i1 hi1 h1
                        have hnw1 := hmap_not_w i1 hi1 h1
                        have hdisj_uw : ∀ a b, (b = u ∨ b = w) →
                            (a = (G.edges[nonInc.getD i1 0]'h1).1 ∨ a = (G.edges[nonInc.getD i1 0]'h1).2) → a ≠ b := by
                          intro a b hb ha heq; subst a
                          rcases hb with hbu | hbw
                          · subst b
                            have := (edgeIncident_iff (G.edges[nonInc.getD i1 0]'h1) u).mpr (by rcases ha with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
                            rw [this] at hnu1; cases hnu1
                          · subst b
                            have := (edgeIncident_iff (G.edges[nonInc.getD i1 0]'h1) w).mpr (by rcases ha with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
                            rw [this] at hnw1; cases hnw1
                        rcases hsu_pair with hp | hp
                        · rw [hp]; exact ⟨hdisj_uw _ _ (Or.inr rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inl rfl) (Or.inl rfl),
                                          hdisj_uw _ _ (Or.inr rfl) (Or.inr rfl), hdisj_uw _ _ (Or.inl rfl) (Or.inr rfl)⟩
                        · rw [hp]; exact ⟨hdisj_uw _ _ (Or.inl rfl) (Or.inl rfl), hdisj_uw _ _ (Or.inr rfl) (Or.inl rfl),
                                          hdisj_uw _ _ (Or.inl rfl) (Or.inr rfl), hdisj_uw _ _ (Or.inr rfl) (Or.inr rfl)⟩
                      · rcases List.mem_map.mp hk1' with ⟨i1, hi1, rfl⟩
                        rcases List.mem_map.mp hk2' with ⟨i2, hi2, rfl⟩
                        have hine : i1 ≠ i2 := fun e => hne (by rw [e])
                        have hi1_del := hM1.2.1 i1 hi1
                        have hi2_del := hM1.2.1 i2 hi2
                        have hi1_ni : i1 < nonInc.length := hni_len ▸ hi1_del
                        have hi2_ni : i2 < nonInc.length := hni_len ▸ hi2_del
                        have hi1_f : i1 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                          simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1_del
                        have hi2_f : i2 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                          simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi2_del
                        rcases nonIncidentIdxsAux_get G.edges 0 u i1 hi1_ni hi1_f with ⟨_, _, heq1, _⟩
                        rcases nonIncidentIdxsAux_get G.edges 0 u i2 hi2_ni hi2_f with ⟨_, _, heq2, _⟩
                        have hdisj := hM1.2.2 i1 hi1 i2 hi2 hine hi1_del hi2_del
                        have hd1 : G1.edges[i1]'hi1_del =
                            (shiftDownVert u (G.edges[nonInc.getD i1 0]'h1).1,
                             shiftDownVert u (G.edges[nonInc.getD i1 0]'h1).2) := by
                          simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                          have hg := getD_eq_getElem nonInc i1 0 hi1_ni
                          have he1 : G.edges[nonInc.getD i1 0]'h1 = (G.edges.filter (fun e => !edgeIncident e u))[i1]'hi1_f := by
                            rw [← heq1]; congr 1
                          rw [he1]
                        have hd2 : G1.edges[i2]'hi2_del =
                            (shiftDownVert u (G.edges[nonInc.getD i2 0]'h2).1,
                             shiftDownVert u (G.edges[nonInc.getD i2 0]'h2).2) := by
                          simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                          have hg := getD_eq_getElem nonInc i2 0 hi2_ni
                          have he2 : G.edges[nonInc.getD i2 0]'h2 = (G.edges.filter (fun e => !edgeIncident e u))[i2]'hi2_f := by
                            rw [← heq2]; congr 1
                          rw [he2]
                        rw [hd1, hd2] at hdisj
                        exact ⟨fun e => hdisj.1 (by rw [e]), fun e => hdisj.2.1 (by rw [e]),
                               fun e => hdisj.2.2.1 (by rw [e]), fun e => hdisj.2.2.2 (by rw [e])⟩
                  have := matching_le_nu hM'; simp only [M', List.length_cons, List.length_map] at this; omega
                -- `G.nu ≤ G1.nu + 1`: erase `j_uw` from any max matching of `G` → matching of `G1`!
                have hub_nu : G.nu ≤ G1.nu + 1 := by
                  rcases exists_max_matching G with ⟨M, hM, hlen⟩
                  let Mrest := M.erase j_uw
                  have hlen_er : M.length ≤ Mrest.length + 1 := by
                    by_cases hm : j_uw ∈ M
                    · have hle : Mrest.length + 1 = M.length := erase_length_of_mem M j_uw hm
                      omega
                    · have : Mrest = M := List.erase_of_not_mem hm; rw [this]; omega
                  have hrest_in_ni : ∀ j ∈ Mrest, j ∈ nonInc := by
                    intro j hj
                    have ⟨hjM, hne⟩ := (mem_erase_iff_of_nodup M j_uw j hM.1).mp hj
                    have hjG := hM.2.1 j hjM
                    have hnot_u : edgeIncident (G.edges[j]'hjG) u = false := by
                      cases hc : edgeIncident (G.edges[j]'hjG) u; rfl; exact (hne (hall_u j hjG hc)).elim
                    exact (nonIncidentIdxsAux_mem_iff G.edges 0 u j).mpr ⟨Nat.zero_le _, by simpa using hjG, by simpa using hnot_u⟩
                  let M1 := Mrest.map (fun j => findPosAux nonInc 0 j)
                  have hpos_get : ∀ j ∈ Mrest, ∃ (h : findPosAux nonInc 0 j < nonInc.length), nonInc[findPosAux nonInc 0 j]'h = j := by
                    intro j hj
                    rcases List.getElem_of_mem (hrest_in_ni j hj) with ⟨i, hi, hij⟩
                    have hp : findPosAux nonInc 0 j = i := by rw [← hij]; simpa using findPosAux_get hni_nd 0 i hi
                    exact ⟨by rw [hp]; exact hi, by simp only [hp]; exact hij⟩
                  have hnd_er : Mrest.Nodup := by
                    have haux : ∀ (L : List Nat), L.Nodup → (L.erase j_uw).Nodup := by
                      intro L; induction L with
                      | nil => intro _; exact List.nodup_nil
                      | cons a t iht =>
                        intro h; rw [List.nodup_cons] at h
                        by_cases ha : a = j_uw
                        · subst ha; simp [h.2]
                        · simp only [List.erase, beq_false_of_ne ha, List.nodup_cons]
                          exact ⟨fun hm => h.1 ((mem_erase_iff_of_nodup t j_uw a h.2).mp hm).1, iht h.2⟩
                    exact haux M hM.1
                  have hM1 : G1.IsMatching M1 := by
                    refine ⟨?_, ?_, ?_⟩
                    · have hinj : ∀ (L : List Nat), L.Nodup → (∀ j ∈ L, j ∈ nonInc) →
                          (L.map (fun j => findPosAux nonInc 0 j)).Nodup := by
                        intro L; induction L with
                        | nil => intro _ _; exact List.nodup_nil
                        | cons a t iht =>
                          intro hnd hmem; rw [List.nodup_cons] at hnd
                          simp only [List.map_cons, List.nodup_cons]
                          refine ⟨fun hm => ?_, iht hnd.2 (fun j hj => hmem j (List.mem_cons_of_mem _ hj))⟩
                          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
                          rcases List.getElem_of_mem (hmem a (List.mem_cons_self ..)) with ⟨ia, hia, hia_eq⟩
                          rcases List.getElem_of_mem (hmem b (List.mem_cons_of_mem _ hb)) with ⟨ib, hib, hib_eq⟩
                          have hpa : findPosAux nonInc 0 a = ia := by rw [← hia_eq]; simpa using findPosAux_get hni_nd 0 ia hia
                          have hpb : findPosAux nonInc 0 b = ib := by rw [← hib_eq]; simpa using findPosAux_get hni_nd 0 ib hib
                          have hi_eq : ib = ia := by omega
                          have hba : b = a := by rw [← hib_eq, ← hia_eq]; congr 1
                          exact hnd.1 (hba ▸ hb)
                      exact hinj Mrest hnd_er hrest_in_ni
                    · intro i hi; rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
                      rcases hpos_get j hj with ⟨hlt, _⟩; rw [← hni_len]; exact hlt
                    · intro i1 hi1 i2 hi2 hne h1 h2
                      rcases List.mem_map.mp hi1 with ⟨j1, hj1, rfl⟩
                      rcases List.mem_map.mp hi2 with ⟨j2, hj2, rfl⟩
                      have hjne : j1 ≠ j2 := fun e => hne (by rw [e])
                      rcases hpos_get j1 hj1 with ⟨hp1, hget1⟩
                      rcases hpos_get j2 hj2 with ⟨hp2, hget2⟩
                      have h1f : findPosAux nonInc 0 j1 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                        simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using h1
                      have h2f : findPosAux nonInc 0 j2 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                        simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using h2
                      rcases nonIncidentIdxsAux_get G.edges 0 u _ hp1 h1f with ⟨_, hj1_lt0, heq1, hnot1⟩
                      rcases nonIncidentIdxsAux_get G.edges 0 u _ hp2 h2f with ⟨_, hj2_lt0, heq2, hnot2⟩
                      have hj1M := ((mem_erase_iff_of_nodup M j_uw j1 hM.1).mp hj1).1
                      have hj2M := ((mem_erase_iff_of_nodup M j_uw j2 hM.1).mp hj2).1
                      have hj1G := hM.2.1 j1 hj1M
                      have hj2G := hM.2.1 j2 hj2M
                      have hd := hM.2.2 j1 hj1M j2 hj2M hjne hj1G hj2G
                      have hd1 : G1.edges[findPosAux nonInc 0 j1]'h1 =
                          (shiftDownVert u (G.edges[j1]'hj1G).1, shiftDownVert u (G.edges[j1]'hj1G).2) := by
                        simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                        have : (G.edges.filter (fun e => !edgeIncident e u))[findPosAux nonInc 0 j1]'h1f = G.edges[j1]'hj1G := by
                          simpa [nonInc, hget1] using heq1.symm
                        rw [this]
                      have hd2 : G1.edges[findPosAux nonInc 0 j2]'h2 =
                          (shiftDownVert u (G.edges[j2]'hj2G).1, shiftDownVert u (G.edges[j2]'hj2G).2) := by
                        simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                        have : (G.edges.filter (fun e => !edgeIncident e u))[findPosAux nonInc 0 j2]'h2f = G.edges[j2]'hj2G := by
                          simpa [nonInc, hget2] using heq2.symm
                        rw [this]
                      have hn1 : edgeIncident (G.edges[j1]'hj1G) u = false := by simpa [nonInc, hget1] using hnot1
                      have hn2 : edgeIncident (G.edges[j2]'hj2G) u = false := by simpa [nonInc, hget2] using hnot2
                      have hu11 : (G.edges[j1]'hj1G).1 ≠ u := fun h => by simp [edgeIncident, h] at hn1
                      have hu12 : (G.edges[j1]'hj1G).2 ≠ u := fun h => by simp [edgeIncident, h] at hn1
                      have hu21 : (G.edges[j2]'hj2G).1 ≠ u := fun h => by simp [edgeIncident, h] at hn2
                      have hu22 : (G.edges[j2]'hj2G).2 ≠ u := fun h => by simp [edgeIncident, h] at hn2
                      rw [hd1, hd2]
                      exact ⟨fun e => hd.1 (shiftDown_inj hu11 hu21 e),
                             fun e => hd.2.1 (shiftDown_inj hu11 hu22 e),
                             fun e => hd.2.2.1 (shiftDown_inj hu12 hu21 e),
                             fun e => hd.2.2.2 (shiftDown_inj hu12 hu22 e)⟩
                  have := matching_le_nu hM1; simp only [M1, List.length_map] at this; omega
                omega
              -- Apply `lemma_P1_K2` on `protectedFn G0` + fresh vars `(x, y, e)`!
              let x := G0.n + G0.edges.length
              let y := x + 1
              let e := x + 2
              have hP1 := lemma_P1_K2 (x := x) (y := y) (e := e)
                (by omega) (by omega) (by omega)
                (protectedFn_nonConst hG0n)
                (protectedFn_not_dependsOn_ge G0 (by omega))
                (protectedFn_not_dependsOn_ge G0 (by omega))
                (protectedFn_not_dependsOn_ge G0 (by omega)) hih
              have hphi_eq : G.phi = G0.phi + 3 := by
                have hnu_ub := two_mul_nu_le_n G0
                unfold FinGraph.phi
                have hn0 : G0.n = G.n - 2 := by simp [G0, G1, FinGraph.deleteVertex]; omega
                omega
              rw [hphi_eq]
              -- Map `protectedFn G` to `protectedFn G0 ∧ (x ∨ e) ∧ (y ∨ e)`!
              let nonInc := nonIncidentIdxsAux G.edges 0 u
              have hni_len : nonInc.length = G1.edges.length := by
                simp only [nonInc, G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
                exact nonIncidentIdxsAux_length G.edges 0 u
              have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
              have hG0_edges_eq : G0.edges = G1.edges.map (fun ed => (shiftDownVert w1 ed.1, shiftDownVert w1 ed.2)) := by
                have hno_w1 : ∀ ed ∈ G1.edges, edgeIncident ed w1 = false := by
                  intro ed hed
                  rcases List.getElem_of_mem hed with ⟨i, hi, rfl⟩
                  exact (deg_eq_zero_iff G1 w1).mp hG1_degw1 i hi
                have hf : G1.edges.filter (fun ed => !edgeIncident ed w1) = G1.edges :=
                  List.filter_eq_self.mpr (fun ed hed => by simp [hno_w1 ed hed])
                simp only [G0, FinGraph.deleteVertex, deleteVertexEdges, hf]
              let φ : Nat → Nat := fun v =>
                if v = u then x
                else if v = w then y
                else if v < G.n then shiftDownVert w1 (shiftDownVert u v)
                else if v = G.n + j_uw then e
                else G0.n + findPosAux nonInc 0 (v - G.n)
              apply fcLB_of_var_equiv φ hP1
              intro env
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, Bool.or_eq_true]
              rw [protectedFn_iff, protectedFn_iff]
              have hφ_u : φ u = x := by simp [φ]
              have hφ_w : φ w = y := by simp [φ, Ne.symm hu_ne_w]
              have hφ_e : φ (G.n + j_uw) = e := by
                simp [φ, show G.n + j_uw ≠ u by omega, show G.n + j_uw ≠ w by omega, show ¬ (G.n + j_uw < G.n) by omega]
              have hφ_v : ∀ z < G.n, z ≠ u → z ≠ w → φ z = shiftDownVert w1 (shiftDownVert u z) := by
                intro z hz hzu hzw; simp [φ, hzu, hzw, hz]
              have hφ_ed : ∀ k < G.edges.length, k ≠ j_uw → φ (G.n + k) = G0.n + findPosAux nonInc 0 k := by
                intro k hk hne
                simp [φ, show G.n + k ≠ u by omega, show G.n + k ≠ w by omega,
                      show ¬ (G.n + k < G.n) by omega, hne, Nat.add_sub_cancel_left]
              constructor
              · intro h
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro v hv
                  have hv1 : shiftUpVert w1 v < G1.n := shiftUpVert_lt (by omega)
                  have hv1_ne : shiftUpVert w1 v ≠ w1 := shiftUpVert_ne w1 v
                  let z := shiftUpVert u (shiftUpVert w1 v)
                  have hz_lt : z < G.n := shiftUpVert_lt (by omega)
                  have hzu : z ≠ u := shiftUpVert_ne u (shiftUpVert w1 v)
                  have hzw : z ≠ w := fun heq => hv1_ne (by
                    have := congrArg (shiftDownVert u) heq
                    rw [show shiftDownVert u z = shiftUpVert w1 v from shiftDownVert_shiftUpVert u _] at this
                    exact this)
                  rcases h z hz_lt with hsw | ⟨k, hk, hinc, henv⟩
                  · left; rw [hφ_v z hz_lt hzu hzw] at hsw
                    have hsd : shiftDownVert w1 (shiftDownVert u z) = v := by
                      dsimp only [z]; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert]
                    rw [hsd] at hsw; exact hsw
                  · have hkne : k ≠ j_uw := by
                      intro heq; subst k; rw [edgeIncident_iff] at hinc
                      rcases hsu_pair with hp | hp <;> rw [hp] at hinc
                      · rcases hinc with h1 | h2; exact hzw h1.symm; exact hzu h2.symm
                      · rcases hinc with h1 | h2; exact hzu h1.symm; exact hzw h2.symm
                    have hnot_u : edgeIncident G.edges[k] u = false := by
                      cases hc : edgeIncident G.edges[k] u; rfl; exact (hkne (hall_u k hk hc)).elim
                    have hk_mem : k ∈ nonInc :=
                      (nonIncidentIdxsAux_mem_iff G.edges 0 u k).mpr ⟨Nat.zero_le _, by simpa using hk, by simpa using hnot_u⟩
                    rcases List.getElem_of_mem hk_mem with ⟨i, hi_ni, hik⟩
                    have hi1 : i < G1.edges.length := hni_len ▸ hi_ni
                    have hi0 : i < G0.edges.length := by rw [hG0e]; exact hi1
                    have hi_f : i < (G.edges.filter (fun ed => !edgeIncident ed u)).length := by
                      simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1
                    rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, _, heq_e, _⟩
                    have hG1e_i : G1.edges[i]'hi1 = (shiftDownVert u (G.edges[k]'hk).1, shiftDownVert u (G.edges[k]'hk).2) := by
                      simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                      have : (G.edges.filter (fun ed => !edgeIncident ed u))[i]'hi_f = G.edges[k]'hk := by
                        simpa [nonInc, hik] using heq_e.symm
                      rw [this]
                    have hG0e_i : G0.edges[i]'hi0 =
                        (shiftDownVert w1 (shiftDownVert u (G.edges[k]'hk).1),
                         shiftDownVert w1 (shiftDownVert u (G.edges[k]'hk).2)) := by
                      simp only [hG0_edges_eq, List.getElem_map, hG1e_i]
                    have hinc0 : edgeIncident (G0.edges[i]'hi0) v = true := by
                      rw [hG0e_i, edgeIncident_iff]; rw [edgeIncident_iff] at hinc
                      have hsd : shiftDownVert w1 (shiftDownVert u z) = v := by
                        dsimp only [z]; rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert]
                      rcases hinc with h1 | h2
                      · exact Or.inl (by rw [h1, hsd])
                      · exact Or.inr (by rw [h2, hsd])
                    have hpos : findPosAux nonInc 0 k = i := by rw [← hik]; simpa using findPosAux_get hni_nd 0 i hi_ni
                    rw [hφ_ed k hk hkne, hpos] at henv
                    exact Or.inr ⟨i, hi0, hinc0, henv⟩
                · rcases h u hu_lt with hsw | ⟨k, hk, hinc, henv⟩
                  · left; rw [hφ_u] at hsw; exact hsw
                  · have hkeq : k = j_uw := hall_u k hk hinc
                    subst hkeq; right; rw [hφ_e] at henv; exact henv
                · rcases h w hw with hsw | ⟨k, hk, hinc, henv⟩
                  · left; rw [hφ_w] at hsw; exact hsw
                  · have hkeq : k = j_uw := hall_w k hk hinc
                    subst hkeq; right; rw [hφ_e] at henv; exact henv
              · rintro ⟨⟨hG0, hu_cl⟩, hw_cl⟩ z hz
                by_cases hzu : z = u
                · subst hzu
                  rcases hu_cl with hx | he
                  · left; rw [hφ_u]; exact hx
                  · right; exact ⟨j_uw, hj_uw, hiu, by rw [hφ_e]; exact he⟩
                · by_cases hzw : z = w
                  · subst z
                    rcases hw_cl with hy | he
                    · left; rw [hφ_w]; exact hy
                    · right; exact ⟨j_uw, hj_uw, hiw, by rw [hφ_e]; exact he⟩
                  · have hz1 : shiftDownVert u z < G1.n := by
                      have := shiftDownVert_lt hu_lt hz hzu; omega
                    have hz1_ne : shiftDownVert u z ≠ w1 := fun heq => hzw (shiftDown_inj hzu (Ne.symm hu_ne_w) heq)
                    have hz0 : shiftDownVert w1 (shiftDownVert u z) < G0.n := by
                      have := shiftDownVert_lt hw1_lt hz1 hz1_ne; omega
                    rcases hG0 _ hz0 with hsw | ⟨i, hi0, hinc0, henv⟩
                    · left; rw [hφ_v z hz hzu hzw]; exact hsw
                    · right
                      have hi1 : i < G1.edges.length := by rw [← hG0e]; exact hi0
                      have hi_ni : i < nonInc.length := hni_len ▸ hi1
                      have hi_f : i < (G.edges.filter (fun ed => !edgeIncident ed u)).length := by
                        simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1
                      rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hkG, heq_e, hnot_u⟩
                      let k := nonInc[i]'hi_ni
                      have hk_lt : k < G.edges.length := by simpa [k, nonInc] using hkG
                      have hk_not_u : edgeIncident (G.edges[k]'hk_lt) u = false := by simpa [k, nonInc] using hnot_u
                      have hk_ne : k ≠ j_uw := fun e => by
                        have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hk_not_u]; congr 2; exact e.symm
                        rw [hiu] at h'; cases h'
                      have hk_not_w : edgeIncident (G.edges[k]'hk_lt) w = false := by
                        cases hc : edgeIncident (G.edges[k]'hk_lt) w; rfl; exact (hk_ne (hall_w k hk_lt hc)).elim
                      have hG1e_i : G1.edges[i]'hi1 =
                          (shiftDownVert u (G.edges[k]'hk_lt).1, shiftDownVert u (G.edges[k]'hk_lt).2) := by
                        simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                        have : (G.edges.filter (fun ed => !edgeIncident ed u))[i]'hi_f = G.edges[k]'hk_lt := by
                          simpa [k, nonInc] using heq_e.symm
                        rw [this]
                      have hG0e_i : G0.edges[i]'hi0 =
                          (shiftDownVert w1 (shiftDownVert u (G.edges[k]'hk_lt).1),
                           shiftDownVert w1 (shiftDownVert u (G.edges[k]'hk_lt).2)) := by
                        simp only [hG0_edges_eq, List.getElem_map, hG1e_i]
                      have hinc_z : edgeIncident (G.edges[k]'hk_lt) z = true := by
                        rw [hG0e_i, edgeIncident_iff] at hinc0
                        rw [edgeIncident_iff]
                        have hu1 : (G.edges[k]'hk_lt).1 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
                        have hu2 : (G.edges[k]'hk_lt).2 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
                        have hw1' : (G.edges[k]'hk_lt).1 ≠ w := fun h => by simp [edgeIncident, h] at hk_not_w
                        have hw2' : (G.edges[k]'hk_lt).2 ≠ w := fun h => by simp [edgeIncident, h] at hk_not_w
                        have hsw1 : shiftDownVert u (G.edges[k]'hk_lt).1 ≠ w1 := fun h => hw1' (shiftDown_inj hu1 (Ne.symm hu_ne_w) h)
                        have hsw2 : shiftDownVert u (G.edges[k]'hk_lt).2 ≠ w1 := fun h => hw2' (shiftDown_inj hu2 (Ne.symm hu_ne_w) h)
                        rcases hinc0 with h1 | h2
                        · exact Or.inl (shiftDown_inj hu1 hzu (shiftDown_inj hsw1 hz1_ne h1))
                        · exact Or.inr (shiftDown_inj hu2 hzu (shiftDown_inj hsw2 hz1_ne h2))
                      have hpos : findPosAux nonInc 0 k = i := by simpa [k] using findPosAux_get hni_nd 0 i hi_ni
                      exact ⟨k, hk_lt, hinc_z, by rw [hφ_ed k hk_lt hk_ne, hpos]; exact henv⟩
          · -- Subcase 2b: `G.deg u = 2`, so `u` has neighbor `p ≠ w`, and `G ≅ starAttach G0 p0 hp0 1`!
            have hdu2 : G.deg u = 2 := by omega
            rcases deg_eq_two_elim hdu2 with ⟨ja, jb, hja, hjb, hjab, hia, hib, hall_u⟩
            have hex_jp : ∃ (j_up : Nat) (hj_up : j_up < G.edges.length),
                j_up ≠ j_uw ∧ edgeIncident G.edges[j_up] u = true ∧
                ∀ (k : Nat) (hk : k < G.edges.length), edgeIncident G.edges[k] u = true → k = j_uw ∨ k = j_up := by
              rcases hall_u j_uw hj_uw hiu with rfl | rfl
              · exact ⟨jb, hjb, Ne.symm hjab, hib, hall_u⟩
              · exact ⟨ja, hja, hjab, hia, fun k hk hki => (hall_u k hk hki).symm⟩
            rcases hex_jp with ⟨j_up, hj_up, hj_ne, hiu_p, hall_u'⟩
            let p := if G.edges[j_up].1 = u then G.edges[j_up].2 else G.edges[j_up].1
            have hsp := otherEndpoint_spec hj_up hiu_p
            have hp_lt : p < G.n := hsp.1
            have hp_ne_u : p ≠ u := hsp.2.1
            have hip : edgeIncident G.edges[j_up] p = true := hsp.2.2.1
            have hsp_pair : G.edges[j_up] = (u, p) ∨ G.edges[j_up] = (p, u) := hsp.2.2.2
            have hp_ne_w : p ≠ w := fun e => by
              rw [e] at hip; exact hj_ne (hall_w j_up hj_up hip)
            -- Delete `u` and `w` to obtain `G0`!
            let G1 := G.deleteVertex u hu_lt
            have hG1n_eq : G1.n = G.n - 1 := rfl
            let w1 := shiftDownVert u w
            have hw1_lt : w1 < G1.n := by
              simp only [w1, shiftDownVert]; split <;> omega
            have hG1_degw1 : G1.deg w1 = 0 := by
              rw [deg_eq_zero_iff]
              intro i hi
              have hni_len : (nonIncidentIdxsAux G.edges 0 u).length = G1.edges.length := by
                simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
                exact nonIncidentIdxsAux_length G.edges 0 u
              have hi_ni : i < (nonIncidentIdxsAux G.edges 0 u).length := hni_len ▸ hi
              have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi
              rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hkG, heq_e, hnot_u⟩
              let k := (nonIncidentIdxsAux G.edges 0 u)[i]'hi_ni
              have hk_lt : k < G.edges.length := by simpa [k] using hkG
              have hk_not_u : edgeIncident (G.edges[k]'hk_lt) u = false := by simpa [k] using hnot_u
              have hk_ne : k ≠ j_uw := fun e => by
                have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hk_not_u]; congr 2; exact e.symm
                rw [hiu] at h'; cases h'
              have hk_not_w : edgeIncident (G.edges[k]'hk_lt) w = false := by
                cases hc : edgeIncident (G.edges[k]'hk_lt) w; rfl; exact (hk_ne (hall_w k hk_lt hc)).elim
              have hdel_e : G1.edges[i]'hi =
                  (shiftDownVert u (G.edges[k]'hk_lt).1, shiftDownVert u (G.edges[k]'hk_lt).2) := by
                simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                have : (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f = G.edges[k]'hk_lt := by
                  simpa [k] using heq_e.symm
                rw [this]
              have hne1 : (G.edges[k]'hk_lt).1 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
              have hne2 : (G.edges[k]'hk_lt).2 ≠ u := fun h => by simp [edgeIncident, h] at hk_not_u
              rw [hdel_e, edgeIncident_shiftDown_iff hne1 hne2, shiftUpVert_shiftDownVert (Ne.symm hu_ne_w)]
              exact hk_not_w
            let G0 := G1.deleteVertex w1 hw1_lt
            have hG0n_eq : G0.n = G1.n - 1 := rfl
            have hp1_lt : shiftDownVert u p < G1.n := by
              have := shiftDownVert_lt hu_lt hp_lt hp_ne_u; omega
            have hp1_ne : shiftDownVert u p ≠ w1 := fun h => hp_ne_w (shiftDown_inj hp_ne_u (Ne.symm hu_ne_w) h)
            let p0 := shiftDownVert w1 (shiftDownVert u p)
            have hp0_lt : p0 < G0.n := by
              have := shiftDownVert_lt hw1_lt hp1_lt hp1_ne; omega
            have hG0n : 1 ≤ G0.n := by omega
            have hG1e : G1.edges.length + 2 = G.edges.length := by
              have hde : G1.edges.length + G.deg u = G.edges.length := deleteVertex_edges_length G u hu_lt
              omega
            have hG0e : G0.edges.length = G1.edges.length := by
              have hde : G0.edges.length + G1.deg w1 = G1.edges.length := deleteVertex_edges_length G1 w1 hw1_lt
              omega
            have hG0Delta : ∀ z < G0.n, G0.deg z ≤ 2 := by
              intro z hz
              have h1 := deleteVertex_deg_le G1 w1 hw1_lt z
              have h2 := deleteVertex_deg_le G u hu_lt (shiftUpVert w1 z)
              have hup1 : shiftUpVert w1 z < G1.n := shiftUpVert_lt (by omega)
              have hup2 : shiftUpVert u (shiftUpVert w1 z) < G.n := shiftUpVert_lt (by omega)
              exact Nat.le_trans (Nat.le_trans h1 h2) (hDelta _ hup2)
            have hih := ih (G0.n + G0.edges.length) (by omega) G0 rfl hG0n hG0Delta
            -- Construct `GraphIso (starAttach G0 p0 hp0_lt 1) G`!
            let S := starAttach G0 p0 hp0_lt 1
            let nonInc := nonIncidentIdxsAux G.edges 0 u
            have hni_len : nonInc.length = G0.edges.length := by
              rw [hG0e]; simp only [nonInc, G1, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
              exact nonIncidentIdxsAux_length G.edges 0 u
            have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
            have hG0_edges_eq : G0.edges = G1.edges.map (fun ed => (shiftDownVert w1 ed.1, shiftDownVert w1 ed.2)) := by
              have hno_w1 : ∀ ed ∈ G1.edges, edgeIncident ed w1 = false := by
                intro ed hed
                rcases List.getElem_of_mem hed with ⟨i, hi, rfl⟩
                exact (deg_eq_zero_iff G1 w1).mp hG1_degw1 i hi
              have hf : G1.edges.filter (fun ed => !edgeIncident ed w1) = G1.edges :=
                List.filter_eq_self.mpr (fun ed hed => by simp [hno_w1 ed hed])
              simp only [G0, FinGraph.deleteVertex, deleteVertexEdges, hf]
            let vfwd (v : Nat) : Nat :=
              if v < G0.n then shiftUpVert u (shiftUpVert w1 v)
              else if v = G0.n then u
              else w
            let vbwd (z : Nat) : Nat :=
              if z = u then G0.n
              else if z = w then G0.n + 1
              else shiftDownVert w1 (shiftDownVert u z)
            let efwd (i : Nat) : Nat :=
              if i < G0.edges.length then nonInc.getD i 0
              else if i = G0.edges.length then j_up
              else j_uw
            let ebwd (k : Nat) : Nat :=
              if k = j_up then G0.edges.length
              else if k = j_uw then G0.edges.length + 1
              else findPosAux nonInc 0 k
            have hSn : S.n = G.n := by
              simp only [S, starAttach_n, G0, G1, FinGraph.deleteVertex]; omega
            have hSe : S.edges.length = G.edges.length := by
              simp only [S, starAttach_edges_length]; omega
            have hni_get_lt : ∀ i < G0.edges.length, nonInc.getD i 0 < G.edges.length := by
              intro i hi
              have hi_ni : i < nonInc.length := hni_len ▸ hi
              have hi1 : i < G1.edges.length := hG0e ▸ hi
              have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1
              rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hkG, _, _⟩
              rw [getD_eq_getElem nonInc i 0 hi_ni]; simpa [nonInc] using hkG
            have hni_not_u : ∀ (i : Nat) (hi : i < G0.edges.length),
                edgeIncident (G.edges[nonInc.getD i 0]'(hni_get_lt i hi)) u = false := by
              intro i hi
              have hi_ni : i < nonInc.length := hni_len ▸ hi
              have hi1 : i < G1.edges.length := hG0e ▸ hi
              have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1
              rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, _, _, hnot⟩
              have hg := getD_eq_getElem nonInc i 0 hi_ni
              have hidx_eq : nonInc.getD i 0 = (nonIncidentIdxsAux G.edges 0 u)[i]'hi_ni - 0 := by
                simpa [nonInc] using hg
              rw [← hnot]; congr 2
            have hiso_S : GraphIso S G := by
              refine ⟨hSn, hSe, vfwd, vbwd, efwd, ebwd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro v hv
                by_cases h1 : v < G0.n
                · simp only [vfwd, h1, ite_true]
                  have hv1 : shiftUpVert w1 v < G1.n := shiftUpVert_lt (by omega)
                  exact shiftUpVert_lt (by omega)
                · by_cases h2 : v = G0.n <;> simp [vfwd, h1, h2, hu_lt, hw]
              · intro z hz
                by_cases hzu : z = u
                · simp only [vbwd, hzu, ite_true, S, starAttach_n]; omega
                · by_cases hzw : z = w
                  · simp only [vbwd, hzw, Ne.symm hu_ne_w, ite_false, ite_true, S, starAttach_n]; omega
                  · simp only [vbwd, hzu, hzw, ite_false]
                    have hz1 : shiftDownVert u z < G1.n := by have := shiftDownVert_lt hu_lt hz hzu; omega
                    have hz1_ne : shiftDownVert u z ≠ w1 := fun h => hzw (shiftDown_inj hzu (Ne.symm hu_ne_w) h)
                    have hz0 : shiftDownVert w1 (shiftDownVert u z) < G0.n := by have := shiftDownVert_lt hw1_lt hz1 hz1_ne; omega
                    rw [starAttach_n]; omega
              · intro v hv
                by_cases h1 : v < G0.n
                · simp only [vfwd, h1, ite_true]
                  have hv1_ne : shiftUpVert w1 v ≠ w1 := shiftUpVert_ne w1 v
                  have hz_ne_u : shiftUpVert u (shiftUpVert w1 v) ≠ u := shiftUpVert_ne u _
                  have hz_ne_w : shiftUpVert u (shiftUpVert w1 v) ≠ w := fun heq => hv1_ne (by
                    have := congrArg (shiftDownVert u) heq; rw [shiftDownVert_shiftUpVert] at this; exact this)
                  simp [vbwd, hz_ne_u, hz_ne_w, shiftDownVert_shiftUpVert]
                · by_cases h2 : v = G0.n
                  · subst v; simp [vfwd, vbwd]
                  · have h3 : v = G0.n + 1 := by rw [starAttach_n] at hv; omega
                    subst v
                    have hlt : ¬ (G0.n + 1 < G0.n) := by omega
                    simp [vfwd, vbwd, hlt, Ne.symm hu_ne_w]
              · intro z hz
                by_cases hzu : z = u
                · subst z; simp [vbwd, vfwd]
                · by_cases hzw : z = w
                  · subst z
                    have hlt : ¬ (G0.n + 1 < G0.n) := by omega
                    simp [vbwd, vfwd, Ne.symm hu_ne_w, hlt]
                  · have hz1 : shiftDownVert u z < G1.n := by have := shiftDownVert_lt hu_lt hz hzu; omega
                    have hz1_ne : shiftDownVert u z ≠ w1 := fun h => hzw (shiftDown_inj hzu (Ne.symm hu_ne_w) h)
                    have hz0 : shiftDownVert w1 (shiftDownVert u z) < G0.n := by have := shiftDownVert_lt hw1_lt hz1 hz1_ne; omega
                    simp [vbwd, vfwd, hzu, hzw, hz0, shiftUpVert_shiftDownVert hz1_ne, shiftUpVert_shiftDownVert hzu]
              · intro i hi
                by_cases h1 : i < G0.edges.length
                · simp only [efwd, h1, ite_true]; exact hni_get_lt i h1
                · by_cases h2 : i = G0.edges.length <;> simp [efwd, h1, h2, hj_up, hj_uw]
              · intro k hk
                by_cases h1 : k = j_up
                · simp only [ebwd, h1, ite_true, S, starAttach_edges_length]; omega
                · by_cases h2 : k = j_uw
                  · simp only [ebwd, h2, Ne.symm hj_ne, ite_false, ite_true, S, starAttach_edges_length]; omega
                  · have hnot_u : edgeIncident (G.edges[k]'hk) u = false := by
                      cases hc : edgeIncident (G.edges[k]'hk) u; rfl
                      rcases hall_u' k hk hc with rfl | rfl; exact (h2 rfl).elim; exact (h1 rfl).elim
                    have hk_mem : k ∈ nonInc :=
                      (nonIncidentIdxsAux_mem_iff G.edges 0 u k).mpr ⟨Nat.zero_le _, by simpa using hk, by simpa using hnot_u⟩
                    rcases List.getElem_of_mem hk_mem with ⟨i, hi_ni, hik⟩
                    have hpos : findPosAux nonInc 0 k = i := by rw [← hik]; simpa using findPosAux_get hni_nd 0 i hi_ni
                    simp only [ebwd, h1, h2, ite_false, hpos, S, starAttach_edges_length]; omega
              · intro i hi
                by_cases h1 : i < G0.edges.length
                · have hnot_u := hni_not_u i h1
                  have hne_p : nonInc.getD i 0 ≠ j_up := fun e => by
                    have h' : edgeIncident G.edges[j_up] u = false := by rw [← hnot_u]; congr 2; exact e.symm
                    rw [hiu_p] at h'; cases h'
                  have hne_w : nonInc.getD i 0 ≠ j_uw := fun e => by
                    have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hnot_u]; congr 2; exact e.symm
                    rw [hiu] at h'; cases h'
                  have hi_ni : i < nonInc.length := hni_len ▸ h1
                  simp only [efwd, h1, ite_true, ebwd, hne_p, hne_w, ite_false]
                  rw [getD_eq_getElem nonInc i 0 hi_ni]
                  simpa using findPosAux_get hni_nd 0 i hi_ni
                · by_cases h2 : i = G0.edges.length
                  · subst i; simp [efwd, ebwd]
                  · have h3 : i = G0.edges.length + 1 := by rw [starAttach_edges_length] at hi; omega
                    subst i
                    have hlt : ¬ (G0.edges.length + 1 < G0.edges.length) := by omega
                    simp [efwd, ebwd, hlt, Ne.symm hj_ne]
              · intro k hk
                by_cases h1 : k = j_up
                · subst k; simp [ebwd, efwd]
                · by_cases h2 : k = j_uw
                  · subst k
                    have hlt : ¬ (G0.edges.length + 1 < G0.edges.length) := by omega
                    simp [ebwd, efwd, Ne.symm hj_ne, hlt]
                  · have hnot_u : edgeIncident (G.edges[k]'hk) u = false := by
                      cases hc : edgeIncident (G.edges[k]'hk) u; rfl
                      rcases hall_u' k hk hc with rfl | rfl; exact (h2 rfl).elim; exact (h1 rfl).elim
                    have hk_mem : k ∈ nonInc :=
                      (nonIncidentIdxsAux_mem_iff G.edges 0 u k).mpr ⟨Nat.zero_le _, by simpa using hk, by simpa using hnot_u⟩
                    rcases List.getElem_of_mem hk_mem with ⟨i, hi_ni, hik⟩
                    have hi0 : i < G0.edges.length := hni_len ▸ hi_ni
                    have hpos : findPosAux nonInc 0 k = i := by rw [← hik]; simpa using findPosAux_get hni_nd 0 i hi_ni
                    simp only [ebwd, h1, h2, ite_false, hpos, efwd, hi0, ite_true]
                    rw [getD_eq_getElem nonInc i 0 hi_ni]; exact hik
              · -- `inc_iff`: check the 3 edge types (`i < G0.edges.length`, `i = G0.edges.length`, `i = G0.edges.length + 1`)!
                intro i hi v hv
                let A := attachEdgeVertex G0 p0 hp0_lt
                have huA : G0.n < A.n := Nat.lt_succ_self _
                have hAe : A.edges.length = G0.edges.length + 1 := by simp [A, attachEdgeVertex]
                by_cases h1 : i < G0.edges.length
                · have hS_e : S.edges[i]'hi = G0.edges[i]'h1 := by
                    change (attachLeaves A G0.n huA 1).edges[i]'hi = G0.edges[i]'h1
                    rw [attachLeaves_edge_old A G0.n huA 1 i (by omega) hi]
                    simp only [A, attachEdgeVertex]; rw [List.getElem_append_left h1]
                  have hi1 : i < G1.edges.length := by rw [← hG0e]; exact h1
                  have hi_ni : i < nonInc.length := hni_len ▸ h1
                  have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
                    simpa [G1, FinGraph.deleteVertex, deleteVertexEdges] using hi1
                  rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, _, heq_e, _⟩
                  have hlt_k := hni_get_lt i h1
                  have hnot_u := hni_not_u i h1
                  have hne_k : nonInc.getD i 0 ≠ j_uw := fun e => by
                    have h' : edgeIncident G.edges[j_uw] u = false := by rw [← hnot_u]; congr 2; exact e.symm
                    rw [hiu] at h'; cases h'
                  have hnot_w : edgeIncident (G.edges[nonInc.getD i 0]'hlt_k) w = false := by
                    cases hc : edgeIncident (G.edges[nonInc.getD i 0]'hlt_k) w; rfl
                    exact (hne_k (hall_w _ hlt_k hc)).elim
                  have hG1e_i : G1.edges[i]'hi1 =
                      (shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).1,
                       shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).2) := by
                    simp only [G1, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
                    have hg := getD_eq_getElem nonInc i 0 hi_ni
                    have : (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f = G.edges[nonInc.getD i 0]'hlt_k := by
                      rw [← heq_e]; congr 1; simpa [nonInc] using hg.symm
                    rw [this]
                  have hG0e_i : G0.edges[i]'h1 =
                      (shiftDownVert w1 (shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).1),
                       shiftDownVert w1 (shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).2)) := by
                    simp only [hG0_edges_eq, List.getElem_map, hG1e_i]
                  have hu1 : (G.edges[nonInc.getD i 0]'hlt_k).1 ≠ u := fun h => by
                    rw [edgeIncident, h] at hnot_u; simp at hnot_u
                  have hu2 : (G.edges[nonInc.getD i 0]'hlt_k).2 ≠ u := fun h => by
                    rw [edgeIncident, h] at hnot_u; simp at hnot_u
                  have hw1' : (G.edges[nonInc.getD i 0]'hlt_k).1 ≠ w := fun h => by
                    rw [edgeIncident, h] at hnot_w; simp at hnot_w
                  have hw2' : (G.edges[nonInc.getD i 0]'hlt_k).2 ≠ w := fun h => by
                    rw [edgeIncident, h] at hnot_w; simp at hnot_w
                  have hsw1 : shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).1 ≠ w1 := fun h => hw1' (shiftDown_inj hu1 (Ne.symm hu_ne_w) h)
                  have hsw2 : shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).2 ≠ w1 := fun h => hw2' (shiftDown_inj hu2 (Ne.symm hu_ne_w) h)
                  have hef : efwd i = nonInc.getD i 0 := by simp [efwd, h1]
                  simp only [hS_e, hef]
                  by_cases hv0 : v < G0.n
                  · simp only [vfwd, hv0, ite_true]
                    rw [hG0e_i]
                    have hmid := edgeIncident_shiftDown_iff
                      (e := (shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).1,
                             shiftDownVert u (G.edges[nonInc.getD i 0]'hlt_k).2))
                      (w := v) hsw1 hsw2
                    rw [hmid, edgeIncident_shiftDown_iff hu1 hu2]
                  · have hlt0 := G0.wf_lt (G0.edges[i]'h1) (List.getElem_mem h1)
                    have hL : edgeIncident (G0.edges[i]'h1) v = false := by
                      simp [edgeIncident, beq_false_of_ne (by omega : (G0.edges[i]'h1).1 ≠ v),
                            beq_false_of_ne (by omega : (G0.edges[i]'h1).2 ≠ v)]
                    rw [hL]
                    by_cases hvu : v = G0.n
                    · simp only [vfwd, hvu, Nat.lt_irrefl, ite_false, ite_true]; exact hnot_u.symm
                    · simp only [vfwd, hv0, hvu, ite_false]; exact hnot_w.symm
                · by_cases h2 : i = G0.edges.length
                  · subst i
                    have hS_e : S.edges[G0.edges.length]'hi = (p0, G0.n) := by
                      change (attachLeaves A G0.n huA 1).edges[G0.edges.length]'hi = (p0, G0.n)
                      rw [attachLeaves_edge_old A G0.n huA 1 G0.edges.length (by omega) hi]
                      simp [A, attachEdgeVertex]
                    have hef : efwd G0.edges.length = j_up := by simp [efwd]
                    simp only [hS_e, hef]
                    apply Bool.eq_iff_iff.mpr
                    rw [edgeIncident_iff, edgeIncident_iff]
                    have hvp0 : vfwd p0 = p := by
                      simp only [vfwd, hp0_lt, ite_true, p0, shiftUpVert_shiftDownVert hp1_ne, shiftUpVert_shiftDownVert hp_ne_u]
                    have hvu : vfwd G0.n = u := by simp [vfwd]
                    have hvinj : ∀ a b, a < S.n → b < S.n → vfwd a = vfwd b → a = b := by
                      intro a b ha hb heq
                      have hvb : ∀ x < S.n, vbwd (vfwd x) = x := by
                        intro x hx
                        by_cases h1' : x < G0.n
                        · simp only [vfwd, h1', ite_true]
                          have hx1_ne : shiftUpVert w1 x ≠ w1 := shiftUpVert_ne w1 x
                          have hxz_ne_u : shiftUpVert u (shiftUpVert w1 x) ≠ u := shiftUpVert_ne u _
                          have hxz_ne_w : shiftUpVert u (shiftUpVert w1 x) ≠ w := fun h => hx1_ne (by
                            have := congrArg (shiftDownVert u) h; rw [shiftDownVert_shiftUpVert] at this; exact this)
                          simp [vbwd, hxz_ne_u, hxz_ne_w, shiftDownVert_shiftUpVert]
                        · by_cases h2' : x = G0.n
                          · subst x; simp [vfwd, vbwd]
                          · have h3' : x = G0.n + 1 := by rw [starAttach_n] at hx; omega
                            subst x
                            have hlt : ¬ (G0.n + 1 < G0.n) := by omega
                            simp [vfwd, vbwd, hlt, Ne.symm hu_ne_w]
                      have := congrArg vbwd heq; rw [hvb a ha, hvb b hb] at this; exact this
                    rcases hsp_pair with hjp | hjp <;> rw [hjp]
                    · constructor
                      · rintro (rfl | rfl); exact Or.inr hvp0.symm; exact Or.inl hvu.symm
                      · rintro (h | h) <;> dsimp only at h
                        · exact Or.inr (hvinj G0.n v (by rw [starAttach_n]; omega) hv (by rw [hvu, h]))
                        · exact Or.inl (hvinj p0 v (by rw [starAttach_n]; omega) hv (by rw [hvp0, h]))
                    · constructor
                      · rintro (rfl | rfl); exact Or.inl hvp0.symm; exact Or.inr hvu.symm
                      · rintro (h | h) <;> dsimp only at h
                        · exact Or.inl (hvinj p0 v (by rw [starAttach_n]; omega) hv (by rw [hvp0, h]))
                        · exact Or.inr (hvinj G0.n v (by rw [starAttach_n]; omega) hv (by rw [hvu, h]))
                  · have hi_eq : i = G0.edges.length + 1 := by rw [starAttach_edges_length] at hi; omega
                    subst i
                    have hidx_lt : A.edges.length + 0 < (attachLeaves A G0.n huA 1).edges.length := by
                      rw [attachLeaves_edges_length]; omega
                    have heq_new := attachLeaves_edge_new A G0.n huA 1 0 (by omega) hidx_lt
                    have hS_e : S.edges[G0.edges.length + 1]'hi = (G0.n, G0.n + 1) := by
                      change (attachLeaves A G0.n huA 1).edges[G0.edges.length + 1]'hi = (G0.n, G0.n + 1)
                      have hget : (attachLeaves A G0.n huA 1).edges[G0.edges.length + 1]'hi =
                                  (attachLeaves A G0.n huA 1).edges[A.edges.length + 0]'hidx_lt := by
                        congr 1; omega
                      rw [hget, heq_new]; simp [A, attachEdgeVertex]
                    have hef : efwd (G0.edges.length + 1) = j_uw := by
                      have hlt : ¬ (G0.edges.length + 1 < G0.edges.length) := by omega
                      simp [efwd, hlt]
                    simp only [hS_e, hef]
                    apply Bool.eq_iff_iff.mpr
                    rw [edgeIncident_iff, edgeIncident_iff]
                    have hvu : vfwd G0.n = u := by simp [vfwd]
                    have hvw : vfwd (G0.n + 1) = w := by
                      have hlt : ¬ (G0.n + 1 < G0.n) := by omega
                      simp [vfwd, hlt]
                    have hvinj : ∀ a b, a < S.n → b < S.n → vfwd a = vfwd b → a = b := by
                      intro a b ha hb heq
                      have hvb : ∀ x < S.n, vbwd (vfwd x) = x := by
                        intro x hx
                        by_cases h1' : x < G0.n
                        · simp only [vfwd, h1', ite_true]
                          have hx1_ne : shiftUpVert w1 x ≠ w1 := shiftUpVert_ne w1 x
                          have hxz_ne_u : shiftUpVert u (shiftUpVert w1 x) ≠ u := shiftUpVert_ne u _
                          have hxz_ne_w : shiftUpVert u (shiftUpVert w1 x) ≠ w := fun h => hx1_ne (by
                            have := congrArg (shiftDownVert u) h; rw [shiftDownVert_shiftUpVert] at this; exact this)
                          simp [vbwd, hxz_ne_u, hxz_ne_w, shiftDownVert_shiftUpVert]
                        · by_cases h2' : x = G0.n
                          · subst x; simp [vfwd, vbwd]
                          · have h3' : x = G0.n + 1 := by rw [starAttach_n] at hx; omega
                            subst x
                            have hlt : ¬ (G0.n + 1 < G0.n) := by omega
                            simp [vfwd, vbwd, hlt, Ne.symm hu_ne_w]
                      have := congrArg vbwd heq; rw [hvb a ha, hvb b hb] at this; exact this
                    rcases hsu_pair with hjw | hjw <;> rw [hjw]
                    · constructor
                      · rintro (rfl | rfl); exact Or.inr hvu.symm; exact Or.inl hvw.symm
                      · rintro (h | h) <;> dsimp only at h
                        · exact Or.inr (hvinj (G0.n + 1) v (by rw [starAttach_n]; omega) hv (by rw [hvw, h]))
                        · exact Or.inl (hvinj G0.n v (by rw [starAttach_n]; omega) hv (by rw [hvu, h]))
                    · constructor
                      · rintro (rfl | rfl); exact Or.inl hvu.symm; exact Or.inr hvw.symm
                      · rintro (h | h) <;> dsimp only at h
                        · exact Or.inl (hvinj G0.n v (by rw [starAttach_n]; omega) hv (by rw [hvu, h]))
                        · exact Or.inr (hvinj (G0.n + 1) v (by rw [starAttach_n]; omega) hv (by rw [hvw, h]))
            have hstar := (theorem_1_star_attach G0 p0 hp0_lt 1 (by omega) G0.phi hih).1
            rw [← graphIso_phi hiso_S, starAttach_phi G0 p0 hp0_lt (by omega)]
            exact fcLB_of_graphIso hiso_S hstar
        · -- Case 3: Every vertex has degree 2 (2-regular)! Plug straight into `theorem_5_hybrid`!
          have hreg : ∀ v < G.n, G.deg v = 2 := by
            intro v hv
            have h1 := hmin1 v hv
            have h2 := hDelta v hv
            apply Classical.byContradiction
            intro hne; exact hleaf ⟨v, hv, by omega⟩
          have hcnt := two_regular_counts hn hreg
          have hdel_all : ∀ (v : Nat) (hv : v < G.n), FcLB (protectedFn (G.deleteVertex v hv)) (G.deleteVertex v hv).phi := by
            intro v hv
            let Gv := G.deleteVertex v hv
            have hGvn_eq : Gv.n = G.n - 1 := rfl
            have hGvn : 1 ≤ Gv.n := by omega
            have hGve : Gv.edges.length + 2 = G.edges.length := by
              have hde : Gv.edges.length + G.deg v = G.edges.length := deleteVertex_edges_length G v hv
              have hdv := hreg v hv; omega
            have hGvDelta : ∀ w < Gv.n, Gv.deg w ≤ 2 := by
              intro w hw
              have hle := deleteVertex_deg_le G v hv w
              have hup : shiftUpVert v w < G.n := shiftUpVert_lt (by omega)
              exact Nat.le_trans hle (hDelta _ hup)
            exact ih (Gv.n + Gv.edges.length) (by omega)
              Gv rfl hGvn hGvDelta
          apply theorem_5_hybrid hn (fun v hv => by rw [hreg v hv]; exact Nat.le_refl 2)
          · intro j hj
            let Ge := G.deleteEdge j
            have hGen_eq : Ge.n = G.n := rfl
            have hGen : 1 ≤ Ge.n := hn
            have hGee : Ge.edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
            have hGeDelta : ∀ w < Ge.n, Ge.deg w ≤ 2 := fun w hw =>
              Nat.le_trans (deleteEdge_deg_le G j w) (hDelta w hw)
            have hih_e := ih (Ge.n + Ge.edges.length) (by omega)
              Ge rfl hGen hGeDelta
            have hphi_ge : G.phi - 2 ≤ Ge.phi := by
              have hnu_le : Ge.nu ≤ G.nu := deleteEdge_nu_le G j hj
              have hnu_ub := two_mul_nu_le_n G
              unfold FinGraph.phi
              omega
            exact fcLB_mono hih_e hphi_ge
          · intro u hu
            right; right
            refine ⟨two_regular_switch_false_lb hreg hu hdel_all, ?_⟩
            have htr := fcLB_restrict_switch_true_of_deleteVertex hu (hdel_all u hu)
            have hphi_ge : G.phi - 4 ≤ (G.deleteVertex u hu).phi + G.deg u := by
              have hde := deleteVertex_edges_length G u hu
              have hdu := hreg u hu
              have hnu_le := deleteVertex_nu_le G u hu
              have hnu_ub := two_mul_nu_le_n G
              unfold FinGraph.phi
              have hdn : (G.deleteVertex u hu).n = G.n - 1 := rfl
              omega
            exact fcLB_mono htr hphi_ge
  exact exactComplexity_of_bounds hlb (protectedFn_monUB hn)

end FcKernel
