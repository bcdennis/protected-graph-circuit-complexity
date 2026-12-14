/-
  FcKernel/Theorem4.lean
  Formalization of **Theorem 4** (`theorem_4_single_hub_unicyclic`) and its three core lemmas:
    - **Lemma 4A** (`lemma_4A_even_cycle_pin`): `B(f_{C_{2k}^+}|_{x_0=0}) ≥ 5k - 2` (`k ≥ 2`)
    - **Lemma 4B** (`lemma_4B_even_cycle_pendant`): `B(f_{(C_{2k} + w_1)^+}|_{x_0=0}) ≥ 5k + 1` (`k ≥ 2`)
    - **Lemma 4C** (`lemma_4C_zero_slack_dag_cycle`): Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem
    - **Theorem 4** (`theorem_4_single_hub_unicyclic`): For EVERY single-hub unicyclic graph `C_m · T`
      (`m ≥ 3`, arbitrary finite tree `T` glued at hub `0`), `ExactComplexity (protectedFn G) G.phi`.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.StarAttach
import FcKernel.Theorem3

namespace FcKernel

open Classical

/-! ## Section 1: Cycles `cycleGraph m` & Pendant Cycles `pendantCycleGraph m` -/

/-- Cycle graph `C_m` on vertices `0 - 1 - ... - (m - 1) - 0` (`m ≥ 3`). -/
def cycleGraph (m : Nat) : FinGraph where
  n := m
  edges := if 3 ≤ m then (List.range m).map (fun i => (i, (i + 1) % m)) else []
  wf_lt := by
    intro e he
    by_cases h3 : 3 ≤ m
    · simp only [h3, ite_true] at he
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have hmod : (i + 1) % m < m := Nat.mod_lt _ (by omega)
      have hne : i ≠ (i + 1) % m := by
        by_cases hlt : i + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hi' : i + 1 = m := by omega
          rw [hi', Nat.mod_self]; omega
      exact ⟨hi, hmod, hne⟩
    · simp [h3] at he
  wf_nodup := by
    by_cases h3 : 3 ≤ m
    · simp only [h3, ite_true]
      have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (i, (i + 1) % m))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
          have : b = a := congrArg Prod.fst hp
          exact hnd.1 (this ▸ hb)
      exact hmap _ List.nodup_range
    · simp [h3]
  wf_no_rev := by
    intro e he hrev
    by_cases h3 : 3 ≤ m
    · simp only [h3, ite_true] at he hrev
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hrev with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj
      have h1 : j = (i + 1) % m := congrArg Prod.fst hp
      have h2 : (j + 1) % m = i := congrArg Prod.snd hp
      by_cases hlt1 : i + 1 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h1
        by_cases hlt2 : j + 1 < m
        · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · have : j + 1 = m := by omega
          rw [this, Nat.mod_self] at h2; omega
      · have hi' : i + 1 = m := by omega
        rw [hi', Nat.mod_self] at h1
        rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · simp [h3] at he

theorem cycleGraph_n (m : Nat) : (cycleGraph m).n = m := rfl

theorem cycleGraph_edges_length {m : Nat} (hm : 3 ≤ m) :
    (cycleGraph m).edges.length = m := by
  simp [cycleGraph, hm]

theorem cycleGraph_edge {m j : Nat} (hm : 3 ≤ m) (_ : j < m)
    (hj' : j < (cycleGraph m).edges.length) :
    (cycleGraph m).edges[j]'hj' = (j, (j + 1) % m) := by
  simp [cycleGraph, hm]

theorem cycleGraph_edge_incident_iff {m j v : Nat} (hm : 3 ≤ m) (hj : j < m) (hv : v < m) :
    edgeIncident (j, (j + 1) % m) v = true ↔ j = v ∨ j = (v + m - 1) % m := by
  rw [edgeIncident_iff]
  dsimp only
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      by_cases hj1 : j + 1 < m
      · rw [Nat.mod_eq_of_lt hj1] at h
        have : v + m - 1 = m + j := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      · have hj' : j + 1 = m := by omega
        rw [hj', Nat.mod_self] at h
        rw [← h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      by_cases hv0 : v = 0
      · subst hv0
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at h
        rw [h, show m - 1 + 1 = m by omega, Nat.mod_self]
      · have hvm : v + m - 1 = m + (v - 1) := by omega
        rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 1 < m)] at h
        rw [h, show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]

theorem cycleGraph_deg {m v : Nat} (hm : 3 ≤ m) (hv : v < m) :
    (cycleGraph m).deg v = 2 := by
  unfold FinGraph.deg
  have hnd := incidentEdgeIdxs_nodup (cycleGraph m).edges v
  let prev := (v + m - 1) % m
  have hprev_lt : prev < m := Nat.mod_lt _ (by omega)
  have hprev_ne : prev ≠ v := by
    dsimp only [prev]
    by_cases hv0 : v = 0
    · subst hv0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : v + m - 1 = m + (v - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hiff : ∀ j, j ∈ incidentEdgeIdxs (cycleGraph m).edges v ↔ j ∈ [v, prev] := by
    intro j
    rw [mem_incidentEdgeIdxs_iff, List.mem_cons, List.mem_singleton]
    constructor
    · rintro ⟨hj, hinc⟩
      have hjm : j < m := by rw [cycleGraph_edges_length hm] at hj; exact hj
      rw [cycleGraph_edge hm hjm hj, cycleGraph_edge_incident_iff hm hjm hv] at hinc
      exact hinc
    · rintro (rfl | rfl)
      · refine ⟨by rw [cycleGraph_edges_length hm]; exact hv, ?_⟩
        rw [cycleGraph_edge hm hv, cycleGraph_edge_incident_iff hm hv hv]; exact Or.inl rfl
      · refine ⟨by rw [cycleGraph_edges_length hm]; exact hprev_lt, ?_⟩
        rw [cycleGraph_edge hm hprev_lt, cycleGraph_edge_incident_iff hm hprev_lt hv]; exact Or.inr rfl
  have hnd2 : [v, prev].Nodup := by simp [Ne.symm hprev_ne]
  have h1 := nodup_length_le_of_subset hnd (fun j hj => (hiff j).mp hj)
  have h2 := nodup_length_le_of_subset hnd2 (fun j hj => (hiff j).mpr hj)
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

theorem cycleGraph_nu {m : Nat} (hm : 3 ≤ m) :
    (cycleGraph m).nu = m / 2 := by
  let M := (List.range (m / 2)).map (fun i => 2 * i)
  have hM : (cycleGraph m).IsMatching M := by
    refine ⟨?_, ?_, ?_⟩
    · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => 2 * i)).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hab⟩
          have : b = a := by omega
          exact hnd.1 (this ▸ hb)
      exact hmap _ List.nodup_range
    · intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [cycleGraph_edges_length hm]; omega
    · intro j1 hj1 j2 hj2 hne h1 h2
      rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩
      rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
      rw [List.mem_range] at hi1 hi2
      rw [cycleGraph_edge hm (by omega) h1, cycleGraph_edge hm (by omega) h2]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hine : i1 ≠ i2 := fun e => hne (by rw [e])
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hEq := nu_eq_of_half hM (by simp [M, cycleGraph_n]; omega)
  simpa [M] using hEq

theorem cycleGraph_phi {m : Nat} (hm : 3 ≤ m) :
    (cycleGraph m).phi = 3 * m - 1 - m / 2 := by
  unfold FinGraph.phi
  rw [cycleGraph_n, cycleGraph_edges_length hm, cycleGraph_nu hm]
  omega

theorem cycleGraph_phi_even {k : Nat} (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).phi = 5 * k - 1 := by
  rw [cycleGraph_phi (by omega)]; omega

theorem cycleGraph_phi_odd {k : Nat} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).phi = 5 * k + 2 := by
  rw [cycleGraph_phi (by omega)]; omega

theorem cycleGraph_exact {m : Nat} (hm : 3 ≤ m) :
    ExactComplexity (protectedFn (cycleGraph m)) (cycleGraph m).phi :=
  theorem_3_delta_le_2 (cycleGraph m) (by rw [cycleGraph_n]; omega)
    (fun v hv => by rw [cycleGraph_deg hm hv]; exact Nat.le_refl 2)

/-- Direct semantic characterization of `protectedFn (cycleGraph m)`. -/
theorem protectedFn_cycleGraph_iff {m : Nat} (hm : 3 ≤ m) (env : Nat → Bool) :
    protectedFn (cycleGraph m) env = true ↔
      ∀ v < m, env v = true ∨ env (m + v) = true ∨ env (m + (v + m - 1) % m) = true := by
  rw [protectedFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
    · exact Or.inl hsw
    · have hjm : j < m := by rw [cycleGraph_edges_length hm] at hj; exact hj
      rw [cycleGraph_edge hm hjm hj, cycleGraph_edge_incident_iff hm hjm hv] at hinc
      rcases hinc with rfl | rfl
      · exact Or.inr (Or.inl henv)
      · exact Or.inr (Or.inr henv)
  · intro h v hv
    rcases h v hv with hsw | he1 | he2
    · exact Or.inl hsw
    · right
      refine ⟨v, by rw [cycleGraph_edges_length hm]; exact hv, ?_, he1⟩
      rw [cycleGraph_edge hm hv, cycleGraph_edge_incident_iff hm hv hv]; exact Or.inl rfl
    · right
      have hp : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      refine ⟨(v + m - 1) % m, by rw [cycleGraph_edges_length hm]; exact hp, ?_, he2⟩
      rw [cycleGraph_edge hm hp, cycleGraph_edge_incident_iff hm hp hv]; exact Or.inr rfl

/-- Deleting vertex `0` from `cycleGraph m` (`m ≥ 3`) gives `pathGraph (m - 1)` on the nose! -/
theorem cycleGraph_deleteVertex0_edges {m : Nat} (hm : 3 ≤ m) :
    ((cycleGraph m).deleteVertex 0 (by rw [cycleGraph_n]; omega)).edges = (pathGraph (m - 1)).edges := by
  simp only [FinGraph.deleteVertex, deleteVertexEdges, cycleGraph, pathGraph, hm, ite_true,
             show 2 ≤ m - 1 by omega]
  have hrange_split : ∀ t, 1 ≤ t → List.range t = List.range (t - 1) ++ [t - 1] := by
    intro t ht
    cases t with
    | zero => omega
    | succ t' => simp [List.range_succ]
  have hfilt : ∀ k, k ≤ m - 1 →
      ((List.range k).map (fun i => (i, (i + 1) % m))).filter (fun e => !edgeIncident e 0) =
      (List.range (k - 1)).map (fun j => (j + 1, j + 2)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.filter_append, ih (by omega)]
      by_cases hk0 : k' = 0
      · subst hk0; simp [edgeIncident]
      · have hne1 : k' ≠ 0 := hk0
        have hne2 : (k' + 1) % m ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hni : edgeIncident (k', (k' + 1) % m) 0 = false := by
          simp [edgeIncident, beq_false_of_ne hne1, beq_false_of_ne hne2]
        have hsing : List.filter (fun e => !edgeIncident e 0) [(k', (k' + 1) % m)] =
            [(k', (k' + 1) % m)] := by simp [hni]
        rw [List.map_singleton, hsing, Nat.add_sub_cancel]
        rw [hrange_split k' (by omega), List.map_append, List.map_singleton]
        congr 1; congr 1
        exact Prod.ext (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [hrange_split m (by omega), List.map_append, List.filter_append, hfilt (m - 1) (Nat.le_refl _)]
  have hlast_inc : edgeIncident (m - 1, (m - 1 + 1) % m) 0 = true := by
    have : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simp [edgeIncident, this]
  have hlast_f : List.filter (fun e => !edgeIncident e 0) [(m - 1, (m - 1 + 1) % m)] = [] := by
    simp [hlast_inc]
  rw [List.map_singleton, hlast_f, List.append_nil, List.map_map]
  congr 1

def cycleGraph_deleteVertex0_iso_pathGraph {m : Nat} (hm : 3 ≤ m) :
    GraphIso ((cycleGraph m).deleteVertex 0 (by rw [cycleGraph_n]; omega)) (pathGraph (m - 1)) where
  vn := rfl
  en := congrArg List.length (cycleGraph_deleteVertex0_edges hm)
  vfwd := id
  vbwd := id
  efwd := id
  ebwd := id
  vfwd_lt := fun _ hv => hv
  vbwd_lt := fun _ hv => hv
  v_left := fun _ _ => rfl
  v_right := fun _ _ => rfl
  efwd_lt := fun j hj => by rw [← cycleGraph_deleteVertex0_edges hm]; exact hj
  ebwd_lt := fun j hj => by rw [cycleGraph_deleteVertex0_edges hm]; exact hj
  e_left := fun _ _ => rfl
  e_right := fun _ _ => rfl
  inc_iff := fun j hj v _ => by simp only [id, cycleGraph_deleteVertex0_edges hm]

/-- Single-pendant cycle `C_m + w_1` (`attachLeaves (cycleGraph m) 0 _ 1` for `m ≥ 3`). -/
def pendantCycleGraph (m : Nat) : FinGraph :=
  if h : 3 ≤ m then attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 else cycleGraph m

theorem pendantCycleGraph_eq_attachLeaves {m : Nat} (hm : 3 ≤ m) :
    pendantCycleGraph m = attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 := by
  simp [pendantCycleGraph, hm]

theorem pendantCycleGraph_n {m : Nat} (hm : 3 ≤ m) :
    (pendantCycleGraph m).n = m + 1 := by
  rw [pendantCycleGraph_eq_attachLeaves hm, attachLeaves_n, cycleGraph_n]

theorem pendantCycleGraph_edges_length {m : Nat} (hm : 3 ≤ m) :
    (pendantCycleGraph m).edges.length = m + 1 := by
  rw [pendantCycleGraph_eq_attachLeaves hm, attachLeaves_edges_length, cycleGraph_edges_length hm]

theorem pendantCycleGraph_nu {m : Nat} (hm : 3 ≤ m) :
    (pendantCycleGraph m).nu = (m - 1) / 2 + 1 := by
  rw [pendantCycleGraph_eq_attachLeaves hm,
      attachLeaves_nu_of_deleteVertex (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) (by omega),
      graphIso_nu (cycleGraph_deleteVertex0_iso_pathGraph hm), pathGraph_nu]

theorem pendantCycleGraph_phi_even {k : Nat} (hk : 2 ≤ k) :
    (pendantCycleGraph (2 * k)).phi = 5 * k + 2 := by
  unfold FinGraph.phi
  rw [pendantCycleGraph_n (by omega), pendantCycleGraph_edges_length (by omega),
      pendantCycleGraph_nu (by omega)]
  omega

theorem pendantCycleGraph_phi_odd {k : Nat} (hk : 1 ≤ k) :
    (pendantCycleGraph (2 * k + 1)).phi = 5 * k + 4 := by
  unfold FinGraph.phi
  rw [pendantCycleGraph_n (by omega), pendantCycleGraph_edges_length (by omega),
      pendantCycleGraph_nu (by omega)]
  omega

/-- Direct semantic characterization of `protectedFn (pathGraph n)`. -/
theorem protectedFn_pathGraph_iff {n : Nat} (hn : 2 ≤ n) (env : Nat → Bool) :
    protectedFn (pathGraph n) env = true ↔
      ∀ v < n, env v = true ∨
        (v < n - 1 ∧ env (n + v) = true) ∨
        (0 < v ∧ env (n + (v - 1)) = true) := by
  rw [protectedFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
    · exact Or.inl hsw
    · have hj' : j < n - 1 := by rw [pathGraph_edges_length (by omega)] at hj; exact hj
      rw [pathGraph_edge hj' hj, edgeIncident_iff] at hinc
      dsimp only at hinc
      rcases hinc with rfl | h1
      · exact Or.inr (Or.inl ⟨hj', henv⟩)
      · have hjv : j = v - 1 := by omega
        subst hjv
        exact Or.inr (Or.inr ⟨by omega, henv⟩)
  · intro h v hv
    rcases h v hv with hsw | ⟨hlt, he⟩ | ⟨hpos, he⟩
    · exact Or.inl hsw
    · right
      refine ⟨v, by rw [pathGraph_edges_length (by omega)]; exact hlt, ?_, he⟩
      rw [pathGraph_edge hlt]; simp [edgeIncident]
    · right
      rw [pathGraph_n] at hv
      have hv1 : v - 1 < n - 1 := by omega
      refine ⟨v - 1, by rw [pathGraph_edges_length (by omega)]; exact hv1, ?_, he⟩
      rw [pathGraph_edge hv1]; simp [edgeIncident, show v - 1 + 1 = v by omega]

/-! ## Section 2: Lemma 4A — Even-Cycle Corner-Pin Bound (`5k - 2`) -/

/-- Base `k = 2` of Lemma 4A Claim 1: `L_2 = f_{C_4^+}|_{x_0=0, x_1=0} = K(F_1)` has `FcLB ≥ 6`
    via `non_ro_rule` + `monRO_of_isReadOnce` + `irredundant_cnf_same_clauses` (instant, zero `whnf` blowup!). -/
theorem lemma_4A_base_L2 :
    FcLB (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false) 6 := by
  let fK : CNF := [[4, 5], [4, 7], [2, 5, 6], [3, 6, 7]]
  have hnorm : isNormCNF fK = true := rfl
  have hess : essVars fK = [2, 3, 4, 5, 6, 7] := rfl
  have hnot_ro : ¬ IsReadOnce (evalCNF fK) (essVars fK) := by
    intro hro
    rcases monRO_of_isReadOnce hnorm hro with ⟨M, hMev, hMnd, hMvars⟩
    have hprops := MonRO.clauses_props M hMnd
    have hsame : ∀ c, c ∈ fK ↔ c ∈ M.clauses :=
      irredundant_cnf_same_clauses
        (fun c hc => (isNormCNF_clauses hnorm c hc).2)
        (fun c hc => (hprops.2.1 c hc).2.1)
        (fun c1 h1 c2 h2 hsub => by
          by_cases heq : c1 = c2
          · exact heq
          · exact (isNormCNF_irredundant hnorm c2 h2 c1 h1 heq hsub).elim)
        hprops.2.2.2
        (fun env => by rw [MonRO.clauses_eval, hMev])
    have hmemM : ∀ x, x ∈ M.vars ↔ x ∈ ([2, 3, 4, 5, 6, 7] : List Nat) := fun x => by
      rw [hMvars x, hess]
    cases M with
    | var x =>
      have h2 : 2 ∈ ([x] : List Nat) := (hmemM 2).mpr (by decide)
      have h3 : 3 ∈ ([x] : List Nat) := (hmemM 3).mpr (by decide)
      simp at h2 h3; omega
    | and l r =>
      simp only [MonRO.vars, List.nodup_append] at hMnd
      have hcl_same_side : ∀ c ∈ fK, (∀ v ∈ c, v ∈ l.vars) ∨ (∀ v ∈ c, v ∈ r.vars) := by
        intro c hc
        have hm := (hsame c).mp hc
        simp only [MonRO.clauses, List.mem_append] at hm
        rcases hm with hl | hr
        · exact Or.inl (fun v hv => ((MonRO.clauses_props l hMnd.1).2.1 c hl).2.2 v hv)
        · exact Or.inr (fun v hv => ((MonRO.clauses_props r hMnd.2.1).2.1 c hr).2.2 v hv)
      have hdisj : ∀ v, v ∈ l.vars → v ∈ r.vars → False := fun v h1 h2 => hMnd.2.2 v h1 v h2 rfl
      have h45 := hcl_same_side [4, 5] (by decide)
      have h47 := hcl_same_side [4, 7] (by decide)
      have h256 := hcl_same_side [2, 5, 6] (by decide)
      have h367 := hcl_same_side [3, 6, 7] (by decide)
      have hAllL_or_R : (∀ v ∈ ([2, 3, 4, 5, 6, 7] : List Nat), v ∈ l.vars) ∨
                        (∀ v ∈ ([2, 3, 4, 5, 6, 7] : List Nat), v ∈ r.vars) := by
        rcases h45 with h45L | h45R
        · have h4L : 4 ∈ l.vars := h45L 4 (by decide)
          have h5L : 5 ∈ l.vars := h45L 5 (by decide)
          have h47L : ∀ v ∈ ([4, 7] : List Nat), v ∈ l.vars :=
            h47.resolve_right (fun hR => hdisj 4 h4L (hR 4 (by decide)))
          have h7L : 7 ∈ l.vars := h47L 7 (by decide)
          have h256L : ∀ v ∈ ([2, 5, 6] : List Nat), v ∈ l.vars :=
            h256.resolve_right (fun hR => hdisj 5 h5L (hR 5 (by decide)))
          have h2L : 2 ∈ l.vars := h256L 2 (by decide)
          have h6L : 6 ∈ l.vars := h256L 6 (by decide)
          have h367L : ∀ v ∈ ([3, 6, 7] : List Nat), v ∈ l.vars :=
            h367.resolve_right (fun hR => hdisj 6 h6L (hR 6 (by decide)))
          have h3L : 3 ∈ l.vars := h367L 3 (by decide)
          left; intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · have h4R : 4 ∈ r.vars := h45R 4 (by decide)
          have h5R : 5 ∈ r.vars := h45R 5 (by decide)
          have h47R : ∀ v ∈ ([4, 7] : List Nat), v ∈ r.vars :=
            h47.resolve_left (fun hL => hdisj 4 (hL 4 (by decide)) h4R)
          have h7R : 7 ∈ r.vars := h47R 7 (by decide)
          have h256R : ∀ v ∈ ([2, 5, 6] : List Nat), v ∈ r.vars :=
            h256.resolve_left (fun hL => hdisj 5 (hL 5 (by decide)) h5R)
          have h2R : 2 ∈ r.vars := h256R 2 (by decide)
          have h6R : 6 ∈ r.vars := h256R 6 (by decide)
          have h367R : ∀ v ∈ ([3, 6, 7] : List Nat), v ∈ r.vars :=
            h367.resolve_left (fun hL => hdisj 6 (hL 6 (by decide)) h6R)
          have h3R : 3 ∈ r.vars := h367R 3 (by decide)
          right; intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      rcases hAllL_or_R with hL | hR
      · cases hr : r.vars with
        | nil => have := MonRO.vars_nonempty r; rw [hr] at this; simp at this
        | cons x _ =>
          have hx : x ∈ ([2, 3, 4, 5, 6, 7] : List Nat) :=
            (hmemM x).mp (List.mem_append_right _ (by rw [hr]; exact List.mem_cons_self ..))
          exact hdisj x (hL x hx) (by rw [hr]; exact List.mem_cons_self ..)
      · cases hl : l.vars with
        | nil => have := MonRO.vars_nonempty l; rw [hl] at this; simp at this
        | cons x _ =>
          have hx : x ∈ ([2, 3, 4, 5, 6, 7] : List Nat) :=
            (hmemM x).mp (List.mem_append_left _ (by rw [hl]; exact List.mem_cons_self ..))
          exact hdisj x (by rw [hl]; exact List.mem_cons_self ..) (hR x hx)
    | or l r =>
      simp only [MonRO.vars, List.nodup_append] at hMnd
      have hdisj : ∀ v, v ∈ l.vars → v ∈ r.vars → False := fun v h1 h2 => hMnd.2.2 v h1 v h2 rfl
      have hco : ∀ a ∈ l.vars, ∀ b ∈ r.vars, ∃ c ∈ fK, a ∈ c ∧ b ∈ c := by
        intro a ha b hb
        rcases (MonRO.clauses_props l hMnd.1).2.2.1 a ha with ⟨c1, hc1, hac1⟩
        rcases (MonRO.clauses_props r hMnd.2.1).2.2.1 b hb with ⟨c2, hc2, hbc2⟩
        have hm : mergeClause c1 c2 ∈ (MonRO.or l r).clauses :=
          List.mem_flatMap.mpr ⟨c1, hc1, List.mem_map_of_mem hc2⟩
        exact ⟨mergeClause c1 c2, (hsame _).mpr hm,
               (mem_mergeClause_iff c1 c2 a).mpr (Or.inl hac1),
               (mem_mergeClause_iff c1 c2 b).mpr (Or.inr hbc2)⟩
      have hpart : ∀ v ∈ ([2, 3, 4, 5, 6, 7] : List Nat), v ∈ l.vars ∨ v ∈ r.vars := fun v hv =>
        List.mem_append.mp ((hmemM v).mpr hv)
      have hsame_of_nonco : ∀ a b, a ∈ ([2, 3, 4, 5, 6, 7] : List Nat) →
          b ∈ ([2, 3, 4, 5, 6, 7] : List Nat) →
          (¬ ∃ c ∈ fK, a ∈ c ∧ b ∈ c) →
          (a ∈ l.vars → b ∈ l.vars) ∧ (a ∈ r.vars → b ∈ r.vars) := by
        intro a b _ hb hnc
        constructor
        · intro haL
          rcases hpart b hb with hbL | hbR
          · exact hbL
          · exact (hnc (hco a haL b hbR)).elim
        · intro haR
          rcases hpart b hb with hbL | hbR
          · exact (hnc (by rcases hco b hbL a haR with ⟨c, hc, h1, h2⟩; exact ⟨c, hc, h2, h1⟩)).elim
          · exact hbR
      have hnc24 : ¬ ∃ c ∈ fK, 2 ∈ c ∧ 4 ∈ c := by intro ⟨c, hc, h1, h2⟩; simp [fK] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2
      have hnc46 : ¬ ∃ c ∈ fK, 4 ∈ c ∧ 6 ∈ c := by intro ⟨c, hc, h1, h2⟩; simp [fK] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2
      have hnc43 : ¬ ∃ c ∈ fK, 4 ∈ c ∧ 3 ∈ c := by intro ⟨c, hc, h1, h2⟩; simp [fK] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2
      have hnc35 : ¬ ∃ c ∈ fK, 3 ∈ c ∧ 5 ∈ c := by intro ⟨c, hc, h1, h2⟩; simp [fK] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2
      have hnc27 : ¬ ∃ c ∈ fK, 2 ∈ c ∧ 7 ∈ c := by intro ⟨c, hc, h1, h2⟩; simp [fK] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp at h1 h2
      have hAllL_or_R : (∀ v ∈ ([2, 3, 4, 5, 6, 7] : List Nat), v ∈ l.vars) ∨
                        (∀ v ∈ ([2, 3, 4, 5, 6, 7] : List Nat), v ∈ r.vars) := by
        rcases hpart 2 (by decide) with h2L | h2R
        · have h4L := (hsame_of_nonco 2 4 (by decide) (by decide) hnc24).1 h2L
          have h6L := (hsame_of_nonco 4 6 (by decide) (by decide) hnc46).1 h4L
          have h3L := (hsame_of_nonco 4 3 (by decide) (by decide) hnc43).1 h4L
          have h5L := (hsame_of_nonco 3 5 (by decide) (by decide) hnc35).1 h3L
          have h7L := (hsame_of_nonco 2 7 (by decide) (by decide) hnc27).1 h2L
          left; intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        · have h4R := (hsame_of_nonco 2 4 (by decide) (by decide) hnc24).2 h2R
          have h6R := (hsame_of_nonco 4 6 (by decide) (by decide) hnc46).2 h4R
          have h3R := (hsame_of_nonco 4 3 (by decide) (by decide) hnc43).2 h4R
          have h5R := (hsame_of_nonco 3 5 (by decide) (by decide) hnc35).2 h3R
          have h7R := (hsame_of_nonco 2 7 (by decide) (by decide) hnc27).2 h2R
          right; intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      rcases hAllL_or_R with hL | hR
      · cases hr : r.vars with
        | nil => have := MonRO.vars_nonempty r; rw [hr] at this; simp at this
        | cons x _ =>
          have hx : x ∈ ([2, 3, 4, 5, 6, 7] : List Nat) :=
            (hmemM x).mp (List.mem_append_right _ (by rw [hr]; exact List.mem_cons_self ..))
          exact hdisj x (hL x hx) (by rw [hr]; exact List.mem_cons_self ..)
      · cases hl : l.vars with
        | nil => have := MonRO.vars_nonempty l; rw [hl] at this; simp at this
        | cons x _ =>
          have hx : x ∈ ([2, 3, 4, 5, 6, 7] : List Nat) :=
            (hmemM x).mp (List.mem_append_left _ (by rw [hl]; exact List.mem_cons_self ..))
          exact hdisj x (by rw [hl]; exact List.mem_cons_self ..) (hR x hx)
  have hlb : FcLB (evalCNF fK) 6 := by
    have h := non_ro_rule (essVars_nodup fK) (fun x hx => (isNormCNF_dependsOn_iff hnorm x).mpr hx) hnot_ro
    rw [hess] at h; exact h
  apply fcLB_of_eq hlb
  intro env
  apply Bool.eq_iff_iff.mpr
  simp only [fK, evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
             Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, restrictFn]
  rw [protectedFn_cycleGraph_iff (by omega)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ v hv
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv_cases with rfl | rfl | rfl | rfl
    · rcases h2 with h | h
      · exact Or.inr (Or.inl (by simp [update, h]))
      · exact Or.inr (Or.inr (by simp [update, h]))
    · rcases h1 with h | h
      · exact Or.inr (Or.inr (by simp [update, h]))
      · exact Or.inr (Or.inl (by simp [update, h]))
    · rcases h3 with h | h | h
      · exact Or.inl (by simp [update, h])
      · exact Or.inr (Or.inr (by simp [update, h]))
      · exact Or.inr (Or.inl (by simp [update, h]))
    · rcases h4 with h | h | h
      · exact Or.inl (by simp [update, h])
      · exact Or.inr (Or.inr (by simp [update, h]))
      · exact Or.inr (Or.inl (by simp [update, h]))
  · intro h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    simp [update] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with a | b; exact Or.inr a; exact Or.inl b
    · exact h0
    · rcases h2 with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inr b)
      · exact Or.inr (Or.inl c)
    · rcases h3 with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inr b)
      · exact Or.inr (Or.inl c)

/-- Variable map from cyclic subpath `s .. m-1, 0` (with `e_0` restoring `x_0`) to `pathGraph (m - s + 1)`. -/
def cycleSubpathFullPhi (m s : Nat) (y : Nat) : Nat :=
  let L := m - s + 1
  if y < m then
    if s ≤ y then y - s else if y = 0 then L - 1 else 0
  else
    let j := y - m
    if j = 0 then L - 1 else L + (j - s)

theorem cycle_subpath_full_equiv {m s : Nat} (hm : 4 ≤ m) (hs1 : 2 ≤ s) (hs2 : s + 1 ≤ m)
    (env : Nat → Bool) :
    (∀ v < m, s ≤ v ∨ v = 0 →
      (if v = 0 then false else env (cycleSubpathFullPhi m s v)) = true ∨
      env (cycleSubpathFullPhi m s (m + v)) = true ∨
      (if (v + m - 1) % m = s - 1 then false else env (cycleSubpathFullPhi m s (m + (v + m - 1) % m))) = true) ↔
    protectedFn (pathGraph (m - s + 1)) env = true := by
  let L := m - s + 1
  let φ := cycleSubpathFullPhi m s
  change (∀ v < m, s ≤ v ∨ v = 0 →
      (if v = 0 then false else env (φ v)) = true ∨
      env (φ (m + v)) = true ∨
      (if (v + m - 1) % m = s - 1 then false else env (φ (m + (v + m - 1) % m))) = true) ↔
    protectedFn (pathGraph L) env = true
  rw [protectedFn_pathGraph_iff (by omega)]
  have hφ_v : ∀ v, s ≤ v → v < m → φ v = v - s := by
    intro v hv1 hv2; simp [φ, cycleSubpathFullPhi, hv1, hv2]
  have hφ_e0 : φ m = L - 1 := by
    simp [φ, cycleSubpathFullPhi, L]
  have hφ_ej : ∀ j, s ≤ j → j < m → φ (m + j) = L + (j - s) := by
    intro j hj1 hj2
    simp [φ, cycleSubpathFullPhi, L, show ¬ (m + j < m) by omega, show j ≠ 0 by omega]
  constructor
  · intro h v hv
    by_cases hvL : v = L - 1
    · subst hvL
      rcases h 0 (by omega) (Or.inr rfl) with h1 | h2 | h3
      · simp at h1
      · left; rw [Nat.add_zero, hφ_e0] at h2; exact h2
      · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hprev] at h3
        have hne : m - 1 ≠ s - 1 := by omega
        simp only [hne, ite_false] at h3
        rw [hφ_ej (m - 1) (by omega) (by omega)] at h3
        right; right
        refine ⟨by omega, ?_⟩
        have hidx : m - 1 - s = L - 1 - 1 := by omega
        rw [← hidx]; exact h3
    · have hv_lt : v < L - 1 := by omega
      have hvs_lt : v + s < m := by omega
      rcases h (v + s) hvs_lt (Or.inl (by omega)) with h1 | h2 | h3
      · have hne0 : v + s ≠ 0 := by omega
        simp only [hne0, ite_false, hφ_v (v + s) (by omega) hvs_lt, Nat.add_sub_cancel] at h1
        exact Or.inl h1
      · rw [hφ_ej (v + s) (by omega) hvs_lt, Nat.add_sub_cancel] at h2
        exact Or.inr (Or.inl ⟨hv_lt, h2⟩)
      · have hprev : (v + s + m - 1) % m = v + s - 1 := by
          have : v + s + m - 1 = m + (v + s - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hprev] at h3
        by_cases hv0 : v = 0
        · subst hv0; simp at h3
        · have hne : v + s - 1 ≠ s - 1 := by omega
          simp only [hne, ite_false, hφ_ej (v + s - 1) (by omega) (by omega)] at h3
          right; right
          refine ⟨by omega, ?_⟩
          have hidx : v + s - 1 - s = v - 1 := by omega
          rw [← hidx]; exact h3
  · intro h v hv hvs
    rcases hvs with hs_le | rfl
    · have hv' : v - s < L := by omega
      rcases h (v - s) hv' with hsw | ⟨hlt, he⟩ | ⟨hpos, he⟩
      · left; simp only [show v ≠ 0 by omega, ite_false, hφ_v v hs_le hv]; exact hsw
      · right; left; rw [hφ_ej v hs_le hv]; exact he
      · right; right
        have hprev : (v + m - 1) % m = v - 1 := by
          have : v + m - 1 = m + (v - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hne : v - 1 ≠ s - 1 := by omega
        simp only [hne, ite_false, hφ_ej (v - 1) (by omega) (by omega)]
        have hidx : v - 1 - s = v - s - 1 := by omega
        rw [hidx]; exact he
    · rcases h (L - 1) (by omega) with hsw | ⟨hlt, _⟩ | ⟨_, he⟩
      · right; left; rw [Nat.add_zero, hφ_e0]; exact hsw
      · omega
      · right; right
        have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hne : m - 1 ≠ s - 1 := by omega
        simp only [hne, ite_false, hφ_ej (m - 1) (by omega) (by omega)]
        have hidx : m - 1 - s = L - 1 - 1 := by omega
        rw [hidx]; exact he

/-- Variable map from cyclic subpath `s .. m-1, 0, 1` (`x_0 = x_1 = 0`, `e_1` restoring `x_1`)
    to `pathGraph (m - s + 2)` pinned at penultimate vertex `m - s` (= vertex `0`). -/
def cycleSubpathPinPhi (m s : Nat) (y : Nat) : Nat :=
  let L := m - s + 2
  if y < m then
    if s ≤ y then y - s else if y = 0 then L - 2 else L - 1
  else
    let j := y - m
    if j = 0 then L + (L - 2)
    else if j = 1 then L - 1
    else L + (j - s)

theorem cycle_subpath_pin_equiv {m s : Nat} (hm : 5 ≤ m) (hs1 : 3 ≤ s) (hs2 : s + 1 ≤ m)
    (env : Nat → Bool) :
    (∀ v < m, s ≤ v ∨ v = 0 ∨ v = 1 →
      (if v = 0 ∨ v = 1 then false else env (cycleSubpathPinPhi m s v)) = true ∨
      env (cycleSubpathPinPhi m s (m + v)) = true ∨
      (if (v + m - 1) % m = s - 1 then false else env (cycleSubpathPinPhi m s (m + (v + m - 1) % m))) = true) ↔
    restrictFn (protectedFn (pathGraph (m - s + 2))) (m - s + 2 - 2) false env = true := by
  let L := m - s + 2
  let φ := cycleSubpathPinPhi m s
  change (∀ v < m, s ≤ v ∨ v = 0 ∨ v = 1 →
      (if v = 0 ∨ v = 1 then false else env (φ v)) = true ∨
      env (φ (m + v)) = true ∨
      (if (v + m - 1) % m = s - 1 then false else env (φ (m + (v + m - 1) % m))) = true) ↔
    restrictFn (protectedFn (pathGraph L)) (L - 2) false env = true
  simp only [restrictFn]
  rw [protectedFn_pathGraph_iff (by omega)]
  have hφ_v : ∀ v, s ≤ v → v < m → φ v = v - s := by
    intro v hv1 hv2; simp [φ, cycleSubpathPinPhi, hv1, hv2]
  have hφ_e0 : φ m = L + (L - 2) := by
    simp [φ, cycleSubpathPinPhi, L]
  have hφ_e1 : φ (m + 1) = L - 1 := by
    simp [φ, cycleSubpathPinPhi, L, show ¬ (m + 1 < m) by omega]
  have hφ_ej : ∀ j, s ≤ j → j < m → φ (m + j) = L + (j - s) := by
    intro j hj1 hj2
    simp [φ, cycleSubpathPinPhi, L, show ¬ (m + j < m) by omega, show j ≠ 0 by omega, show j ≠ 1 by omega]
  constructor
  · intro h v hv
    by_cases hv1 : v = L - 1
    · subst hv1
      rcases h 1 (by omega) (Or.inr (Or.inr rfl)) with h1 | h2 | h3
      · simp at h1
      · left; rw [hφ_e1] at h2; simp [update, show L - 1 ≠ L - 2 by omega, h2]
      · have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hprev] at h3
        have hne : 0 ≠ s - 1 := by omega
        simp only [hne, ite_false] at h3
        rw [Nat.add_zero, hφ_e0] at h3
        right; right
        refine ⟨by omega, ?_⟩
        have hidx : L + (L - 1 - 1) = L + (L - 2) := by omega
        rw [hidx]; simp [update, h3]
    · by_cases hv0 : v = L - 2
      · subst hv0
        rcases h 0 (by omega) (Or.inr (Or.inl rfl)) with h1 | h2 | h3
        · simp at h1
        · rw [Nat.add_zero, hφ_e0] at h2
          right; left
          refine ⟨by omega, by simp [update, h2]⟩
        · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h3
          have hne : m - 1 ≠ s - 1 := by omega
          simp only [hne, ite_false] at h3
          rw [hφ_ej (m - 1) (by omega) (by omega)] at h3
          right; right
          refine ⟨by omega, ?_⟩
          have hidx : m - 1 - s = L - 2 - 1 := by omega
          rw [← hidx]; simp [update, show L + (m - 1 - s) ≠ L - 2 by omega, h3]
      · have hv_lt : v < L - 2 := by omega
        have hvs_lt : v + s < m := by omega
        rcases h (v + s) hvs_lt (Or.inl (by omega)) with h1 | h2 | h3
        · have hne01 : ¬ (v + s = 0 ∨ v + s = 1) := by omega
          simp only [hne01, ite_false, hφ_v (v + s) (by omega) hvs_lt, Nat.add_sub_cancel] at h1
          left; simp [update, hv0, h1]
        · rw [hφ_ej (v + s) (by omega) hvs_lt, Nat.add_sub_cancel] at h2
          right; left
          refine ⟨by omega, by simp [update, show L + v ≠ L - 2 by omega, h2]⟩
        · have hprev : (v + s + m - 1) % m = v + s - 1 := by
            have : v + s + m - 1 = m + (v + s - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h3
          by_cases hvz : v = 0
          · subst hvz; simp at h3
          · have hne : v + s - 1 ≠ s - 1 := by omega
            simp only [hne, ite_false, hφ_ej (v + s - 1) (by omega) (by omega)] at h3
            right; right
            refine ⟨by omega, ?_⟩
            have hidx : v + s - 1 - s = v - 1 := by omega
            rw [← hidx]; simp [update, show L + (v + s - 1 - s) ≠ L - 2 by omega, h3]
  · intro h v hv hvs
    rcases hvs with hs_le | rfl | rfl
    · have hv' : v - s < L := by omega
      have hne01 : ¬ (v = 0 ∨ v = 1) := by omega
      rcases h (v - s) hv' with hsw | ⟨hlt, he⟩ | ⟨hpos, he⟩
      · left; simp only [hne01, ite_false, hφ_v v hs_le hv]
        simp [update, show v - s ≠ L - 2 by omega] at hsw; exact hsw
      · right; left; rw [hφ_ej v hs_le hv]
        simp [update, show L + (v - s) ≠ L - 2 by omega] at he; exact he
      · right; right
        have hprev : (v + m - 1) % m = v - 1 := by
          have : v + m - 1 = m + (v - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hne : v - 1 ≠ s - 1 := by omega
        simp only [hne, ite_false, hφ_ej (v - 1) (by omega) (by omega)]
        simp [update, show L + (v - s - 1) ≠ L - 2 by omega] at he
        have hidx : v - 1 - s = v - s - 1 := by omega
        rw [hidx]; exact he
    · rcases h (L - 2) (by omega) with hsw | ⟨_, he⟩ | ⟨_, he⟩
      · simp [update] at hsw
      · right; left; rw [Nat.add_zero, hφ_e0]
        simp [update] at he; exact he
      · right; right
        have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hne : m - 1 ≠ s - 1 := by omega
        simp only [hne, ite_false, hφ_ej (m - 1) (by omega) (by omega)]
        simp [update, show L + (L - 2 - 1) ≠ L - 2 by omega] at he
        have hidx : m - 1 - s = L - 2 - 1 := by omega
        rw [hidx]; exact he
    · rcases h (L - 1) (by omega) with hsw | ⟨hlt, _⟩ | ⟨_, he⟩
      · right; left; rw [hφ_e1]
        simp [update, show L - 1 ≠ L - 2 by omega] at hsw; exact hsw
      · omega
      · right; right
        have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hprev]
        have hne : 0 ≠ s - 1 := by omega
        simp only [hne, ite_false, Nat.add_zero, hφ_e0]
        simp [update, show L + (L - 1 - 1) ≠ L - 2 by omega] at he
        have hidx : L - 1 - 1 = L - 2 := by omega
        rw [hidx] at he; exact he

/-- **Lemma 4A Claim 1:** For all `k ≥ 2`, `B(f_{C_{2k}^+}|_{x_0=0, x_1=0}) ≥ 5k - 4`. -/
theorem lemma_4A_claim1 (k : Nat) (hk : 2 ≤ k) :
    FcLB (restrictFn (restrictFn (protectedFn (cycleGraph (2 * k))) 0 false) 1 false) (5 * k - 4) := by
  by_cases hk2 : k = 2
  · subst hk2; exact lemma_4A_base_L2
  · have hk3 : 3 ≤ k := by omega
    let m := 2 * k
    have hm6 : 6 ≤ m := by omega
    have hm_ne : ∀ a < 5, ∀ b, m + b ≠ a := fun a ha b => by omega
    let L_k := restrictFn (restrictFn (protectedFn (cycleGraph m)) 0 false) 1 false
    -- `L_k` depends on `x_2 = 2` (at `e_1 = e_2 = false`, all other vars `= true`)
    have hdep_x2 : DependsOn L_k 2 := by
      let env : Nat → Bool := fun y => y != m + 1 && y != m + 2
      refine ⟨env, ?_⟩
      simp only [L_k, restrictFn]
      have hf : protectedFn (cycleGraph m) (update (update (update env 2 false) 1 false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update env 2 false) 1 false) 0 false)
        · rfl
        · exfalso
          have h2 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 2 (by omega)
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2] at h2
          rcases h2 with a | b | c
          · simp [update] at a
          · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                update_other _ (hm_ne 2 (by omega) 2)] at b
            simp [env] at b
          · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                update_other _ (hm_ne 2 (by omega) 1)] at c
            simp [env] at c
      have ht : protectedFn (cycleGraph m) (update (update (update env 2 true) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv
        by_cases hv0 : v = 0
        · subst hv0; right; left
          rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
              update_other _ (hm_ne 2 (by omega) 0)]
          simp [env]
        · by_cases hv1 : v = 1
          · subst hv1; right; right
            have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
            rw [hp1, update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)]
            simp [env]
          · by_cases hv2 : v = 2
            · subst hv2; left; simp [update]
            · left; simp [update, env, hv0, hv1, hv2, show v ≠ m + 1 by omega, show v ≠ m + 2 by omega]
      rw [hf, ht]; simp
    -- Branch 1 (`x_2 = true`): pin `e_2 = m + 2` to `false` → `pathGraph (m - 1)` pinned at `m - 3` (`≥ 5k - 5`)!
    have hbr1 : FcLB (restrictFn L_k 2 true) (5 * k - 5) := by
      have hdep_e2 : DependsOn (restrictFn L_k 2 true) (m + 2) := by
        let env : Nat → Bool := fun y => y != 3 && y != m + 3
        refine ⟨env, ?_⟩
        simp only [L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update env (m + 2) false) 2 true) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update env (m + 2) false) 2 true) 1 false) 0 false)
          · rfl
          · exfalso
            have h3 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 3 (by omega)
            have hp3 : (3 + m - 1) % m = 2 := by
              have : 3 + m - 1 = m + 2 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp3] at h3
            rcases h3 with a | b | c
            · rw [update_other _ (by omega : (3 : Nat) ≠ 0), update_other _ (by omega : (3 : Nat) ≠ 1),
                  update_other _ (by omega : (3 : Nat) ≠ 2), update_other _ (by omega : 3 ≠ m + 2)] at a
              simp [env] at a
            · rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                  update_other _ (hm_ne 2 (by omega) 3), update_other _ (by omega : m + 3 ≠ m + 2)] at b
              simp [env] at b
            · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                  update_other _ (hm_ne 2 (by omega) 2), update_same] at c
              cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update env (m + 2) true) 2 true) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [env, show m ≠ 3 by omega]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (by omega : m + 1 ≠ m + 2)]
              simp [env, show m ≠ 2 by omega]
            · by_cases hv2 : v = 2
              · subst hv2; left; simp [update]
              · by_cases hv3 : v = 3
                · subst hv3; right; right
                  have hp3 : (3 + m - 1) % m = 2 := by
                    have : 3 + m - 1 = m + 2 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp3, update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                      update_other _ (hm_ne 2 (by omega) 2), update_same]
                · left; simp [update, env, hv0, hv1, hv2, hv3, show v ≠ m + 2 by omega, show v ≠ m + 3 by omega]
        rw [hf, ht]; simp
      let L1 := m - 3 + 2
      let φ1 := cycleSubpathPinPhi m 3
      have heq1 : ∀ env : Nat → Bool,
          restrictFn (restrictFn L_k 2 true) (m + 2) false (fun y => env (φ1 y)) =
          restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false env := by
        intro env
        apply Bool.eq_iff_iff.mpr
        rw [← cycle_subpath_pin_equiv (m := m) (s := 3) (by omega) (by omega) (by omega) env]
        simp only [L_k, restrictFn]
        rw [protectedFn_cycleGraph_iff (by omega)]
        let base := update (update (update (update (fun y => env (φ1 y)) (m + 2) false) 2 true) 1 false) 0 false
        have hb_sw : ∀ v, 3 ≤ v → v < m → base v = env (φ1 v) := fun v hv1 hv2 => by
          dsimp only [base]
          rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
        have hb_ed : ∀ j, j ≠ 2 → base (m + j) = env (φ1 (m + j)) := fun j hj => by
          dsimp only [base]
          rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
              update_other _ (hm_ne 2 (by omega) j), update_other _ (by omega)]
        have hb_e2 : base (m + 2) = false := by
          dsimp only [base]
          rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
              update_other _ (hm_ne 2 (by omega) 2), update_same]
        change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
        constructor
        · intro h v hv hvs
          rcases h v hv with hsw | he1 | he2
          · left
            rcases hvs with h3 | rfl | rfl
            · rw [hb_sw v h3 hv] at hsw; simp [show ¬ (v = 0 ∨ v = 1) by omega]; exact hsw
            · simp [base, update] at hsw
            · simp [base, update] at hsw
          · right; left; rw [hb_ed v (by omega)] at he1; exact he1
          · right; right
            by_cases hp2 : (v + m - 1) % m = 2
            · rw [hp2, hb_e2] at he2; cases he2
            · rw [hb_ed _ hp2] at he2; simp [show (v + m - 1) % m ≠ 3 - 1 by omega]; exact he2
        · intro h v hv
          by_cases hv2 : v = 2
          · subst hv2; left; simp [base, update]
          · have hvs : 3 ≤ v ∨ v = 0 ∨ v = 1 := by omega
            rcases h v hv hvs with hsw | he1 | he2
            · left
              rcases hvs with h3 | rfl | rfl
              · simp [show ¬ (v = 0 ∨ v = 1) by omega] at hsw; rw [hb_sw v h3 hv]; exact hsw
              · simp at hsw
              · simp at hsw
            · right; left; rw [hb_ed v hv2]; exact he1
            · right; right
              by_cases hp2 : (v + m - 1) % m = 2
              · simp [hp2] at he2
              · simp [show (v + m - 1) % m ≠ 3 - 1 by omega] at he2
                rw [hb_ed _ hp2]; exact he2
      have hlb_p := pathGraph_pin_penultimate L1 (by omega)
      have hphi_p : (pathGraph (L1 - 2)).phi + 4 = 5 * k - 6 := by
        rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
      rw [hphi_p] at hlb_p
      have hnc_p : NonConst (restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : protectedFn (pathGraph L1) (update (fun _ => false) (L1 - 2) false) = false := by
          cases hc : protectedFn (pathGraph L1) (update (fun _ => false) (L1 - 2) false)
          · rfl
          · exfalso
            rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b⟩ | ⟨c, _⟩
            · simp [update] at a
            · simp [update] at b
            · omega
        have ht : protectedFn (pathGraph L1) (update (fun _ => true) (L1 - 2) false) = true := by
          apply (protectedFn_pathGraph_iff (by omega) _).mpr
          intro v hv
          by_cases h : v = L1 - 2
          · subst h; right; left; exact ⟨by omega, by simp [update]⟩
          · left; simp [update, h]
        rw [hf, ht]; simp
      have hres := pin1_add hdep_e2 (nonConst_of_var_equiv φ1 hnc_p heq1) (fcLB_of_var_equiv φ1 hlb_p heq1)
      exact fcLB_mono hres (by omega)
    -- Branch 2 (`x_2 = false`): pin `x_3 = true`, `e_3 = false`, then `SPLIT_2(e_2)` (`≥ 5k - 5`)!
    have hbr0 : FcLB (restrictFn L_k 2 false) (5 * k - 5) := by
      let L2 := restrictFn L_k 2 false
      have hdep_x3 : DependsOn L2 3 := by
        let env : Nat → Bool := fun y => y != m + 2 && y != m + 3
        refine ⟨env, ?_⟩
        simp only [L2, L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update env 3 false) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update env 3 false) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            have h3 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 3 (by omega)
            have hp3 : (3 + m - 1) % m = 2 := by
              have : 3 + m - 1 = m + 2 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp3] at h3
            rcases h3 with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                  update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3)] at b
              simp [env] at b
            · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                  update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2)] at c
              simp [env] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update env 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0)]
            simp [env]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1)]
              simp [env]
            · by_cases hv2 : v = 2
              · subst hv2; right; right
                have hp2 : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1)]
                simp [env]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, env, hv0, hv1, hv2, hv3, show v ≠ m + 2 by omega, show v ≠ m + 3 by omega]
        rw [hf, ht]; simp
      have hdep_e3 : DependsOn (restrictFn L2 3 true) (m + 3) := by
        let env : Nat → Bool := fun y => y != 4 && y != m + 4
        refine ⟨env, ?_⟩
        simp only [L2, L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update env (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update env (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            have h4 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 4 (by omega)
            have hp4 : (4 + m - 1) % m = 3 := by
              have : 4 + m - 1 = m + 3 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp4] at h4
            rcases h4 with a | b | c
            · rw [update_other _ (by omega : (4 : Nat) ≠ 0), update_other _ (by omega : (4 : Nat) ≠ 1),
                  update_other _ (by omega : (4 : Nat) ≠ 2), update_other _ (by omega : (4 : Nat) ≠ 3),
                  update_other _ (by omega : 4 ≠ m + 3)] at a
              simp [env] at a
            · rw [update_other _ (hm_ne 0 (by omega) 4), update_other _ (hm_ne 1 (by omega) 4),
                  update_other _ (hm_ne 2 (by omega) 4), update_other _ (hm_ne 3 (by omega) 4),
                  update_other _ (by omega : m + 4 ≠ m + 3)] at b
              simp [env] at b
            · rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                  update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same] at c
              cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update env (m + 3) true) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3)]
            simp [env, show m ≠ 4 by omega]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3)]
              simp [env, show m ≠ 3 by omega]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3)]
                simp [env, show m ≠ 2 by omega]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · by_cases hv4 : v = 4
                  · subst hv4; right; right
                    have hp4 : (4 + m - 1) % m = 3 := by
                      have : 4 + m - 1 = m + 3 := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hp4, update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                        update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same]
                  · left; simp [update, env, hv0, hv1, hv2, hv3, hv4, show v ≠ m + 3 by omega, show v ≠ m + 4 by omega]
        rw [hf, ht]; simp
      let Mk := restrictFn (restrictFn L2 3 true) (m + 3) false
      -- `Mk` depends on `e_2 = m + 2`!
      have hdep_e2 : DependsOn Mk (m + 2) := by
        let env : Nat → Bool := fun y => y != m + 1
        refine ⟨env, ?_⟩
        simp only [Mk, L2, L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update (update env (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update (update env (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            have h2 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 2 (by omega)
            have hp2 : (2 + m - 1) % m = 1 := by
              have : 2 + m - 1 = m + 1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp2] at h2
            rcases h2 with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                  update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                  update_other _ (by omega : m + 2 ≠ m + 3), update_same] at b
              cases b
            · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)] at c
              simp [env] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update env (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [env]
          · by_cases hv1 : v = 1
            · subst hv1; right; right
              have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
              rw [hp1, update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
              simp [env]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, env, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
        rw [hf, ht]; simp
      -- Sub-branch `e_2 = false`: pin `e_1 = true` → `pathGraph (m - 3)` (`≥ 5k - 9`)!
      have hMk0 : FcLB (restrictFn Mk (m + 2) false) (5 * k - 9) := by
        have hdep_e1 : DependsOn (restrictFn Mk (m + 2) false) (m + 1) := by
          refine ⟨fun _ => true, ?_⟩
          simp only [Mk, L2, L_k, restrictFn]
          have hf : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (update (fun _ => true) (m + 1) false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
            cases hc : protectedFn (cycleGraph m)
                (update (update (update (update (update (update (update (fun _ => true) (m + 1) false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
            · rfl
            · exfalso
              have h2 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 2 (by omega)
              have hp2 : (2 + m - 1) % m = 1 := by
                have : 2 + m - 1 = m + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hp2] at h2
              rcases h2 with a | b | c
              · simp [update] at a
              · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same] at b
                cases b
              · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2),
                    update_same] at c
                cases c
          have ht : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (update (fun _ => true) (m + 1) true) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
            apply (protectedFn_cycleGraph_iff (by omega) _).mpr
            intro v hv
            by_cases hv0 : v = 0
            · subst hv0; right; left
              rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2),
                  update_other _ (by omega : m + 0 ≠ m + 1)]
            · by_cases hv1 : v = 1
              · subst hv1; right; left
                rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2),
                    update_same]
              · by_cases hv2 : v = 2
                · subst hv2; right; right
                  have hp2 : (2 + m - 1) % m = 1 := by
                    have : 2 + m - 1 = m + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                      update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                      update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2),
                      update_same]
                · by_cases hv3 : v = 3
                  · subst hv3; left; simp [update]
                  · left; simp [update, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
          rw [hf, ht]; simp
        let L0 := m - 4 + 1
        let φ0 := cycleSubpathFullPhi m 4
        have heq0 : ∀ env : Nat → Bool,
            restrictFn (restrictFn Mk (m + 2) false) (m + 1) true (fun y => env (φ0 y)) =
            protectedFn (pathGraph L0) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          rw [← cycle_subpath_full_equiv (m := m) (s := 4) (by omega) (by omega) (by omega) env]
          simp only [Mk, L2, L_k, restrictFn]
          rw [protectedFn_cycleGraph_iff (by omega)]
          let base := update (update (update (update (update (update (update (fun y => env (φ0 y))
            (m + 1) true) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false
          have hb_sw : ∀ v, 4 ≤ v → v < m → base v = env (φ0 v) := fun v hv1 hv2 => by
            dsimp only [base]
            rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega)]
          have hb_ed : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 3 → base (m + j) = env (φ0 (m + j)) := fun j h1 h2 h3 => by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
                update_other _ (hm_ne 2 (by omega) j), update_other _ (hm_ne 3 (by omega) j),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
          have hb_e1 : base (m + 1) = true := by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                update_other _ (by omega), update_other _ (by omega), update_same]
          have hb_e3 : base (m + 3) = false := by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same]
          change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
          constructor
          · intro h v hv hvs
            rcases h v hv with hsw | he1 | he2
            · left
              rcases hvs with h4 | rfl
              · rw [hb_sw v h4 hv] at hsw; simp [show v ≠ 0 by omega]; exact hsw
              · simp [base, update] at hsw
            · right; left; rw [hb_ed v (by omega) (by omega) (by omega)] at he1; exact he1
            · right; right
              by_cases hp3 : (v + m - 1) % m = 3
              · rw [hp3, hb_e3] at he2; cases he2
              · have hp_ne12 : (v + m - 1) % m ≠ 1 ∧ (v + m - 1) % m ≠ 2 := by
                  rcases hvs with h4 | rfl
                  · have hprev : (v + m - 1) % m = v - 1 := by
                      have : v + m - 1 = m + (v - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hprev]; omega
                  · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                    rw [hprev]; omega
                rw [hb_ed _ hp_ne12.1 hp_ne12.2 hp3] at he2
                simp [show (v + m - 1) % m ≠ 4 - 1 by omega]; exact he2
          · intro h v hv
            by_cases hv3 : v = 3
            · subst hv3; left; simp [base, update]
            · by_cases hv1 : v = 1
              · subst hv1; right; left; exact hb_e1
              · by_cases hv2 : v = 2
                · subst hv2; right; right
                  have hp2 : (2 + m - 1) % m = 1 := by
                    have : 2 + m - 1 = m + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp2]; exact hb_e1
                · have hvs : 4 ≤ v ∨ v = 0 := by omega
                  rcases h v hv hvs with hsw | he1 | he2
                  · left
                    rcases hvs with h4 | rfl
                    · simp [show v ≠ 0 by omega] at hsw; rw [hb_sw v h4 hv]; exact hsw
                    · simp at hsw
                  · right; left; rw [hb_ed v hv1 hv2 hv3]; exact he1
                  · right; right
                    by_cases hp3 : (v + m - 1) % m = 3
                    · simp [hp3] at he2
                    · have hp_ne12 : (v + m - 1) % m ≠ 1 ∧ (v + m - 1) % m ≠ 2 := by
                        rcases hvs with h4 | rfl
                        · have hprev : (v + m - 1) % m = v - 1 := by
                            have : v + m - 1 = m + (v - 1) := by omega
                            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                          rw [hprev]; omega
                        · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                          rw [hprev]; omega
                      simp [show (v + m - 1) % m ≠ 4 - 1 by omega] at he2
                      rw [hb_ed _ hp_ne12.1 hp_ne12.2 hp3]; exact he2
        have hlb0 := (pathGraph_exact L0 (by omega)).1
        have hphi0 : (pathGraph L0).phi = 5 * k - 10 := by rw [pathGraph_phi (by omega)]; dsimp only [L0, m]; omega
        rw [hphi0] at hlb0
        have hres := pin1_add hdep_e1
          (nonConst_of_var_equiv φ0 (protectedFn_nonConst (by rw [pathGraph_n]; omega)) heq0)
          (fcLB_of_var_equiv φ0 hlb0 heq0)
        exact fcLB_mono hres (by omega)
      -- Sub-branch `e_2 = true`: `pathGraph (m - 2)` pinned at `m - 4` (`≥ 5k - 9`)!
      have hMk1 : FcLB (restrictFn Mk (m + 2) true) (5 * k - 9) := by
        let L1 := m - 4 + 2
        let φ1 := cycleSubpathPinPhi m 4
        have heq1 : ∀ env : Nat → Bool,
            restrictFn Mk (m + 2) true (fun y => env (φ1 y)) =
            restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          rw [← cycle_subpath_pin_equiv (m := m) (s := 4) (by omega) (by omega) (by omega) env]
          simp only [Mk, L2, L_k, restrictFn]
          rw [protectedFn_cycleGraph_iff (by omega)]
          let base := update (update (update (update (update (update (fun y => env (φ1 y))
            (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false
          have hb_sw : ∀ v, 4 ≤ v → v < m → base v = env (φ1 v) := fun v hv1 hv2 => by
            dsimp only [base]
            rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
          have hb_ed : ∀ j, j ≠ 2 → j ≠ 3 → base (m + j) = env (φ1 (m + j)) := fun j h2 h3 => by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
                update_other _ (hm_ne 2 (by omega) j), update_other _ (hm_ne 3 (by omega) j),
                update_other _ (by omega), update_other _ (by omega)]
          have hb_e2 : base (m + 2) = true := by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                update_other _ (by omega), update_same]
          have hb_e3 : base (m + 3) = false := by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same]
          change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
          constructor
          · intro h v hv hvs
            rcases h v hv with hsw | he1 | he2
            · left
              rcases hvs with h4 | rfl | rfl
              · rw [hb_sw v h4 hv] at hsw; simp [show ¬ (v = 0 ∨ v = 1) by omega]; exact hsw
              · simp [base, update] at hsw
              · simp [base, update] at hsw
            · right; left; rw [hb_ed v (by omega) (by omega)] at he1; exact he1
            · right; right
              by_cases hp3 : (v + m - 1) % m = 3
              · rw [hp3, hb_e3] at he2; cases he2
              · have hp_ne2 : (v + m - 1) % m ≠ 2 := by
                  rcases hvs with h4 | rfl | rfl
                  · have hprev : (v + m - 1) % m = v - 1 := by
                      have : v + m - 1 = m + (v - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hprev]; omega
                  · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                    rw [hprev]; omega
                  · have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
                    rw [hprev]; omega
                rw [hb_ed _ hp_ne2 hp3] at he2
                simp [show (v + m - 1) % m ≠ 4 - 1 by omega]; exact he2
          · intro h v hv
            by_cases hv3 : v = 3
            · subst hv3; left; simp [base, update]
            · by_cases hv2 : v = 2
              · subst hv2; right; left; exact hb_e2
              · have hvs : 4 ≤ v ∨ v = 0 ∨ v = 1 := by omega
                rcases h v hv hvs with hsw | he1 | he2
                · left
                  rcases hvs with h4 | rfl | rfl
                  · simp [show ¬ (v = 0 ∨ v = 1) by omega] at hsw; rw [hb_sw v h4 hv]; exact hsw
                  · simp at hsw
                  · simp at hsw
                · right; left; rw [hb_ed v hv2 hv3]; exact he1
                · right; right
                  by_cases hp3 : (v + m - 1) % m = 3
                  · simp [hp3] at he2
                  · have hp_ne2 : (v + m - 1) % m ≠ 2 := by
                      rcases hvs with h4 | rfl | rfl
                      · have hprev : (v + m - 1) % m = v - 1 := by
                          have : v + m - 1 = m + (v - 1) := by omega
                          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                        rw [hprev]; omega
                      · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                        rw [hprev]; omega
                      · have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
                        rw [hprev]; omega
                    simp [show (v + m - 1) % m ≠ 4 - 1 by omega] at he2
                    rw [hb_ed _ hp_ne2 hp3]; exact he2
        have hlb1 := pathGraph_pin_penultimate L1 (by omega)
        have hphi1 : (pathGraph (L1 - 2)).phi + 4 = 5 * k - 9 := by
          rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
        rw [hphi1] at hlb1
        exact fcLB_of_var_equiv φ1 hlb1 heq1
      have hnc_Mk0 : NonConst (restrictFn Mk (m + 2) false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [Mk, L2, L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (fun _ => false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (fun _ => false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)] at b
              cases b
            · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                  update_other _ (hm_ne 2 (by omega) _), update_other _ (hm_ne 3 (by omega) _),
                  update_other _ (by omega : m + (m - 1) ≠ m + 3), update_other _ (by omega : m + (m - 1) ≠ m + 2)] at c
              cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (fun _ => true) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
            · by_cases hv2 : v = 2
              · subst hv2; right; right
                have hp2 : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega]
        rw [hf, ht]; simp
      have hnc_Mk1 : NonConst (restrictFn Mk (m + 2) true) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [Mk, L2, L_k, restrictFn]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (fun _ => false) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (fun _ => false) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)] at b
              cases b
            · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                  update_other _ (hm_ne 2 (by omega) _), update_other _ (hm_ne 3 (by omega) _),
                  update_other _ (by omega : m + (m - 1) ≠ m + 3), update_other _ (by omega : m + (m - 1) ≠ m + 2)] at c
              cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (fun _ => true) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega]
        rw [hf, ht]; simp
      have hlb_Mk : FcLB Mk (5 * k - 7) :=
        fcLB_mono (split2_add hdep_e2 hnc_Mk0 hnc_Mk1 hMk0 hMk1) (by omega)
      have hres := pin1_add hdep_x3 (dependsOn_nonConst hdep_e3)
        (pin1_add hdep_e3 (dependsOn_nonConst hdep_e2) hlb_Mk)
      exact fcLB_mono hres (by omega)
    have hnc0 : NonConst (restrictFn L_k 2 false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [L_k, restrictFn]
      have hf : protectedFn (cycleGraph m) (update (update (update (fun _ => false) 2 false) 1 false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update (fun _ => false) 2 false) 1 false) 0 false)
        · rfl
        · exfalso
          rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
          · simp [update] at a
          · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)] at b; cases b
          · rw [update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                update_other _ (hm_ne 2 (by omega) _)] at c; cases c
      have ht : protectedFn (cycleGraph m) (update (update (update (fun _ => true) 2 false) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v _; right; left
        rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v),
            update_other _ (hm_ne 2 (by omega) v)]
      rw [hf, ht]; simp
    have hnc1 : NonConst (restrictFn L_k 2 true) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [L_k, restrictFn]
      have hf : protectedFn (cycleGraph m) (update (update (update (fun _ => false) 2 true) 1 false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update (fun _ => false) 2 true) 1 false) 0 false)
        · rfl
        · exfalso
          rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
          · simp [update] at a
          · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)] at b; cases b
          · rw [update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                update_other _ (hm_ne 2 (by omega) _)] at c; cases c
      have ht : protectedFn (cycleGraph m) (update (update (update (fun _ => true) 2 true) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v _; right; left
        rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v),
            update_other _ (hm_ne 2 (by omega) v)]
      rw [hf, ht]; simp
    exact fcLB_mono (split2_add hdep_x2 hnc0 hnc1 hbr0 hbr1) (by omega)

/-- **Lemma 4A (Even-Cycle Corner-Pin Bound, All `k ≥ 2`):**
    `B(f_{C_{2k}^+}|_{x_0 = 0}) ≥ 5k - 2 = Φ(C_{2k}) - 1`. -/
theorem lemma_4A_even_cycle_pin (k : Nat) (hk : 2 ≤ k) :
    FcLB (restrictFn (protectedFn (cycleGraph (2 * k))) 0 false) (5 * k - 2) := by
  let m := 2 * k
  have hm4 : 4 ≤ m := by omega
  have hm_ne : ∀ a < 3, ∀ b, m + b ≠ a := fun a ha b => by omega
  let F0 := restrictFn (protectedFn (cycleGraph m)) 0 false
  -- `F0` depends on `x_1 = 1` (at `e_0 = e_1 = false`, all other vars `= true`)
  have hdep_x1 : DependsOn F0 1 := by
    let env : Nat → Bool := fun y => y != m && y != m + 1
    refine ⟨env, ?_⟩
    simp only [F0, restrictFn]
    have hf : protectedFn (cycleGraph m) (update (update env 1 false) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (update env 1 false) 0 false)
      · rfl
      · exfalso
        have h1 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 1 (by omega)
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1] at h1
        rcases h1 with a | b | c
        · simp [update] at a
        · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1)] at b
          simp [env] at b
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at c
          simp [env] at c
    have ht : protectedFn (cycleGraph m) (update (update env 1 true) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; right; right
        have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)]
        simp [env, show m - 1 ≠ 0 by omega, show m ≠ 2 by omega]
      · by_cases hv1 : v = 1
        · subst hv1; left; simp [update]
        · left; simp [update, env, hv0, hv1, show v ≠ m by omega, show v ≠ m + 1 by omega]
    rw [hf, ht]; simp
  -- Branch `x_1 = true`: pin `e_1 = m + 1` to `false` → `pathGraph (m - 1)` (`≥ 5k - 4`)!
  have hbr1 : FcLB (restrictFn F0 1 true) (5 * k - 4) := by
    have hdep_e1 : DependsOn (restrictFn F0 1 true) (m + 1) := by
      let env : Nat → Bool := fun y => y != 2 && y != m + 2
      refine ⟨env, ?_⟩
      simp only [F0, restrictFn]
      have hf : protectedFn (cycleGraph m) (update (update (update env (m + 1) false) 1 true) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update env (m + 1) false) 1 true) 0 false)
        · rfl
        · exfalso
          have h2 := (protectedFn_cycleGraph_iff (by omega) _).mp hc 2 (by omega)
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2] at h2
          rcases h2 with a | b | c
          · rw [update_other _ (by omega : (2 : Nat) ≠ 0), update_other _ (by omega : (2 : Nat) ≠ 1),
                update_other _ (by omega : 2 ≠ m + 1)] at a
            simp [env] at a
          · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                update_other _ (by omega : m + 2 ≠ m + 1)] at b
            simp [env] at b
          · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same] at c
            cases c
      have ht : protectedFn (cycleGraph m) (update (update (update env (m + 1) true) 1 true) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv
        by_cases hv0 : v = 0
        · subst hv0; right; left
          rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
              update_other _ (by omega : m + 0 ≠ m + 1)]
          simp [env, show m ≠ 2 by omega]
        · by_cases hv1 : v = 1
          · subst hv1; left; simp [update]
          · by_cases hv2 : v = 2
            · subst hv2; right; right
              have hp2 : (2 + m - 1) % m = 1 := by
                have : 2 + m - 1 = m + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same]
            · left; simp [update, env, hv0, hv1, hv2, show v ≠ m + 1 by omega, show v ≠ m + 2 by omega]
      rw [hf, ht]; simp
    let L1 := m - 2 + 1
    let φ1 := cycleSubpathFullPhi m 2
    have heq1 : ∀ env : Nat → Bool,
        restrictFn (restrictFn F0 1 true) (m + 1) false (fun y => env (φ1 y)) =
        protectedFn (pathGraph L1) env := by
      intro env
      apply Bool.eq_iff_iff.mpr
      rw [← cycle_subpath_full_equiv (m := m) (s := 2) (by omega) (by omega) (by omega) env]
      simp only [F0, restrictFn]
      rw [protectedFn_cycleGraph_iff (by omega)]
      let base := update (update (update (fun y => env (φ1 y)) (m + 1) false) 1 true) 0 false
      have hb_sw : ∀ v, 2 ≤ v → v < m → base v = env (φ1 v) := fun v hv1 hv2 => by
        dsimp only [base]
        rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
      have hb_ed : ∀ j, j ≠ 1 → base (m + j) = env (φ1 (m + j)) := fun j h1 => by
        dsimp only [base]
        rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j), update_other _ (by omega)]
      have hb_e1 : base (m + 1) = false := by
        dsimp only [base]
        rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same]
      change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
      constructor
      · intro h v hv hvs
        rcases h v hv with hsw | he1 | he2
        · left
          rcases hvs with h2 | rfl
          · rw [hb_sw v h2 hv] at hsw; simp [show v ≠ 0 by omega]; exact hsw
          · simp [base, update] at hsw
        · right; left; rw [hb_ed v (by omega)] at he1; exact he1
        · right; right
          by_cases hp1 : (v + m - 1) % m = 1
          · rw [hp1, hb_e1] at he2; cases he2
          · rw [hb_ed _ hp1] at he2; simp [show (v + m - 1) % m ≠ 2 - 1 by omega]; exact he2
      · intro h v hv
        by_cases hv1 : v = 1
        · subst hv1; left; simp [base, update]
        · have hvs : 2 ≤ v ∨ v = 0 := by omega
          rcases h v hv hvs with hsw | he1 | he2
          · left
            rcases hvs with h2 | rfl
            · simp [show v ≠ 0 by omega] at hsw; rw [hb_sw v h2 hv]; exact hsw
            · simp at hsw
          · right; left; rw [hb_ed v hv1]; exact he1
          · right; right
            by_cases hp1 : (v + m - 1) % m = 1
            · simp [hp1] at he2
            · simp [show (v + m - 1) % m ≠ 2 - 1 by omega] at he2
              rw [hb_ed _ hp1]; exact he2
    have hlb1 := (pathGraph_exact L1 (by omega)).1
    have hphi1 : (pathGraph L1).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
    rw [hphi1] at hlb1
    have hres := pin1_add hdep_e1
      (nonConst_of_var_equiv φ1 (protectedFn_nonConst (by rw [pathGraph_n]; omega)) heq1)
      (fcLB_of_var_equiv φ1 hlb1 heq1)
    exact fcLB_mono hres (by omega)
  have hnc0 : NonConst (restrictFn F0 1 false) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [F0, restrictFn]
    have hf : protectedFn (cycleGraph m) (update (update (fun _ => false) 1 false) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (update (fun _ => false) 1 false) 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at b; cases b
        · rw [update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)] at c; cases c
    have ht : protectedFn (cycleGraph m) (update (update (fun _ => true) 1 false) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v _; right; left
      rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v)]
    rw [hf, ht]; simp
  have hnc1 : NonConst (restrictFn F0 1 true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [F0, restrictFn]
    have hf : protectedFn (cycleGraph m) (update (update (fun _ => false) 1 true) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (update (fun _ => false) 1 true) 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at b; cases b
        · rw [update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)] at c; cases c
    have ht : protectedFn (cycleGraph m) (update (update (fun _ => true) 1 true) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v _; right; left
      rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v)]
    rw [hf, ht]; simp
  exact fcLB_mono (split2_add hdep_x1 hnc0 hnc1 (lemma_4A_claim1 k hk) hbr1) (by omega)

/-! ## Section 3: Shared Circuit Algebra Helpers & Lemma 4B (`5k + 1` Even-Cycle Pendant) -/

theorem countTrue_ge_of_list {P : Nat → Bool} {n : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n) (hP : ∀ x ∈ xs, P x = true) :
    xs.length ≤ countTrue P n := by
  have h1 := countTrue_mem_nodup xs n hnd hlt
  have h2 : countTrue (fun i => xs.contains i) n ≤ countTrue P n := by
    apply countTrue_mono
    intro i _ hi
    exact hP i (List.contains_iff_mem.mp hi)
  omega

theorem mem_of_countTrue_eq_list {P : Nat → Bool} {n : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n) (hP : ∀ x ∈ xs, P x = true)
    (hcap : countTrue P n ≤ xs.length) {k : Nat} (hk : k < n) (hPk : P k = true) :
    k ∈ xs := by
  apply Classical.byContradiction
  intro hnot
  have hnd' : (k :: xs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hlt' : ∀ x ∈ k :: xs, x < n := fun x hx => by
    rw [List.mem_cons] at hx; rcases hx with rfl | h; exact hk; exact hlt x h
  have hP' : ∀ x ∈ k :: xs, P x = true := fun x hx => by
    rw [List.mem_cons] at hx; rcases hx with rfl | h; exact hPk; exact hP x h
  have hge := countTrue_ge_of_list hnd' hlt' hP'
  simp only [List.length_cons] at hge
  omega

def Gate.otherLit {α : Type} [DecidableEq α] (g : Gate α) (w : Wire α) : Lit α :=
  if g.lhs.wire = w then g.rhs else g.lhs

theorem Gate.otherLit_lt {α : Type} [DecidableEq α] {g : Gate α} {i : Nat}
    (h : g.lt i) (w : Wire α) : (g.otherLit w).wire.lt i := by
  unfold Gate.otherLit; split
  · exact h.2
  · exact h.1

theorem Gate.otherLit_wire_ne {α : Type} [DecidableEq α] {g : Gate α} {w : Wire α}
    (hdis : g.lhs.wire ≠ g.rhs.wire) (_huse : g.usesWire w) :
    (g.otherLit w).wire ≠ w := by
  unfold Gate.otherLit; split
  · next hl => intro hr; exact hdis (hl.trans hr.symm)
  · next hl => exact hl

theorem Gate.otherLit_wire_eq {α : Type} [DecidableEq α] {g : Gate α} {w1 w2 : Wire α}
    (huse1 : g.usesWire w1) (huse2 : g.usesWire w2) (hne : w1 ≠ w2) :
    (g.otherLit w1).wire = w2 := by
  unfold Gate.otherLit; split
  · next hl =>
    rcases huse2 with h | h
    · exact (hne (hl.symm.trans h)).elim
    · exact h
  · next hl =>
    rcases huse1 with h | h
    · exact (hl h).elim
    · rcases huse2 with h2 | h2
      · exact h2
      · exact (hne (h.symm.trans h2)).elim

theorem evalGate_of_ctrl_false {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x))
    (hctrl : (C.gate i).ctrlOfWire (.var x) = false) (env : α → Bool) :
    C.evalGate env i =
      xor (env x && C.evalLit env (((C.gate i).otherLit (.var x)).flip (C.gate i).op.ctrlVal))
          (C.gate i).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hi, Circuit.evalLit_flip]
  by_cases hl : (C.gate i).lhs.wire = .var x
  · have hoth : (C.gate i).otherLit (.var x) = (C.gate i).rhs := by simp [Gate.otherLit, hl]
    have hct : ctrlOfLit (C.gate i).op (C.gate i).lhs = false := by
      simp [Gate.ctrlOfWire, hl] at hctrl; exact hctrl
    rw [hoth]
    simp only [Circuit.evalLit, hl, Circuit.evalWire]
    unfold ctrlOfLit at hct
    cases hop : (C.gate i).op <;>
      cases hln : (C.gate i).lhs.neg <;>
      cases env x <;> cases (xor (C.evalWire env (C.gate i).rhs.wire) (C.gate i).rhs.neg) <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]
  · have hr : (C.gate i).rhs.wire = .var x := huse.resolve_left hl
    have hoth : (C.gate i).otherLit (.var x) = (C.gate i).lhs := by simp [Gate.otherLit, hl]
    have hct : ctrlOfLit (C.gate i).op (C.gate i).rhs = false := by
      simp [Gate.ctrlOfWire, hl] at hctrl; exact hctrl
    rw [hoth]
    simp only [Circuit.evalLit, hr, Circuit.evalWire]
    unfold ctrlOfLit at hct
    cases hop : (C.gate i).op <;>
      cases hrn : (C.gate i).rhs.neg <;>
      cases env x <;> cases (xor (C.evalWire env (C.gate i).lhs.wire) (C.gate i).lhs.neg) <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]

theorem evalGate_of_ctrl_true {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.size) {x : α}
    (huse : (C.gate i).usesWire (.var x))
    (hctrl : (C.gate i).ctrlOfWire (.var x) = true) (env : α → Bool) :
    C.evalGate env i =
      xor (env x || C.evalLit env (((C.gate i).otherLit (.var x)).flip (!(C.gate i).op.ctrlVal)))
          (!(C.gate i).op.ctrlVal) := by
  rw [Circuit.evalGate_eq hwf env hi, Circuit.evalLit_flip]
  by_cases hl : (C.gate i).lhs.wire = .var x
  · have hoth : (C.gate i).otherLit (.var x) = (C.gate i).rhs := by simp [Gate.otherLit, hl]
    have hct : ctrlOfLit (C.gate i).op (C.gate i).lhs = true := by
      simp [Gate.ctrlOfWire, hl] at hctrl; exact hctrl
    rw [hoth]
    simp only [Circuit.evalLit, hl, Circuit.evalWire]
    unfold ctrlOfLit at hct
    cases hop : (C.gate i).op <;>
      cases hln : (C.gate i).lhs.neg <;>
      cases env x <;> cases (xor (C.evalWire env (C.gate i).rhs.wire) (C.gate i).rhs.neg) <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]
  · have hr : (C.gate i).rhs.wire = .var x := huse.resolve_left hl
    have hoth : (C.gate i).otherLit (.var x) = (C.gate i).lhs := by simp [Gate.otherLit, hl]
    have hct : ctrlOfLit (C.gate i).op (C.gate i).rhs = true := by
      simp [Gate.ctrlOfWire, hl] at hctrl; exact hctrl
    rw [hoth]
    simp only [Circuit.evalLit, hr, Circuit.evalWire]
    unfold ctrlOfLit at hct
    cases hop : (C.gate i).op <;>
      cases hrn : (C.gate i).rhs.neg <;>
      cases env x <;> cases (xor (C.evalWire env (C.gate i).lhs.wire) (C.gate i).lhs.neg) <;>
      simp_all [GateOp.ctrlVal, GateOp.eval]

theorem evalGate_eq_below_of_no_var {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {bound : Nat} (hno : ∀ j < bound, j < C.size → ¬ (C.gate j).usesWire (.var x))
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    (i : Nat) (hib : i < bound) (hi : i < C.size) :
    C.evalGate e1 i = C.evalGate e2 i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
    have ⟨hl, hr⟩ := hwf.1 i hi
    have hnu := hno i hib hi
    have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var x → C.evalLit e1 l = C.evalLit e2 l := by
      intro l hlt hne
      cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var y =>
        have hyx : y ≠ x := fun h => hne (by rw [hw, h])
        simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
      | gate j =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hib) (Nat.lt_trans hlt hi)]
    rw [hL _ hl (fun h => hnu (Or.inl h)), hL _ hr (fun h => hnu (Or.inr h))]

theorem evalLit_eq_below_of_no_var {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {bound : Nat} (hb : bound ≤ C.size)
    (hno : ∀ j < bound, j < C.size → ¬ (C.gate j).usesWire (.var x))
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    {l : Lit α} (hlt : l.wire.lt bound) (hne : l.wire ≠ .var x) :
    C.evalLit e1 l = C.evalLit e2 l := by
  cases hw : l.wire with
  | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
  | var y =>
    have hyx : y ≠ x := fun h => hne (by rw [hw, h])
    simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
  | gate j =>
    rw [hw] at hlt
    simp only [Circuit.evalLit, Circuit.evalWire, hw]
    rw [evalGate_eq_below_of_no_var hwf hno hagree j hlt (Nat.lt_of_lt_of_le hlt hb)]

theorem evalGate_eq_of_unique_var_agree {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {g : Nat} (honly : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    (hg_eq : C.evalGate e1 g = C.evalGate e2 g)
    (i : Nat) (hi : i < C.size) :
    C.evalGate e1 i = C.evalGate e2 i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hig : i = g
    · subst i; exact hg_eq
    · rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have hnu : ¬ (C.gate i).usesWire (.var x) := fun hu => hig (honly i hi hu)
      have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var x → C.evalLit e1 l = C.evalLit e2 l := by
        intro l hlt hne
        cases hw : l.wire with
        | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
        | var y =>
          have hyx : y ≠ x := fun h => hne (by rw [hw, h])
          simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
        | gate j =>
          rw [hw] at hlt
          simp only [Circuit.evalLit, Circuit.evalWire, hw]
          rw [ih j hlt (Nat.lt_trans hlt hi)]
      rw [hL _ hl (fun h => hnu (Or.inl h)), hL _ hr (fun h => hnu (Or.inr h))]

theorem evalLit_eq_of_unique_var_agree {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {g : Nat} (honly : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    (hg_eq : C.evalGate e1 g = C.evalGate e2 g)
    {l : Lit α} (hlt : l.wire.lt C.size) (hne : l.wire ≠ .var x) :
    C.evalLit e1 l = C.evalLit e2 l := by
  cases hw : l.wire with
  | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
  | var y =>
    have hyx : y ≠ x := fun h => hne (by rw [hw, h])
    simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
  | gate j =>
    rw [hw] at hlt
    simp only [Circuit.evalLit, Circuit.evalWire, hw]
    rw [evalGate_eq_of_unique_var_agree hwf honly hagree hg_eq j hlt]

theorem evalGate_eq_of_chain_agree {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {g1 g2 : Nat}
    (honly1 : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g1)
    (honly2 : ∀ j < C.size, (C.gate j).usesWire (.gate g1) → j = g2)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    (hg2_eq : C.evalGate e1 g2 = C.evalGate e2 g2)
    (i : Nat) (hi : i < C.size) (hne1 : i ≠ g1) :
    C.evalGate e1 i = C.evalGate e2 i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hig2 : i = g2
    · subst i; exact hg2_eq
    · rw [Circuit.evalGate_eq hwf e1 hi, Circuit.evalGate_eq hwf e2 hi]
      have ⟨hl, hr⟩ := hwf.1 i hi
      have hnx : ¬ (C.gate i).usesWire (.var x) := fun hu => hne1 (honly1 i hi hu)
      have hng : ¬ (C.gate i).usesWire (.gate g1) := fun hu => hig2 (honly2 i hi hu)
      have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var x → l.wire ≠ .gate g1 →
          C.evalLit e1 l = C.evalLit e2 l := by
        intro l hlt hne_x hne_g
        cases hw : l.wire with
        | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
        | var y =>
          have hyx : y ≠ x := fun h => hne_x (by rw [hw, h])
          simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
        | gate j =>
          rw [hw] at hlt hne_g
          have hjg1 : j ≠ g1 := fun h => hne_g (by rw [h])
          simp only [Circuit.evalLit, Circuit.evalWire, hw]
          rw [ih j hlt (Nat.lt_trans hlt hi) hjg1]
      rw [hL _ hl (fun h => hnx (Or.inl h)) (fun h => hng (Or.inl h)),
          hL _ hr (fun h => hnx (Or.inr h)) (fun h => hng (Or.inr h))]

theorem evalLit_eq_of_chain_agree {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {x : α} {g1 g2 : Nat}
    (honly1 : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = g1)
    (honly2 : ∀ j < C.size, (C.gate j).usesWire (.gate g1) → j = g2)
    {e1 e2 : α → Bool} (hagree : ∀ y, y ≠ x → e1 y = e2 y)
    (hg2_eq : C.evalGate e1 g2 = C.evalGate e2 g2)
    {l : Lit α} (hlt : l.wire.lt C.size) (hne_x : l.wire ≠ .var x) (hne_g : l.wire ≠ .gate g1) :
    C.evalLit e1 l = C.evalLit e2 l := by
  cases hw : l.wire with
  | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
  | var y =>
    have hyx : y ≠ x := fun h => hne_x (by rw [hw, h])
    simp [Circuit.evalLit, Circuit.evalWire, hw, hagree y hyx]
  | gate j =>
    rw [hw] at hlt hne_g
    have hjg1 : j ≠ g1 := fun h => hne_g (by rw [h])
    simp only [Circuit.evalLit, Circuit.evalWire, hw]
    rw [evalGate_eq_of_chain_agree hwf honly1 honly2 hagree hg2_eq j hlt hjg1]

theorem deadUnder_of_constUnder {α : Type} {C : Circuit α} {σ : α → Option Bool} {i : Nat}
    (h : constUnder C σ i = true) : deadUnder C σ i = true := by
  simp [deadUnder, h]

theorem deadUnder_of_uses_wireConst {α : Type} {C : Circuit α} {σ : α → Option Bool} {j : Nat}
    {w : Wire α} (huse : (C.gate j).usesWire w) (hw : wireConstUnder C σ w = true) :
    deadUnder C σ j = true := by
  simp only [deadUnder, frontierUnder]
  cases hc : constUnder C σ j
  · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rcases huse with hl | hr
    · left; rw [hl]; exact hw
    · right; rw [hr]; exact hw
  · simp

theorem deadUnder_of_uses_constUnder {α : Type} {C : Circuit α} {σ : α → Option Bool} {u j : Nat}
    (hu : u < C.size) (hcu : constUnder C σ u = true) (huse : (C.gate j).usesWire (.gate u)) :
    deadUnder C σ j = true :=
  deadUnder_of_uses_wireConst huse (by simp [wireConstUnder, hu, hcu])

theorem deadUnder_of_uses_var_some {α : Type} {C : Circuit α} {σ : α → Option Bool} {x : α} {j : Nat}
    (hσ : (σ x).isSome) (huse : (C.gate j).usesWire (.var x)) :
    deadUnder C σ j = true :=
  deadUnder_of_uses_wireConst huse (by simp [wireConstUnder, hσ])

theorem exists_consumer_of_constUnder {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (σ : α → Option Bool) (hnc : NonConst (restrictPartial f σ))
    {u : Nat} (hu : u < C.size) (hcu : constUnder C σ u = true) :
    ∃ s, u < s ∧ s < C.size ∧ (C.gate s).usesWire (.gate u) := by
  rcases min_gate_live hmin hu with ho | hex
  · exact (constUnder_not_out hmin.2.1 σ hnc hcu ho).elim
  · exact hex

theorem gate_lt_of_uses_gate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {u j : Nat} (hj : j < C.size) (huse : (C.gate j).usesWire (.gate u)) : u < j := by
  have ⟨hl, hr⟩ := hwf.1 j hj
  rcases huse with h | h
  · rw [h] at hl; exact hl
  · rw [h] at hr; exact hr

theorem constUnder_of_uses_two_wireConst {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) {j : Nat} (hj : j < C.size)
    {w1 w2 : Wire α} (hne : w1 ≠ w2)
    (huse1 : (C.gate j).usesWire w1) (huse2 : (C.gate j).usesWire w2)
    (hc1 : wireConstUnder C σ w1 = true) (hc2 : wireConstUnder C σ w2 = true) :
    constUnder C σ j = true := by
  apply constUnder_of_both_wireConst hwf σ hj
  · rcases huse1 with hl1 | hr1
    · rw [hl1]; exact hc1
    · rcases huse2 with hl2 | hr2
      · rw [hl2]; exact hc2
      · exact (hne (hr1.symm.trans hr2)).elim
  · rcases huse1 with hl1 | hr1
    · rcases huse2 with hl2 | hr2
      · exact (hne (hl1.symm.trans hl2)).elim
      · rw [hr2]; exact hc2
    · rw [hr1]; exact hc1

theorem attachLeaves_zero (G0 : FinGraph) (u : Nat) (hu : u < G0.n) :
    attachLeaves G0 u hu 0 = G0 := by
  cases G0; simp [attachLeaves]

theorem reducible_of_const_in {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.size) {c : Bool}
    (hc : (C.gate i).lhs.wire = .const c ∨ (C.gate i).rhs.wire = .const c) :
    ∃ r : Lit α, r.wire.lt i ∧ ∀ env, C.evalGate env i = C.evalLit env r := by
  have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
  rcases hc with hcl | hcr
  · cases hctrl : (xor c (C.gate i).lhs.neg == (C.gate i).op.ctrlVal)
    · refine ⟨(C.gate i).rhs, hr_lt, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hi]
      simp only [Circuit.evalLit, Circuit.evalWire, hcl]
      cases hop : (C.gate i).op <;> cases c <;> cases hln : (C.gate i).lhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
    · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hi, Circuit.evalLit_const]
      simp only [Circuit.evalLit, Circuit.evalWire, hcl]
      cases hop : (C.gate i).op <;> cases c <;> cases hln : (C.gate i).lhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
  · cases hctrl : (xor c (C.gate i).rhs.neg == (C.gate i).op.ctrlVal)
    · refine ⟨(C.gate i).lhs, hl_lt, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hi]
      simp only [Circuit.evalLit, Circuit.evalWire, hcr]
      cases hop : (C.gate i).op <;> cases c <;> cases hrn : (C.gate i).rhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]
    · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
      rw [Circuit.evalGate_eq hwf env hi, Circuit.evalLit_const]
      simp only [Circuit.evalLit, Circuit.evalWire, hcr]
      cases hop : (C.gate i).op <;> cases c <;> cases hrn : (C.gate i).rhs.neg <;>
        simp_all [GateOp.ctrlVal, GateOp.eval]

/-- **Lemma 4B (Single Pendant on Any Even Cycle, All `k ≥ 2`):**
    `B(f_{(C_{2k} + w_1)^+}|_{x_0 = 0}) ≥ 5k + 1 = Φ(C_{2k} + w_1) - 1`. -/
theorem lemma_4B_even_cycle_pendant (k : Nat) (hk : 2 ≤ k) :
    FcLB (restrictFn (protectedFn (pendantCycleGraph (2 * k))) 0 false) (5 * k + 1) := by
  let m := 2 * k
  have hm4 : 4 ≤ m := by omega
  have hGeq : pendantCycleGraph m = attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 :=
    pendantCycleGraph_eq_attachLeaves (by omega)
  let G := attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1
  rw [show pendantCycleGraph (2 * k) = G from hGeq]
  -- Variable indices in `G`:
  --   cycle switches: `0 .. m - 1` (`0` pinned to `false`, `x1 = 1`)
  --   pendant switch: `p = m`
  --   cycle edges: `e i = m + 1 + i` (`e0 = m + 1`, `e1 = m + 2`, `eLast = 2 * m`)
  --   pendant edge: `b = 2 * m + 1`
  let p := m
  let e0 := m + 1
  let e1 := m + 2
  let eLast := m + 1 + (m - 1)
  let b := m + 1 + m
  let H := restrictFn (protectedFn G) 0 false
  let R := restrictFn H b true
  have hCe : (cycleGraph m).edges.length = m := cycleGraph_edges_length (by omega)
  -- Semantic characterization of `H` and `R`:
  have hH_iff : ∀ env : Nat → Bool, H env = true ↔
      (∀ v < m, v ≠ 0 → env v = true ∨ env (m + 1 + v) = true ∨ env (m + 1 + (v + m - 1) % m) = true) ∧
      (env b = true ∨ env e0 = true ∨ env eLast = true) ∧
      (env p = true ∨ env b = true) := by
    intro env
    simp only [H, restrictFn, G]
    rw [protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1]
    have hCn : (cycleGraph m).n = m := rfl
    simp only [hCn, hCe]
    constructor
    · rintro ⟨hother, hu_cl, hleaf⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v hv hv0
        rcases hother v hv hv0 with hsw | ⟨j, hj, hinc, henv⟩
        · left; simp [update, hv0] at hsw; exact hsw
        · rw [cycleGraph_edge (by omega) hj, cycleGraph_edge_incident_iff (by omega) hj hv] at hinc
          rw [update_other _ (by omega : m + 1 + j ≠ 0)] at henv
          rcases hinc with rfl | rfl
          · exact Or.inr (Or.inl henv)
          · exact Or.inr (Or.inr henv)
      · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨i, hi, henv⟩
        · simp [update] at hsw
        · rw [cycleGraph_edge (by omega) hj, cycleGraph_edge_incident_iff (by omega) hj (by omega)] at hinc
          rw [update_other _ (by omega : m + 1 + j ≠ 0)] at henv
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0] at hinc
          rcases hinc with rfl | rfl
          · exact Or.inr (Or.inl henv)
          · exact Or.inr (Or.inr henv)
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)] at henv
          exact Or.inl henv
      · rcases hleaf 0 (by omega) with hsw | henv
        · left; rw [update_other _ (by omega : m + 0 ≠ 0)] at hsw; exact hsw
        · right; rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)] at henv; exact henv
    · rintro ⟨hother, hu_cl, hleaf⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v hv hv0
        rcases hother v hv hv0 with hsw | he1' | he2'
        · left; rw [update_other _ hv0]; exact hsw
        · right
          refine ⟨v, hv, ?_, by rw [update_other _ (by omega : m + 1 + v ≠ 0)]; exact he1'⟩
          rw [cycleGraph_edge (by omega) hv, cycleGraph_edge_incident_iff (by omega) hv hv]; exact Or.inl rfl
        · right
          have hpv : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          refine ⟨(v + m - 1) % m, hpv, ?_, by rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ 0)]; exact he2'⟩
          rw [cycleGraph_edge (by omega) hpv, cycleGraph_edge_incident_iff (by omega) hpv hv]; exact Or.inr rfl
      · rcases hu_cl with hb | he0' | hel'
        · right; right; exact ⟨0, by omega, by rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)]; exact hb⟩
        · right; left
          refine ⟨0, by omega, ?_, by rw [update_other _ (by omega : m + 1 + 0 ≠ 0)]; exact he0'⟩
          rw [cycleGraph_edge (by omega) (by omega), cycleGraph_edge_incident_iff (by omega) (by omega) (by omega)]
          exact Or.inl rfl
        · right; left
          refine ⟨m - 1, by omega, ?_, by rw [update_other _ (by omega : m + 1 + (m - 1) ≠ 0)]; exact hel'⟩
          rw [cycleGraph_edge (by omega) (by omega), cycleGraph_edge_incident_iff (by omega) (by omega) (by omega)]
          right; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rcases hleaf with hp' | hb'
        · left; rw [update_other _ (by omega : m + 0 ≠ 0)]; exact hp'
        · right; rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)]; exact hb'
  have hR_iff : ∀ env : Nat → Bool, R env = true ↔
      ∀ v < m, v ≠ 0 → env v = true ∨ env (m + 1 + v) = true ∨ env (m + 1 + (v + m - 1) % m) = true := by
    intro env
    simp only [R, restrictFn]
    rw [hH_iff]
    constructor
    · rintro ⟨hother, _, _⟩ v hv hv0
      rcases hother v hv hv0 with h1 | h2 | h3
      · left; rw [update_other _ (by omega : v ≠ b)] at h1; exact h1
      · right; left; rw [update_other _ (by omega : m + 1 + v ≠ b)] at h2; exact h2
      · right; right
        have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b)] at h3; exact h3
    · intro h
      refine ⟨fun v hv hv0 => ?_, Or.inl (by simp [update]), Or.inr (by simp [update])⟩
      rcases h v hv hv0 with h1 | h2 | h3
      · left; rw [update_other _ (by omega : v ≠ b)]; exact h1
      · right; left; rw [update_other _ (by omega : m + 1 + v ≠ b)]; exact h2
      · right; right
        have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b)]; exact h3
  -- Helper: `R` does not depend on `p` or `b`!
  have hR_indep_pb : ∀ env vp vb, R (update (update env b vb) p vp) = R env := by
    intro env vp vb
    apply Bool.eq_iff_iff.mpr
    rw [hR_iff, hR_iff]
    constructor <;> intro h v hv hv0 <;>
    · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      rcases h v hv hv0 with h1 | h2 | h3
      · left; simpa [update, show v ≠ p by omega, show v ≠ b by omega] using h1
      · right; left; simpa [update, show m + 1 + v ≠ p by omega, show m + 1 + v ≠ b by omega] using h2
      · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ p by omega,
                             show m + 1 + (v + m - 1) % m ≠ b by omega] using h3
  -- Base lower bounds on `H` and `R`:
  -- 1) `H|_{p = 1}` has `FcLB ≥ 5k - 1`
  have hlb_p1 : FcLB (restrictFn H p true) (5 * k - 1) := by
    rcases attachLeaves_restrict_leafSwitch_true (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 0 (by omega)
      with ⟨φ, hφ⟩
    have hC0 : attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 = cycleGraph m :=
      attachLeaves_zero (cycleGraph m) 0 _
    have hlbC : FcLB (protectedFn (cycleGraph m)) (5 * k - 1) := by
      rw [← cycleGraph_phi_even hk]; exact (cycleGraph_exact (by omega)).1
    exact fcLB_of_var_equiv φ (by rw [hC0]; exact hlbC) hφ
  have hnc_p1 : NonConst (restrictFn H p true) := by
    rcases attachLeaves_restrict_leafSwitch_true (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 0 (by omega)
      with ⟨φ, hφ⟩
    exact nonConst_of_var_equiv φ (protectedFn_nonConst (by rw [attachLeaves_n, cycleGraph_n]; omega)) hφ
  -- 2) `H|_{b = 0}` has `FcLB ≥ 5k - 1` (pin `p = 1` → `lemma_4A_even_cycle_pin`!)
  have hdep_p_b0 : DependsOn (restrictFn H b false) p := by
    refine ⟨fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : H (update (update (fun _ => true) p false) b false) = false := by
      cases hc : H (update (update (fun _ => true) p false) b false)
      · rfl
      · exfalso
        rcases ((hH_iff _).mp hc).2.2 with h1 | h2
        · rw [update_other _ (by omega : p ≠ b), update_same] at h1; cases h1
        · rw [update_same] at h2; cases h2
    have ht : H (update (update (fun _ => true) p true) b false) = true := by
      apply (hH_iff _).mpr
      exact ⟨fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ b), update_other _ (by omega : v ≠ p)]),
             Or.inr (Or.inl (by rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p)])),
             Or.inl (by rw [update_other _ (by omega : p ≠ b), update_same])⟩
    rw [hf, ht]; simp
  have hlb_b0 : FcLB (restrictFn H b false) (5 * k - 1) := by
    rcases attachLeaves_restrict_leafEdge_false (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 0 (by omega)
      with ⟨φ, hφ⟩
    have hC0 : attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 = cycleGraph m :=
      attachLeaves_zero (cycleGraph m) 0 _
    have hφ' : ∀ env : Nat → Bool,
        restrictFn (restrictFn H b false) p true (fun y => env (φ y)) =
        restrictFn (protectedFn (cycleGraph m)) 0 false env := by
      intro env
      have h1 := hφ env
      rw [hC0] at h1
      have hCn : (cycleGraph m).n = m := rfl
      simpa only [hCn, hCe, Nat.add_zero, H, G, b, p] using h1
    have hlb4A := lemma_4A_even_cycle_pin k hk
    have hnc4A : NonConst (restrictFn (protectedFn (cycleGraph m)) 0 false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn]
      have hf : protectedFn (cycleGraph m) (update (fun _ => false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (fun _ => false) 0 false)
        · rfl
        · exfalso
          rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b' | c
          · simp [update] at a
          · rw [update_other _ (by omega : m + 0 ≠ 0)] at b'; cases b'
          · rw [update_other _ (by omega : m + (0 + m - 1) % m ≠ 0)] at c; cases c
      have ht : protectedFn (cycleGraph m) (update (fun _ => true) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v _; right; left; rw [update_other _ (by omega : m + v ≠ 0)]
      rw [hf, ht]; simp
    have hres := pin1_add hdep_p_b0
      (nonConst_of_var_equiv φ hnc4A hφ')
      (fcLB_of_var_equiv φ hlb4A hφ')
    exact fcLB_mono hres (by omega)
  -- 3) `R` has `FcLB ≥ 5k - 3`, and `H|_{p = 0}` has `FcLB ≥ 5k - 2`!
  have hlb_R : FcLB R (5 * k - 3) := by
    let φR : Nat → Nat := fun y => if y < m then y else m + (y - (m + 1))
    have heqR : ∀ env : Nat → Bool, R (fun y => env (φR y)) = restrictFn (protectedFn (cycleGraph m)) 0 true env := by
      intro env
      apply Bool.eq_iff_iff.mpr
      rw [hR_iff]; simp only [restrictFn]; rw [protectedFn_cycleGraph_iff (by omega)]
      have hφ_v : ∀ v < m, φR v = v := fun v hv => by simp [φR, hv]
      have hφ_e : ∀ j < m, φR (m + 1 + j) = m + j := fun j hj => by
        simp [φR, show ¬ (m + 1 + j < m) by omega]
      constructor
      · intro h v hv
        by_cases hv0 : v = 0
        · subst hv0; left; simp [update]
        · rcases h v hv hv0 with a | b' | c
          · left; rw [hφ_v v hv] at a; rw [update_other _ hv0]; exact a
          · right; left; rw [hφ_e v hv] at b'; rw [update_other _ (by omega : m + v ≠ 0)]; exact b'
          · right; right
            have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
            rw [hφ_e _ hp_lt] at c; rw [update_other _ (by omega : m + (v + m - 1) % m ≠ 0)]; exact c
      · intro h v hv hv0
        rcases h v hv with a | b' | c
        · left; rw [update_other _ hv0] at a; rw [hφ_v v hv]; exact a
        · right; left; rw [update_other _ (by omega : m + v ≠ 0)] at b'; rw [hφ_e v hv]; exact b'
        · right; right
          have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          rw [update_other _ (by omega : m + (v + m - 1) % m ≠ 0)] at c; rw [hφ_e _ hp_lt]; exact c
    have hdel : FcLB (protectedFn ((cycleGraph m).deleteVertex 0 (by rw [cycleGraph_n]; omega))) (5 * k - 5) := by
      have hiso := graphIso_symm (cycleGraph_deleteVertex0_iso_pathGraph (m := m) (by omega))
      have hP := (pathGraph_exact (m - 1) (by omega)).1
      have hphiP : (pathGraph (m - 1)).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [m]; omega
      rw [hphiP] at hP
      exact fcLB_of_graphIso hiso hP
    have htr := fcLB_restrict_switch_true_of_deleteVertex (G := cycleGraph m) (u := 0) (by rw [cycleGraph_n]; omega) hdel
    rw [cycleGraph_deg (by omega) (by omega)] at htr
    exact fcLB_mono (fcLB_of_var_equiv φR htr heqR) (by omega)
  have hnc_R : NonConst R := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have hf : R (fun _ => false) = false := by
      cases hc : R (fun _ => false)
      · rfl
      · exfalso
        rcases (hR_iff _).mp hc 1 (by omega) (by omega) with a | b' | c
        · cases a
        · cases b'
        · cases c
    have ht : R (fun _ => true) = true := (hR_iff _).mpr (fun _ _ _ => Or.inl rfl)
    rw [hf, ht]; simp
  have hdep_b_p0 : DependsOn (restrictFn H p false) b := by
    refine ⟨fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : H (update (update (fun _ => true) b false) p false) = false := by
      cases hc : H (update (update (fun _ => true) b false) p false)
      · rfl
      · exfalso
        rcases ((hH_iff _).mp hc).2.2 with h1 | h2
        · rw [update_same] at h1; cases h1
        · rw [update_other _ (by omega : b ≠ p), update_same] at h2; cases h2
    have ht : H (update (update (fun _ => true) b true) p false) = true := by
      apply (hH_iff _).mpr
      exact ⟨fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ p), update_other _ (by omega : v ≠ b)]),
             Or.inl (by rw [update_other _ (by omega : b ≠ p), update_same]),
             Or.inr (by rw [update_other _ (by omega : b ≠ p), update_same])⟩
    rw [hf, ht]; simp
  have hlb_p0 : FcLB (restrictFn H p false) (5 * k - 2) := by
    have hcomm : restrictFn (restrictFn H p false) b true = R := by
      funext env
      rw [restrictFn_comm H (by omega : p ≠ b) false true]
      simp only [R, restrictFn]
      have := hR_indep_pb env false true
      simp only [R, restrictFn] at this
      rw [← this, update_comm _ (by omega : b ≠ p), update_idem]
    have hres := pin1_add hdep_b_p0 (by rw [hcomm]; exact hnc_R) (by rw [hcomm]; exact hlb_R)
    exact fcLB_mono hres (by omega)
  have hdep_p : DependsOn H p := by
    rcases hdep_p_b0 with ⟨env, hne⟩
    exact ⟨update env b false, by simpa [restrictFn, update_comm env (by omega : b ≠ p)] using hne⟩
  have hdep_b : DependsOn H b := by
    rcases hdep_b_p0 with ⟨env, hne⟩
    exact ⟨update env p false, by simpa [restrictFn, update_comm env (by omega : p ≠ b)] using hne⟩
  -- 4) Bounds on `R|_{e0 = 0}` (`≥ 5k - 4`) and `R|_{e0 = 1}` (`≥ 5k - 6`, independent of `1`)!
  have hlb_Re0f : FcLB (restrictFn R e0 false) (5 * k - 4) := by
    have hdep_eLast : DependsOn (restrictFn R e0 false) eLast := by
      let env : Nat → Bool := fun y => y != (m - 1) && y != (m + 1 + (m - 2))
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update env eLast false) e0 false) = false := by
        cases hc : R (update (update env eLast false) e0 false)
        · rfl
        · exfalso
          have hm1 := (hR_iff _).mp hc (m - 1) (by omega) (by omega)
          have hpm1 : (m - 1 + m - 1) % m = m - 2 := by
            have : m - 1 + m - 1 = m + (m - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hpm1] at hm1
          rcases hm1 with a | b' | c
          · rw [update_other _ (by omega : m - 1 ≠ e0), update_other _ (by omega : m - 1 ≠ eLast)] at a
            simp [env] at a
          · rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_same] at b'; cases b'
          · rw [update_other _ (by omega : m + 1 + (m - 2) ≠ e0), update_other _ (by omega : m + 1 + (m - 2) ≠ eLast)] at c
            simp [env] at c
      have ht : R (update (update env eLast true) e0 false) = true := by
        apply (hR_iff _).mpr
        intro v hv hv0
        by_cases hvm1 : v = m - 1
        · subst hvm1; right; left
          rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_same]
        · left
          rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast)]
          simp [env, hvm1, show v ≠ m + 1 + (m - 2) by omega]
      rw [hf, ht]; simp
    -- After `e0 = false, eLast = false`, `R` is `pathGraph (m - 1)` on vertices `1 .. m - 1`!
    let φP1 : Nat → Nat := fun y => if y < m then y - 1 else (m - 1) + (y - (m + 2))
    have heqP1 : ∀ env : Nat → Bool,
        restrictFn (restrictFn R e0 false) eLast false (fun y => env (φP1 y)) =
        protectedFn (pathGraph (m - 1)) env := by
      intro env
      apply Bool.eq_iff_iff.mpr
      simp only [restrictFn]; rw [hR_iff, protectedFn_pathGraph_iff (by omega)]
      have hφ_v : ∀ v, 1 ≤ v → v < m → φP1 v = v - 1 := fun v _ hv2 => by simp [φP1, hv2]
      have hφ_e : ∀ j, 1 ≤ j → j < m - 1 → φP1 (m + 1 + j) = (m - 1) + (j - 1) := fun j hj1 _ => by
        simp only [φP1, show ¬ (m + 1 + j < m) by omega, ite_false]
        congr 1; omega
      constructor
      · intro h v hv
        rcases h (v + 1) (by omega) (by omega) with a | b' | c
        · left
          rw [update_other _ (by omega : v + 1 ≠ e0), update_other _ (by omega : v + 1 ≠ eLast),
              hφ_v (v + 1) (by omega) (by omega), Nat.add_sub_cancel] at a
          exact a
        · by_cases hvl : v = m - 2
          · subst hvl
            have heq : m + 1 + (m - 2 + 1) = eLast := by dsimp only [eLast]; omega
            rw [heq, update_other _ (by omega : eLast ≠ e0), update_same] at b'; cases b'
          · right; left
            refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 1) ≠ e0),
                update_other _ (by omega : m + 1 + (v + 1) ≠ eLast),
                hφ_e (v + 1) (by omega) (by omega), Nat.add_sub_cancel] at b'
            exact b'
        · have hp : (v + 1 + m - 1) % m = v := by
            have : v + 1 + m - 1 = m + v := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp] at c
          by_cases hv0 : v = 0
          · subst hv0
            have heq : m + 1 + 0 = e0 := rfl
            rw [heq, update_same] at c; cases c
          · right; right
            refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + v ≠ e0),
                update_other _ (by omega : m + 1 + v ≠ eLast),
                hφ_e v (by omega) (by omega)] at c
            exact c
      · intro h v hv hv0
        rcases h (v - 1) (by omega) with a | ⟨hlt, b'⟩ | ⟨hpos, c⟩
        · left
          rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
              hφ_v v (by omega) hv]; exact a
        · right; left
          rw [update_other _ (by omega : m + 1 + v ≠ e0),
              update_other _ (by omega : m + 1 + v ≠ eLast),
              hφ_e v (by omega) (by omega)]; exact b'
        · right; right
          have hp : (v + m - 1) % m = v - 1 := by
            have : v + m - 1 = m + (v - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp, update_other _ (by omega : m + 1 + (v - 1) ≠ e0),
              update_other _ (by omega : m + 1 + (v - 1) ≠ eLast),
              hφ_e (v - 1) (by omega) (by omega)]
          have hidx : v - 1 - 1 = v - 1 - 1 := rfl
          exact c
    have hlbP := (pathGraph_exact (m - 1) (by omega)).1
    have hphiP : (pathGraph (m - 1)).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [m]; omega
    rw [hphiP] at hlbP
    have hres := pin1_add hdep_eLast
      (nonConst_of_var_equiv φP1 (protectedFn_nonConst (by rw [pathGraph_n]; omega)) heqP1)
      (fcLB_of_var_equiv φP1 hlbP heqP1)
    exact fcLB_mono hres (by omega)
  have hlb_Re0t : FcLB (restrictFn R e0 true) (5 * k - 6) := by
    have hdep_e1 : DependsOn (restrictFn R e0 true) e1 := by
      let env : Nat → Bool := fun y => y != 2 && y != (m + 1 + 2)
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update env e1 false) e0 true) = false := by
        cases hc : R (update (update env e1 false) e0 true)
        · rfl
        · exfalso
          have h2 := (hR_iff _).mp hc 2 (by omega) (by omega)
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2] at h2
          rcases h2 with a | b' | c
          · rw [update_other _ (by omega : 2 ≠ e0), update_other _ (by omega : 2 ≠ e1)] at a; simp [env] at a
          · rw [update_other _ (by omega : m + 1 + 2 ≠ e0), update_other _ (by omega : m + 1 + 2 ≠ e1)] at b'; simp [env] at b'
          · rw [update_other _ (by omega : m + 1 + 1 ≠ e0), update_same] at c; cases c
      have ht : R (update (update env e1 true) e0 true) = true := by
        apply (hR_iff _).mpr
        intro v hv hv0
        by_cases hv2 : v = 2
        · subst hv2; right; right
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2, update_other _ (by omega : m + 1 + 1 ≠ e0), update_same]
        · left
          rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1)]
          simp [env, hv2, show v ≠ m + 1 + 2 by omega]
      rw [hf, ht]; simp
    have hdep_eLast : DependsOn (restrictFn (restrictFn R e0 true) e1 false) eLast := by
      let env : Nat → Bool := fun y => y != (m - 1) && y != (m + 1 + (m - 2))
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update (update env eLast false) e1 false) e0 true) = false := by
        cases hc : R (update (update (update env eLast false) e1 false) e0 true)
        · rfl
        · exfalso
          have hm1 := (hR_iff _).mp hc (m - 1) (by omega) (by omega)
          have hpm1 : (m - 1 + m - 1) % m = m - 2 := by
            have : m - 1 + m - 1 = m + (m - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hpm1] at hm1
          rcases hm1 with a | b' | c
          · rw [update_other _ (by omega : m - 1 ≠ e0), update_other _ (by omega : m - 1 ≠ e1),
                update_other _ (by omega : m - 1 ≠ eLast)] at a
            simp [env] at a
          · rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_other _ (by omega : m + 1 + (m - 1) ≠ e1),
                update_same] at b'; cases b'
          · rw [update_other _ (by omega : m + 1 + (m - 2) ≠ e0), update_other _ (by omega : m + 1 + (m - 2) ≠ e1),
                update_other _ (by omega : m + 1 + (m - 2) ≠ eLast)] at c
            simp [env] at c
      have ht : R (update (update (update env eLast true) e1 false) e0 true) = true := by
        apply (hR_iff _).mpr
        intro v hv hv0
        by_cases hv1 : v = 1
        · subst hv1; right; right
          have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
          rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
        · by_cases hvm1 : v = m - 1
          · subst hvm1; right; left
            rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_other _ (by omega : m + 1 + (m - 1) ≠ e1),
                update_same]
          · left
            rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1),
                update_other _ (by omega : v ≠ eLast)]
            simp [env, hvm1, show v ≠ m + 1 + (m - 2) by omega]
      rw [hf, ht]; simp
    -- After `e0 = true, e1 = false, eLast = false`, `R` is `pathGraph (m - 2)` on vertices `2 .. m - 1`!
    let φP2 : Nat → Nat := fun y => if y < m then y - 2 else (m - 2) + (y - (m + 3))
    have heqP2 : ∀ env : Nat → Bool,
        restrictFn (restrictFn (restrictFn R e0 true) e1 false) eLast false (fun y => env (φP2 y)) =
        protectedFn (pathGraph (m - 2)) env := by
      intro env
      apply Bool.eq_iff_iff.mpr
      simp only [restrictFn]; rw [hR_iff, protectedFn_pathGraph_iff (by omega)]
      have hφ_v : ∀ v, 2 ≤ v → v < m → φP2 v = v - 2 := fun v _ hv2 => by simp [φP2, hv2]
      have hφ_e : ∀ j, 2 ≤ j → j < m - 1 → φP2 (m + 1 + j) = (m - 2) + (j - 2) := fun j hj1 _ => by
        simp only [φP2, show ¬ (m + 1 + j < m) by omega, ite_false]
        congr 1; omega
      constructor
      · intro h v hv
        rcases h (v + 2) (by omega) (by omega) with a | b' | c
        · left
          rw [update_other _ (by omega : v + 2 ≠ e0), update_other _ (by omega : v + 2 ≠ e1),
              update_other _ (by omega : v + 2 ≠ eLast),
              hφ_v (v + 2) (by omega) (by omega), Nat.add_sub_cancel] at a
          exact a
        · by_cases hvl : v = m - 3
          · subst hvl
            have heq : m + 1 + (m - 3 + 2) = eLast := by dsimp only [eLast]; omega
            rw [heq, update_other _ (by omega : eLast ≠ e0), update_other _ (by omega : eLast ≠ e1),
                update_same] at b'; cases b'
          · right; left
            refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 2) ≠ e0),
                update_other _ (by omega : m + 1 + (v + 2) ≠ e1),
                update_other _ (by omega : m + 1 + (v + 2) ≠ eLast),
                hφ_e (v + 2) (by omega) (by omega), Nat.add_sub_cancel] at b'
            exact b'
        · have hp : (v + 2 + m - 1) % m = v + 1 := by
            have : v + 2 + m - 1 = m + (v + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp] at c
          by_cases hv0 : v = 0
          · subst hv0
            have heq : m + 1 + (0 + 1) = e1 := rfl
            rw [heq, update_other _ (by omega : e1 ≠ e0), update_same] at c; cases c
          · right; right
            refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 1) ≠ e0),
                update_other _ (by omega : m + 1 + (v + 1) ≠ e1),
                update_other _ (by omega : m + 1 + (v + 1) ≠ eLast),
                hφ_e (v + 1) (by omega) (by omega)] at c
            have hidx : v + 1 - 2 = v - 1 := by omega
            rw [hidx] at c; exact c
      · intro h v hv hv0
        by_cases hv1 : v = 1
        · subst hv1; right; right
          have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
          rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
        · rcases h (v - 2) (by omega) with a | ⟨hlt, b'⟩ | ⟨hpos, c⟩
          · left
            rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1),
                update_other _ (by omega : v ≠ eLast), hφ_v v (by omega) hv]; exact a
          · right; left
            rw [update_other _ (by omega : m + 1 + v ≠ e0), update_other _ (by omega : m + 1 + v ≠ e1),
                update_other _ (by omega : m + 1 + v ≠ eLast), hφ_e v (by omega) (by omega)]; exact b'
          · right; right
            have hp : (v + m - 1) % m = v - 1 := by
              have : v + m - 1 = m + (v - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp, update_other _ (by omega : m + 1 + (v - 1) ≠ e0),
                update_other _ (by omega : m + 1 + (v - 1) ≠ e1),
                update_other _ (by omega : m + 1 + (v - 1) ≠ eLast),
                hφ_e (v - 1) (by omega) (by omega)]
            have hidx : v - 1 - 2 = v - 2 - 1 := by omega
            rw [hidx]; exact c
    have hlbP := (pathGraph_exact (m - 2) (by omega)).1
    have hphiP : (pathGraph (m - 2)).phi = 5 * k - 8 := by rw [pathGraph_phi (by omega)]; dsimp only [m]; omega
    rw [hphiP] at hlbP
    have hres := pin1_add hdep_e1 (dependsOn_nonConst hdep_eLast)
      (pin1_add hdep_eLast
        (nonConst_of_var_equiv φP2 (protectedFn_nonConst (by rw [pathGraph_n]; omega)) heqP2)
        (fcLB_of_var_equiv φP2 hlbP heqP2))
    exact fcLB_mono hres (by omega)
  have hnc_Re0t : NonConst (restrictFn R e0 true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : R (update (fun _ => false) e0 true) = false := by
      cases hc : R (update (fun _ => false) e0 true)
      · rfl
      · exfalso
        have h2 := (hR_iff _).mp hc 2 (by omega) (by omega)
        have hp2 : (2 + m - 1) % m = 1 := by
          have : 2 + m - 1 = m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hp2] at h2
        rcases h2 with a | b' | c
        · rw [update_other _ (by omega : 2 ≠ e0)] at a; cases a
        · rw [update_other _ (by omega : m + 1 + 2 ≠ e0)] at b'; cases b'
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at c; cases c
    have ht : R (update (fun _ => true) e0 true) = true := (hR_iff _).mpr (fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ e0)]))
    rw [hf, ht]; simp
  have hRe0t_indep_1 : ∀ b1 : Bool, restrictPartial R (assign2 e0 true 1 b1) = restrictFn R e0 true := by
    intro b1; funext env
    rw [restrictPartial_assign2 R (by omega : e0 ≠ 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [restrictFn]; rw [hR_iff, hR_iff]
    constructor <;> intro h v hv hv0
    · by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rcases h v hv hv0 with a | b' | c
        · left; rw [update_other _ (by omega : v ≠ e0), update_other _ hv1] at a; rw [update_other _ (by omega : v ≠ e0)]; exact a
        · right; left; simpa [update, show m + 1 + v ≠ 1 by omega] using b'
        · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ 1 by omega] using c
    · by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rcases h v hv hv0 with a | b' | c
        · left; rw [update_other _ (by omega : v ≠ e0)] at a; rw [update_other _ (by omega : v ≠ e0), update_other _ hv1]; exact a
        · right; left; simpa [update, show m + 1 + v ≠ 1 by omega] using b'
        · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ 1 by omega] using c
  -- Now prove `FcLB H (5 * k + 1)` by contradiction!
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C1, hmin1, hsz1⟩
  -- Step 2: Fanout-1 pair cascade on `p` (ctrl `false`) and `b` (ctrl `true`) in `C1`!
  rcases fanout1_of_restrict_lb (need := 5 * k + 1) (a := false) hmin1 hsz1 hdep_p hnc_p1
    (by simpa using hlb_p1) with ⟨gp, hgp_lt, hfo_p, hno_out_p, huse_gp, hctrl_gp⟩
  rcases fanout1_of_restrict_lb (need := 5 * k + 1) (a := true) hmin1 hsz1 hdep_b
    (dependsOn_nonConst hdep_p_b0) (by simpa using hlb_b0)
    with ⟨gb, hgb_lt, hfo_b, hno_out_b, huse_gb, hctrl_gb⟩
  have honly_p : ∀ j < C1.size, (C1.gate j).usesWire (.var p) → j = gp :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgp_lt hu huse_gp
  have honly_b : ∀ j < C1.size, (C1.gate j).usesWire (.var b) → j = gb :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgb_lt hu huse_gb
  have hgp_ne_gb : gp ≠ gb :=
    f1_pair_gates_ne hmin1 hsz1 (by omega : p ≠ b) hgp_lt hgb_lt
      hfo_p hno_out_p huse_gp hctrl_gp hfo_b hno_out_b huse_gb hctrl_gb (Or.inl (Or.inl hdep_b_p0))
  -- Under `p = false`, `gp` is constant, `gp ≠ out`, and `fo(gp) = 1`!
  have hcgp_p0 : constUnder C1 (assign1 p false) gp = true :=
    constUnder_of_ctrl_var hmin1.1 (assign1 p false) hgp_lt huse_gp (by simp [assign1, hctrl_gp])
  have hnc_p0 : NonConst (restrictPartial H (assign1 p false)) := by
    rw [restrictPartial_assign1]; exact dependsOn_nonConst hdep_b_p0
  have hgp_ne_out : C1.out.wire ≠ .gate gp := constUnder_not_out hmin1.2.1 (assign1 p false) hnc_p0 hcgp_p0
  rcases exists_consumer_of_constUnder hmin1 (assign1 p false) hnc_p0 hgp_lt hcgp_p0
    with ⟨sp, hgp_lt_sp, hsp_lt, huse_sp⟩
  have hdead_p0_cap : countTrue (deadUnder C1 (assign1 p false)) C1.size ≤ 2 := by
    have hd := deadUnder_lb hmin1.1 hmin1.2.1 (assign1 p false) (by rw [restrictPartial_assign1]; exact hlb_p0)
    omega
  have honly_gp : ∀ j < C1.size, (C1.gate j).usesWire (.gate gp) → j = sp := by
    intro j hj huse
    have hmem := mem_of_countTrue_eq_list (xs := [gp, sp])
      (by simp [Nat.ne_of_lt hgp_lt_sp])
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      (fun x hx => by
        simp at hx; rcases hx with rfl | rfl
        · exact deadUnder_of_constUnder hcgp_p0
        · exact deadUnder_of_uses_constUnder hgp_lt hcgp_p0 huse_sp)
      hdead_p0_cap hj (deadUnder_of_uses_constUnder hgp_lt hcgp_p0 huse)
    simp at hmem
    rcases hmem with h1 | h2
    · have hlt := gate_lt_of_uses_gate hmin1.1 hj huse; omega
    · exact h2
  -- Under `σ01 := assign2 p false b true`, `restrictPartial H σ01 = R` (`≤ 3` deaths)!
  let σ01 := assign2 p false b true
  have hH_σ01 : restrictPartial H σ01 = R := by
    funext env
    rw [restrictPartial_assign2 H (by omega : p ≠ b), restrictFn_comm H (by omega : p ≠ b)]
    simp only [R, restrictFn]
    have := hR_indep_pb env false true
    simp only [R, restrictFn] at this
    rw [← this, update_comm _ (by omega : b ≠ p), update_idem]
  have hnc_σ01 : NonConst (restrictPartial H σ01) := by rw [hH_σ01]; exact hnc_R
  have hdead_σ01_cap : countTrue (deadUnder C1 σ01) C1.size ≤ 3 := by
    have hd := deadUnder_lb hmin1.1 hmin1.2.1 σ01 (by rw [hH_σ01]; exact hlb_R)
    omega
  have hcgp_01 : constUnder C1 σ01 gp = true :=
    constUnder_of_ctrl_var hmin1.1 σ01 hgp_lt huse_gp (by simp [σ01, assign2, hctrl_gp])
  have hcgb_01 : constUnder C1 σ01 gb = true :=
    constUnder_of_ctrl_var hmin1.1 σ01 hgb_lt huse_gb (by simp [σ01, assign2, show b ≠ p by omega, hctrl_gb])
  have hgb_ne_out : C1.out.wire ≠ .gate gb := constUnder_not_out hmin1.2.1 σ01 hnc_σ01 hcgb_01
  -- Prove `sp = gb`!
  have hsp_eq_gb : sp = gb := by
    apply Classical.byContradiction
    intro hne_sp_gb
    have hsp_ne_gp : sp ≠ gp := Nat.ne_of_gt hgp_lt_sp
    -- `[gp, gb, sp]` are 3 distinct gates in `deadUnder C1 σ01`!
    have hnd3 : [gp, gb, sp].Nodup := by simp [hgp_ne_gb, Ne.symm hsp_ne_gp, Ne.symm hne_sp_gb]
    have hlt3 : ∀ x ∈ [gp, gb, sp], x < C1.size := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3 : ∀ x ∈ [gp, gb, sp], deadUnder C1 σ01 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder hcgp_01
      · exact deadUnder_of_constUnder hcgb_01
      · exact deadUnder_of_uses_constUnder hgp_lt hcgp_01 huse_sp
    -- Every consumer of `gb` must lie in `{gp, gb, sp}` (and be `> gb`), so in `{gp, sp}`!
    -- Can `gb` ONLY feed `gp`? No, else `H|_{p=0}` wouldn't depend on `b`!
    have hex_sb : ∃ sb, gb < sb ∧ sb < C1.size ∧ (C1.gate sb).usesWire (.gate gb) ∧ sb ≠ gp := by
      apply Classical.byContradiction
      intro hno
      have honly_gb : ∀ j < C1.size, (C1.gate j).usesWire (.gate gb) → j = gp := by
        intro j hj huse
        apply Classical.byContradiction
        intro hjne
        exact hno ⟨j, gate_lt_of_uses_gate hmin1.1 hj huse, hj, huse, hjne⟩
      have hnd := not_dependsOn_of_chain_const hmin1.1 (assign1 p false) honly_b hno_out_b honly_gb hgb_ne_out hcgp_p0
      rw [hmin1.2.1, restrictPartial_assign1] at hnd
      exact hnd hdep_b_p0
    rcases hex_sb with ⟨sb, hgb_lt_sb, hsb_lt, huse_sb, hsb_ne_gp⟩
    have hmem_sb := mem_of_countTrue_eq_list hnd3 hlt3 hP3 hdead_σ01_cap hsb_lt
      (deadUnder_of_uses_constUnder hgb_lt hcgb_01 huse_sb)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_sb
    have hsb_eq_sp : sb = sp := by
      rcases hmem_sb with h1 | h2 | h3
      · exact (hsb_ne_gp h1).elim
      · exact (Nat.lt_irrefl gb (h2 ▸ hgb_lt_sb)).elim
      · exact h3
    subst sb
    -- Now `sp` uses BOTH `.gate gp` and `.gate gb` (distinct!), so `sp` is `constUnder C1 σ01`!
    have hcsp : constUnder C1 σ01 sp = true :=
      constUnder_of_uses_two_wireConst hmin1.1 σ01 hsp_lt
        (fun e => hgp_ne_gb (Wire.gate.inj e)) huse_sp huse_sb
        (by simp [wireConstUnder, hgp_lt, hcgp_01]) (by simp [wireConstUnder, hgb_lt, hcgb_01])
    rcases exists_consumer_of_constUnder hmin1 σ01 hnc_σ01 hsp_lt hcsp with ⟨s', hsp_lt_s', hs'_lt, huse_s'⟩
    have hmem_s' := mem_of_countTrue_eq_list hnd3 hlt3 hP3 hdead_σ01_cap hs'_lt
      (deadUnder_of_uses_constUnder hsp_lt hcsp huse_s')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_s'
    rcases hmem_s' with rfl | rfl | rfl <;> omega
  subst sp
  -- Now `gp < gb`, `gb` is the unique consumer of `gp`, and `gb` uses `.var b` and `.gate gp`!
  let c_gp := (C1.gate gp).op.ctrlVal
  let c_gb := (C1.gate gb).op.ctrlVal
  let litA := ((C1.gate gp).otherLit (.var p)).flip c_gp
  have hlitA_lt : litA.wire.lt gp := Gate.otherLit_lt (hmin1.1.1 gp hgp_lt) (.var p)
  have hlitA_ne_p : litA.wire ≠ .var p := Gate.otherLit_wire_ne (min_distinct_inputs hmin1 hgp_lt) huse_gp
  have hlitA_ne_b : litA.wire ≠ .var b := fun h => by
    have huse : (C1.gate gp).usesWire (.var b) := by
      dsimp only [litA, Lit.flip] at h
      unfold Gate.otherLit at h
      split at h
      · exact Or.inr h
      · exact Or.inl h
    exact hgp_ne_gb (honly_b gp hgp_lt huse)
  have hgp_eval : ∀ env, C1.evalGate env gp = xor (env p && C1.evalLit env litA) c_gp :=
    evalGate_of_ctrl_false hmin1.1 hgp_lt huse_gp hctrl_gp
  -- Derive `C1.evalGate env gb = xor (env b || (env p && C1.evalLit env litA)) (!c_gb)`!
  have hgb_other_wire : ((C1.gate gb).otherLit (.var b)).wire = .gate gp :=
    Gate.otherLit_wire_eq huse_gb huse_sp (by simp)
  let neg_gp := (((C1.gate gb).otherLit (.var b)).flip (!c_gb)).neg
  have hgb_eval_raw : ∀ env, C1.evalGate env gb =
      xor (env b || xor (env p && C1.evalLit env litA) (xor c_gp neg_gp)) (!c_gb) := by
    intro env
    rw [evalGate_of_ctrl_true hmin1.1 hgb_lt huse_gb hctrl_gb env]
    congr 1; congr 1
    rw [Circuit.evalLit]
    simp only [neg_gp, Lit.flip, hgb_other_wire, Circuit.evalWire, hgp_eval env]
    exact Bool.xor_assoc _ _ _
  have hpol_false : xor c_gp neg_gp = false := by
    cases hp : xor c_gp neg_gp
    · rfl
    · exfalso
      have hcgb_p0 : constUnder C1 (assign1 p false) gb = true := by
        rw [constUnder_iff]
        refine ⟨xor true (!c_gb), fun env => ?_⟩
        rw [hgb_eval_raw, hp]
        simp [applyPartial, assign1]
      have hnd := not_dependsOn_of_unique_gate_const hmin1.1 (assign1 p false) hgb_lt honly_b hno_out_b hcgb_p0
      rw [hmin1.2.1, restrictPartial_assign1] at hnd
      exact hnd hdep_b_p0
  have hgb_eval : ∀ env, C1.evalGate env gb = xor (env b || (env p && C1.evalLit env litA)) (!c_gb) := by
    intro env; rw [hgb_eval_raw env, hpol_false, Bool.xor_false]
  -- Step 3: Extract `CR` of exact size `5k - 3` (`IsMinCircuit CR R`) by deleting `gb`, `gp`, `sb`!
  let D0 := C1.substPartial (assign1 b true)
  have hD0wf : D0.WellFormed := C1.substPartial_wf hmin1.1 (assign1 b true)
  have hD0ev : D0.eval = R := by rw [C1.substPartial_eval hmin1.1, hmin1.2.1, restrictPartial_assign1]
  have hD0gb : ∀ env, D0.evalGate env gb = D0.evalLit env (Lit.const c_gb) := fun env => by
    rw [C1.substPartial_evalGate hmin1.1 (assign1 b true) env gb hgb_lt, Circuit.evalLit_const, hgb_eval]
    simp [applyPartial, assign1]
  let D1 := inlineGate D0 gb (Lit.const c_gb)
  have hD1wf : D1.WellFormed := inlineGate_wf hD0wf hgb_lt (r := Lit.const c_gb) trivial
  have hD1ev : D1.eval = R := by
    rw [inlineGate_eval hD0wf hgb_lt (r := Lit.const c_gb) trivial hD0gb, hD0ev]
  -- In `D1`, gate `gp` (`< gb`) is UNUSED!
  have hD1_gp_lt : gp < D1.size := by simp only [D1, inlineGate, D0, Circuit.substPartial]; omega
  have hD1_no_gp_g : ∀ j < D1.size, ¬ (D1.gate j).usesWire (.gate gp) := by
    intro j hj huse
    have hsu_lt : shiftUp gb j < C1.size := by
      simp only [D1, inlineGate, D0, Circuit.substPartial] at hj
      unfold shiftUp; split <;> omega
    have hsu_ne : shiftUp gb j ≠ gb := by unfold shiftUp; split <;> omega
    have huse_C1 : (C1.gate (shiftUp gb j)).usesWire (.gate gp) := by
      have hlit_gp : ∀ l : Lit Nat, (inlineLit gb (Lit.const c_gb) (l.substPartial (assign1 b true))).wire = .gate gp →
          l.wire = .gate gp := by
        intro l hl
        cases hw : l.wire with
        | const _ => simp [Lit.substPartial, Wire.substPartial, inlineLit, hw] at hl
        | var y =>
          simp only [Lit.substPartial, Wire.substPartial, hw] at hl
          cases ha : assign1 b true y <;> simp [ha, inlineLit] at hl
        | gate u =>
          simp only [Lit.substPartial, Wire.substPartial, hw, inlineLit] at hl
          by_cases hub : u = gb
          · simp [hub, Lit.flip, Lit.const] at hl
          · simp only [hub, ite_false] at hl
            have hsd : shiftDown gb u = gp := Wire.gate.inj hl
            have : shiftUp gb (shiftDown gb u) = shiftUp gb gp := congrArg (shiftUp gb) hsd
            rw [shiftUp_shiftDown hub, show shiftUp gb gp = gp by simp [shiftUp, hgp_lt_sp]] at this
            rw [this]
      rcases huse with hl | hr
      · exact Or.inl (hlit_gp _ hl)
      · exact Or.inr (hlit_gp _ hr)
    exact hsu_ne (honly_gp (shiftUp gb j) hsu_lt huse_C1)
  have hD1_no_gp_o : D1.out.wire ≠ .gate gp := by
    intro ho
    cases hw : C1.out.wire with
    | const _ => simp [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, inlineLit, hw] at ho
    | var y =>
      simp only [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw] at ho
      cases ha : assign1 b true y <;> simp [ha, inlineLit] at ho
    | gate u =>
      simp only [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw, inlineLit] at ho
      by_cases hub : u = gb
      · simp [hub, Lit.flip, Lit.const] at ho
      · simp only [hub, ite_false] at ho
        have hsd : shiftDown gb u = gp := Wire.gate.inj ho
        have : shiftUp gb (shiftDown gb u) = shiftUp gb gp := congrArg (shiftUp gb) hsd
        rw [shiftUp_shiftDown hub, show shiftUp gb gp = gp by simp [shiftUp, hgp_lt_sp]] at this
        exact hgp_ne_out (by rw [hw, this])
  let D2 := inlineGate D1 gp (Lit.const false)
  have hD2wf : D2.WellFormed := inlineGate_wf hD1wf hD1_gp_lt (r := Lit.const false) trivial
  have hD2ev : D2.eval = R := by rw [inlineGate_eval_unused hD1wf hD1_gp_lt hD1_no_gp_g hD1_no_gp_o, hD1ev]
  -- Every consumer `s` of `gb` in `C1` (`gb < s`) becomes a reducible gate `s - 2` in `D2`!
  have hD2_red_of_use_gb : ∀ s < C1.size, (C1.gate s).usesWire (.gate gb) →
      s - 2 < D2.size ∧ ∃ r : Lit Nat, r.wire.lt (s - 2) ∧ ∀ env, D2.evalGate env (s - 2) = D2.evalLit env r := by
    intro s hs huse
    have hgb_lt_s : gb < s := gate_lt_of_uses_gate hmin1.1 hs huse
    have hs2_lt : s - 2 < D2.size := by simp only [D2, D1, inlineGate, D0, Circuit.substPartial]; omega
    have hsu_gp : shiftUp gp (s - 2) = s - 1 := by simp [shiftUp, show ¬ (s - 2 < gp) by omega]; omega
    have hsu_gb : shiftUp gb (s - 1) = s := by simp [shiftUp, show ¬ (s - 1 < gb) by omega]; omega
    have hconst_in : (D2.gate (s - 2)).lhs.wire = .const c_gb ∨ (D2.gate (s - 2)).rhs.wire = .const c_gb := by
      have hlit_gb : ∀ l : Lit Nat, l.wire = .gate gb →
          (inlineLit gp (Lit.const false) (inlineLit gb (Lit.const c_gb) (l.substPartial (assign1 b true)))).wire = .const c_gb := by
        intro l hl; simp [Lit.substPartial, Wire.substPartial, hl, inlineLit, Lit.flip, Lit.const]
      change (inlineLit gp (Lit.const false) (inlineLit gb (Lit.const c_gb) ((C1.gate (shiftUp gb (shiftUp gp (s - 2)))).lhs.substPartial (assign1 b true)))).wire = .const c_gb ∨
             (inlineLit gp (Lit.const false) (inlineLit gb (Lit.const c_gb) ((C1.gate (shiftUp gb (shiftUp gp (s - 2)))).rhs.substPartial (assign1 b true)))).wire = .const c_gb
      rw [hsu_gp, hsu_gb]
      rcases huse with hl | hr
      · exact Or.inl (hlit_gb _ hl)
      · exact Or.inr (hlit_gb _ hr)
    exact ⟨hs2_lt, reducible_of_const_in hD2wf hs2_lt hconst_in⟩
  rcases exists_consumer_of_constUnder hmin1 σ01 hnc_σ01 hgb_lt hcgb_01 with ⟨sb, hgb_lt_sb, hsb_lt, huse_sb⟩
  rcases hD2_red_of_use_gb sb hsb_lt huse_sb with ⟨hsb2_lt, r_sb, hr_sb_lt, hr_sb_eq⟩
  let CR := inlineGate D2 (sb - 2) r_sb
  have hCRwf : CR.WellFormed := inlineGate_wf hD2wf hsb2_lt hr_sb_lt
  have hCRev : CR.eval = R := by rw [inlineGate_eval hD2wf hsb2_lt hr_sb_lt hr_sb_eq, hD2ev]
  have hCRsz_le : CR.size ≤ 5 * k - 3 := by
    simp only [CR, D2, D1, inlineGate, D0, Circuit.substPartial]; omega
  have hCRsz_ge : 5 * k - 3 ≤ CR.size := hlb_R CR hCRwf hCRev
  have hCRsz : CR.size = 5 * k - 3 := by omega
  have hCRmin : IsMinCircuit CR R := ⟨hCRwf, hCRev, fun C' hwf' hev' => by rw [hCRsz]; exact hlb_R C' hwf' hev'⟩
  -- `litA` evaluates identically in `CR` and `C1` (and doesn't depend on `p` or `b` in `C1`)!
  have hgp_le_CR : gp ≤ CR.size := by
    simp only [CR, D2, D1, inlineGate, D0, Circuit.substPartial]; omega
  have hlitA_lt_CR : litA.wire.lt CR.size := Wire.lt_mono hlitA_lt hgp_le_CR
  have hCR_evalGate_below_gp : ∀ env j, j < gp → CR.evalGate env j = C1.evalGate (update env b true) j := by
    intro env j hj
    have hj_sb2 : j < sb - 2 := by omega
    have hj_D2 : j < D2.size - 1 := by simp only [D2, D1, inlineGate, D0, Circuit.substPartial]; omega
    have hj_D1 : j < D1.size - 1 := by simp only [D1, inlineGate, D0, Circuit.substPartial]; omega
    have hj_D0 : j < D0.size - 1 := by simp only [D0, Circuit.substPartial]; omega
    rw [inlineGate_evalGate hD2wf hsb2_lt hr_sb_lt env (hr_sb_eq env) j hj_D2,
        show shiftUp (sb - 2) j = j by simp [shiftUp, hj_sb2],
        inlineGate_evalGate_unused hD1wf hD1_gp_lt hD1_no_gp_g env j hj_D1,
        show shiftUp gp j = j by simp [shiftUp, hj],
        inlineGate_evalGate hD0wf hgb_lt (r := Lit.const c_gb) trivial env (hD0gb env) j hj_D0,
        show shiftUp gb j = j by simp [shiftUp, show j < gb by omega],
        C1.substPartial_evalGate hmin1.1 (assign1 b true) env j (by omega)]
    congr 1; funext y; by_cases hy : y = b <;> simp [applyPartial, assign1, update, hy]
  have hC1_litA_indep_p : ∀ env vp, C1.evalLit (update env p vp) litA = C1.evalLit env litA := fun env vp =>
    evalLit_eq_below_of_no_var hmin1.1 (Nat.le_of_lt hgp_lt)
      (fun j hj hlt hu => by have := honly_p j hlt hu; omega)
      (fun y hy => update_other env hy vp) hlitA_lt hlitA_ne_p
  have hC1_litA_indep_b : ∀ env vb, C1.evalLit (update env b vb) litA = C1.evalLit env litA := fun env vb =>
    evalLit_eq_below_of_no_var hmin1.1 (Nat.le_of_lt hgp_lt)
      (fun j hj hlt hu => by have := honly_b j hlt hu; omega)
      (fun y hy => update_other env hy vb) hlitA_lt hlitA_ne_b
  have hCR_evalLit_A : ∀ env, CR.evalLit env litA = C1.evalLit env litA := by
    intro env
    cases hw : litA.wire with
    | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | var y => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | gate j =>
      have hj : j < gp := by rw [hw] at hlitA_lt; exact hlitA_lt
      have heq1 : CR.evalLit env litA = C1.evalLit (update env b true) litA := by
        simp only [Circuit.evalLit, Circuit.evalWire, hw, hCR_evalGate_below_gp env j hj]
      rw [heq1, hC1_litA_indep_b env true]
  -- Key property of `litA`: whenever `R env = true`, `CR.evalLit env litA = (env e0 || env eLast)`!
  have hlitA_spec : ∀ env, R env = true → CR.evalLit env litA = (env e0 || env eLast) := by
    intro env hRenv
    rw [hCR_evalLit_A]
    cases hdisj : (env e0 || env eLast)
    · -- `env e0 = false ∧ env eLast = false`: compare `e10` vs `e11`!
      have he0f : env e0 = false := by cases h1 : env e0; rfl; simp [h1] at hdisj
      have helf : env eLast = false := by cases h2 : env eLast; rfl; simp [h2] at hdisj
      let e10 := update (update env p true) b false
      let e11 := update (update env p true) b true
      have hH10 : H e10 = false := by
        cases hc : H e10
        · rfl
        · exfalso
          rcases ((hH_iff _).mp hc).2.1 with h1 | h2 | h3
          · simp [e10, update] at h1
          · dsimp only [e10] at h2
            rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p)] at h2; rw [he0f] at h2; cases h2
          · dsimp only [e10] at h3
            rw [update_other _ (by omega : eLast ≠ b), update_other _ (by omega : eLast ≠ p)] at h3; rw [helf] at h3; cases h3
      have hH11 : H e11 = true := by
        apply (hH_iff _).mpr
        have hR' : R e11 = true := by
          rw [show e11 = update (update env b true) p true from update_comm env (by omega : p ≠ b) true true,
              hR_indep_pb env true true]; exact hRenv
        exact ⟨(hR_iff _).mp hR', Or.inl (by simp [e11, update]), Or.inr (by simp [e11, update])⟩
      cases hA : C1.evalLit env litA
      · rfl
      · exfalso
        have hA10 : C1.evalLit e10 litA = true := by
          dsimp only [e10]; rw [hC1_litA_indep_b, hC1_litA_indep_p, hA]
        have hA11 : C1.evalLit e11 litA = true := by
          dsimp only [e11]; rw [hC1_litA_indep_b, hC1_litA_indep_p, hA]
        have hgb_eq : C1.evalGate e10 gb = C1.evalGate e11 gb := by
          rw [hgb_eval e10, hgb_eval e11, hA10, hA11]
          simp [e10, e11, update, show p ≠ b by omega]
        have hev_eq : C1.eval e10 = C1.eval e11 :=
          evalLit_eq_of_unique_var_agree hmin1.1 honly_b
            (fun y hy => by simp [e10, e11, update, hy]) hgb_eq hmin1.1.2 hno_out_b
        rw [hmin1.2.1] at hev_eq
        change H e10 = H e11 at hev_eq
        rw [hH10, hH11] at hev_eq; cases hev_eq
    · -- `env e0 = true ∨ env eLast = true`: compare `e00` vs `e10`!
      let e00 := update (update env b false) p false
      let e10 := update (update env b false) p true
      have hH00 : H e00 = false := by
        cases hc : H e00
        · rfl
        · exfalso
          rcases ((hH_iff _).mp hc).2.2 with h1 | h2
          · simp [e00, update] at h1
          · dsimp only [e00] at h2
            rw [update_other _ (by omega : b ≠ p), update_same] at h2; cases h2
      have hH10 : H e10 = true := by
        apply (hH_iff _).mpr
        have hR' : R e10 = true := by rw [hR_indep_pb env true false]; exact hRenv
        refine ⟨(hR_iff _).mp hR', ?_, Or.inl (by simp [e10, update])⟩
        rw [Bool.or_eq_true] at hdisj
        rcases hdisj with he0t | helt
        · right; left; dsimp only [e10]; rw [update_other _ (by omega : e0 ≠ p), update_other _ (by omega : e0 ≠ b)]; exact he0t
        · right; right; dsimp only [e10]; rw [update_other _ (by omega : eLast ≠ p), update_other _ (by omega : eLast ≠ b)]; exact helt
      cases hA : C1.evalLit env litA
      · exfalso
        have hA00 : C1.evalLit e00 litA = false := by
          dsimp only [e00]; rw [hC1_litA_indep_p, hC1_litA_indep_b, hA]
        have hA10 : C1.evalLit e10 litA = false := by
          dsimp only [e10]; rw [hC1_litA_indep_p, hC1_litA_indep_b, hA]
        have hgp_eq : C1.evalGate e00 gp = C1.evalGate e10 gp := by
          rw [hgp_eval e00, hgp_eval e10, hA00, hA10]; simp
        have hev_eq : C1.eval e00 = C1.eval e10 :=
          evalLit_eq_of_unique_var_agree hmin1.1 honly_p
            (fun y hy => by simp [e00, e10, update, hy]) hgp_eq hmin1.1.2 hno_out_p
        rw [hmin1.2.1] at hev_eq
        change H e00 = H e10 at hev_eq
        rw [hH00, hH10] at hev_eq; cases hev_eq
      · rfl
  -- Step 4: Fanout-1 of `e0` in `CR` (`|CR| = 5k - 3`) and the 6 witnesses!
  have hdep_R_e0 : DependsOn R e0 := by
    let env : Nat → Bool := fun y => y != 1 && y != e1
    refine ⟨env, ?_⟩
    have hf : R (update env e0 false) = false := by
      cases hc : R (update env e0 false)
      · rfl
      · exfalso
        have h1 := (hR_iff _).mp hc 1 (by omega) (by omega)
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1] at h1
        rcases h1 with a | b' | c
        · rw [update_other _ (by omega : 1 ≠ e0)] at a; simp [env] at a
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at b'; simp [env, e1] at b'
        · rw [show m + 1 + 0 = e0 from rfl, update_same] at c; cases c
    have ht : R (update env e0 true) = true := by
      apply (hR_iff _).mpr
      intro v hv hv0
      by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · left; rw [update_other _ (by omega : v ≠ e0)]; simp [env, hv1, show v ≠ e1 by omega]
    rw [hf, ht]; simp
  have hnc_Re0f : NonConst (restrictFn R e0 false) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : R (update (fun _ => false) e0 false) = false := by
      cases hc : R (update (fun _ => false) e0 false)
      · rfl
      · exfalso
        rcases (hR_iff _).mp hc 1 (by omega) (by omega) with a | b' | c
        · rw [update_other _ (by omega : 1 ≠ e0)] at a; cases a
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at b'; cases b'
        · rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self],
              show m + 1 + 0 = e0 from rfl, update_same] at c; cases c
    have ht : R (update (fun _ => true) e0 false) = true :=
      (hR_iff _).mpr (fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ e0)]))
    rw [hf, ht]; simp
  rcases fanout1_of_restrict_lb (need := 5 * k - 2) (a := true) hCRmin (by omega) hdep_R_e0 hnc_Re0f
    (by exact fcLB_mono hlb_Re0f (by omega))
    with ⟨q1, hq1_lt, hfo_e0, hno_out_e0, huse_q1, hctrl_q1⟩
  have honly_e0 : ∀ j < CR.size, (CR.gate j).usesWire (.var e0) → j = q1 :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hq1_lt hu huse_q1
  let c_q1 := (CR.gate q1).op.ctrlVal
  let litW1 := ((CR.gate q1).otherLit (.var e0)).flip (!c_q1)
  have hlitW1_lt : litW1.wire.lt q1 := Gate.otherLit_lt (hCRwf.1 q1 hq1_lt) (.var e0)
  have hq1_eval : ∀ env, CR.evalGate env q1 = xor (env e0 || CR.evalLit env litW1) (!c_q1) :=
    evalGate_of_ctrl_true hCRwf hq1_lt huse_q1 hctrl_q1
  -- Define the 6 explicit witnesses:
  let wα : Nat → Bool := update (update (fun _ => true) e0 false) eLast false
  let wβ : Nat → Bool := update (update (update (update (fun _ => true) 1 false) e1 false) e0 false) eLast false
  let wβ' : Nat → Bool := update wβ 1 true
  let wz2 : Nat → Bool := update wβ eLast true
  let wz3 : Nat → Bool := update wz2 1 true
  let wγ : Nat → Bool := update (update (update (fun _ => true) 1 false) e0 false) eLast false
  -- Evaluate `R` on each witness and its `e0 = true` partner:
  have hR_wα : R wα = true := (hR_iff _).mpr (fun v hv _ => Or.inl (by
    dsimp only [wα]
    rw [update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0)]))
  have hR_wα1 : R (update wα e0 true) = true := (hR_iff _).mpr (fun v hv _ => Or.inl (by
    dsimp only [wα]
    rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
        update_other _ (by omega : v ≠ e0)]))
  have hR_wβ : R wβ = false := by
    cases hc : R wβ
    · rfl
    · exfalso
      have h1 := (hR_iff _).mp hc 1 (by omega) (by omega)
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1] at h1
      rcases h1 with a | b' | c
      · dsimp only [wβ] at a
        rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0),
            update_other _ (by omega : 1 ≠ e1), update_same] at a; cases a
      · dsimp only [wβ] at b'
        rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
            update_other _ (by omega : e1 ≠ e0), update_same] at b'; cases b'
      · dsimp only [wβ] at c
        rw [show m + 1 + 0 = e0 from rfl, update_other _ (by omega : e0 ≠ eLast), update_same] at c; cases c
  have hR_wβ1 : R (update wβ e0 true) = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; right; right
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
    · left; dsimp only [wβ]
      rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
  have hR_wβ' : R wβ' = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; left; simp [wβ', update]
    · left; dsimp only [wβ', wβ]
      rw [update_other _ hv1, update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
  have hR_wβ'1 : R (update wβ' e0 true) = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; left; rw [update_other _ (by omega : 1 ≠ e0)]; simp [wβ', update]
    · left; dsimp only [wβ', wβ]
      rw [update_other _ (by omega : v ≠ e0), update_other _ hv1, update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
  have hR_wz2 : R wz2 = false := by
    cases hc : R wz2
    · rfl
    · exfalso
      have h1 := (hR_iff _).mp hc 1 (by omega) (by omega)
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1] at h1
      rcases h1 with a | b' | c
      · dsimp only [wz2, wβ] at a
        rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ eLast),
            update_other _ (by omega : 1 ≠ e0), update_other _ (by omega : 1 ≠ e1), update_same] at a; cases a
      · dsimp only [wz2, wβ] at b'
        rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
            update_other _ (by omega : e1 ≠ eLast), update_other _ (by omega : e1 ≠ e0), update_same] at b'; cases b'
      · dsimp only [wz2, wβ] at c
        rw [show m + 1 + 0 = e0 from rfl, update_other _ (by omega : e0 ≠ eLast),
            update_other _ (by omega : e0 ≠ eLast), update_same] at c; cases c
  have hR_wz21 : R (update wz2 e0 true) = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; right; right
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
    · left; dsimp only [wz2, wβ]
      rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0),
          update_other _ (by omega : v ≠ e1), update_other _ hv1]
  have hR_wz3 : R wz3 = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; left; simp [wz3, update]
    · left; dsimp only [wz3, wz2, wβ]
      rw [update_other _ hv1, update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
  have hR_wγ : R wγ = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; right; left
      dsimp only [wγ]; rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
        update_other _ (by omega : e1 ≠ e0), update_other _ (by omega : e1 ≠ 1)]
    · left; dsimp only [wγ]
      rw [update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0), update_other _ hv1]
  have hR_wγ1 : R (update wγ e0 true) = true := by
    apply (hR_iff _).mpr
    intro v hv hv0
    by_cases hv1 : v = 1
    · subst hv1; right; right
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
    · left; dsimp only [wγ]
      rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
          update_other _ (by omega : v ≠ e0), update_other _ hv1]
  -- Evaluate `litA` on `wα, wα1, wβ', wβ'1, wz3, wγ, wγ1`!
  have hA_wα : CR.evalLit wα litA = false := by
    rw [hlitA_spec wα hR_wα]; dsimp only [wα]
    rw [update_other _ (by omega : e0 ≠ eLast), update_same, update_same]; rfl
  have hA_wα1 : CR.evalLit (update wα e0 true) litA = true := by
    rw [hlitA_spec _ hR_wα1, update_same]; rfl
  have hA_wβ' : CR.evalLit wβ' litA = false := by
    rw [hlitA_spec wβ' hR_wβ']; dsimp only [wβ', wβ]
    rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast), update_same,
        update_other _ (by omega : eLast ≠ 1), update_same]; rfl
  have hA_wβ'1 : CR.evalLit (update wβ' e0 true) litA = true := by
    rw [hlitA_spec _ hR_wβ'1, update_same]; rfl
  have hA_wz3 : CR.evalLit wz3 litA = true := by
    rw [hlitA_spec wz3 hR_wz3]; dsimp only [wz3, wz2]
    rw [update_other _ (by omega : eLast ≠ 1), update_same]; simp
  have hA_wγ : CR.evalLit wγ litA = false := by
    rw [hlitA_spec wγ hR_wγ]; dsimp only [wγ]
    rw [update_other _ (by omega : e0 ≠ eLast), update_same, update_same]; rfl
  have hA_wγ1 : CR.evalLit (update wγ e0 true) litA = true := by
    rw [hlitA_spec _ hR_wγ1, update_same]; rfl
  -- Note `litA.wire ≠ .var e0` (since `wα` and `wz3` both have `e0 = false` yet `litA` differs!):
  have hlitA_ne_e0 : litA.wire ≠ .var e0 := by
    intro h
    have h1 : CR.evalLit wα litA = CR.evalLit wz3 litA := by
      simp only [Circuit.evalLit, h, Circuit.evalWire]
      have hα0 : wα e0 = false := by dsimp only [wα]; rw [update_other _ (by omega : e0 ≠ eLast), update_same]
      have hz0 : wz3 e0 = false := by
        dsimp only [wz3, wz2, wβ]
        rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast),
            update_other _ (by omega : e0 ≠ eLast), update_same]
      rw [hα0, hz0]
    rw [hA_wα, hA_wz3] at h1; cases h1
  -- Helper: if `CR.evalLit w litA ≠ CR.evalLit (update w e0 true) litA` OR `R w ≠ R (update w e0 true)`,
  -- then `CR.evalLit w litW1 = false`!
  have hW1_false_of_flip : ∀ w : Nat → Bool,
      (CR.evalLit w litA ≠ CR.evalLit (update w e0 true) litA ∨ R w ≠ R (update w e0 true)) →
      CR.evalLit w litW1 = false := by
    intro w hflip
    cases hW : CR.evalLit w litW1
    · rfl
    · exfalso
      have hW_upd : CR.evalLit (update w e0 true) litW1 = true := by
        refine Eq.trans ?_ hW
        exact (evalLit_eq_below_of_no_var hCRwf (Nat.le_of_lt hq1_lt)
          (fun j hj hlt hu => by have := honly_e0 j hlt hu; omega)
          (fun y hy => (update_other w hy true).symm) hlitW1_lt
          (Gate.otherLit_wire_ne (min_distinct_inputs hCRmin hq1_lt) huse_q1)).symm
      have hq1_eq : CR.evalGate w q1 = CR.evalGate (update w e0 true) q1 := by
        rw [hq1_eval w, hq1_eval (update w e0 true), hW, hW_upd]; simp
      rcases hflip with hAflip | hRflip
      · exact hAflip (evalLit_eq_of_unique_var_agree hCRwf honly_e0
          (fun y hy => (update_other w hy true).symm) hq1_eq hlitA_lt_CR hlitA_ne_e0)
      · exact hRflip (by
          rw [← hCRev]; exact evalLit_eq_of_unique_var_agree hCRwf honly_e0
            (fun y hy => (update_other w hy true).symm) hq1_eq hCRwf.2 hno_out_e0)
  have hW1_wα : CR.evalLit wα litW1 = false := hW1_false_of_flip wα (Or.inl (by rw [hA_wα, hA_wα1]; simp))
  have hW1_wβ : CR.evalLit wβ litW1 = false := hW1_false_of_flip wβ (Or.inr (by rw [hR_wβ, hR_wβ1]; simp))
  have hW1_wβ' : CR.evalLit wβ' litW1 = false := hW1_false_of_flip wβ' (Or.inl (by rw [hA_wβ', hA_wβ'1]; simp))
  have hW1_wz2 : CR.evalLit wz2 litW1 = false := hW1_false_of_flip wz2 (Or.inr (by rw [hR_wz2, hR_wz21]; simp))
  -- Therefore `litW1.wire ≠ .var 1` (`q1` does NOT use `.var 1`!)
  have hlitW1_ne_1 : litW1.wire ≠ .var 1 := by
    intro h
    have h1 : CR.evalLit wα litW1 = xor true litW1.neg := by
      simp only [Circuit.evalLit, h, Circuit.evalWire]
      dsimp only [wα]; rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0)]
    have h2 : CR.evalLit wβ litW1 = xor false litW1.neg := by
      simp only [Circuit.evalLit, h, Circuit.evalWire]
      dsimp only [wβ]
      rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0),
          update_other _ (by omega : 1 ≠ e1), update_same]
    rw [hW1_wα] at h1; rw [hW1_wβ] at h2
    cases hn : litW1.neg <;> rw [hn] at h1 h2 <;> simp at h1 h2
  have hq1_no_1 : ¬ (CR.gate q1).usesWire (.var 1) := by
    intro hu
    have hoth := Gate.otherLit_wire_eq huse_q1 hu (fun e => by have := Wire.var.inj e; omega)
    exact hlitW1_ne_1 hoth
  -- Step 5: Double-Kill under `assign2 e0 true 1 b1` (`b1 ∈ {false, true}`) in `CR`!
  have hdead_cap_b1 : ∀ b1 : Bool, countTrue (deadUnder CR (assign2 e0 true 1 b1)) CR.size ≤ 3 := by
    intro b1
    have hd := deadUnder_lb hCRwf hCRev (assign2 e0 true 1 b1) (by rw [hRe0t_indep_1 b1]; exact hlb_Re0t)
    omega
  have hnc_b1 : ∀ b1 : Bool, NonConst (restrictPartial R (assign2 e0 true 1 b1)) := fun b1 => by
    rw [hRe0t_indep_1 b1]; exact hnc_Re0t
  have hcq1_b1 : ∀ b1 : Bool, constUnder CR (assign2 e0 true 1 b1) q1 = true := fun b1 =>
    constUnder_of_ctrl_var hCRwf (assign2 e0 true 1 b1) hq1_lt huse_q1 (by simp [assign2, hctrl_q1])
  -- `R` depends on `1` (at `wβ` vs `wβ'`), so some gate `qx` uses `.var 1`, and `CR.out.wire ≠ .var 1`!
  have hdep_R_1 : DependsOn R 1 := by
    refine ⟨wβ, ?_⟩
    have h0 : update wβ 1 false = wβ := by
      funext y; by_cases hy : y = 1
      · subst hy; dsimp only [wβ]
        rw [update_same, update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0),
            update_other _ (by omega : 1 ≠ e1), update_same]
      · simp [update, hy]
    rw [h0, show update wβ 1 true = wβ' from rfl, hR_wβ, hR_wβ']; simp
  have hno_out_1 : CR.out.wire ≠ .var 1 := min_out_ne_var hCRmin (by omega) 1
  have hnc_R1t : NonConst (restrictFn R 1 true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : R (update (fun _ => false) 1 true) = false := by
      cases hc : R (update (fun _ => false) 1 true)
      · rfl
      · exfalso
        rcases (hR_iff _).mp hc 2 (by omega) (by omega) with a | b' | c
        · rw [update_other _ (by omega : (2 : Nat) ≠ 1)] at a; cases a
        · rw [update_other _ (by omega : m + 1 + 2 ≠ 1)] at b'; cases b'
        · rw [update_other _ (by omega : m + 1 + (2 + m - 1) % m ≠ 1)] at c; cases c
    have ht : R (update (fun _ => true) 1 true) = true := (hR_iff _).mpr (fun v _ _ => Or.inl (by by_cases h : v = 1 <;> simp [update, h]))
    rw [hf, ht]; simp
  rcases essential_var_in_gate hCRwf hCRev hdep_R_1 ⟨true, hnc_R1t⟩ with ⟨qx0, hqx0_lt, huse_qx0⟩
  rcases exists_consumer_of_constUnder hCRmin (assign2 e0 true 1 false) (hnc_b1 false) hq1_lt (hcq1_b1 false)
    with ⟨s1_0, hq1_lt_s1, hs1_lt, huse_s1⟩
  -- Split into Case 1 (`∃ s*` using both `.gate q1` and `.var 1`) vs Case 2 (no such `s*`)!
  by_cases hcase1 : ∃ s < CR.size, (CR.gate s).usesWire (.gate q1) ∧ (CR.gate s).usesWire (.var 1)
  · -- **Case 1:** `s*` uses both `.gate q1` and `.var 1`!
    rcases hcase1 with ⟨sStar, hsStar_lt, huse_sStar_q1, huse_sStar_1⟩
    let σ0 := assign2 e0 true 1 false
    have hq1_lt_sStar : q1 < sStar := gate_lt_of_uses_gate hCRwf hsStar_lt huse_sStar_q1
    have hcsStar : constUnder CR σ0 sStar = true :=
      constUnder_of_uses_two_wireConst hCRwf σ0 hsStar_lt (by simp) huse_sStar_q1 huse_sStar_1
        (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 false)
        (by simp [wireConstUnder, σ0, assign2, show (1 : Nat) ≠ e0 by omega])
    rcases exists_consumer_of_constUnder hCRmin σ0 (hnc_b1 false) hsStar_lt hcsStar
      with ⟨s', hsStar_lt_s', hs'_lt, huse_s'⟩
    have hnd3 : [q1, sStar, s'].Nodup := by simp [show q1 ≠ sStar by omega, show q1 ≠ s' by omega, show sStar ≠ s' by omega]
    have hlt3 : ∀ x ∈ [q1, sStar, s'], x < CR.size := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3 : ∀ x ∈ [q1, sStar, s'], deadUnder CR σ0 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder (hcq1_b1 false)
      · exact deadUnder_of_constUnder hcsStar
      · exact deadUnder_of_uses_constUnder hsStar_lt hcsStar huse_s'
    -- Consequence 1: NO gate `< sStar` uses `.var 1`!
    have hno_1_below : ∀ j < sStar, j < CR.size → ¬ (CR.gate j).usesWire (.var 1) := by
      intro j hj hj_lt huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hj_lt
        (deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse)
      simp at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hq1_no_1 huse
      · omega
      · omega
    -- Consequence 2: `sStar` is the UNIQUE consumer of `q1`!
    have honly_q1 : ∀ j < CR.size, (CR.gate j).usesWire (.gate q1) → j = sStar := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hj
        (deadUnder_of_uses_constUnder hq1_lt (hcq1_b1 false) huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · have hlt := gate_lt_of_uses_gate hCRwf hj huse; omega
      · exact h2
      · -- If `s'` also uses `q1`, then `s'` has BOTH `q1` and `sStar` constant under `σ0`, killing a 4th gate `s''`!
        subst h3
        have hcs' : constUnder CR σ0 j = true :=
          constUnder_of_uses_two_wireConst hCRwf σ0 hj
            (fun e => by have := Wire.gate.inj e; omega) huse huse_s'
            (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 false)
            (by simp [wireConstUnder, hsStar_lt, hcsStar])
        rcases exists_consumer_of_constUnder hCRmin σ0 (hnc_b1 false) hj hcs'
          with ⟨s'', hs'_lt_s'', hs''_lt, huse_s''⟩
        have hmem'' := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hs''_lt
          (deadUnder_of_uses_constUnder hj hcs' huse_s'')
        simp at hmem''
        rcases hmem'' with h1' | h2' | h3' <;> omega
    -- Split on `litA.wire = .gate q1` vs `litA.wire ≠ .gate q1`:
    by_cases hAq1 : litA.wire = .gate q1
    · -- Subcase 1a: `litA.wire = .gate q1` → `wz2` vs `wz3`!
      have hnegA : litA.neg = !c_q1 := by
        have h1 : CR.evalLit (update wα e0 true) litA = xor c_q1 litA.neg := by
          simp only [Circuit.evalLit, hAq1, Circuit.evalWire, hq1_eval, update_same]
          cases c_q1 <;> rfl
        rw [hA_wα1] at h1
        cases hc : c_q1 <;> cases hn : litA.neg <;> simp [hc, hn] at h1 ⊢
      have hW1_wz3 : CR.evalLit wz3 litW1 = false := by
        rw [← hW1_wz2]
        exact (evalLit_eq_below_of_no_var hCRwf (Nat.le_of_lt hsStar_lt) hno_1_below
          (fun y hy => (update_other wz2 hy true).symm) (Wire.lt_mono hlitW1_lt (Nat.le_of_lt hq1_lt_sStar))
          hlitW1_ne_1).symm
      have hA_wz3_f : CR.evalLit wz3 litA = false := by
        rw [Circuit.evalLit, hAq1, Circuit.evalWire, hq1_eval, hW1_wz3, hnegA]
        have he0_z3 : wz3 e0 = false := by
          dsimp only [wz3, wz2, wβ]
          rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast),
              update_other _ (by omega : e0 ≠ eLast), update_same]
        rw [he0_z3]; cases c_q1 <;> rfl
      rw [hA_wz3] at hA_wz3_f; cases hA_wz3_f
    · -- Subcase 1b: `litA.wire ≠ .gate q1` → `wα` (if `cx = true`) or `wγ` (if `cx = false`)!
      let cx := (CR.gate sStar).ctrlOfWire (.var 1)
      let w := if cx then wα else wγ
      have hw_1 : w 1 = cx := by
        cases hcx : cx
        · simp only [w, hcx, Bool.false_eq_true, ite_false]
          dsimp only [wγ]
          rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0), update_same]
        · simp only [w, hcx, ite_true]
          dsimp only [wα]
          rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0)]
      have hw_A_flip : CR.evalLit w litA ≠ CR.evalLit (update w e0 true) litA := by
        cases hcx : cx
        · simp only [w, hcx, Bool.false_eq_true, ite_false]; rw [hA_wγ, hA_wγ1]; simp
        · simp only [w, hcx, ite_true]; rw [hA_wα, hA_wα1]; simp
      have hsStar_eq : CR.evalGate w sStar = CR.evalGate (update w e0 true) sStar := by
        have hconst_sStar : constUnder CR (assign1 1 cx) sStar = true :=
          constUnder_of_ctrl_var hCRwf (assign1 1 cx) hsStar_lt huse_sStar_1 (by simp [assign1, cx])
        rw [constUnder_iff] at hconst_sStar
        rcases hconst_sStar with ⟨bv, hbv⟩
        have h1 : applyPartial (assign1 1 cx) w = w := by
          funext y; by_cases hy : y = 1
          · subst hy; simp [applyPartial, assign1, hw_1]
          · simp [applyPartial, assign1, hy]
        have h2 : applyPartial (assign1 1 cx) (update w e0 true) = update w e0 true := by
          funext y; by_cases hy : y = 1
          · subst hy; simp [applyPartial, assign1, update_other w (by omega : 1 ≠ e0), hw_1]
          · simp [applyPartial, assign1, hy]
        calc CR.evalGate w sStar
            = CR.evalGate (applyPartial (assign1 1 cx) w) sStar := by rw [h1]
          _ = bv := hbv w
          _ = CR.evalGate (applyPartial (assign1 1 cx) (update w e0 true)) sStar := (hbv (update w e0 true)).symm
          _ = CR.evalGate (update w e0 true) sStar := by rw [h2]
      exact hw_A_flip (evalLit_eq_of_chain_agree hCRwf honly_e0 honly_q1
        (fun y hy => (update_other w hy true).symm) hsStar_eq hlitA_lt_CR hlitA_ne_e0 hAq1)
  · -- **Case 2:** No gate uses both `.gate q1` and `.var 1`!
    let σ0 := assign2 e0 true 1 false
    have hqx0_ne_q1 : qx0 ≠ q1 := fun e => hq1_no_1 (e ▸ huse_qx0)
    have hqx0_ne_s1 : qx0 ≠ s1_0 := fun e => hcase1 ⟨s1_0, hs1_lt, huse_s1, e ▸ huse_qx0⟩
    have hnd3 : [q1, s1_0, qx0].Nodup := by
      simp [show q1 ≠ s1_0 by omega, Ne.symm hqx0_ne_q1, Ne.symm hqx0_ne_s1]
    have hlt3 : ∀ x ∈ [q1, s1_0, qx0], x < CR.size := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3_0 : ∀ x ∈ [q1, s1_0, qx0], deadUnder CR σ0 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder (hcq1_b1 false)
      · exact deadUnder_of_uses_constUnder hq1_lt (hcq1_b1 false) huse_s1
      · exact deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse_qx0
    -- `qx0` is the UNIQUE gate using `.var 1`!
    have honly_1 : ∀ j < CR.size, (CR.gate j).usesWire (.var 1) → j = qx0 := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3_0 (hdead_cap_b1 false) hj
        (deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact (hq1_no_1 (h1 ▸ huse)).elim
      · exact (hcase1 ⟨s1_0, hs1_lt, huse_s1, h2 ▸ huse⟩).elim
      · exact h3
    -- Now apply `σc := assign2 e0 true 1 cx` where `cx` is the controlling value of `1` at `qx0`!
    let cx := (CR.gate qx0).ctrlOfWire (.var 1)
    let σc := assign2 e0 true 1 cx
    have hcqx_c : constUnder CR σc qx0 = true :=
      constUnder_of_ctrl_var hCRwf σc hqx0_lt huse_qx0 (by simp [σc, assign2, show (1 : Nat) ≠ e0 by omega, cx])
    have hqx0_ne_out : CR.out.wire ≠ .gate qx0 := constUnder_not_out hCRev σc (hnc_b1 cx) hcqx_c
    have hP3_c : ∀ x ∈ [q1, s1_0, qx0], deadUnder CR σc x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder (hcq1_b1 cx)
      · exact deadUnder_of_uses_constUnder hq1_lt (hcq1_b1 cx) huse_s1
      · exact deadUnder_of_constUnder hcqx_c
    -- Every consumer of `qx0` MUST be `q1`!
    have honly_qx0 : ∀ j < CR.size, (CR.gate j).usesWire (.gate qx0) → j = q1 := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3_c (hdead_cap_b1 cx) hj
        (deadUnder_of_uses_constUnder hqx0_lt hcqx_c huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact h1
      · -- If `s1_0` uses `qx0`, then `s1_0` uses BOTH `q1` and `qx0`, killing a 4th gate `s1'`!
        subst h2
        have hcs1 : constUnder CR σc j = true :=
          constUnder_of_uses_two_wireConst hCRwf σc hj
            (fun e => hqx0_ne_q1 (Wire.gate.inj e).symm) huse_s1 huse
            (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 cx)
            (by simp [wireConstUnder, hqx0_lt, hcqx_c])
        rcases exists_consumer_of_constUnder hCRmin σc (hnc_b1 cx) hj hcs1
          with ⟨s1', hs1_lt_s1', hs1'_lt, huse_s1'⟩
        have hmem' := mem_of_countTrue_eq_list hnd3 hlt3 hP3_c (hdead_cap_b1 cx) hs1'_lt
          (deadUnder_of_uses_constUnder hj hcs1 huse_s1')
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
        have hqx0_lt_s1 : qx0 < j := gate_lt_of_uses_gate hCRwf hj huse
        rcases hmem' with h1' | h2' | h3' <;> omega
      · have hlt := gate_lt_of_uses_gate hCRwf hj huse; omega
    -- Now compare `wβ` and `wβ' = update wβ 1 true`: `q1` agrees on both!
    have hq1_eq : CR.evalGate wβ q1 = CR.evalGate wβ' q1 := by
      rw [hq1_eval wβ, hq1_eval wβ', hW1_wβ, hW1_wβ']
      have he0_eq : wβ e0 = wβ' e0 := (update_other wβ (by omega : e0 ≠ 1) true).symm
      rw [he0_eq]
    have hev_eq : CR.eval wβ = CR.eval wβ' :=
      evalLit_eq_of_chain_agree hCRwf honly_1 honly_qx0
        (fun y hy => (update_other wβ hy true).symm) hq1_eq hCRwf.2 hno_out_1 hqx0_ne_out
    rw [hCRev, hR_wβ, hR_wβ'] at hev_eq; cases hev_eq

/-! ## Section 4: Lemma 4C — Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem -/

theorem sumNat_const_one (n : Nat) : sumNat (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumNat, ih]

theorem sumNat_ind_le_one (P : Nat → Prop) [DecidablePred P] (n : Nat)
    (huniq : ∀ i < n, ∀ j < n, P i → P j → i = j) :
    sumNat (fun i => if P i then 1 else 0) n ≤ 1 := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    by_cases hPm : P m
    · have hzero : sumNat (fun i => if P i then 1 else 0) m = 0 := by
        rw [sumNat_eq_zero_iff]; intro i hi
        have hni : ¬ P i := fun hPi => by
          have := huniq i (by omega) m (by omega) hPi hPm; omega
        simp [hni]
      simp [hPm, hzero]
    · simp only [hPm, ite_false, Nat.add_zero]
      exact ih (fun i hi j hj => huniq i (by omega) j (by omega))

theorem sumNat_ge_two_of_ne (f : Nat → Nat) {n a b : Nat}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) (hfa : 1 ≤ f a) (hfb : 1 ≤ f b) :
    2 ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases ham : a = m
    · subst ham
      have := sumNat_ge_of_elem (f := f) (show b < a by omega)
      omega
    · by_cases hbm : b = m
      · subst hbm
        have := sumNat_ge_of_elem (f := f) (show a < b by omega)
        omega
      · have := ih (by omega) (by omega)
        omega

theorem eq_one_of_sumNat_le {f : Nat → Nat} {n : Nat}
    (hge : ∀ i < n, 1 ≤ f i) (hle : sumNat f n ≤ n) : ∀ i < n, f i = 1 := by
  induction n with
  | zero => intro _ h; omega
  | succ m ih =>
    simp only [sumNat] at hle
    have hsum_ge : m ≤ sumNat f m := by
      have := sumNat_le (f := fun _ => 1) (g := f) (n := m) (fun i hi => hge i (by omega))
      rw [sumNat_const_one] at this; exact this
    have hfm : f m = 1 := by have := hge m (Nat.lt_succ_self m); omega
    intro i hi
    by_cases him : i = m
    · subst him; exact hfm
    · exact ih (fun j hj => hge j (by omega)) (by omega) i (by omega)

theorem attachLeaves_phi_of_deg2 (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hdeg : G0.deg u = 2) (hdel_n : 1 ≤ (G0.deleteVertex u hu).n) {r : Nat} (hr : 1 ≤ r) :
    (attachLeaves G0 u hu r).phi = (G0.deleteVertex u hu).phi + 3 * r + 4 := by
  unfold FinGraph.phi
  rw [attachLeaves_n, attachLeaves_edges_length, attachLeaves_nu_of_deleteVertex G0 u hu hr]
  have hdel_n_eq : (G0.deleteVertex u hu).n = G0.n - 1 := rfl
  have hdel_e : (G0.deleteVertex u hu).edges.length + 2 = G0.edges.length := by
    have := deleteVertex_edges_length G0 u hu; omega
  have hnu_del : 2 * (G0.deleteVertex u hu).nu ≤ (G0.deleteVertex u hu).n :=
    two_mul_nu_le_n (G0.deleteVertex u hu)
  omega

theorem exists_edge_incident_of_deg_pos (G0 : FinGraph) (u : Nat) (hpos : 0 < G0.deg u) :
    ∃ (j0 : Nat) (hj0 : j0 < G0.edges.length), edgeIncident (G0.edges[j0]'hj0) u = true := by
  unfold FinGraph.deg at hpos
  cases hinc : incidentEdgeIdxs G0.edges u with
  | nil => rw [hinc] at hpos; simp at hpos
  | cons j0 rest =>
    have hmem : j0 ∈ incidentEdgeIdxsAux G0.edges 0 u := by
      change j0 ∈ incidentEdgeIdxs G0.edges u; rw [hinc]; exact List.mem_cons_self ..
    rcases (mem_incidentEdgeIdxsAux_iff G0.edges 0 u j0).mp hmem with ⟨_, hj0, hedge⟩
    exact ⟨j0, by simpa using hj0, by simpa using hedge⟩

/-- **Lemma 4C (Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem, Full `FC`):**
    Let `G0` be any simple graph with a vertex `u < G0.n` of degree `2`, `1 ≤ (G0 - u).n`,
    and `FcLB (protectedFn (G0 - u)) (G0 - u).phi`.
    If the 1-leaf attachment `G1 := attachLeaves G0 u hu 1` satisfies BOTH
      `FcLB (protectedFn G1) G1.phi` and
      `FcLB (restrictFn (protectedFn G1) u false) (G1.phi - 1)`,
    then EVERY `r`-leaf attachment `attachLeaves G0 u hu r` (`r ≥ 1`) satisfies BOTH
      `FcLB (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi` and
      `FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false) ((attachLeaves G0 u hu r).phi - 1)`. -/
theorem lemma_4C_zero_slack_dag_cycle (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hdeg : G0.deg u = 2)
    (hdel_n : 1 ≤ (G0.deleteVertex u hu).n)
    (hdel_lb : FcLB (protectedFn (G0.deleteVertex u hu)) (G0.deleteVertex u hu).phi)
    (hbase_full : FcLB (protectedFn (attachLeaves G0 u hu 1)) (attachLeaves G0 u hu 1).phi)
    (hbase_pin : FcLB (restrictFn (protectedFn (attachLeaves G0 u hu 1)) u false)
                      ((attachLeaves G0 u hu 1).phi - 1)) :
    ∀ r ≥ 1,
      FcLB (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false)
           ((attachLeaves G0 u hu r).phi - 1) := by
  have hG0n_ge2 : 2 ≤ G0.n := by
    have : (G0.deleteVertex u hu).n = G0.n - 1 := rfl; omega
  have hnc_G0_true : NonConst (restrictFn (protectedFn G0) u true) := by
    let v0 := if u = 0 then 1 else 0
    have hv0_lt : v0 < G0.n := by unfold v0; split <;> omega
    have hv0_ne : v0 ≠ u := by unfold v0; split <;> omega
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : protectedFn G0 (update (fun _ => false) u true) = false := by
      cases hc : protectedFn G0 (update (fun _ => false) u true)
      · rfl
      · exfalso
        rcases (protectedFn_iff G0 _).mp hc v0 hv0_lt with h1 | ⟨j, _, _, h2⟩
        · rw [update_other _ hv0_ne] at h1; cases h1
        · rw [update_other _ (by omega : G0.n + j ≠ u)] at h2; cases h2
    have ht : protectedFn G0 (update (fun _ => true) u true) = true :=
      (protectedFn_iff G0 _).mpr (fun v _ => Or.inl (by by_cases h : v = u <;> simp [update, h]))
    rw [hf, ht]; simp
  have hlb_G0_true : FcLB (restrictFn (protectedFn G0) u true) ((G0.deleteVertex u hu).phi + 2) := by
    have h := fcLB_restrict_switch_true_of_deleteVertex (G := G0) (u := u) hu hdel_lb
    rw [hdeg] at h; exact h
  rcases exists_edge_incident_of_deg_pos G0 u (by omega) with ⟨j0, hj0_lt, hj0_inc⟩
  -- Helper: from `x_u = 0` pin LB, `PIN_1(x_u = 0)` lifts to the full LB!
  have hlift : ∀ m ≥ 1,
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu m)) u false)
           ((attachLeaves G0 u hu m).phi - 1) →
      FcLB (protectedFn (attachLeaves G0 u hu m)) (attachLeaves G0 u hu m).phi := by
    intro m hm hpin
    have hphi_eq := attachLeaves_phi_of_deg2 G0 u hu hdeg hdel_n hm
    have hdep_u : DependsOn (protectedFn (attachLeaves G0 u hu m)) u :=
      protectedFn_dependsOn_switch (by rw [attachLeaves_n]; omega)
    have hnc_u0 : NonConst (restrictFn (protectedFn (attachLeaves G0 u hu m)) u false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn]
      have hf : protectedFn (attachLeaves G0 u hu m) (update (fun _ => false) u false) = false := by
        cases hc : protectedFn (attachLeaves G0 u hu m) (update (fun _ => false) u false)
        · rfl
        · exfalso
          rcases ((protectedFn_attachLeaves_iff G0 u hu m _).mp hc).2.2 0 (by omega) with h1 | h2
          · rw [update_other _ (by omega : G0.n + 0 ≠ u)] at h1; cases h1
          · rw [update_other _ (by omega : G0.n + m + G0.edges.length + 0 ≠ u)] at h2; cases h2
      have ht : protectedFn (attachLeaves G0 u hu m) (update (fun _ => true) u false) = true := by
        apply (protectedFn_attachLeaves_iff G0 u hu m _).mpr
        exact ⟨fun v _ hvu => Or.inl (by rw [update_other _ hvu]),
               Or.inr (Or.inr ⟨0, by omega, by rw [update_other _ (by omega : G0.n + m + G0.edges.length + 0 ≠ u)]⟩),
               fun k _ => Or.inl (by rw [update_other _ (by omega : G0.n + k ≠ u)])⟩
      rw [hf, ht]; simp
    exact fcLB_mono (pin1_add hdep_u hnc_u0 hpin) (by omega)
  -- Induct on `r ≥ 1`!
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => exact ⟨hbase_full, hbase_pin⟩
    | succ r0 =>
      let r1 := r0 + 1
      have hr1 : 1 ≤ r1 := by omega
      rcases ih hr1 with ⟨hlb_r_full, hlb_r_pin⟩
      let N := r1 + 1
      have hN2 : 2 ≤ N := by omega
      let G := attachLeaves G0 u hu N
      let F := restrictFn (protectedFn G) u false
      let σ := attachLeavesSigma G0 N
      let xi (i : Nat) := G0.n + i
      let ei (i : Nat) := G.n + G0.edges.length + i
      have hGn : G.n = G0.n + N := rfl
      have hphi_r := attachLeaves_phi_of_deg2 G0 u hu hdeg hdel_n hr1
      have hphi_N := attachLeaves_phi_of_deg2 G0 u hu hdeg hdel_n (by omega : 1 ≤ N)
      let B0_pin := (attachLeaves G0 u hu r1).phi - 1
      have hB0_eq : B0_pin = (G0.deleteVertex u hu).phi + 3 * r1 + 3 := by dsimp only [B0_pin]; omega
      have hGphi_sub : G.phi - 1 = B0_pin + 3 := by
        dsimp only [G]; rw [hphi_N, hB0_eq]; dsimp only [N]; omega
      -- Prove `FcLB F (G.phi - 1)` by contradiction!
      suffices hpinN : FcLB F (G.phi - 1) from ⟨hlift N (by omega) hpinN, hpinN⟩
      apply Classical.byContradiction
      intro hnot
      rw [hGphi_sub] at hnot
      rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
      -- Step 1–3: Shared U-Avoiding Wire-Counting Core (`attachLeaves_wire_count`)!
      rcases attachLeaves_wire_count G0 u hu hr1 (B0_pin := B0_pin)
        (fcLB_mono hlb_r_full (by dsimp only [B0_pin]; rw [hphi_r]; omega))
        hlb_r_pin
        hnc_G0_true hmin hsz
        with ⟨g, h, hg_spec, hh_spec, hpair_disj, hU_sub, hwc⟩
      let U := attachLeavesU N g h
      let H := attachLeavesH N h
      let S' : Nat → Bool := fun k => constUnder C σ k && !U k
      let Sstar : Nat → Bool := fun k => S' k && decide (ReachesOutAvoiding C U k)
      let Sdead : Nat → Bool := fun k => S' k && !decide (ReachesOutAvoiding C U k)
      let T : Nat → Bool := fun k => Sstar k || frontierUnder C σ k
      change ∀ i < N, g i < C.size ∧ fanout C (.var (xi i)) = 1 ∧ C.out.wire ≠ .var (xi i) ∧
        (C.gate (g i)).usesWire (.var (xi i)) ∧ (C.gate (g i)).ctrlOfWire (.var (xi i)) = false at hg_spec
      change ∀ i < N, h i < C.size ∧ fanout C (.var (ei i)) = 1 ∧ C.out.wire ≠ .var (ei i) ∧
        (C.gate (h i)).usesWire (.var (ei i)) ∧ (C.gate (h i)).ctrlOfWire (.var (ei i)) = true at hh_spec
      change ∀ i < N, ∀ j < N, (i ≠ j → g i ≠ g j) ∧ (i ≠ j → h i ≠ h j) ∧ g i ≠ h j at hpair_disj
      change ∀ k < C.size, U k = true → constUnder C σ k = true at hU_sub
      change 3 * N + countTrue Sdead C.size +
        sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size ≤
        countTrue (deadUnder C σ) C.size at hwc
      -- Under `σ`, `F|_σ` is `restrictFn (protectedFn G0) u true`, giving `|deadUnder| ≤ 3 * N` → ZERO SLACK!
      rcases attachLeaves_restrict_sigma G0 u hu (by omega : 1 ≤ N) with ⟨φσ, hφσ⟩
      have hnc_Fσ : NonConst (restrictPartial F σ) := nonConst_of_var_equiv φσ hnc_G0_true hφσ
      have hlb_Fσ : FcLB (restrictPartial F σ) ((G0.deleteVertex u hu).phi + 2) :=
        fcLB_of_var_equiv φσ hlb_G0_true hφσ
      have hdead_lb : (G0.deleteVertex u hu).phi + 2 + countTrue (deadUnder C σ) C.size ≤ C.size :=
        deadUnder_lb hmin.1 hmin.2.1 σ hlb_Fσ
      have hdead_cap : countTrue (deadUnder C σ) C.size ≤ 3 * N := by dsimp only [N]; omega
      have hSdead_zero : countTrue Sdead C.size = 0 := by omega
      have hfan_zero : sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size = 0 := by omega
      have hSdead_false : ∀ v < C.size, Sdead v = false :=
        (countTrue_eq_zero_iff Sdead C.size).mp hSdead_zero
      have hU_gi : ∀ i < N, U (g i) = true := fun i hi =>
        List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      have hH_gi : ∀ i < N, H (g i) = false := by
        intro i hi
        cases hHg : H (g i)
        · rfl
        · exfalso
          rcases List.mem_map.mp (List.contains_iff_mem.mp hHg) with ⟨k, hk, hkg⟩
          exact (hpair_disj i hi k (List.mem_range.mp hk)).2.2 hkg.symm
      have hfan_T_gi : ∀ i < N, fanoutInto C T (g i) = 0 := by
        intro i hi
        have hz := (sumNat_eq_zero_iff _ C.size).mp hfan_zero (g i) (hg_spec i hi).1
        simp only [hU_gi i hi, hH_gi i hi, Bool.not_false, Bool.and_true, ite_true] at hz
        exact hz
      -- Uniqueness helpers for `xi i` and `ei i`:
      have honly_xi : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (xi i)) → j = g i :=
        fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hg_spec i hi).2.1; omega)
          hj (hg_spec i hi).1 hu' (hg_spec i hi).2.2.2.1
      have honly_ei : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (ei i)) → j = h i :=
        fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hh_spec i hi).2.1; omega)
          hj (hh_spec i hi).1 hu' (hh_spec i hi).2.2.2.1
      -- Step 4: Every consumer `v` of `g i` has `U v = true`!
      have hcons_g_in_U : ∀ i < N, ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → U v = true := by
        intro i hi v hv huse
        cases hUv : U v
        · exfalso
          have hgi_lt := (hg_spec i hi).1
          have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi_lt (hU_gi i hi)
          have hTv : T v = true := by
            simp only [T, Bool.or_eq_true]
            cases hcv : constUnder C σ v
            · right
              simp only [frontierUnder, hcv, Bool.not_false, Bool.true_and, Bool.or_eq_true]
              rcases huse with hl | hr
              · left; simp [hl, wireConstUnder, hgi_lt, hcgi]
              · right; simp [hr, wireConstUnder, hgi_lt, hcgi]
            · left
              have hSdv := hSdead_false v hv
              have hS'v : S' v = true := by simp [S', hcv, hUv]
              simp only [Sdead, hS'v, Bool.true_and, Bool.not_eq_false'] at hSdv
              simp [Sstar, hS'v, hSdv]
          have hpos : 1 ≤ fanoutInto C T (g i) := by
            have hslot : 1 ≤ (if T v then slotUses (C.gate v) (.gate (g i)) else 0) := by
              simp only [hTv, ite_true, slotUses]
              rcases huse with hl | hr
              · simp [hl]
              · simp [hr]
            exact Nat.le_trans hslot (sumNat_ge_of_elem
              (f := fun w => if T w then slotUses (C.gate w) (.gate (g i)) else 0) hv)
          have hz := hfan_T_gi i hi
          omega
        · rfl
      -- Step 5: NO `g i` feeds ANY `g j`!
      have hno_g_to_g : ∀ i < N, ∀ j < N, ¬ (C.gate (g j)).usesWire (.gate (g i)) := by
        intro i hi j hj huse
        have hgi := hg_spec i hi
        have hgj := hg_spec j hj
        have hgi_lt_gj : g i < g j := gate_lt_of_uses_gate hmin.1 hgj.1 huse
        have hij : i ≠ j := fun e => by subst e; omega
        let c_gi := (C.gate (g i)).op.ctrlVal
        let c_gj := (C.gate (g j)).op.ctrlVal
        let litA_i := ((C.gate (g i)).otherLit (.var (xi i))).flip c_gi
        have hlitA_lt : litA_i.wire.lt (g i) := Gate.otherLit_lt (hmin.1.1 (g i) hgi.1) (.var (xi i))
        have hlitA_ne_xi : litA_i.wire ≠ .var (xi i) :=
          Gate.otherLit_wire_ne (min_distinct_inputs hmin hgi.1) hgi.2.2.2.1
        have hlitA_ne_xj : litA_i.wire ≠ .var (xi j) := fun heq => by
          have huse_xj : (C.gate (g i)).usesWire (.var (xi j)) := by
            dsimp only [litA_i, Lit.flip] at heq; unfold Gate.otherLit at heq
            split at heq
            · exact Or.inr heq
            · exact Or.inl heq
          have := honly_xi j hj (g i) hgi.1 huse_xj; omega
        have hgi_eval : ∀ env, C.evalGate env (g i) = xor (env (xi i) && C.evalLit env litA_i) c_gi :=
          evalGate_of_ctrl_false hmin.1 hgi.1 hgi.2.2.2.1 hgi.2.2.2.2
        have hgj_other_wire : ((C.gate (g j)).otherLit (.var (xi j))).wire = .gate (g i) :=
          Gate.otherLit_wire_eq hgj.2.2.2.1 huse (by simp)
        let neg_gi := (((C.gate (g j)).otherLit (.var (xi j))).flip c_gj).neg
        have hgj_eval : ∀ env, C.evalGate env (g j) =
            xor (env (xi j) && xor (env (xi i) && C.evalLit env litA_i) (xor c_gi neg_gi)) c_gj := by
          intro env
          rw [evalGate_of_ctrl_false hmin.1 hgj.1 hgj.2.2.2.1 hgj.2.2.2.2 env]
          congr 1; congr 1
          rw [Circuit.evalLit]
          simp only [neg_gi, Lit.flip, hgj_other_wire, Circuit.evalWire, hgi_eval env]
          exact Bool.xor_assoc _ _ _
        cases hp : xor c_gi neg_gi
        · -- `pol = false`: under `xi i = false`, `g j` is constant, contradicting `DependsOn (F|_{xi i = false}) (xi j)`!
          have hcgj : constUnder C (assign1 (xi i) false) (g j) = true := by
            rw [constUnder_iff]
            refine ⟨c_gj, fun env => ?_⟩
            rw [hgj_eval, hp]; simp [applyPartial, assign1]
          have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 (xi i) false) hgj.1
            (honly_xi j hj) hgj.2.2.1 hcgj
          rw [hmin.2.1, restrictPartial_assign1] at hnd
          apply hnd
          let env : Nat → Bool := fun y => y != ei j
          refine ⟨env, ?_⟩
          simp only [F, restrictFn]
          have hf : protectedFn G (update (update (update env (xi j) false) (xi i) false) u false) = false := by
            cases hc : protectedFn G (update (update (update env (xi j) false) (xi i) false) u false)
            · rfl
            · exfalso
              rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 j hj with h1 | h2
              · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
                rw [update_other _ (by dsimp only [xi]; omega : xi j ≠ u),
                    update_other _ (by dsimp only [xi]; omega : xi j ≠ xi i), update_same] at h1
                cases h1
              · have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei j ≠ u),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei j ≠ xi i),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei j ≠ xi j)] at h2
                simp [env] at h2
          have ht : protectedFn G (update (update (update env (xi j) true) (xi i) false) u false) = true := by
            apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
            refine ⟨fun v hv hvu => Or.inl (by
                      rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega : v ≠ xi i),
                          update_other _ (by dsimp only [xi]; omega : v ≠ xi j)]
                      simp [env, show v ≠ ei j by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inr ⟨i, hi, by
                      have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]
                      rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                          update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i),
                          update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi j)]
                      simp [env, show ei i ≠ ei j by dsimp only [ei]; omega]⟩),
                    fun k hk => ?_⟩
            by_cases hki : k = i
            · subst hki; right
              have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he]
              rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei k ≠ u),
                  update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei k ≠ xi k),
                  update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei k ≠ xi j)]
              simp [env, show ei k ≠ ei j by dsimp only [ei]; omega]
            · by_cases hkj : k = j
              · subst hkj; left
                have hx : G0.n + k = xi k := rfl; rw [hx]
                rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ u),
                    update_other _ (by dsimp only [xi]; omega : xi k ≠ xi i), update_same]
              · left
                have hx : G0.n + k = xi k := rfl; rw [hx]
                rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ u),
                    update_other _ (by dsimp only [xi]; omega : xi k ≠ xi i),
                    update_other _ (by dsimp only [xi]; omega : xi k ≠ xi j)]
                simp [env, show xi k ≠ ei j by dsimp only [xi, ei]; rw [hGn]; omega]
          rw [hf, ht]; simp
        · -- `pol = true`: use `env0` (`ei i = false, ei j = false`, all else `true`)!
          let env0 : Nat → Bool := fun y => (y != ei i) && (y != ei j)
          let e01 := update (update env0 (xi j) true) (xi i) false
          let e11 := update (update env0 (xi j) true) (xi i) true
          let e10 := update (update env0 (xi i) true) (xi j) false
          have hF_e01 : F e01 = false := by
            cases hc : F e01
            · rfl
            · exfalso
              simp only [F, restrictFn] at hc
              rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 i hi with h1 | h2
              · have hx : G0.n + i = xi i := rfl; rw [hx] at h1; dsimp only [e01] at h1
                rw [update_other _ (by dsimp only [xi]; omega : xi i ≠ u), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2; dsimp only [e01] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi j)] at h2
                simp [env0] at h2
          have hF_e11 : F e11 = true := by
            simp only [F, restrictFn]
            apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
            refine ⟨fun v hv hvu => Or.inl (by
                      dsimp only [e11]
                      rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega : v ≠ xi i),
                          update_other _ (by dsimp only [xi]; omega : v ≠ xi j)]
                      simp [env0, show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega,
                            show v ≠ ei j by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inl ⟨j0, hj0_lt, hj0_inc, by
                      dsimp only [e11]
                      rw [update_other _ (by omega : G0.n + N + j0 ≠ u),
                          update_other _ (by dsimp only [xi]; omega : G0.n + N + j0 ≠ xi i),
                          update_other _ (by dsimp only [xi]; omega : G0.n + N + j0 ≠ xi j)]
                      simp [env0, show G0.n + N + j0 ≠ ei i by dsimp only [ei]; rw [hGn]; omega,
                            show G0.n + N + j0 ≠ ei j by dsimp only [ei]; rw [hGn]; omega]⟩),
                    fun k hk => Or.inl (by
                      have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [e11]
                      rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ u)]
                      by_cases hki : k = i
                      · subst hki; rw [update_same]
                      · rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ xi i)]
                        by_cases hkj : k = j
                        · subst hkj; rw [update_same]
                        · rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ xi j)]
                          simp [env0, show xi k ≠ ei i by dsimp only [xi, ei]; rw [hGn]; omega,
                                show xi k ≠ ei j by dsimp only [xi, ei]; rw [hGn]; omega])⟩
          have hF_e10 : F e10 = false := by
            cases hc : F e10
            · rfl
            · exfalso
              simp only [F, restrictFn] at hc
              rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 j hj with h1 | h2
              · have hx : G0.n + j = xi j := rfl; rw [hx] at h1; dsimp only [e10] at h1
                rw [update_other _ (by dsimp only [xi]; omega : xi j ≠ u), update_same] at h1; cases h1
              · have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he] at h2; dsimp only [e10] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei j ≠ u),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei j ≠ xi j),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei j ≠ xi i)] at h2
                simp [env0] at h2
          -- `litA_i` is independent of both `xi i` and `xi j`!
          have hA_indep_xi : ∀ env b, C.evalLit (update env (xi i) b) litA_i = C.evalLit env litA_i :=
            fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
              (fun m hm hlt hu' => by have := honly_xi i hi m hlt hu'; omega)
              (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xi
          have hA_indep_xj : ∀ env b, C.evalLit (update env (xi j) b) litA_i = C.evalLit env litA_i :=
            fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
              (fun m hm hlt hu' => by have := honly_xi j hj m hlt hu'; omega)
              (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xj
          -- Since `F e01 ≠ F e11`, `C.evalLit env0 litA_i` MUST be `true`!
          have hA_env0 : C.evalLit env0 litA_i = true := by
            cases hA : C.evalLit env0 litA_i
            · exfalso
              have hA01 : C.evalLit e01 litA_i = false := by
                dsimp only [e01]; rw [hA_indep_xi, hA_indep_xj, hA]
              have hA11 : C.evalLit e11 litA_i = false := by
                dsimp only [e11]; rw [hA_indep_xi, hA_indep_xj, hA]
              have hgi_eq : C.evalGate e01 (g i) = C.evalGate e11 (g i) := by
                rw [hgi_eval e01, hgi_eval e11, hA01, hA11]; simp
              have hev_eq : C.eval e01 = C.eval e11 :=
                evalLit_eq_of_unique_var_agree hmin.1 (honly_xi i hi)
                  (fun y hy => by simp [e01, e11, update, hy]) hgi_eq hmin.1.2 hgi.2.2.1
              rw [hmin.2.1] at hev_eq; change F e01 = F e11 at hev_eq
              rw [hF_e01, hF_e11] at hev_eq; cases hev_eq
            · rfl
          -- Now `C.evalGate e10 (g j) = C.evalGate e11 (g j)`, contradicting `F e10 = false ≠ true = F e11`!
          have hA10 : C.evalLit e10 litA_i = true := by
            dsimp only [e10]; rw [hA_indep_xj, hA_indep_xi, hA_env0]
          have hA11 : C.evalLit e11 litA_i = true := by
            dsimp only [e11]; rw [hA_indep_xi, hA_indep_xj, hA_env0]
          have hgj_eq : C.evalGate e10 (g j) = C.evalGate e11 (g j) := by
            rw [hgj_eval e10, hgj_eval e11, hp, hA10, hA11]
            have h1 : e10 (xi i) = true := by
              dsimp only [e10]; rw [update_other _ (by dsimp only [xi]; omega : xi i ≠ xi j), update_same]
            have h2 : e11 (xi i) = true := by dsimp only [e11]; rw [update_same]
            rw [h1, h2]; simp
          have hagree_xj : ∀ y, y ≠ xi j → e10 y = e11 y := by
            intro y hy
            dsimp only [e10, e11]
            by_cases hyi : y = xi i
            · subst hyi; rw [update_other _ hy, update_same, update_same]
            · rw [update_other _ hy, update_other _ hyi, update_other _ hyi, update_other _ hy]
          have hev_eq : C.eval e10 = C.eval e11 :=
            evalLit_eq_of_unique_var_agree hmin.1 (honly_xi j hj) hagree_xj hgj_eq hmin.1.2 hgj.2.2.1
          rw [hmin.2.1] at hev_eq; change F e10 = F e11 at hev_eq
          rw [hF_e10, hF_e11] at hev_eq; cases hev_eq
      -- Step 6: Pigeonhole → `h i` is the UNIQUE consumer of `g i`!
      have hcons_g_in_H : ∀ i < N, ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) →
          ∃ k < N, v = h k := by
        intro i hi v hv huse
        have hUv := hcons_g_in_U i hi v hv huse
        have hmem := List.contains_iff_mem.mp hUv
        rw [List.mem_append] at hmem
        rcases hmem with hmg | hmh
        · rcases List.mem_map.mp hmg with ⟨j, hj, rfl⟩
          exact (hno_g_to_g i hi j (List.mem_range.mp hj) huse).elim
        · rcases List.mem_map.mp hmh with ⟨k, hk, rfl⟩
          exact ⟨k, List.mem_range.mp hk, rfl⟩
      let ind (i k : Nat) : Nat := if (C.gate (h k)).usesWire (.gate (g i)) then 1 else 0
      have hrow_ge : ∀ i < N, 1 ≤ sumNat (ind i) N := by
        intro i hi
        have hgi_lt := (hg_spec i hi).1
        have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi_lt (hU_gi i hi)
        rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi_lt hcgi with ⟨v, _, hv_lt, huse⟩
        rcases hcons_g_in_H i hi v hv_lt huse with ⟨k, hk, rfl⟩
        have h1 : 1 ≤ ind i k := by simp [ind, huse]
        exact Nat.le_trans h1 (sumNat_ge_of_elem (f := ind i) hk)
      have hcol_le : ∀ k < N, sumNat (fun i => ind i k) N ≤ 1 := by
        intro k hk
        apply sumNat_ind_le_one (fun i => (C.gate (h k)).usesWire (.gate (g i))) N
        intro i1 hi1 i2 hi2 hu1 hu2
        have hhk := hh_spec k hk
        have h1 := Gate.otherLit_wire_eq hhk.2.2.2.1 hu1 (by simp)
        have h2 := Gate.otherLit_wire_eq hhk.2.2.2.1 hu2 (by simp)
        have hgeq : g i1 = g i2 := Wire.gate.inj (h1.symm.trans h2)
        apply Classical.byContradiction
        intro hne
        exact (hpair_disj i1 hi1 i2 hi2).1 hne hgeq
      have hsum_le : sumNat (fun i => sumNat (ind i) N) N ≤ N := by
        rw [sumNat_swap]
        have h1 := sumNat_le (f := fun k => sumNat (fun i => ind i k) N) (g := fun _ => 1) hcol_le
        rw [sumNat_const_one] at h1; exact h1
      have hrow_eq1 : ∀ i < N, sumNat (ind i) N = 1 :=
        eq_one_of_sumNat_le hrow_ge hsum_le
      -- Every `g i` has `h i` as its UNIQUE consumer!
      have hgi_to_hi : ∀ i < N, (C.gate (h i)).usesWire (.gate (g i)) ∧
          (∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → v = h i) := by
        intro i hi
        have hgi := hg_spec i hi
        have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi.1 (hU_gi i hi)
        rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi.1 hcgi with ⟨v0, _, hv0_lt, huse0⟩
        rcases hcons_g_in_H i hi v0 hv0_lt huse0 with ⟨k, hk, rfl⟩
        have honly_gi : ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → v = h k := by
          intro v hv husev
          rcases hcons_g_in_H i hi v hv husev with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · rw [hkk']
          · exfalso
            have hge2 := sumNat_ge_two_of_ne (ind i) hk hk' (Ne.symm hkk')
              (by simp [ind, huse0]) (by simp [ind, husev])
            have heq1 := hrow_eq1 i hi
            omega
        have hki : k = i := by
          apply Classical.byContradiction
          intro hne
          have hhk := hh_spec k hk
          have hchk : constUnder C (assign1 (ei k) true) (h k) = true :=
            constUnder_of_ctrl_var hmin.1 (assign1 (ei k) true) hhk.1 hhk.2.2.2.1 (by simp [assign1, hhk.2.2.2.2])
          have hgi_ne_out : C.out.wire ≠ .gate (g i) := constUnder_not_out hmin.2.1 σ hnc_Fσ hcgi
          have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 (ei k) true)
            (honly_xi i hi) hgi.2.2.1 honly_gi hgi_ne_out hchk
          rw [hmin.2.1, restrictPartial_assign1] at hnd
          apply hnd
          let env : Nat → Bool := fun y => y != ei i
          refine ⟨env, ?_⟩
          simp only [F, restrictFn]
          have hf : protectedFn G (update (update (update env (xi i) false) (ei k) true) u false) = false := by
            cases hc : protectedFn G (update (update (update env (xi i) false) (ei k) true) u false)
            · rfl
            · exfalso
              rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 i hi with h1 | h2
              · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
                rw [update_other _ (by dsimp only [xi]; omega : xi i ≠ u),
                    update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi i ≠ ei k), update_same] at h1
                cases h1
              · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                    update_other _ (by dsimp only [ei]; omega : ei i ≠ ei k),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i)] at h2
                simp [env] at h2
          have ht : protectedFn G (update (update (update env (xi i) true) (ei k) true) u false) = true := by
            apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
            refine ⟨fun v hv hvu => Or.inl (by
                      rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega : v ≠ ei k),
                          update_other _ (by dsimp only [xi]; omega : v ≠ xi i)]
                      simp [env, show v ≠ ei i by dsimp only [ei]; rw [hGn]; omega]),
                    Or.inr (Or.inr ⟨k, hk, by
                      have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he]
                      rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei k ≠ u), update_same]⟩),
                    fun t ht' => Or.inl (by
                      have hx : G0.n + t = xi t := rfl; rw [hx]
                      rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ u),
                          update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi t ≠ ei k)]
                      by_cases hti : t = i
                      · subst hti; rw [update_same]
                      · rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ xi i)]
                        simp [env, show xi t ≠ ei i by dsimp only [xi, ei]; rw [hGn]; omega])⟩
          rw [hf, ht]; simp
        subst hki
        exact ⟨huse0, honly_gi⟩
      -- Exact algebraic formula for `g i` and `h i` (polarity fixed via `xi i = false`)!
      let litA (i : Nat) : Lit Nat := ((C.gate (g i)).otherLit (.var (xi i))).flip (C.gate (g i)).op.ctrlVal
      have hgi_lt_hi : ∀ i < N, g i < h i :=
        fun i hi => gate_lt_of_uses_gate hmin.1 (hh_spec i hi).1 (hgi_to_hi i hi).1
      have hgi_eval : ∀ i < N, ∀ env,
          C.evalGate env (g i) = xor (env (xi i) && C.evalLit env (litA i)) (C.gate (g i)).op.ctrlVal :=
        fun i hi => evalGate_of_ctrl_false hmin.1 (hg_spec i hi).1 (hg_spec i hi).2.2.2.1 (hg_spec i hi).2.2.2.2
      have hhi_eval : ∀ i < N, ∀ env,
          C.evalGate env (h i) =
            xor (env (ei i) || (env (xi i) && C.evalLit env (litA i))) (!(C.gate (h i)).op.ctrlVal) := by
        intro i hi
        have hhi := hh_spec i hi
        have huse_gi := (hgi_to_hi i hi).1
        have hoth_w : ((C.gate (h i)).otherLit (.var (ei i))).wire = .gate (g i) :=
          Gate.otherLit_wire_eq hhi.2.2.2.1 huse_gi (by simp)
        let c_gi := (C.gate (g i)).op.ctrlVal
        let c_hi := (C.gate (h i)).op.ctrlVal
        let neg_gi := (((C.gate (h i)).otherLit (.var (ei i))).flip (!c_hi)).neg
        have hraw : ∀ env, C.evalGate env (h i) =
            xor (env (ei i) || xor (env (xi i) && C.evalLit env (litA i)) (xor c_gi neg_gi)) (!c_hi) := by
          intro env
          rw [evalGate_of_ctrl_true hmin.1 hhi.1 hhi.2.2.2.1 hhi.2.2.2.2 env]
          congr 1; congr 1
          rw [Circuit.evalLit]
          simp only [neg_gi, Lit.flip, hoth_w, Circuit.evalWire, hgi_eval i hi env]
          exact Bool.xor_assoc _ _ _
        have hpol : xor c_gi neg_gi = false := by
          cases hp : xor c_gi neg_gi
          · rfl
          · exfalso
            have hchi : constUnder C (assign1 (xi i) false) (h i) = true := by
              rw [constUnder_iff]
              refine ⟨xor true (!c_hi), fun env => ?_⟩
              rw [hraw, hp]; simp [applyPartial, assign1]
            have hnd := not_dependsOn_of_unique_gate_const hmin.1 (assign1 (xi i) false) hhi.1
              (honly_ei i hi) hhi.2.2.1 hchi
            rw [hmin.2.1, restrictPartial_assign1] at hnd
            apply hnd
            let env : Nat → Bool := fun y => y != xi i
            refine ⟨env, ?_⟩
            simp only [F, restrictFn]
            have hf : protectedFn G (update (update (update env (ei i) false) (xi i) false) u false) = false := by
              cases hc : protectedFn G (update (update (update env (ei i) false) (xi i) false) u false)
              · rfl
              · exfalso
                rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 i hi with h1 | h2
                · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
                  rw [update_other _ (by dsimp only [xi]; omega : xi i ≠ u), update_same] at h1; cases h1
                · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                      update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i), update_same] at h2
                  cases h2
            have ht : protectedFn G (update (update (update env (ei i) true) (xi i) false) u false) = true := by
              apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
              refine ⟨fun v hv hvu => Or.inl (by
                        rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega : v ≠ xi i),
                            update_other _ (by dsimp only [ei]; rw [hGn]; omega : v ≠ ei i)]
                        simp [env, show v ≠ xi i by dsimp only [xi]; omega]),
                      Or.inr (Or.inr ⟨i, hi, by
                        have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                            update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i), update_same]⟩),
                      fun t ht' => ?_⟩
              by_cases hti : t = i
              · subst hti; right
                have he : G0.n + N + G0.edges.length + t = ei t := rfl; rw [he]
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei t ≠ u),
                    update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei t ≠ xi t), update_same]
              · left
                have hx : G0.n + t = xi t := rfl; rw [hx]
                rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ u),
                    update_other _ (by dsimp only [xi]; omega : xi t ≠ xi i),
                    update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi t ≠ ei i)]
                simp [env, show xi t ≠ xi i by dsimp only [xi]; omega]
            rw [hf, ht]; simp
        intro env; rw [hraw env, hpol, Bool.xor_false]
      -- Step 7: For every `i ≠ j` (`i, j < N`), prove `h j < g i` → DAG cycle `h 1 < g 0 < h 0 < g 1 < h 1`!
      have hhj_lt_gi : ∀ i < N, ∀ j < N, i ≠ j → h j < g i := by
        intro i hi j hj hij
        have hgi := hg_spec i hi
        have hhi := hh_spec i hi
        have hlitA_lt : (litA i).wire.lt (g i) := Gate.otherLit_lt (hmin.1.1 (g i) hgi.1) (.var (xi i))
        have hlitA_ne_xi : (litA i).wire ≠ .var (xi i) :=
          Gate.otherLit_wire_ne (min_distinct_inputs hmin hgi.1) hgi.2.2.2.1
        have hlitA_ne_e : ∀ k < N, (litA i).wire ≠ .var (ei k) := fun k hk heq => by
          have huse_ek : (C.gate (g i)).usesWire (.var (ei k)) := by
            dsimp only [litA, Lit.flip] at heq; unfold Gate.otherLit at heq
            split at heq
            · exact Or.inr heq
            · exact Or.inl heq
          exact (hpair_disj i hi k hk).2.2 (honly_ei k hk (g i) hgi.1 huse_ek)
        let base (b : Bool) : Nat → Bool := fun y => decide (y < G.n ∧ y ≠ u) || decide (y = ei j ∧ b = true)
        -- Claim A: `C.evalLit (base true) (litA i) = true` (flip `xi i` at `base true`)!
        have hA_true : C.evalLit (base true) (litA i) = true := by
          cases hA : C.evalLit (base true) (litA i)
          · exfalso
            let ef := update (base true) (xi i) false
            let et := update (base true) (xi i) true
            have hF_ef : F ef = false := by
              cases hc : F ef
              · rfl
              · exfalso
                simp only [F, restrictFn] at hc
                rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.2 i hi with h1 | h2
                · have hx : G0.n + i = xi i := rfl; rw [hx] at h1; dsimp only [ef] at h1
                  rw [update_other _ (by dsimp only [xi]; omega : xi i ≠ u), update_same] at h1; cases h1
                · have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he] at h2; dsimp only [ef] at h2
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u),
                      update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei i ≠ xi i)] at h2
                  simp [base, show ¬ (ei i < G.n) by dsimp only [ei]; omega,
                        show ei i ≠ ei j by dsimp only [ei]; omega] at h2
            have hF_et : F et = true := by
              simp only [F, restrictFn]
              apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
              refine ⟨fun v hv hvu => Or.inl (by
                        dsimp only [et]
                        rw [update_other _ hvu, update_other _ (by dsimp only [xi]; omega : v ≠ xi i)]
                        simp [base, hvu, show v < G.n by rw [hGn]; omega]),
                      Or.inr (Or.inr ⟨j, hj, by
                        have he : G0.n + N + G0.edges.length + j = ei j := rfl; rw [he]; dsimp only [et]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei j ≠ u),
                            update_other _ (by dsimp only [ei, xi]; rw [hGn]; omega : ei j ≠ xi i)]
                        simp [base]⟩),
                      fun k hk => Or.inl (by
                        have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [et]
                        rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ u)]
                        by_cases hki : k = i
                        · subst hki; rw [update_same]
                        · rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ xi i)]
                          simp [base, show xi k < G.n by dsimp only [xi]; rw [hGn]; omega,
                                show xi k ≠ u by dsimp only [xi]; omega])⟩
            have hA_ind : ∀ b, C.evalLit (update (base true) (xi i) b) (litA i) = false := fun b => by
              rw [← hA]
              exact evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
                (fun m hm hlt hu' => by have := honly_xi i hi m hlt hu'; omega)
                (fun y hy => update_other (base true) hy b) hlitA_lt hlitA_ne_xi
            have hgi_eq : C.evalGate ef (g i) = C.evalGate et (g i) := by
              rw [hgi_eval i hi ef, hgi_eval i hi et, hA_ind false, hA_ind true]; simp
            have hev_eq : C.eval ef = C.eval et :=
              evalLit_eq_of_unique_var_agree hmin.1 (honly_xi i hi)
                (fun y hy => by simp [ef, et, update, hy]) hgi_eq hmin.1.2 hgi.2.2.1
            rw [hmin.2.1] at hev_eq; change F ef = F et at hev_eq
            rw [hF_ef, hF_et] at hev_eq; cases hev_eq
          · rfl
        -- Claim B: `C.evalLit (base false) (litA i) = false` (flip `ei i` at `base false`)!
        have hA_false : C.evalLit (base false) (litA i) = false := by
          cases hA : C.evalLit (base false) (litA i)
          · rfl
          · exfalso
            let ef := update (base false) (ei i) false
            let et := update (base false) (ei i) true
            have hF_ef : F ef = false := by
              cases hc : F ef
              · rfl
              · exfalso
                simp only [F, restrictFn] at hc
                rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.1 with h1 | ⟨e, he, _, h2⟩ | ⟨k, _, h3⟩
                · simp [update] at h1
                · dsimp only [ef] at h2
                  rw [update_other _ (by omega : G0.n + N + e ≠ u),
                      update_other _ (by dsimp only [ei]; rw [hGn]; omega : G0.n + N + e ≠ ei i)] at h2
                  simp [base, show ¬ (G0.n + N + e < G.n) by rw [hGn]; omega] at h2
                · have he : G0.n + N + G0.edges.length + k = ei k := rfl; rw [he] at h3; dsimp only [ef] at h3
                  rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei k ≠ u)] at h3
                  by_cases hki : k = i
                  · subst hki; rw [update_same] at h3; cases h3
                  · rw [update_other _ (by dsimp only [ei]; omega : ei k ≠ ei i)] at h3
                    simp [base, show ¬ (ei k < G.n) by dsimp only [ei]; omega] at h3
            have hF_et : F et = true := by
              simp only [F, restrictFn]
              apply (protectedFn_attachLeaves_iff G0 u hu N _).mpr
              refine ⟨fun v hv hvu => Or.inl (by
                        dsimp only [et]
                        rw [update_other _ hvu, update_other _ (by dsimp only [ei]; rw [hGn]; omega : v ≠ ei i)]
                        simp [base, hvu, show v < G.n by rw [hGn]; omega]),
                      Or.inr (Or.inr ⟨i, hi, by
                        have he : G0.n + N + G0.edges.length + i = ei i := rfl; rw [he]; dsimp only [et]
                        rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei i ≠ u), update_same]⟩),
                      fun k hk => Or.inl (by
                        have hx : G0.n + k = xi k := rfl; rw [hx]; dsimp only [et]
                        rw [update_other _ (by dsimp only [xi]; omega : xi k ≠ u),
                            update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi k ≠ ei i)]
                        simp [base, show xi k < G.n by dsimp only [xi]; rw [hGn]; omega,
                              show xi k ≠ u by dsimp only [xi]; omega])⟩
            have hA_ind : ∀ b, C.evalLit (update (base false) (ei i) b) (litA i) = true := fun b => by
              refine Eq.trans ?_ hA
              exact evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
                (fun m hm hlt hu' => by have := honly_ei i hi m hlt hu'; have := hgi_lt_hi i hi; omega)
                (fun y hy => update_other (base false) hy b) hlitA_lt (hlitA_ne_e i hi)
            have hxi_ef : ef (xi i) = true := by
              dsimp only [ef]
              rw [update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi i ≠ ei i)]
              simp [base, show xi i < G.n by dsimp only [xi]; rw [hGn]; omega,
                    show xi i ≠ u by dsimp only [xi]; omega]
            have hxi_et : et (xi i) = true := by
              dsimp only [et]
              rw [update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi i ≠ ei i)]
              simp [base, show xi i < G.n by dsimp only [xi]; rw [hGn]; omega,
                    show xi i ≠ u by dsimp only [xi]; omega]
            have hhi_eq : C.evalGate ef (h i) = C.evalGate et (h i) := by
              rw [hhi_eval i hi ef, hhi_eval i hi et, hA_ind false, hA_ind true, hxi_ef, hxi_et]; simp
            have hev_eq : C.eval ef = C.eval et :=
              evalLit_eq_of_unique_var_agree hmin.1 (honly_ei i hi)
                (fun y hy => by simp [ef, et, update, hy]) hhi_eq hmin.1.2 hhi.2.2.1
            rw [hmin.2.1] at hev_eq; change F ef = F et at hev_eq
            rw [hF_ef, hF_et] at hev_eq; cases hev_eq
        -- Claim C: `base false` and `base true` agree on all `y ≠ ei j`, yet `litA i` differs → `h j < g i`!
        apply Classical.byContradiction
        intro hnot_lt
        have heq_lit : C.evalLit (base false) (litA i) = C.evalLit (base true) (litA i) :=
          evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
            (fun m hm hlt hu' => by have := honly_ei j hj m hlt hu'; omega)
            (fun y hy => by simp [base, hy]) hlitA_lt (hlitA_ne_e j hj)
        rw [hA_false, hA_true] at heq_lit; cases heq_lit
      -- Contradiction from the 4-cycle `h 1 < g 0 < h 0 < g 1 < h 1`!
      have h1 := hhj_lt_gi 0 (by omega) 1 (by omega) (by omega)
      have h2 := hgi_lt_hi 0 (by omega)
      have h3 := hhj_lt_gi 1 (by omega) 0 (by omega) (by omega)
      have h4 := hgi_lt_hi 1 (by omega)
      omega

/-! ## Section 5: Theorem 4 — Every Single-Hub Unicyclic Graph `C_m · T` -/

theorem FinGraph.ext {G1 G2 : FinGraph} (hn : G1.n = G2.n) (he : G1.edges = G2.edges) : G1 = G2 := by
  cases G1; cases G2; simp only at hn he; subst hn; subst he; rfl

/-- Base `r = 1` for odd cycles: `B(f_{(C_{2k+1} + w_1)^+}|_{x_0 = 0}) ≥ 5k + 3 = Φ(C_{2k+1} + w_1) - 1`
    via `PIN_1(p = true)`. -/
theorem pendantCycleGraph_odd_pin_lb (k : Nat) (hk : 1 ≤ k) :
    FcLB (restrictFn (protectedFn (pendantCycleGraph (2 * k + 1))) 0 false) (5 * k + 3) := by
  let m := 2 * k + 1
  have hm3 : 3 ≤ m := by omega
  let G := attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1
  rw [show pendantCycleGraph (2 * k + 1) = G from pendantCycleGraph_eq_attachLeaves hm3]
  let H := restrictFn (protectedFn G) 0 false
  let p := m
  let b := m + 1 + m
  have hCe : (cycleGraph m).edges.length = m := cycleGraph_edges_length hm3
  have hdep_p : DependsOn H p := by
    let env : Nat → Bool := fun y => y != b
    refine ⟨env, ?_⟩
    simp only [H, restrictFn, G]
    have hf : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
        (update (update env p false) 0 false) = false := by
      cases hc : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
          (update (update env p false) 0 false)
      · rfl
      · exfalso
        rcases ((protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 _).mp hc).2.2 0 (by omega)
          with h1 | h2
        · have hx : (cycleGraph m).n + 0 = p := by rw [cycleGraph_n]
          rw [hx, update_other _ (by omega : p ≠ 0), update_same] at h1; cases h1
        · have hb : (cycleGraph m).n + 1 + (cycleGraph m).edges.length + 0 = b := by rw [cycleGraph_n, hCe]; omega
          rw [hb, update_other _ (by omega : b ≠ 0), update_other _ (by omega : b ≠ p)] at h2; simp [env] at h2
    have ht : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
        (update (update env p true) 0 false) = true := by
      apply (protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 _).mpr
      refine ⟨fun v hv hv0 => Or.inl (by
                rw [cycleGraph_n] at hv
                rw [update_other _ hv0, update_other _ (by omega : v ≠ p)]
                simp [env, show v ≠ b by omega]),
              Or.inr (Or.inl ⟨0, by rw [hCe]; omega, by rw [cycleGraph_edge hm3 (by omega)]; simp [edgeIncident], by
                rw [cycleGraph_n]
                rw [update_other _ (by omega : m + 1 + 0 ≠ 0), update_other _ (by omega : m + 1 + 0 ≠ p)]
                simp [env, show m + 1 + 0 ≠ b by omega]⟩),
              fun i hi => by
                have hi0 : i = 0 := by omega
                subst hi0; left
                have hx : (cycleGraph m).n + 0 = p := by rw [cycleGraph_n]
                rw [hx, update_other _ (by omega : p ≠ 0), update_same]⟩
    rw [hf, ht]; simp
  rcases attachLeaves_restrict_leafSwitch_true (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 0 (by omega)
    with ⟨φ, hφ⟩
  have hC0 : attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 0 = cycleGraph m :=
    attachLeaves_zero (cycleGraph m) 0 _
  have hφ' : ∀ env, restrictFn H p true (fun y => env (φ y)) = protectedFn (cycleGraph m) env := by
    intro env; have h1 := hφ env; rw [hC0] at h1; exact h1
  have hlbC : FcLB (protectedFn (cycleGraph m)) (5 * k + 2) := by
    rw [← cycleGraph_phi_odd hk]; exact (cycleGraph_exact hm3).1
  have hncC : NonConst (protectedFn (cycleGraph m)) :=
    protectedFn_nonConst (by rw [cycleGraph_n]; omega)
  exact pin1_add hdep_p (nonConst_of_var_equiv φ hncC hφ') (fcLB_of_var_equiv φ hlbC hφ')

/-- Exact `FC` complexity of EVERY multi-pendant cycle `attachLeaves (cycleGraph m) 0 _ r` (`m ≥ 3`, `r ≥ 0`). -/
theorem cycleGraph_attachLeaves_exact (m : Nat) (hm : 3 ≤ m) (r : Nat) :
    ExactComplexity (protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r))
                    (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r).phi := by
  cases r with
  | zero =>
    rw [attachLeaves_zero]; exact cycleGraph_exact hm
  | succ r' =>
    have hr : 1 ≤ r' + 1 := by omega
    have hdel_lb : FcLB (protectedFn ((cycleGraph m).deleteVertex 0 (by rw [cycleGraph_n]; omega)))
                        ((cycleGraph m).deleteVertex 0 (by rw [cycleGraph_n]; omega)).phi := by
      have hiso := graphIso_symm (cycleGraph_deleteVertex0_iso_pathGraph hm)
      rw [← graphIso_phi hiso]
      exact fcLB_of_graphIso hiso (pathGraph_exact (m - 1) (by omega)).1
    have hbase_pin : FcLB (restrictFn (protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)) 0 false)
                          ((attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1).phi - 1) := by
      rw [← pendantCycleGraph_eq_attachLeaves hm]
      by_cases hpar : m % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
        rw [pendantCycleGraph_phi_even (by omega)]
        exact lemma_4B_even_cycle_pendant k (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
        rw [pendantCycleGraph_phi_odd (by omega)]
        exact pendantCycleGraph_odd_pin_lb k (by omega)
    have hbase_full : FcLB (protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1))
                           (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1).phi := by
      have hphi1 := attachLeaves_phi_of_deg2 (cycleGraph m) 0 (by rw [cycleGraph_n]; omega)
        (cycleGraph_deg hm (by omega)) (by simp [FinGraph.deleteVertex, cycleGraph_n]; omega) (by omega : 1 ≤ 1)
      have hdep0 : DependsOn (protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)) 0 :=
        protectedFn_dependsOn_switch (by rw [attachLeaves_n, cycleGraph_n]; omega)
      have hnc0 : NonConst (restrictFn (protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)) 0 false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
            (update (fun _ => false) 0 false) = false := by
          cases hc : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
              (update (fun _ => false) 0 false)
          · rfl
          · exfalso
            rcases ((protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 _).mp hc).2.2 0 (by omega)
              with h1 | h2
            · rw [update_other _ (by rw [cycleGraph_n]; omega)] at h1; cases h1
            · rw [update_other _ (by rw [cycleGraph_n]; omega)] at h2; cases h2
        have ht : protectedFn (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1)
            (update (fun _ => true) 0 false) = true := by
          apply (protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 _).mpr
          exact ⟨fun v _ hv0 => Or.inl (by rw [update_other _ hv0]),
                 Or.inr (Or.inr ⟨0, by omega, by rw [update_other _ (by rw [cycleGraph_n]; omega)]⟩),
                 fun k _ => Or.inl (by rw [update_other _ (by rw [cycleGraph_n]; omega)])⟩
        rw [hf, ht]; simp
      exact fcLB_mono (pin1_add hdep0 hnc0 hbase_pin) (by omega)
    have hlb := (lemma_4C_zero_slack_dag_cycle (cycleGraph m) 0 (by rw [cycleGraph_n]; omega)
      (cycleGraph_deg hm (by omega))
      (by simp [FinGraph.deleteVertex, cycleGraph_n]; omega)
      hdel_lb hbase_full hbase_pin (r' + 1) hr).1
    exact exactComplexity_of_bounds hlb (protectedFn_monUB (by rw [attachLeaves_n, cycleGraph_n]; omega))

/-! ### Small List Helpers for Deepest-Star Peeling -/

theorem foldl_max_ge_init : ∀ (L : List Nat) (acc : Nat), acc ≤ L.foldl max acc
  | [], _ => Nat.le_refl _
  | a :: rest, acc =>
    Nat.le_trans (Nat.le_max_left acc a) (foldl_max_ge_init rest (max acc a))

theorem foldl_max_ge_mem : ∀ (L : List Nat) (acc x : Nat), x ∈ L → x ≤ L.foldl max acc
  | [], _, _, h => by simp at h
  | a :: rest, acc, x, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | h'
    · exact Nat.le_trans (Nat.le_max_right acc x) (foldl_max_ge_init rest (max acc x))
    · exact foldl_max_ge_mem rest (max acc a) x h'

theorem foldl_max_mem_or_init :
    ∀ (L : List Nat) (acc : Nat), L.foldl max acc = acc ∨ L.foldl max acc ∈ L
  | [], acc => Or.inl rfl
  | a :: rest, acc => by
    rcases foldl_max_mem_or_init rest (max acc a) with heq | hmem
    · simp only [List.foldl_cons, heq]
      by_cases h : acc ≤ a
      · right; rw [Nat.max_eq_right h]; exact List.mem_cons_self ..
      · left; exact Nat.max_eq_left (by omega)
    · right; exact List.mem_cons_of_mem a hmem

theorem list_getElem_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys)
    {i : Nat} (hi : i < xs.length) (hj : i < ys.length) :
    xs[i]'hi = ys[i]'hj := by
  subst h; rfl

theorem filter_range_strictMono (P : Nat → Bool) :
    ∀ (n a b : Nat) (ha : a < ((List.range n).filter P).length) (hb : b < ((List.range n).filter P).length),
      a < b → ((List.range n).filter P)[a]'ha < ((List.range n).filter P)[b]'hb := by
  intro n
  induction n with
  | zero => intro _ _ ha; simp at ha
  | succ k ih =>
    intro a b ha hb hab
    have hsplit : (List.range (k + 1)).filter P =
        (List.range k).filter P ++ if P k then [k] else [] := by
      rw [List.range_succ, List.filter_append]
      cases hPk : P k <;> simp [hPk]
    cases hPk : P k
    · have heq : (List.range (k + 1)).filter P = (List.range k).filter P := by
        simpa [hPk] using hsplit
      have ha' : a < ((List.range k).filter P).length := by rw [← heq]; exact ha
      have hb' : b < ((List.range k).filter P).length := by rw [← heq]; exact hb
      rw [list_getElem_eq_of_eq heq ha ha', list_getElem_eq_of_eq heq hb hb']
      exact ih a b ha' hb' hab
    · have heq : (List.range (k + 1)).filter P = (List.range k).filter P ++ [k] := by
        simpa [hPk] using hsplit
      have hlen : ((List.range (k + 1)).filter P).length = ((List.range k).filter P).length + 1 := by
        rw [heq, List.length_append, List.length_singleton]
      by_cases hbk : b < ((List.range k).filter P).length
      · have hak : a < ((List.range k).filter P).length := Nat.lt_trans hab hbk
        rw [list_getElem_eq_of_eq heq ha (by rw [← heq]; exact ha), List.getElem_append_left hak,
            list_getElem_eq_of_eq heq hb (by rw [← heq]; exact hb), List.getElem_append_left hbk]
        exact ih a b hak hbk hab
      · have hbe : b = ((List.range k).filter P).length := by omega
        have hak : a < ((List.range k).filter P).length := by omega
        rw [list_getElem_eq_of_eq heq ha (by rw [← heq]; exact ha), List.getElem_append_left hak,
            list_getElem_eq_of_eq heq hb (by rw [← heq]; exact hb),
            List.getElem_append_right (by omega)]
        simp only [hbe, Nat.sub_self, List.getElem_cons_zero]
        have hmem := List.getElem_mem hak
        exact List.mem_range.mp (List.mem_filter.mp hmem).1

theorem list_getElem_congr {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

theorem filter_partition3_length {α : Type} (xs : List α) (P1 P2 P3 : α → Bool)
    (hpart : ∀ x ∈ xs, (if P1 x then 1 else 0) + (if P2 x then 1 else 0) + (if P3 x then 1 else 0) = 1) :
    (xs.filter P1).length + (xs.filter P2).length + (xs.filter P3).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha := hpart a (List.mem_cons_self ..)
    have hr := ih (fun x hx => hpart x (List.mem_cons_of_mem _ hx))
    simp only [List.filter, List.length_cons]
    cases h1 : P1 a <;> cases h2 : P2 a <;> cases h3 : P3 a <;> simp [h1, h2, h3] at ha ⊢ <;> omega

theorem filter_range_eq_singleton :
    ∀ (n k : Nat), k < n → (List.range n).filter (fun i => i == k) = [k] := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k hk
    rw [List.range_succ, List.filter_append]
    by_cases hkm : k = m
    · subst hkm
      have hnil : (List.range k).filter (fun i => i == k) = [] := by
        cases hf : (List.range k).filter (fun i => i == k) with
        | nil => rfl
        | cons x _ =>
          have hmem : x ∈ (List.range k).filter (fun i => i == k) := by rw [hf]; exact List.mem_cons_self ..
          rcases List.mem_filter.mp hmem with ⟨h1, h2⟩
          rw [List.mem_range] at h1; simp at h2; omega
      simp [hnil]
    · have hne : (m == k) = false := beq_false_of_ne (Ne.symm hkm)
      simp [ih k (by omega), hne]

/-! ### Single-Hub Unicyclic Graphs `C_m · T` & Theorem 4 -/

/-- Valid parent array for attaching a rooted tree of `parents.length` non-root vertices
    `m, m + 1, ..., m + parents.length - 1` onto hub `0` of cycle `C_m`. -/
def ValidTreeParents (m : Nat) (parents : List Nat) : Prop :=
  ∀ (i : Nat) (hi : i < parents.length),
    parents[i]'hi < m + i ∧ (parents[i]'hi = 0 ∨ m ≤ parents[i]'hi)

/-- The single-hub unicyclic graph `C_m · T` defined by `cycleGraph m` (`m ≥ 3`) plus
    tree vertices `m + i` attached to `parents[i]`. -/
def singleHubGraph (m : Nat) (_hm : 3 ≤ m) (parents : List Nat) (hvalid : ValidTreeParents m parents) : FinGraph where
  n := m + parents.length
  edges := (cycleGraph m).edges ++ (List.range parents.length).map (fun i => (parents.getD i 0, m + i))
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with heC | heT
    · have ⟨h1, h2, hne⟩ := (cycleGraph m).wf_lt e heC
      rw [cycleGraph_n] at h1 h2
      exact ⟨by omega, by omega, hne⟩
    · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [getD_eq_getElem parents i 0 hi]
      have hv := (hvalid i hi).1
      exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨(cycleGraph m).wf_nodup, ?_, ?_⟩
    · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (parents.getD i 0, m + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm' => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm' with ⟨b, hb, hp⟩
          have : b = a := by have := congrArg Prod.snd hp; omega
          exact hnd.1 (this ▸ hb)
      exact hmap _ List.nodup_range
    · intro a ha b hb hab
      subst hab
      have hlt := ((cycleGraph m).wf_lt a ha).2.1
      rw [cycleGraph_n] at hlt
      rcases List.mem_map.mp hb with ⟨i, _, hp⟩
      have : a.2 = m + i := congrArg Prod.snd hp.symm
      omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with heC | heT <;> rcases hrev with hrC | hrT
    · exact (cycleGraph m).wf_no_rev e heC hrC
    · have hlt := ((cycleGraph m).wf_lt e heC).1
      rw [cycleGraph_n] at hlt
      rcases List.mem_map.mp hrT with ⟨i, _, hp⟩
      have : e.1 = m + i := congrArg Prod.snd hp.symm
      omega
    · have hlt := ((cycleGraph m).wf_lt (e.2, e.1) hrC).1
      rw [cycleGraph_n] at hlt
      rcases List.mem_map.mp heT with ⟨i, _, rfl⟩
      dsimp only at hlt; omega
    · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hrT with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj
      have h1 : parents.getD j 0 = m + i := congrArg Prod.fst hp
      have h2 : m + j = parents.getD i 0 := congrArg Prod.snd hp
      rw [getD_eq_getElem parents j 0 hj] at h1
      rw [getD_eq_getElem parents i 0 hi] at h2
      have hvi := (hvalid i hi).1
      have hvj := (hvalid j hj).1
      omega

theorem singleHubGraph_n (m : Nat) (hm : 3 ≤ m) (parents : List Nat) (hvalid : ValidTreeParents m parents) :
    (singleHubGraph m hm parents hvalid).n = m + parents.length := rfl

theorem singleHubGraph_edges_length (m : Nat) (hm : 3 ≤ m) (parents : List Nat) (hvalid : ValidTreeParents m parents) :
    (singleHubGraph m hm parents hvalid).edges.length = m + parents.length := by
  simp [singleHubGraph, cycleGraph_edges_length hm]

theorem singleHubGraph_edge_cycle (m : Nat) (hm : 3 ≤ m) (parents : List Nat) (hvalid : ValidTreeParents m parents)
    {j : Nat} (hj : j < m) (hj' : j < (singleHubGraph m hm parents hvalid).edges.length) :
    (singleHubGraph m hm parents hvalid).edges[j]'hj' = (j, (j + 1) % m) := by
  have hCe : (cycleGraph m).edges.length = m := cycleGraph_edges_length hm
  simp only [singleHubGraph]
  rw [List.getElem_append_left (by rw [hCe]; exact hj)]
  exact cycleGraph_edge hm hj (by rw [hCe]; exact hj)

theorem singleHubGraph_edge_tree (m : Nat) (hm : 3 ≤ m) (parents : List Nat) (hvalid : ValidTreeParents m parents)
    {i : Nat} (hi : i < parents.length) (hidx : m + i < (singleHubGraph m hm parents hvalid).edges.length) :
    (singleHubGraph m hm parents hvalid).edges[m + i]'hidx = (parents[i]'hi, m + i) := by
  have hCe : (cycleGraph m).edges.length = m := cycleGraph_edges_length hm
  simp only [singleHubGraph]
  rw [List.getElem_append_right (by rw [hCe]; omega)]
  simp only [hCe, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, getD_eq_getElem parents i 0 hi]

/-- Standalone isomorphism `starAttach (singleHubGraph m hm ps' hv') p' hp' children.length ≅ singleHubGraph m hm ps hv`
    with `keep`, `children`, `ps'` abstracted as parameters so elaboration stays instantaneous. -/
def singleHubGraph_starAttach_iso
    (m : Nat) (hm : 3 ≤ m)
    (ps : List Nat) (hv : ValidTreeParents m ps)
    (ps' : List Nat) (hv' : ValidTreeParents m ps')
    (p' : Nat) (hp' : p' < (singleHubGraph m hm ps' hv').n)
    (u i_u : Nat) (hi_u : i_u < ps.length) (hu_eq : u = m + i_u)
    (keep children : List Nat)
    (hkeep_nd : keep.Nodup) (hchild_nd : children.Nodup)
    (hps'_len : ps'.length = keep.length)
    (hpart_len : keep.length + 1 + children.length = ps.length)
    (hkeep_lt : ∀ a (ha : a < keep.length), keep[a]'ha < ps.length)
    (hchild_lt : ∀ d (hd : d < children.length), children[d]'hd < ps.length)
    (hchild_par : ∀ d (hd : d < children.length), ps[children[d]'hd]'(hchild_lt d hd) = u)
    (hkeep_spec : ∀ a (ha : a < keep.length), keep[a]'ha ≠ i_u ∧ ps[keep[a]'ha]'(hkeep_lt a ha) ≠ u)
    (hmem_child : ∀ k < ps.length, ps.getD k 0 = u → k ∈ children)
    (hmem_keep : ∀ k < ps.length, k ≠ i_u → ps.getD k 0 ≠ u → k ∈ keep)
    (hreidx_get : ∀ a (ha : a < keep.length),
      ps'[a]'(by rw [hps'_len]; exact ha) =
        let w := ps[keep[a]'ha]'(hkeep_lt a ha)
        if w < m then w else m + findPosAux keep 0 (w - m))
    (hp'_eq : p' = let w := ps[i_u]'hi_u; if w < m then w else m + findPosAux keep 0 (w - m))
    (hpar_lt_u : ∀ a (ha : a < keep.length), ps[keep[a]'ha]'(hkeep_lt a ha) < u)
    (hlt_u_in_keep : ∀ w, m ≤ w → w < u → w - m ∈ keep) :
    GraphIso (starAttach (singleHubGraph m hm ps' hv') p' hp' children.length)
             (singleHubGraph m hm ps hv) :=
  let T0 := singleHubGraph m hm ps' hv'
  let S := starAttach T0 p' hp' children.length
  let G := singleHubGraph m hm ps hv
  let fwd (v : Nat) : Nat :=
    if v < m then v
    else if v < m + keep.length then m + keep.getD (v - m) 0
    else if v = m + keep.length then m + i_u
    else m + children.getD (v - (m + keep.length + 1)) 0
  let bwd (w : Nat) : Nat :=
    if w < m then w
    else if w - m = i_u then m + keep.length
    else if ps.getD (w - m) 0 == u then m + keep.length + 1 + findPosAux children 0 (w - m)
    else m + findPosAux keep 0 (w - m)
  have hp_u_lt : ps[i_u]'hi_u < u := by have := (hv i_u hi_u).1; omega
  have hSn : S.n = m + ps.length := by
    rw [starAttach_n, singleHubGraph_n, hps'_len]; omega
  have hSe : S.edges.length = m + ps.length := by
    rw [starAttach_edges_length, singleHubGraph_edges_length, hps'_len]; omega
  have hGn : G.n = m + ps.length := rfl
  have hGe : G.edges.length = m + ps.length := singleHubGraph_edges_length m hm ps hv
  have hfwd_lt : ∀ v < m + ps.length, fwd v < m + ps.length := by
    intro v hv0
    unfold fwd
    split
    · omega
    · split
      · next _ h2 =>
        have ha : v - m < keep.length := by omega
        rw [getD_eq_getElem keep (v - m) 0 ha]; have := hkeep_lt (v - m) ha; omega
      · split
        · omega
        · next _ _ _ =>
          have hd : v - (m + keep.length + 1) < children.length := by omega
          rw [getD_eq_getElem children _ 0 hd]; have := hchild_lt _ hd; omega
  have hbwd_lt : ∀ w < m + ps.length, bwd w < m + ps.length := by
    intro w hw0
    unfold bwd
    split
    · omega
    · split
      · omega
      · split
        · next _ _ h3 =>
          have hmem : w - m ∈ children := hmem_child (w - m) (by omega) (beq_iff_eq.mp h3)
          rcases List.getElem_of_mem hmem with ⟨d, hd, hdeq⟩
          have hp := findPosAux_get hchild_nd 0 d hd
          rw [hdeq, Nat.zero_add] at hp; omega
        · next _ h2 h3 =>
          have hmem : w - m ∈ keep := hmem_keep (w - m) (by omega) h2 (fun heq => h3 (beq_iff_eq.mpr heq))
          rcases List.getElem_of_mem hmem with ⟨a, ha, haeq⟩
          have hp := findPosAux_get hkeep_nd 0 a ha
          rw [haeq, Nat.zero_add] at hp; omega
  have h_left : ∀ v < m + ps.length, bwd (fwd v) = v := by
    intro v hv0
    by_cases h1 : v < m
    · simp [fwd, bwd, h1]
    · by_cases h2 : v < m + keep.length
      · have ha : v - m < keep.length := by omega
        have hf : fwd v = m + keep[v - m]'ha := by
          simp only [fwd, h1, h2, ite_false, ite_true, getD_eq_getElem keep (v - m) 0 ha]
        rw [hf]
        have hks := hkeep_spec (v - m) ha
        have hlt := hkeep_lt (v - m) ha
        have hnc : (ps.getD (keep[v - m]'ha) 0 == u) = false := by
          rw [getD_eq_getElem ps _ 0 hlt]; exact beq_false_of_ne hks.2
        have hp := findPosAux_get hkeep_nd 0 (v - m) ha
        simp only [bwd, show ¬ (m + keep[v - m]'ha < m) by omega, ite_false,
          Nat.add_sub_cancel_left, hks.1, hnc, Bool.false_eq_true, hp, Nat.zero_add]
        omega
      · by_cases h3 : v = m + keep.length
        · subst h3
          simp [fwd, bwd, show ¬ (m + keep.length < m) by omega, show ¬ (m + i_u < m) by omega]
        · have hd : v - (m + keep.length + 1) < children.length := by omega
          have hf : fwd v = m + children[v - (m + keep.length + 1)]'hd := by
            simp only [fwd, h1, h2, h3, ite_false, getD_eq_getElem children _ 0 hd]
          rw [hf]
          have hclt := hchild_lt _ hd
          have hcpar := hchild_par _ hd
          have hne_iu : children[v - (m + keep.length + 1)]'hd ≠ i_u := by
            intro heq
            have : ps[i_u]'hi_u = u := by
              rw [← hcpar]; exact list_getElem_congr hi_u hclt heq.symm
            omega
          have hc_eq : (ps.getD (children[v - (m + keep.length + 1)]'hd) 0 == u) = true := by
            rw [getD_eq_getElem ps _ 0 hclt, hcpar]; simp
          have hp := findPosAux_get hchild_nd 0 (v - (m + keep.length + 1)) hd
          simp only [bwd, show ¬ (m + children[v - (m + keep.length + 1)]'hd < m) by omega,
            ite_false, Nat.add_sub_cancel_left, hne_iu, hc_eq, ite_true, hp, Nat.zero_add]
          omega
  have h_right : ∀ w < m + ps.length, fwd (bwd w) = w := by
    intro w hw0
    by_cases h1 : w < m
    · simp [bwd, fwd, h1]
    · by_cases h2 : w - m = i_u
      · simp only [bwd, h1, ite_false, h2, ite_true, fwd,
          show ¬ (m + keep.length < m) by omega, Nat.lt_irrefl]
        omega
      · by_cases h3 : (ps.getD (w - m) 0 == u) = true
        · have hmem : w - m ∈ children := hmem_child (w - m) (by omega) (beq_iff_eq.mp h3)
          rcases List.getElem_of_mem hmem with ⟨d, hd, hdeq⟩
          have hp := findPosAux_get hchild_nd 0 d hd
          rw [hdeq, Nat.zero_add] at hp
          have hb : bwd w = m + keep.length + 1 + d := by
            dsimp only [bwd]; simp only [h1, h2, h3, ite_false, ite_true, hp]
          rw [hb]
          simp only [fwd, show ¬ (m + keep.length + 1 + d < m) by omega,
            show ¬ (m + keep.length + 1 + d < m + keep.length) by omega,
            show m + keep.length + 1 + d ≠ m + keep.length by omega, ite_false,
            Nat.add_sub_cancel_left, getD_eq_getElem children d 0 hd, hdeq]
          omega
        · have hmem : w - m ∈ keep := hmem_keep (w - m) (by omega) h2 (fun heq => h3 (beq_iff_eq.mpr heq))
          rcases List.getElem_of_mem hmem with ⟨a, ha, haeq⟩
          have hp := findPosAux_get hkeep_nd 0 a ha
          rw [haeq, Nat.zero_add] at hp
          have hb : bwd w = m + a := by
            have h3f : (ps.getD (w - m) 0 == u) = false := Bool.eq_false_iff.mpr h3
            dsimp only [bwd]; simp only [h1, h2, h3f, Bool.false_eq_true, ite_false, hp]
          rw [hb]
          simp only [fwd, show ¬ (m + a < m) by omega, ite_false,
            show m + a < m + keep.length by omega, ite_true,
            Nat.add_sub_cancel_left, getD_eq_getElem keep a 0 ha, haeq]
          omega
  have hfwd_reidx : ∀ w, (w = 0 ∨ (m ≤ w ∧ w < u)) →
      fwd (if w < m then w else m + findPosAux keep 0 (w - m)) = w := by
    intro w hw
    rcases hw with rfl | ⟨hmw, hwu⟩
    · simp [fwd, show 0 < m by omega]
    · rcases List.getElem_of_mem (hlt_u_in_keep w hmw hwu) with ⟨b, hb, hbeq⟩
      have hp := findPosAux_get hkeep_nd 0 b hb
      rw [hbeq, Nat.zero_add] at hp
      simp only [show ¬ (w < m) by omega, ite_false, hp]
      simp only [fwd, show ¬ (m + b < m) by omega, ite_false,
        show m + b < m + keep.length by omega, ite_true,
        Nat.add_sub_cancel_left, getD_eq_getElem keep b 0 hb, hbeq]
      omega
  have hedge_fwd : ∀ (j : Nat) (hjS : j < S.edges.length) (hjG : fwd j < G.edges.length),
      G.edges[fwd j]'hjG = (fwd (S.edges[j]'hjS).1, fwd (S.edges[j]'hjS).2) := by
    intro j hjS hjG
    let A := attachEdgeVertex T0 p' hp'
    have huA : T0.n < A.n := Nat.lt_succ_self _
    have hT0n : T0.n = m + keep.length := by rw [singleHubGraph_n, hps'_len]
    have hT0e : T0.edges.length = m + keep.length := by rw [singleHubGraph_edges_length, hps'_len]
    have hAe : A.edges.length = m + keep.length + 1 := by
      simp only [A, attachEdgeVertex, List.length_append, List.length_singleton, hT0e]
    by_cases h1 : j < m
    · have hjA : j < A.edges.length := by omega
      have hjT0 : j < T0.edges.length := by omega
      have hSej : S.edges[j]'hjS = (j, (j + 1) % m) := by
        change (attachLeaves A T0.n huA children.length).edges[j]'hjS = _
        rw [attachLeaves_edge_old A T0.n huA children.length j hjA hjS]
        simp only [A, attachEdgeVertex]
        rw [List.getElem_append_left hjT0]
        exact singleHubGraph_edge_cycle m hm ps' hv' h1 hjT0
      have hfj : fwd j = j := by simp [fwd, h1]
      have hGej : G.edges[fwd j]'hjG = (j, (j + 1) % m) := by
        rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
        exact singleHubGraph_edge_cycle m hm ps hv h1 (by rw [← hfj]; exact hjG)
      rw [hGej, hSej]
      have hmod : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      simp [fwd, h1, hmod]
    · by_cases h2 : j < m + keep.length
      · have ha : j - m < keep.length := by omega
        have hjA : j < A.edges.length := by omega
        have hjT0 : j < T0.edges.length := by omega
        have hidx : m + (j - m) = j := by omega
        have hSej : S.edges[j]'hjS = (ps'[j - m]'(by rw [hps'_len]; exact ha), j) := by
          change (attachLeaves A T0.n huA children.length).edges[j]'hjS = _
          rw [attachLeaves_edge_old A T0.n huA children.length j hjA hjS]
          simp only [A, attachEdgeVertex]
          rw [List.getElem_append_left hjT0]
          rw [list_getElem_congr hjT0 (by rw [hidx]; exact hjT0) hidx.symm]
          rw [singleHubGraph_edge_tree m hm ps' hv' (i := j - m) (by rw [hps'_len]; exact ha) (by rw [hidx]; exact hjT0)]
          exact Prod.ext rfl hidx
        have hfj : fwd j = m + keep[j - m]'ha := by
          simp only [fwd, h1, h2, ite_false, ite_true, getD_eq_getElem keep (j - m) 0 ha]
        have hka : keep[j - m]'ha < ps.length := hkeep_lt (j - m) ha
        have hGej : G.edges[fwd j]'hjG = (ps[keep[j - m]'ha]'hka, m + keep[j - m]'ha) := by
          rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
          exact singleHubGraph_edge_tree m hm ps hv hka (by rw [← hfj]; exact hjG)
        rw [hGej, hSej]; dsimp only
        rw [hfj]; congr 1
        rw [hreidx_get (j - m) ha]; dsimp only
        symm; apply hfwd_reidx
        rcases (hv _ hka).2 with h0 | hm_le
        · exact Or.inl h0
        · exact Or.inr ⟨hm_le, hpar_lt_u (j - m) ha⟩
      · by_cases h3 : j = m + keep.length
        · subst j
          have hjA : m + keep.length < A.edges.length := by omega
          have hSej : S.edges[m + keep.length]'hjS = (p', m + keep.length) := by
            change (attachLeaves A T0.n huA children.length).edges[m + keep.length]'hjS = _
            rw [attachLeaves_edge_old A T0.n huA children.length (m + keep.length) hjA hjS]
            simp only [A, attachEdgeVertex]
            rw [List.getElem_append_right (by omega)]
            simp only [hT0e, hT0n, Nat.sub_self, List.getElem_cons_zero]
          have hfj : fwd (m + keep.length) = m + i_u := by
            simp only [fwd, h1, h2, ite_false, ite_true]
          have hGej : G.edges[fwd (m + keep.length)]'hjG = (ps[i_u]'hi_u, m + i_u) := by
            rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
            exact singleHubGraph_edge_tree m hm ps hv hi_u (by rw [← hfj]; exact hjG)
          rw [hGej, hSej]; dsimp only
          rw [hfj]; congr 1
          rw [hp'_eq]; dsimp only
          symm; apply hfwd_reidx
          rcases (hv i_u hi_u).2 with h0 | hm_le
          · exact Or.inl h0
          · exact Or.inr ⟨hm_le, hp_u_lt⟩
        · have hd : j - (m + keep.length + 1) < children.length := by omega
          have hidxA : A.edges.length + (j - (m + keep.length + 1)) = j := by omega
          have hSej : S.edges[j]'hjS = (m + keep.length, j) := by
            have hjS' : j < (attachLeaves A T0.n huA children.length).edges.length := hjS
            change (attachLeaves A T0.n huA children.length).edges[j]'hjS' = _
            rw [list_getElem_congr hjS' (by rw [hidxA]; exact hjS') hidxA.symm]
            rw [attachLeaves_edge_new A T0.n huA children.length (j - (m + keep.length + 1)) hd (by rw [hidxA]; exact hjS')]
            have hAn : A.n = m + keep.length + 1 := by simp only [A, attachEdgeVertex, hT0n]
            rw [hT0n, hAn]
            exact Prod.ext rfl (by omega)
          have hfj : fwd j = m + children[j - (m + keep.length + 1)]'hd := by
            simp only [fwd, h1, h2, h3, ite_false, getD_eq_getElem children _ 0 hd]
          have hcd : children[j - (m + keep.length + 1)]'hd < ps.length := hchild_lt _ hd
          have hGej : G.edges[fwd j]'hjG = (u, m + children[j - (m + keep.length + 1)]'hd) := by
            rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
            rw [singleHubGraph_edge_tree m hm ps hv hcd (by rw [← hfj]; exact hjG), hchild_par _ hd]
          rw [hGej, hSej]; dsimp only
          rw [hfj]
          exact Prod.ext (by simp only [fwd, show ¬ (m + keep.length < m) by omega, Nat.lt_irrefl, ite_false, ite_true]; omega) rfl
  { vn := by rw [hSn, hGn]
    en := by rw [hSe, hGe]
    vfwd := fwd
    vbwd := bwd
    efwd := fwd
    ebwd := bwd
    vfwd_lt := fun v hv0 => by rw [hGn]; exact hfwd_lt v (by rw [← hSn]; exact hv0)
    vbwd_lt := fun w hw0 => by rw [hSn]; exact hbwd_lt w (by rw [← hGn]; exact hw0)
    v_left := fun v hv0 => h_left v (by rw [← hSn]; exact hv0)
    v_right := fun w hw0 => h_right w (by rw [← hGn]; exact hw0)
    efwd_lt := fun j hj0 => by rw [hGe]; exact hfwd_lt j (by rw [← hSe]; exact hj0)
    ebwd_lt := fun j hj0 => by rw [hSe]; exact hbwd_lt j (by rw [← hGe]; exact hj0)
    e_left := fun j hj0 => h_left j (by rw [← hSe]; exact hj0)
    e_right := fun j hj0 => h_right j (by rw [← hGe]; exact hj0)
    inc_iff := fun j hj v hv0 => by
      have hjG : fwd j < G.edges.length := by rw [hGe]; exact hfwd_lt j (by rw [← hSe]; exact hj)
      rw [hedge_fwd j hj hjG]
      have hwf := S.wf_lt (S.edges[j]'hj) (List.getElem_mem hj)
      have hinj : ∀ a b, a < m + ps.length → b < m + ps.length → (fwd a == fwd b) = (a == b) := by
        intro a b ha hb
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun heq => by have := congrArg bwd heq; rw [h_left a ha, h_left b hb] at this; exact this,
               fun heq => by rw [heq]⟩
      simp only [edgeIncident]
      rw [hinj _ _ (by rw [← hSn]; exact hwf.1) (by rw [← hSn]; exact hv0),
          hinj _ _ (by rw [← hSn]; exact hwf.2.1) (by rw [← hSn]; exact hv0)] }

/-- **Theorem 4 (Exact Complexity of ALL Single-Hub Unicyclic Graphs `C_m · T`, Full `FC` & Monotone & `C`):**
    For EVERY cycle length `m ≥ 3` and EVERY finite tree `T` attached at hub `0` (given by any
    valid parent array `parents`),
      `B(f_{(C_m · T)^+}) = C(f_{(C_m · T)^+}) = B_mon(f_{(C_m · T)^+}) = Φ(C_m · T)`! -/
theorem theorem_4_single_hub_unicyclic (m : Nat) (hm : 3 ≤ m)
    (parents : List Nat) (hvalid : ValidTreeParents m parents) :
    ExactComplexity (protectedFn (singleHubGraph m hm parents hvalid))
                    (singleHubGraph m hm parents hvalid).phi := by
  -- Strong induction on `t = parents.length`!
  suffices hstrong : ∀ (t : Nat) (ps : List Nat) (hv : ValidTreeParents m ps), ps.length = t →
      ExactComplexity (protectedFn (singleHubGraph m hm ps hv))
                      (singleHubGraph m hm ps hv).phi from
    hstrong parents.length parents hvalid rfl
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ps hv hlen
    by_cases hall0 : ∀ (i : Nat) (hi : i < ps.length), ps[i]'hi = 0
    · -- Base family: ALL tree vertices are leaves attached to hub `0` → multi-pendant cycle!
      have heqG : singleHubGraph m hm ps hv =
          attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) ps.length := by
        apply FinGraph.ext
        · rfl
        · simp only [singleHubGraph, attachLeaves, cycleGraph_n]
          congr 1
          apply List.map_congr_left
          intro i hi
          rw [List.mem_range] at hi
          rw [getD_eq_getElem ps i 0 hi, hall0 i hi]
      rw [heqG]
      exact cycleGraph_attachLeaves_exact m hm ps.length
    · -- Inductive case: peel the deepest internal star centered at `u := max(ps) ≥ m` via Theorem 1!
      have hex_nz : ∃ (i : Nat) (hi : i < ps.length), ps[i]'hi ≠ 0 := by
        apply Classical.byContradiction
        intro hno; exact hall0 (fun i hi => Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩)
      rcases hex_nz with ⟨i0, hi0, hnz0⟩
      have hge_m0 : m ≤ ps[i0]'hi0 := (hv i0 hi0).2.resolve_left hnz0
      let u := ps.foldl max 0
      have hu_ge_all : ∀ (i : Nat) (hi : i < ps.length), ps[i]'hi ≤ u :=
        fun i hi => foldl_max_ge_mem ps 0 (ps[i]'hi) (List.getElem_mem hi)
      have hu_ge_m : m ≤ u := Nat.le_trans hge_m0 (hu_ge_all i0 hi0)
      have hu_mem : u ∈ ps := by
        rcases foldl_max_mem_or_init ps 0 with h0 | hmem
        · omega
        · exact hmem
      rcases List.getElem_of_mem hu_mem with ⟨ic0, hic0, hic0_eq⟩
      have hu_lt_n : u < m + ps.length := by
        have := (hv ic0 hic0).1; omega
      let i_u := u - m
      have hi_u : i_u < ps.length := by dsimp only [i_u]; omega
      have hu_eq : u = m + i_u := by dsimp only [i_u]; omega
      let p_u := ps[i_u]'hi_u
      have hp_u_lt : p_u < u := by have := (hv i_u hi_u).1; omega
      -- Partition `List.range ps.length` into `keep`, `{i_u}`, and `children`!
      let isChild (i : Nat) : Bool := ps.getD i 0 == u
      let isKeep (i : Nat) : Bool := (i != i_u) && (ps.getD i 0 != u)
      let children := (List.range ps.length).filter isChild
      let keep := (List.range ps.length).filter isKeep
      have hchild_nd : children.Nodup := nodup_filter _ List.nodup_range
      have hkeep_nd : keep.Nodup := nodup_filter _ List.nodup_range
      have hchild_pos : 1 ≤ children.length := by
        have hmem_c : ic0 ∈ children := by
          rw [List.mem_filter]; refine ⟨List.mem_range.mpr hic0, ?_⟩
          simp only [isChild, getD_eq_getElem ps ic0 0 hic0, hic0_eq, beq_self_eq_true]
        cases hc : children with
        | nil => rw [hc] at hmem_c; simp at hmem_c
        | cons _ _ => simp
      have hpart_len : keep.length + 1 + children.length = ps.length := by
        have hp := filter_partition3_length (List.range ps.length) isKeep (fun i => i == i_u) isChild (by
          intro i hi
          rw [List.mem_range] at hi
          by_cases hiu : i = i_u
          · subst i
            have hnc : (ps.getD i_u 0 == u) = false := by
              rw [getD_eq_getElem ps i_u 0 hi]; exact beq_false_of_ne (by omega)
            simp only [isKeep, isChild, bne, beq_self_eq_true, Bool.not_true, Bool.false_and,
              hnc, Bool.false_eq_true, ite_false, ite_true]
          · have hne_b : (i == i_u) = false := beq_false_of_ne hiu
            cases hc : (ps.getD i 0 == u)
            · simp only [isKeep, isChild, bne, hne_b, hc, Bool.not_false, Bool.true_and,
                Bool.false_eq_true, ite_true, ite_false]
            · simp only [isKeep, isChild, bne, hne_b, hc, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ite_false, ite_true])
        have hsing := filter_range_eq_singleton ps.length i_u hi_u
        rw [hsing, List.length_singleton, List.length_range] at hp
        exact hp
      have hkeep_lt : ∀ a (ha : a < keep.length), keep[a]'ha < ps.length := fun a ha =>
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1
      have hchild_lt : ∀ d (hd : d < children.length), children[d]'hd < ps.length := fun d hd =>
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hd)).1
      have hchild_par : ∀ d (hd : d < children.length), ps[children[d]'hd]'(hchild_lt d hd) = u := by
        intro d hd
        have hmem := (List.mem_filter.mp (List.getElem_mem hd)).2
        simp only [isChild, beq_iff_eq, getD_eq_getElem ps _ 0 (hchild_lt d hd)] at hmem
        exact hmem
      have hkeep_spec : ∀ a (ha : a < keep.length),
          keep[a]'ha ≠ i_u ∧ ps[keep[a]'ha]'(hkeep_lt a ha) ≠ u := by
        intro a ha
        have hmem := (List.mem_filter.mp (List.getElem_mem ha)).2
        simp only [isKeep, Bool.and_eq_true, bne_iff_ne, getD_eq_getElem ps _ 0 (hkeep_lt a ha)] at hmem
        exact hmem
      have hlt_u_in_keep : ∀ w, m ≤ w → w < u → w - m ∈ keep := by
        intro w hmw hwu
        rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
        have hlt_ps : w - m < ps.length := by omega
        have hne_iu : w - m ≠ i_u := by omega
        have hne_u : ps.getD (w - m) 0 ≠ u := by
          rw [getD_eq_getElem ps (w - m) 0 hlt_ps]
          have := (hv (w - m) hlt_ps).1; omega
        simp only [isKeep, Bool.and_eq_true, bne_iff_ne]
        exact ⟨hne_iu, hne_u⟩
      let reidx (w : Nat) : Nat := if w < m then w else m + findPosAux keep 0 (w - m)
      have hreidx_lt : ∀ w, (w = 0 ∨ (m ≤ w ∧ w < u)) → reidx w < m + keep.length := by
        intro w hw
        rcases hw with rfl | ⟨hmw, hwu⟩
        · simp [reidx, show 0 < m by omega]; omega
        · simp only [reidx, show ¬ (w < m) by omega, ite_false]
          rcases List.getElem_of_mem (hlt_u_in_keep w hmw hwu) with ⟨b, hb, hbeq⟩
          have hp := findPosAux_get hkeep_nd 0 b hb
          rw [hbeq, Nat.zero_add] at hp; omega
      let ps' : List Nat := keep.map (fun j => reidx (ps.getD j 0))
      have hps'_len : ps'.length = keep.length := List.length_map ..
      have hvalid' : ValidTreeParents m ps' := by
        intro a ha
        have ha' : a < keep.length := by rw [hps'_len] at ha; exact ha
        have hja : keep[a]'ha' < ps.length := hkeep_lt a ha'
        have hget : ps'[a]'ha = reidx (ps[keep[a]'ha']'hja) := by
          simp only [ps', List.getElem_map, getD_eq_getElem ps _ 0 hja]
        rw [hget]
        have hpar_spec := hv (keep[a]'ha') hja
        have hpar_ne_u := (hkeep_spec a ha').2
        have hpar_le_u := hu_ge_all (keep[a]'ha') hja
        rcases hpar_spec.2 with h0 | hm_le
        · rw [h0]; simp [reidx, show 0 < m by omega]; omega
        · have hpar_lt_u : ps[keep[a]'ha']'hja < u := by omega
          refine ⟨?_, Or.inr (by simp [reidx, show ¬ (ps[keep[a]'ha']'hja < m) by omega])⟩
          simp only [reidx, show ¬ (ps[keep[a]'ha']'hja < m) by omega, ite_false]
          rcases List.getElem_of_mem (hlt_u_in_keep _ hm_le hpar_lt_u) with ⟨b, hb, hbeq⟩
          have hp := findPosAux_get hkeep_nd 0 b hb
          rw [hbeq, Nat.zero_add] at hp; rw [hp]
          have hba : b < a := by
            apply Classical.byContradiction
            intro hge
            by_cases hab : a = b
            · subst hab; omega
            · have hlt_elem : keep[a]'ha' < keep[b]'hb :=
                filter_range_strictMono isKeep ps.length a b ha' hb (by omega)
              omega
          omega
      let T0 := singleHubGraph m hm ps' hvalid'
      have hIH : ExactComplexity (protectedFn T0) T0.phi :=
        ih ps'.length (by rw [hps'_len]; omega) ps' hvalid' rfl
      let p' := reidx p_u
      have hp'_lt : p' < T0.n := by
        rw [singleHubGraph_n, hps'_len]
        apply hreidx_lt
        rcases (hv i_u hi_u).2 with h0 | hm_le
        · exact Or.inl h0
        · exact Or.inr ⟨hm_le, hp_u_lt⟩
      let S := starAttach T0 p' hp'_lt children.length
      have hS_exact : ExactComplexity (protectedFn S) S.phi :=
        theorem_1_star_attach_exact T0 p' hp'_lt children.length hchild_pos hIH.1
      let hiso := singleHubGraph_starAttach_iso m hm ps hv ps' hvalid' p' hp'_lt u i_u hi_u hu_eq
        keep children hkeep_nd hchild_nd hps'_len hpart_len hkeep_lt hchild_lt hchild_par hkeep_spec
        (fun k hk heq => by rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, by simp only [isChild, heq, beq_self_eq_true]⟩)
        (fun k hk hne1 hne2 => by
          rw [List.mem_filter]; refine ⟨List.mem_range.mpr hk, ?_⟩
          simp only [isKeep, Bool.and_eq_true, bne_iff_ne]; exact ⟨hne1, hne2⟩)
        (fun a ha => by simp only [ps', List.getElem_map, getD_eq_getElem ps _ 0 (hkeep_lt a ha), reidx])
        rfl
        (fun a ha => by have := hu_ge_all _ (hkeep_lt a ha); have := (hkeep_spec a ha).2; omega)
        hlt_u_in_keep
      exact graphIso_exact hiso (by rw [starAttach_n, singleHubGraph_n]; omega) hS_exact

/-! ### Inductive `RootedTree` Representation & Corollary -/

/-- Arbitrary finite rooted tree (a root node with an ordered list of child subtrees). -/
inductive RootedTree where
  | node (children : List RootedTree)

mutual
  def RootedTree.appendNode (m parent : Nat) : RootedTree → List Nat → List Nat
    | .node kids, acc =>
      let v := m + acc.length
      RootedTree.appendList m v kids (acc ++ [parent])

  def RootedTree.appendList (m parent : Nat) : List RootedTree → List Nat → List Nat
    | [], acc => acc
    | t :: rest, acc =>
      RootedTree.appendList m parent rest (RootedTree.appendNode m parent t acc)
end

/-- Convert any finite `RootedTree` into a `ValidTreeParents m` list rooted at hub `0`. -/
def RootedTree.toParents (m : Nat) : RootedTree → List Nat
  | .node kids => RootedTree.appendList m 0 kids []

theorem validTreeParents_snoc {m parent : Nat} {acc : List Nat}
    (hacc : ValidTreeParents m acc)
    (hlt : parent < m + acc.length) (hdom : parent = 0 ∨ m ≤ parent) :
    ValidTreeParents m (acc ++ [parent]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < acc.length
  · have hget : (acc ++ [parent])[i]'(by rw [List.length_append, List.length_singleton]; omega) = acc[i]'hil :=
      List.getElem_append_left hil
    rw [hget]; exact hacc i hil
  · have hie : i = acc.length := by omega
    subst hie
    have hget : (acc ++ [parent])[acc.length]'(by rw [List.length_append, List.length_singleton]; omega) = parent := by
      rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hget]; exact ⟨hlt, hdom⟩

mutual
  theorem RootedTree.appendNode_valid (m parent : Nat) (t : RootedTree) (acc : List Nat)
      (hacc : ValidTreeParents m acc)
      (hlt : parent < m + acc.length) (hdom : parent = 0 ∨ m ≤ parent) :
      ValidTreeParents m (RootedTree.appendNode m parent t acc) ∧
      acc.length ≤ (RootedTree.appendNode m parent t acc).length := by
    cases t with
    | node kids =>
      simp only [RootedTree.appendNode]
      have h1 := validTreeParents_snoc hacc hlt hdom
      have hlen1 : (acc ++ [parent]).length = acc.length + 1 := by simp
      have h2 := RootedTree.appendList_valid m (m + acc.length) kids (acc ++ [parent])
        h1 (by omega) (Or.inr (by omega))
      exact ⟨h2.1, by omega⟩

  theorem RootedTree.appendList_valid (m parent : Nat) (ts : List RootedTree) (acc : List Nat)
      (hacc : ValidTreeParents m acc)
      (hlt : parent < m + acc.length) (hdom : parent = 0 ∨ m ≤ parent) :
      ValidTreeParents m (RootedTree.appendList m parent ts acc) ∧
      acc.length ≤ (RootedTree.appendList m parent ts acc).length := by
    cases ts with
    | nil => exact ⟨hacc, Nat.le_refl _⟩
    | cons t rest =>
      simp only [RootedTree.appendList]
      have h1 := RootedTree.appendNode_valid m parent t acc hacc hlt hdom
      have h2 := RootedTree.appendList_valid m parent rest (RootedTree.appendNode m parent t acc)
        h1.1 (by omega) hdom
      exact ⟨h2.1, Nat.le_trans h1.2 h2.2⟩
end

theorem RootedTree.toParents_valid {m : Nat} (hm : 1 ≤ m) (T : RootedTree) :
    ValidTreeParents m (T.toParents m) := by
  cases T with
  | node kids =>
    exact (RootedTree.appendList_valid m 0 kids [] (fun _ hi => by simp at hi) (by simp; omega) (Or.inl rfl)).1

/-- The single-hub unicyclic graph `C_m · T` constructed directly from an inductive `RootedTree`. -/
def singleHubTreeGraph (m : Nat) (hm : 3 ≤ m) (T : RootedTree) : FinGraph :=
  singleHubGraph m hm (T.toParents m) (RootedTree.toParents_valid (by omega) T)

/-- **Theorem 4 (`RootedTree` Corollary):**
    For EVERY cycle `C_m` (`m ≥ 3`) and EVERY finite rooted tree `T : RootedTree` glued at hub `0`,
      `B(f_{(C_m · T)^+}) = C(f_{(C_m · T)^+}) = B_mon(f_{(C_m · T)^+}) = Φ(C_m · T)`! -/
theorem theorem_4_rooted_tree (m : Nat) (hm : 3 ≤ m) (T : RootedTree) :
    ExactComplexity (protectedFn (singleHubTreeGraph m hm T))
                    (singleHubTreeGraph m hm T).phi :=
  theorem_4_single_hub_unicyclic m hm (T.toParents m) (RootedTree.toParents_valid (by omega) T)

end FcKernel
