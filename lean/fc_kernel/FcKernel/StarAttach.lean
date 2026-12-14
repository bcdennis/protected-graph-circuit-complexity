/-
  FcKernel/StarAttach.lean
  Formalization of:
    - General `GraphIso` preservation lemmas (`graphIso_symm`, `graphIso_nu`, `graphIso_phi`)
    - Universal `attachLeaves` construction, `attachLeaves_nu_of_deleteVertex`, and the
      shared `attachLeaves_wire_count` lemma (used by both Theorem 1 and Lemma 4C)
    - **Theorem 1** (`theorem_1_star_attach`): Universal Protected Star-Attachment Theorem
    - Exact `FC` complexity of all paths `pathGraph n` (`n ≥ 1`)
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.Graph

namespace FcKernel

open Classical

/-! ## Section 1: General `FcLB`, `countTrue`, `sumNat`, and `GraphIso` Helpers -/

theorem fcLB_of_eq {α : Type} {f g : BoolFn α} {n : Nat}
    (h : FcLB f n) (heq : ∀ env, f env = g env) : FcLB g n := by
  have hfg : f = g := funext heq
  rw [← hfg]
  exact h

theorem nonConst_of_var_equiv {α β : Type} {f : BoolFn α} {g : BoolFn β}
    (φ : β → α) (hnc : NonConst f) (heq : ∀ env, g (fun b => env (φ b)) = f env) :
    NonConst g := by
  rcases hnc with ⟨e1, e2, hne⟩
  exact ⟨fun b => e1 (φ b), fun b => e2 (φ b), by rw [heq e1, heq e2]; exact hne⟩

theorem countTrue_eq_zero_iff (P : Nat → Bool) (n : Nat) :
    countTrue P n = 0 ↔ ∀ i < n, P i = false := by
  induction n with
  | zero => simp [countTrue]
  | succ m ih =>
    simp only [countTrue]
    cases hPm : P m
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, ih]
      constructor
      · intro h i hi
        by_cases him : i = m
        · subst him; exact hPm
        · exact h i (by omega)
      · intro h i hi; exact h i (by omega)
    · simp only [ite_true]
      constructor
      · intro h; omega
      · intro h; have := h m (Nat.lt_succ_self m); rw [hPm] at this; cases this

theorem sumNat_eq_zero_iff (f : Nat → Nat) (n : Nat) :
    sumNat f n = 0 ↔ ∀ i < n, f i = 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    constructor
    · intro h i hi
      have h1 : sumNat f m = 0 := by omega
      have h2 : f m = 0 := by omega
      by_cases him : i = m
      · subst him; exact h2
      · exact (ih.mp h1) i (by omega)
    · intro h
      have h1 : sumNat f m = 0 := ih.mpr (fun i hi => h i (by omega))
      have h2 : f m = 0 := h m (Nat.lt_succ_self m)
      omega

theorem countTrue_congr {P Q : Nat → Bool} {n : Nat} (h : ∀ i < n, P i = Q i) :
    countTrue P n = countTrue Q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countTrue, ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem countTrue_mem_nodup :
    ∀ (L : List Nat) (n : Nat), L.Nodup → (∀ x ∈ L, x < n) →
      countTrue (fun k => L.contains k) n = L.length := by
  intro L
  induction L with
  | nil =>
    intro n _ _
    simp only [List.length_nil]
    rw [countTrue_eq_zero_iff]
    intro _ _; rfl
  | cons a rest ih =>
    intro n hnd hlt
    rw [List.nodup_cons] at hnd
    have ha_lt : a < n := hlt a (List.mem_cons_self ..)
    have hrest := ih n hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    have hsplit : ∀ m, m ≤ n →
        countTrue (fun k => (a :: rest).contains k) m =
        countTrue (fun k => rest.contains k) m + (if a < m then 1 else 0) := by
      intro m
      induction m with
      | zero => intro _; simp [countTrue]
      | succ k ihk =>
        intro hkm
        simp only [countTrue, ihk (by omega)]
        by_cases hak : a = k
        · subst hak
          have hnot_in : rest.contains a = false := by
            cases hc : rest.contains a
            · rfl
            · exact (hnd.1 (List.contains_iff_mem.mp hc)).elim
          have hcon : (a :: rest).contains a = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
          have hlt1 : ¬ (a < a) := Nat.lt_irrefl a
          have hlt2 : a < a + 1 := Nat.lt_succ_self a
          simp only [hnot_in, hcon, Bool.false_eq_true, ite_true, ite_false, hlt1, hlt2]
        · have hcon : (a :: rest).contains k = rest.contains k := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.contains_iff_mem, List.mem_cons]
            exact ⟨fun h => h.resolve_left (Ne.symm hak), Or.inr⟩
          by_cases h1 : a < k
          · have h2 : a < k + 1 := by omega
            simp only [hcon, h1, h2, ite_true]; omega
          · have h2 : ¬ (a < k + 1) := by omega
            simp only [hcon, h1, h2, ite_false]; omega
    rw [hsplit n (Nat.le_refl n), hrest]
    simp [ha_lt]

theorem deleteVertex_edges_length (G : FinGraph) (u : Nat) (hu : u < G.n) :
    (G.deleteVertex u hu).edges.length + G.deg u = G.edges.length := by
  simp only [FinGraph.deleteVertex, deleteVertexEdges, List.length_map, FinGraph.deg]
  have haux : ∀ (es : List (Nat × Nat)) (idx : Nat),
      (es.filter (fun e => !edgeIncident e u)).length + (incidentEdgeIdxsAux es idx u).length = es.length := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro idx
      simp only [List.filter, incidentEdgeIdxsAux, List.length_cons]
      cases edgeIncident e u
      · simp only [Bool.not_false, Bool.false_eq_true, ite_false, List.length_cons]
        have := ih (idx + 1); omega
      · simp only [Bool.not_true, ite_true, List.length_cons]
        have := ih (idx + 1); omega
  exact haux G.edges 0

def graphIso_symm {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : GraphIso G2 G1 where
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
    have h := iso.inc_iff (iso.ebwd j) (iso.ebwd_lt j hj) (iso.vbwd v) (iso.vbwd_lt v hv)
    simp only [iso.e_right j hj, iso.v_right v hv] at h
    exact h.symm

theorem graphIso_nu_le {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.nu ≤ G2.nu := by
  rcases exists_max_matching G1 with ⟨M, hM, hlen⟩
  let M2 := M.map iso.efwd
  have hM2 : G2.IsMatching M2 := by
    refine ⟨?_, ?_, ?_⟩
    · have hinj : ∀ (L : List Nat), L.Nodup → (∀ j ∈ L, j < G1.edges.length) → (L.map iso.efwd).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have ha_lt := hlt a (List.mem_cons_self ..)
          have hb_lt := hlt b (List.mem_cons_of_mem _ hb)
          have heq : b = a := by
            have := congrArg iso.ebwd hab
            rw [iso.e_left b hb_lt, iso.e_left a ha_lt] at this
            exact this
          exact hnd.1 (heq ▸ hb)
      exact hinj M hM.1 hM.2.1
    · intro j2 hj2
      rcases List.mem_map.mp hj2 with ⟨j1, hj1, rfl⟩
      exact iso.efwd_lt j1 (hM.2.1 j1 hj1)
    · intro k1 hk1 k2 hk2 hne hlt1 hlt2
      rcases List.mem_map.mp hk1 with ⟨j1, hj1, rfl⟩
      rcases List.mem_map.mp hk2 with ⟨j2, hj2, rfl⟩
      have hjne : j1 ≠ j2 := fun e => hne (by rw [e])
      have hj1_lt := hM.2.1 j1 hj1
      have hj2_lt := hM.2.1 j2 hj2
      have hdisj := hM.2.2 j1 hj1 j2 hj2 hjne hj1_lt hj2_lt
      have hno_shared : ∀ w < G2.n,
          edgeIncident G2.edges[iso.efwd j1] w = true →
          edgeIncident G2.edges[iso.efwd j2] w = true → False := by
        intro w hw hi1 hi2
        let v := iso.vbwd w
        have hv : v < G1.n := iso.vbwd_lt w hw
        have h1 := iso.inc_iff j1 hj1_lt v hv
        have h2 := iso.inc_iff j2 hj2_lt v hv
        simp only [v, iso.v_right w hw] at h1 h2
        rw [hi1] at h1; rw [hi2] at h2
        rw [edgeIncident_iff] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact hdisj.1 (h1a.trans h2a.symm)
        · exact hdisj.2.1 (h1a.trans h2b.symm)
        · exact hdisj.2.2.1 (h1b.trans h2a.symm)
        · exact hdisj.2.2.2 (h1b.trans h2b.symm)
      have hw1 := G2.wf_lt G2.edges[iso.efwd j1] (List.getElem_mem hlt1)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro heq; exact hno_shared _ hw1.1 (by simp [edgeIncident]) (by rw [heq]; simp [edgeIncident])
      · intro heq; exact hno_shared _ hw1.1 (by simp [edgeIncident]) (by rw [heq]; simp [edgeIncident])
      · intro heq; exact hno_shared _ hw1.2.1 (by simp [edgeIncident]) (by rw [heq]; simp [edgeIncident])
      · intro heq; exact hno_shared _ hw1.2.1 (by simp [edgeIncident]) (by rw [heq]; simp [edgeIncident])
  have hle := matching_le_nu hM2
  simp only [M2, List.length_map] at hle
  omega

theorem graphIso_nu {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.nu = G2.nu :=
  Nat.le_antisymm (graphIso_nu_le iso) (graphIso_nu_le (graphIso_symm iso))

theorem graphIso_phi {G1 G2 : FinGraph} (iso : GraphIso G1 G2) : G1.phi = G2.phi := by
  unfold FinGraph.phi
  rw [iso.vn, iso.en, graphIso_nu iso]

theorem graphIso_exact {G1 G2 : FinGraph} (iso : GraphIso G1 G2) (hn1 : 1 ≤ G1.n)
    (h1 : ExactComplexity (protectedFn G1) G1.phi) :
    ExactComplexity (protectedFn G2) G2.phi := by
  apply exactComplexity_of_bounds
  · rw [← graphIso_phi iso]
    exact fcLB_of_graphIso iso h1.1
  · exact protectedFn_monUB (by rw [← iso.vn]; exact hn1)

theorem fcLB_restrict_switch_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2)
    {u : Nat} (hu : u < G1.n) (a : Bool) {k : Nat}
    (hlb : FcLB (restrictFn (protectedFn G1) u a) k) :
    FcLB (restrictFn (protectedFn G2) (iso.vfwd u) a) k := by
  let φ : Nat → Nat := fun y =>
    if y < G2.n then iso.vbwd y else G1.n + iso.ebwd (y - G2.n)
  apply fcLB_of_var_equiv φ hlb
  intro env
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn]
  rw [protectedFn_iff, protectedFn_iff]
  have hsw : ∀ v < G1.n,
      update (fun y => env (φ y)) (iso.vfwd u) a (iso.vfwd v) = update env u a v := by
    intro v hv
    by_cases hvu : v = u
    · subst hvu; simp [update]
    · have hne : iso.vfwd v ≠ iso.vfwd u := by
        intro heq
        have := congrArg iso.vbwd heq
        rw [iso.v_left v hv, iso.v_left u hu] at this
        exact hvu this
      simp [update, hvu, hne, φ, iso.vfwd_lt v hv, iso.v_left v hv]
  have hed : ∀ j < G1.edges.length,
      update (fun y => env (φ y)) (iso.vfwd u) a (G2.n + iso.efwd j) = update env u a (G1.n + j) := by
    intro j hj
    have h1 : G2.n + iso.efwd j ≠ iso.vfwd u := by have := iso.vfwd_lt u hu; omega
    have h2 : ¬ (G2.n + iso.efwd j < G2.n) := by omega
    have h3 : G1.n + j ≠ u := by omega
    simp [update, h1, h3, φ, h2, iso.e_left j hj]
  constructor
  · intro h v hv
    rcases h (iso.vfwd v) (iso.vfwd_lt v hv) with h1 | ⟨j2, hj2, hinc2, h2⟩
    · left; rw [hsw v hv] at h1; exact h1
    · right
      let j1 := iso.ebwd j2
      have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
      have hinc1 : edgeIncident G1.edges[j1] v = true := by
        have h0 := iso.inc_iff j1 hj1 v hv
        have heq : iso.efwd j1 = j2 := iso.e_right j2 hj2
        simp only [heq] at h0; rw [h0]; exact hinc2
      have h2' : update env u a (G1.n + j1) = true := by
        rw [← hed j1 hj1]; simpa [j1, iso.e_right j2 hj2] using h2
      exact ⟨j1, hj1, hinc1, h2'⟩
  · intro h w hw
    let v := iso.vbwd w
    have hv : v < G1.n := iso.vbwd_lt w hw
    rcases h v hv with h1 | ⟨j, hj, hinc, h2⟩
    · left; have := hsw v hv; simp only [v, iso.v_right w hw] at this; rw [this]; exact h1
    · right
      have he_lt : iso.efwd j < G2.edges.length := iso.efwd_lt j hj
      have hinc2 : edgeIncident G2.edges[iso.efwd j] w = true := by
        have h0 := iso.inc_iff j hj v hv
        simp only [v, iso.v_right w hw] at h0; rw [← h0]; exact hinc
      exact ⟨iso.efwd j, he_lt, hinc2, by rw [hed j hj]; exact h2⟩

theorem deleteEdge_nu_le (G : FinGraph) (j : Nat) (hj : j < G.edges.length) :
    (G.deleteEdge j).nu ≤ G.nu := by
  rcases exists_max_matching (G.deleteEdge j) with ⟨M, hM, hlen⟩
  let M' := M.map (shiftUp j)
  have hlen_del : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  have hedge_eq : ∀ (k : Nat) (hk : k < (G.deleteEdge j).edges.length) (hk' : shiftUp j k < G.edges.length),
      G.edges[shiftUp j k]'hk' = (G.deleteEdge j).edges[k]'hk := by
    intro k hk hk'
    by_cases hkj : k < j
    · simp only [shiftUp, hkj, ite_true] at hk' ⊢
      exact (removeAt_getElem_lt G.edges j k hk hk' hkj).symm
    · simp only [shiftUp, hkj, ite_false] at hk' ⊢
      exact (removeAt_getElem_ge G.edges j k hk hk' (by omega)).symm
  have hM' : G.IsMatching M' := by
    refine ⟨?_, ?_, ?_⟩
    · have hinj : ∀ (L : List Nat), L.Nodup → (L.map (shiftUp j)).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have heq : b = a := by
            unfold shiftUp at hab
            by_cases h1 : b < j <;> by_cases h2 : a < j <;> simp [h1, h2] at hab <;> omega
          exact hnd.1 (heq ▸ hb)
      exact hinj M hM.1
    · intro k hk
      rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
      have hi_lt := hM.2.1 i hi
      unfold shiftUp; split <;> omega
    · intro k1 hk1 k2 hk2 hne h1 h2
      rcases List.mem_map.mp hk1 with ⟨i1, hi1, rfl⟩
      rcases List.mem_map.mp hk2 with ⟨i2, hi2, rfl⟩
      have hine : i1 ≠ i2 := fun e => hne (by rw [e])
      have hi1_lt := hM.2.1 i1 hi1
      have hi2_lt := hM.2.1 i2 hi2
      rw [hedge_eq i1 hi1_lt h1, hedge_eq i2 hi2_lt h2]
      exact hM.2.2 i1 hi1 i2 hi2 hine hi1_lt hi2_lt
  have hle := matching_le_nu hM'
  simp only [M', List.length_map] at hle
  omega

theorem deleteVertex_nu_le (G : FinGraph) (u : Nat) (hu : u < G.n) :
    (G.deleteVertex u hu).nu ≤ G.nu := by
  rcases exists_max_matching (G.deleteVertex u hu) with ⟨M, hM, hlen⟩
  let nonInc := nonIncidentIdxsAux G.edges 0 u
  have hni_len : nonInc.length = (G.deleteVertex u hu).edges.length := by
    simp only [nonInc, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G.edges 0 u
  have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
  let M' := M.map (fun i => nonInc.getD i 0)
  have hM' : G.IsMatching M' := by
    refine ⟨?_, ?_, ?_⟩
    · have hinj : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < nonInc.length) →
          (L.map (fun i => nonInc.getD i 0)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have ha_lt := hlt a (List.mem_cons_self ..)
          have hb_lt := hlt b (List.mem_cons_of_mem _ hb)
          rw [getD_eq_getElem nonInc b 0 hb_lt, getD_eq_getElem nonInc a 0 ha_lt] at hab
          have hpos_b := findPosAux_get hni_nd 0 b hb_lt
          have hpos_a := findPosAux_get hni_nd 0 a ha_lt
          rw [hab] at hpos_b
          have hba : b = a := by omega
          exact hnd.1 (hba ▸ hb)
      exact hinj M hM.1 (fun i hi => hni_len ▸ hM.2.1 i hi)
    · intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      have hi_del := hM.2.1 i hi
      have hi_ni : i < nonInc.length := hni_len ▸ hi_del
      have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
        simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi_del
      rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hjG, _, _⟩
      rw [getD_eq_getElem nonInc i 0 hi_ni]
      simpa [nonInc] using hjG
    · intro k1 hk1 k2 hk2 hne h1 h2
      rcases List.mem_map.mp hk1 with ⟨i1, hi1, rfl⟩
      rcases List.mem_map.mp hk2 with ⟨i2, hi2, rfl⟩
      have hine : i1 ≠ i2 := fun e => hne (by rw [e])
      have hi1_del := hM.2.1 i1 hi1
      have hi2_del := hM.2.1 i2 hi2
      have hi1_ni : i1 < nonInc.length := hni_len ▸ hi1_del
      have hi2_ni : i2 < nonInc.length := hni_len ▸ hi2_del
      have hi1_f : i1 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
        simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi1_del
      have hi2_f : i2 < (G.edges.filter (fun e => !edgeIncident e u)).length := by
        simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi2_del
      rcases nonIncidentIdxsAux_get G.edges 0 u i1 hi1_ni hi1_f with ⟨_, hj1G, heq1, hnot1⟩
      rcases nonIncidentIdxsAux_get G.edges 0 u i2 hi2_ni hi2_f with ⟨_, hj2G, heq2, hnot2⟩
      have hdisj := hM.2.2 i1 hi1 i2 hi2 hine hi1_del hi2_del
      have hd1 : (G.deleteVertex u hu).edges[i1]'hi1_del =
          (shiftDownVert u (G.edges[nonInc.getD i1 0]'h1).1,
           shiftDownVert u (G.edges[nonInc.getD i1 0]'h1).2) := by
        simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
        have he1 : G.edges[nonInc.getD i1 0]'h1 = (G.edges.filter (fun e => !edgeIncident e u))[i1]'hi1_f := by
          have hg := getD_eq_getElem nonInc i1 0 hi1_ni
          rw [← heq1]; congr 1
        rw [he1]
      have hd2 : (G.deleteVertex u hu).edges[i2]'hi2_del =
          (shiftDownVert u (G.edges[nonInc.getD i2 0]'h2).1,
           shiftDownVert u (G.edges[nonInc.getD i2 0]'h2).2) := by
        simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
        have he2 : G.edges[nonInc.getD i2 0]'h2 = (G.edges.filter (fun e => !edgeIncident e u))[i2]'hi2_f := by
          have hg := getD_eq_getElem nonInc i2 0 hi2_ni
          rw [← heq2]; congr 1
        rw [he2]
      rw [hd1, hd2] at hdisj
      refine ⟨fun e => hdisj.1 (by rw [e]), fun e => hdisj.2.1 (by rw [e]),
              fun e => hdisj.2.2.1 (by rw [e]), fun e => hdisj.2.2.2 (by rw [e])⟩
  have hle := matching_le_nu hM'
  simp only [M', List.length_map] at hle
  omega

/-! ## Section 2: General Leaf-Attachment `attachLeaves` & Shared Wire-Counting Core -/

/-- Attach `r` new leaf vertices `G0.n .. G0.n + r - 1` to vertex `u < G0.n` of `G0`. -/
def attachLeaves (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r : Nat) : FinGraph where
  n := G0.n + r
  edges := G0.edges ++ (List.range r).map (fun i => (u, G0.n + i))
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he0 | he1
    · have ⟨h1, h2, hne⟩ := G0.wf_lt e he0
      exact ⟨by omega, by omega, hne⟩
    · rcases List.mem_map.mp he1 with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨G0.wf_nodup, ?_, ?_⟩
    · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (u, G0.n + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hpair⟩
          have : b = a := by have := congrArg Prod.snd hpair; omega
          exact hnd.1 (this ▸ hb)
      exact hmap (List.range r) List.nodup_range
    · intro a ha b hb hab
      subst hab
      have ha_lt := (G0.wf_lt a ha).2.1
      rcases List.mem_map.mp hb with ⟨i, _, heq⟩
      have : a.2 = G0.n + i := congrArg Prod.snd heq.symm
      omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with he0 | he1 <;> rcases hrev with hr0 | hr1
    · exact G0.wf_no_rev e he0 hr0
    · have hlt := G0.wf_lt e he0
      rcases List.mem_map.mp hr1 with ⟨i, _, hp⟩
      have : e.1 = G0.n + i := congrArg Prod.snd hp.symm
      omega
    · rcases List.mem_map.mp he1 with ⟨i, _, rfl⟩
      have hlt := G0.wf_lt (G0.n + i, u) hr0
      omega
    · rcases List.mem_map.mp he1 with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hr1 with ⟨j, _, hp⟩
      have : u = G0.n + i := congrArg Prod.fst hp
      omega

theorem attachLeaves_n (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r : Nat) :
    (attachLeaves G0 u hu r).n = G0.n + r := rfl

theorem attachLeaves_edges_length (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r : Nat) :
    (attachLeaves G0 u hu r).edges.length = G0.edges.length + r := by
  simp [attachLeaves]

theorem attachLeaves_edge_old (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r j : Nat)
    (hj : j < G0.edges.length) (hj' : j < (attachLeaves G0 u hu r).edges.length) :
    (attachLeaves G0 u hu r).edges[j]'hj' = G0.edges[j]'hj := by
  simp [attachLeaves, List.getElem_append_left hj]

theorem attachLeaves_edge_new (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r i : Nat)
    (_hi : i < r) (hidx : G0.edges.length + i < (attachLeaves G0 u hu r).edges.length) :
    (attachLeaves G0 u hu r).edges[G0.edges.length + i]'hidx = (u, G0.n + i) := by
  simp only [attachLeaves]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp [Nat.add_sub_cancel_left]

/-- **Universal Matching Number of `attachLeaves`:**
    For EVERY `G0`, `u < G0.n`, and `1 ≤ r`, `ν(attachLeaves G0 u hu r) = ν(G0 - u) + 1`! -/
theorem attachLeaves_nu_of_deleteVertex (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    {r : Nat} (hr : 1 ≤ r) :
    (attachLeaves G0 u hu r).nu = (G0.deleteVertex u hu).nu + 1 := by
  let G := attachLeaves G0 u hu r
  let nonInc := nonIncidentIdxsAux G0.edges 0 u
  have hni_len : nonInc.length = (G0.deleteVertex u hu).edges.length := by
    simp only [nonInc, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G0.edges 0 u
  have hni_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G0.edges 0 u
  -- Lower bound: take max matching of `G0 - u`, embed into `G`, add leaf edge `G0.edges.length`!
  have hlb : (G0.deleteVertex u hu).nu + 1 ≤ G.nu := by
    rcases exists_max_matching (G0.deleteVertex u hu) with ⟨M0, hM0, hlen0⟩
    let M1 := G0.edges.length :: M0.map (fun i => nonInc.getD i 0)
    have hM1 : G.IsMatching M1 := by
      have hmap_lt : ∀ i ∈ M0, nonInc.getD i 0 < G0.edges.length := by
        intro i hi
        have hi_del := hM0.2.1 i hi
        have hi_ni : i < nonInc.length := hni_len ▸ hi_del
        have hi_f : i < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
          simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi_del
        rcases nonIncidentIdxsAux_get G0.edges 0 u i hi_ni hi_f with ⟨_, hjG, _, _⟩
        rw [getD_eq_getElem nonInc i 0 hi_ni]
        simpa [nonInc] using hjG
      have hmap_not_u : ∀ i ∈ M0, ∀ (h : nonInc.getD i 0 < G0.edges.length),
          edgeIncident (G0.edges[nonInc.getD i 0]'h) u = false := by
        intro i hi h
        have hi_del := hM0.2.1 i hi
        have hi_ni : i < nonInc.length := hni_len ▸ hi_del
        have hi_f : i < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
          simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi_del
        rcases nonIncidentIdxsAux_get G0.edges 0 u i hi_ni hi_f with ⟨_, _, _, hnot⟩
        have hg := getD_eq_getElem nonInc i 0 hi_ni
        have hidx_eq : nonInc.getD i 0 = (nonIncidentIdxsAux G0.edges 0 u)[i]'hi_ni - 0 := by
          simpa [nonInc] using hg
        rw [← hnot]; congr 2
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_map.mp hm with ⟨i, hi, heq⟩
          have := hmap_lt i hi; omega
        · have hinj : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < nonInc.length) →
              (L.map (fun i => nonInc.getD i 0)).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons a rest ih =>
              intro hnd hlt; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
              intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
              have ha_lt := hlt a (List.mem_cons_self ..)
              have hb_lt := hlt b (List.mem_cons_of_mem _ hb)
              rw [getD_eq_getElem nonInc b 0 hb_lt, getD_eq_getElem nonInc a 0 ha_lt] at hab
              have hpa := findPosAux_get hni_nd 0 a ha_lt
              have hpb := findPosAux_get hni_nd 0 b hb_lt
              rw [hab] at hpb
              have hba : b = a := by omega
              exact hnd.1 (hba ▸ hb)
          exact hinj M0 hM0.1 (fun i hi => hni_len ▸ hM0.2.1 i hi)
      · intro j hj
        rw [List.mem_cons] at hj
        rcases hj with rfl | hj'
        · rw [attachLeaves_edges_length]; omega
        · rcases List.mem_map.mp hj' with ⟨i, hi, rfl⟩
          have := hmap_lt i hi
          rw [attachLeaves_edges_length]; omega
      · intro j1 hj1 j2 hj2 hne h1 h2
        have hleaf : G.edges[G0.edges.length]'(by rw [attachLeaves_edges_length]; omega) = (u, G0.n) := by
          simpa using attachLeaves_edge_new G0 u hu r 0 (by omega) (by rw [attachLeaves_edges_length]; omega)
        rw [List.mem_cons] at hj1 hj2
        rcases hj1 with rfl | hj1' <;> rcases hj2 with rfl | hj2'
        · exact (hne rfl).elim
        · rcases List.mem_map.mp hj2' with ⟨i2, hi2, rfl⟩
          have hlt2 := hmap_lt i2 hi2
          have hnot2 := hmap_not_u i2 hi2 hlt2
          have hwf2 := G0.wf_lt G0.edges[nonInc.getD i2 0] (List.getElem_mem hlt2)
          rw [hleaf, attachLeaves_edge_old G0 u hu r _ hlt2 h2]
          refine ⟨fun h => (by have ht := (edgeIncident_iff (G0.edges[nonInc.getD i2 0]'hlt2) u).mpr (Or.inl h.symm); rw [ht] at hnot2; cases hnot2),
                  fun h => (by have ht := (edgeIncident_iff (G0.edges[nonInc.getD i2 0]'hlt2) u).mpr (Or.inr h.symm); rw [ht] at hnot2; cases hnot2),
                  by omega, by omega⟩
        · rcases List.mem_map.mp hj1' with ⟨i1, hi1, rfl⟩
          have hlt1 := hmap_lt i1 hi1
          have hnot1 := hmap_not_u i1 hi1 hlt1
          have hwf1 := G0.wf_lt G0.edges[nonInc.getD i1 0] (List.getElem_mem hlt1)
          rw [hleaf, attachLeaves_edge_old G0 u hu r _ hlt1 h1]
          refine ⟨fun h => (by have ht := (edgeIncident_iff (G0.edges[nonInc.getD i1 0]'hlt1) u).mpr (Or.inl h); rw [ht] at hnot1; cases hnot1),
                  by omega,
                  fun h => (by have ht := (edgeIncident_iff (G0.edges[nonInc.getD i1 0]'hlt1) u).mpr (Or.inr h); rw [ht] at hnot1; cases hnot1),
                  by omega⟩
        · rcases List.mem_map.mp hj1' with ⟨i1, hi1, rfl⟩
          rcases List.mem_map.mp hj2' with ⟨i2, hi2, rfl⟩
          have hine : i1 ≠ i2 := fun e => hne (by rw [e])
          have hlt1 := hmap_lt i1 hi1
          have hlt2 := hmap_lt i2 hi2
          rw [attachLeaves_edge_old G0 u hu r _ hlt1 h1, attachLeaves_edge_old G0 u hu r _ hlt2 h2]
          have hi1_del := hM0.2.1 i1 hi1
          have hi2_del := hM0.2.1 i2 hi2
          have hi1_ni : i1 < nonInc.length := hni_len ▸ hi1_del
          have hi2_ni : i2 < nonInc.length := hni_len ▸ hi2_del
          have hi1_f : i1 < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi1_del
          have hi2_f : i2 < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi2_del
          rcases nonIncidentIdxsAux_get G0.edges 0 u i1 hi1_ni hi1_f with ⟨_, _, heq1, _⟩
          rcases nonIncidentIdxsAux_get G0.edges 0 u i2 hi2_ni hi2_f with ⟨_, _, heq2, _⟩
          have hdisj := hM0.2.2 i1 hi1 i2 hi2 hine hi1_del hi2_del
          have hd1 : (G0.deleteVertex u hu).edges[i1]'hi1_del =
              (shiftDownVert u (G0.edges[nonInc.getD i1 0]'hlt1).1,
               shiftDownVert u (G0.edges[nonInc.getD i1 0]'hlt1).2) := by
            simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hg := getD_eq_getElem nonInc i1 0 hi1_ni
            have he1 : G0.edges[nonInc.getD i1 0]'hlt1 = (G0.edges.filter (fun e => !edgeIncident e u))[i1]'hi1_f := by
              rw [← heq1]; congr 1
            rw [he1]
          have hd2 : (G0.deleteVertex u hu).edges[i2]'hi2_del =
              (shiftDownVert u (G0.edges[nonInc.getD i2 0]'hlt2).1,
               shiftDownVert u (G0.edges[nonInc.getD i2 0]'hlt2).2) := by
            simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hg := getD_eq_getElem nonInc i2 0 hi2_ni
            have he2 : G0.edges[nonInc.getD i2 0]'hlt2 = (G0.edges.filter (fun e => !edgeIncident e u))[i2]'hi2_f := by
              rw [← heq2]; congr 1
            rw [he2]
          rw [hd1, hd2] at hdisj
          refine ⟨fun e => hdisj.1 (by rw [e]), fun e => hdisj.2.1 (by rw [e]),
                  fun e => hdisj.2.2.1 (by rw [e]), fun e => hdisj.2.2.2 (by rw [e])⟩
    have hle := matching_le_nu hM1
    simp only [M1, List.length_cons, List.length_map] at hle
    omega
  -- Upper bound: any matching `M` of `G` has at most 1 edge incident to `u`; all others lie in `G0 - u`!
  have hub : G.nu ≤ (G0.deleteVertex u hu).nu + 1 := by
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    let isIncU (j : Nat) : Bool :=
      if h : j < G.edges.length then edgeIncident (G.edges[j]'h) u else false
    let M_inc := M.filter isIncU
    let M_rest := M.filter (fun j => !isIncU j)
    have hlen_split : M_inc.length + M_rest.length = M.length := by
      have haux : ∀ (L : List Nat), (L.filter isIncU).length + (L.filter (fun j => !isIncU j)).length = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter, List.length_cons]
          cases isIncU a <;> simp <;> omega
      exact haux M
    have hinc_le1 : M_inc.length ≤ 1 := by
      cases hmi : M_inc with
      | nil => simp
      | cons j1 rest =>
        cases rest with
        | nil => simp
        | cons j2 _ =>
          exfalso
          have hnd : M_inc.Nodup := nodup_filter _ hM.1
          rw [hmi, List.nodup_cons] at hnd
          have hjne : j1 ≠ j2 := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
          have hm1 : j1 ∈ M_inc := by rw [hmi]; exact List.mem_cons_self ..
          have hm2 : j2 ∈ M_inc := by rw [hmi]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          rcases List.mem_filter.mp hm1 with ⟨hj1M, hi1⟩
          rcases List.mem_filter.mp hm2 with ⟨hj2M, hi2⟩
          have h1 := hM.2.1 j1 hj1M
          have h2 := hM.2.1 j2 hj2M
          simp only [isIncU, h1, h2, dite_true, edgeIncident_iff] at hi1 hi2
          have hd := hM.2.2 j1 hj1M j2 hj2M hjne h1 h2
          rcases hi1 with ha | hb <;> rcases hi2 with hc | hd'
          · exact hd.1 (ha.trans hc.symm)
          · exact hd.2.1 (ha.trans hd'.symm)
          · exact hd.2.2.1 (hb.trans hc.symm)
          · exact hd.2.2.2 (hb.trans hd'.symm)
    -- Every `j ∈ M_rest` is an old edge of `G0` NOT incident to `u`, hence in `nonInc`!
    have hrest_in_ni : ∀ j ∈ M_rest, j ∈ nonInc := by
      intro j hj
      rcases List.mem_filter.mp hj with ⟨hjM, hnot⟩
      simp only [Bool.not_eq_true'] at hnot
      have hjG := hM.2.1 j hjM
      simp only [isIncU, hjG, dite_true] at hnot
      have hj0 : j < G0.edges.length := by
        apply Classical.byContradiction
        intro hge
        have hj_lt : j - G0.edges.length < r := by rw [attachLeaves_edges_length] at hjG; omega
        have heq := attachLeaves_edge_new G0 u hu r (j - G0.edges.length) hj_lt (by simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt hge)] using hjG)
        have hidx : G0.edges.length + (j - G0.edges.length) = j := by omega
        simp only [hidx] at heq
        rw [heq] at hnot
        simp [edgeIncident] at hnot
      rw [attachLeaves_edge_old G0 u hu r j hj0 hjG] at hnot
      exact (nonIncidentIdxsAux_mem_iff G0.edges 0 u j).mpr ⟨Nat.zero_le _, by simpa using hj0, by simpa using hnot⟩
    let M_del := M_rest.map (fun j => findPosAux nonInc 0 j)
    have hM_del : (G0.deleteVertex u hu).IsMatching M_del := by
      have hpos_get : ∀ j ∈ M_rest, ∃ (h : findPosAux nonInc 0 j < nonInc.length), nonInc[findPosAux nonInc 0 j]'h = j := by
        intro j hj
        rcases List.getElem_of_mem (hrest_in_ni j hj) with ⟨i, hi, hij⟩
        have hp : findPosAux nonInc 0 j = i := by rw [← hij]; simpa using findPosAux_get hni_nd 0 i hi
        exact ⟨by rw [hp]; exact hi, by simp only [hp]; exact hij⟩
      refine ⟨?_, ?_, ?_⟩
      · have hinj : ∀ (L : List Nat), L.Nodup → (∀ j ∈ L, j ∈ nonInc) →
            (L.map (fun j => findPosAux nonInc 0 j)).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a t iht =>
            intro hnd hmem; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, iht hnd.2 (fun j hj => hmem j (List.mem_cons_of_mem _ hj))⟩
            intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
            rcases List.getElem_of_mem (hmem a (List.mem_cons_self ..)) with ⟨ia, hia, hia_eq⟩
            rcases List.getElem_of_mem (hmem b (List.mem_cons_of_mem _ hb)) with ⟨ib, hib, hib_eq⟩
            have hpa : findPosAux nonInc 0 a = ia := by rw [← hia_eq]; simpa using findPosAux_get hni_nd 0 ia hia
            have hpb : findPosAux nonInc 0 b = ib := by rw [← hib_eq]; simpa using findPosAux_get hni_nd 0 ib hib
            have hi_eq : ib = ia := by omega
            have hba : b = a := by rw [← hib_eq, ← hia_eq]; congr 1
            exact hnd.1 (hba ▸ hb)
        exact hinj M_rest (nodup_filter _ hM.1) hrest_in_ni
      · intro i hi
        rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
        rcases hpos_get j hj with ⟨hlt, _⟩
        rw [← hni_len]; exact hlt
      · intro i1 hi1 i2 hi2 hne h1 h2
        rcases List.mem_map.mp hi1 with ⟨j1, hj1, rfl⟩
        rcases List.mem_map.mp hi2 with ⟨j2, hj2, rfl⟩
        have hjne : j1 ≠ j2 := fun e => hne (by rw [e])
        rcases hpos_get j1 hj1 with ⟨hp1, hget1⟩
        rcases hpos_get j2 hj2 with ⟨hp2, hget2⟩
        have h1f : findPosAux nonInc 0 j1 < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
          simpa [FinGraph.deleteVertex, deleteVertexEdges] using h1
        have h2f : findPosAux nonInc 0 j2 < (G0.edges.filter (fun e => !edgeIncident e u)).length := by
          simpa [FinGraph.deleteVertex, deleteVertexEdges] using h2
        rcases nonIncidentIdxsAux_get G0.edges 0 u _ hp1 h1f with ⟨_, hj1_lt0, heq1, hnot1⟩
        rcases nonIncidentIdxsAux_get G0.edges 0 u _ hp2 h2f with ⟨_, hj2_lt0, heq2, hnot2⟩
        have hj1M : j1 ∈ M := (List.mem_filter.mp hj1).1
        have hj2M : j2 ∈ M := (List.mem_filter.mp hj2).1
        have hj1G := hM.2.1 j1 hj1M
        have hj2G := hM.2.1 j2 hj2M
        have hj1_lt : j1 < G0.edges.length := by simpa [nonInc, hget1] using hj1_lt0
        have hj2_lt : j2 < G0.edges.length := by simpa [nonInc, hget2] using hj2_lt0
        have hdisj := hM.2.2 j1 hj1M j2 hj2M hjne hj1G hj2G
        rw [attachLeaves_edge_old G0 u hu r j1 hj1_lt hj1G,
            attachLeaves_edge_old G0 u hu r j2 hj2_lt hj2G] at hdisj
        have hd1 : (G0.deleteVertex u hu).edges[findPosAux nonInc 0 j1]'h1 =
            (shiftDownVert u (G0.edges[j1]'hj1_lt).1, shiftDownVert u (G0.edges[j1]'hj1_lt).2) := by
          simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have : (G0.edges.filter (fun e => !edgeIncident e u))[findPosAux nonInc 0 j1]'h1f = G0.edges[j1]'hj1_lt := by
            simpa [nonInc, hget1] using heq1.symm
          rw [this]
        have hd2 : (G0.deleteVertex u hu).edges[findPosAux nonInc 0 j2]'h2 =
            (shiftDownVert u (G0.edges[j2]'hj2_lt).1, shiftDownVert u (G0.edges[j2]'hj2_lt).2) := by
          simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have : (G0.edges.filter (fun e => !edgeIncident e u))[findPosAux nonInc 0 j2]'h2f = G0.edges[j2]'hj2_lt := by
            simpa [nonInc, hget2] using heq2.symm
          rw [this]
        have hn1 : edgeIncident (G0.edges[j1]'hj1_lt) u = false := by simpa [nonInc, hget1] using hnot1
        have hn2 : edgeIncident (G0.edges[j2]'hj2_lt) u = false := by simpa [nonInc, hget2] using hnot2
        have hu11 : (G0.edges[j1]'hj1_lt).1 ≠ u := fun h => by simp [edgeIncident, h] at hn1
        have hu12 : (G0.edges[j1]'hj1_lt).2 ≠ u := fun h => by simp [edgeIncident, h] at hn1
        have hu21 : (G0.edges[j2]'hj2_lt).1 ≠ u := fun h => by simp [edgeIncident, h] at hn2
        have hu22 : (G0.edges[j2]'hj2_lt).2 ≠ u := fun h => by simp [edgeIncident, h] at hn2
        rw [hd1, hd2]
        refine ⟨fun e => hdisj.1 (shiftDown_inj hu11 hu21 e),
                fun e => hdisj.2.1 (shiftDown_inj hu11 hu22 e),
                fun e => hdisj.2.2.1 (shiftDown_inj hu12 hu21 e),
                fun e => hdisj.2.2.2 (shiftDown_inj hu12 hu22 e)⟩
    have hle := matching_le_nu hM_del
    simp only [M_del, List.length_map] at hle
    omega
  dsimp only [G] at hlb hub
  omega

/-- Semantic characterization of `protectedFn (attachLeaves G0 u hu r)`. -/
theorem protectedFn_attachLeaves_iff (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (r : Nat)
    (env : Nat → Bool) :
    protectedFn (attachLeaves G0 u hu r) env = true ↔
      (∀ v < G0.n, v ≠ u →
        env v = true ∨ ∃ (j : Nat) (hj : j < G0.edges.length),
          edgeIncident G0.edges[j] v = true ∧ env (G0.n + r + j) = true) ∧
      (env u = true ∨
        (∃ (j : Nat) (hj : j < G0.edges.length),
          edgeIncident G0.edges[j] u = true ∧ env (G0.n + r + j) = true) ∨
        (∃ i < r, env (G0.n + r + G0.edges.length + i) = true)) ∧
      (∀ i < r, env (G0.n + i) = true ∨ env (G0.n + r + G0.edges.length + i) = true) := by
  let G := attachLeaves G0 u hu r
  rw [protectedFn_iff]
  have hGn : G.n = G0.n + r := rfl
  have hGe : G.edges.length = G0.edges.length + r := attachLeaves_edges_length G0 u hu r
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases h v (by rw [hGn]; omega) with hsw | ⟨k, hk, hinc, henv⟩
      · exact Or.inl hsw
      · by_cases hk0 : k < G0.edges.length
        · rw [attachLeaves_edge_old G0 u hu r k hk0 hk] at hinc
          exact Or.inr ⟨k, hk0, hinc, henv⟩
        · exfalso
          have hi : k - G0.edges.length < r := by rw [hGe] at hk; omega
          have heq := attachLeaves_edge_new G0 u hu r (k - G0.edges.length) hi
            (by simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt hk0)] using hk)
          have hidx : G0.edges.length + (k - G0.edges.length) = k := by omega
          simp only [hidx] at heq
          rw [heq, edgeIncident_iff] at hinc
          rcases hinc with h1 | h2
          · exact hvu h1.symm
          · omega
    · rcases h u (by rw [hGn]; omega) with hsw | ⟨k, hk, hinc, henv⟩
      · exact Or.inl hsw
      · by_cases hk0 : k < G0.edges.length
        · rw [attachLeaves_edge_old G0 u hu r k hk0 hk] at hinc
          exact Or.inr (Or.inl ⟨k, hk0, hinc, henv⟩)
        · have hi : k - G0.edges.length < r := by rw [hGe] at hk; omega
          have hidx : G0.edges.length + (k - G0.edges.length) = k := by omega
          right; right
          refine ⟨k - G0.edges.length, hi, ?_⟩
          have hvar : G0.n + r + G0.edges.length + (k - G0.edges.length) = G.n + k := by omega
          rw [hvar]; exact henv
    · intro i hi
      rcases h (G0.n + i) (by rw [hGn]; omega) with hsw | ⟨k, hk, hinc, henv⟩
      · exact Or.inl hsw
      · by_cases hk0 : k < G0.edges.length
        · exfalso
          rw [attachLeaves_edge_old G0 u hu r k hk0 hk, edgeIncident_iff] at hinc
          have hlt := G0.wf_lt G0.edges[k] (List.getElem_mem hk0)
          rcases hinc with h1 | h2 <;> omega
        · have hk' : k - G0.edges.length < r := by rw [hGe] at hk; omega
          have heq := attachLeaves_edge_new G0 u hu r (k - G0.edges.length) hk'
            (by simpa [Nat.add_sub_cancel' (Nat.le_of_not_lt hk0)] using hk)
          have hidx : G0.edges.length + (k - G0.edges.length) = k := by omega
          simp only [hidx] at heq
          rw [heq, edgeIncident_iff] at hinc
          rcases hinc with h1 | h2
          · omega
          · have hki : k = G0.edges.length + i := by omega
            right
            have hvar : G0.n + r + G0.edges.length + i = G.n + k := by omega
            rw [hvar]; exact henv
  · rintro ⟨hother, hu_cl, hleaf⟩ v hv
    by_cases hv0 : v < G0.n
    · by_cases hvu : v = u
      · subst hvu
        rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨i, hi, henv⟩
        · exact Or.inl hsw
        · right
          have hj' : j < G.edges.length := by rw [hGe]; omega
          refine ⟨j, hj', ?_, henv⟩
          rw [attachLeaves_edge_old G0 v hu r j hj hj']; exact hinc
        · right
          have hk' : G0.edges.length + i < G.edges.length := by rw [hGe]; omega
          refine ⟨G0.edges.length + i, hk', ?_, ?_⟩
          · rw [attachLeaves_edge_new G0 v hu r i hi hk']; simp [edgeIncident]
          · have hvar : G.n + (G0.edges.length + i) = G0.n + r + G0.edges.length + i := by omega
            rw [hvar]; exact henv
      · rcases hother v hv0 hvu with hsw | ⟨j, hj, hinc, henv⟩
        · exact Or.inl hsw
        · right
          have hj' : j < G.edges.length := by rw [hGe]; omega
          refine ⟨j, hj', ?_, henv⟩
          rw [attachLeaves_edge_old G0 u hu r j hj hj']; exact hinc
    · have hi : v - G0.n < r := by rw [hGn] at hv; omega
      have hvi : G0.n + (v - G0.n) = v := by omega
      rcases hleaf (v - G0.n) hi with hsw | henv
      · rw [hvi] at hsw; exact Or.inl hsw
      · right
        have hk' : G0.edges.length + (v - G0.n) < G.edges.length := by rw [hGe]; omega
        refine ⟨G0.edges.length + (v - G0.n), hk', ?_, ?_⟩
        · rw [attachLeaves_edge_new G0 u hu r (v - G0.n) hi hk']; simp [edgeIncident, hvi]
        · have hvar : G.n + (G0.edges.length + (v - G0.n)) = G0.n + r + G0.edges.length + (v - G0.n) := by omega
          rw [hvar]; exact henv

/-- Helper: under `x_u = 0` and `x_{w_i} = 1` in `attachLeaves G0 u hu (r+1)`,
    edge `e_i` plays the exact role of `x_u` in `attachLeaves G0 u hu r`! -/
theorem attachLeaves_restrict_leafSwitch_true (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (r i : Nat) (hi : i < r + 1) :
    let G := attachLeaves G0 u hu (r + 1)
    let G' := attachLeaves G0 u hu r
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (restrictFn (protectedFn G) u false) (G0.n + i) true (fun y => env (φ y)) =
      protectedFn G' env := by
  intro G G'
  let xi := G0.n + i
  let ei := G0.n + (r + 1) + G0.edges.length + i
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y
    else if y < G0.n + (r + 1) then
      G0.n + shiftDown i (y - G0.n)
    else if y < G0.n + (r + 1) + G0.edges.length then
      G0.n + r + (y - (G0.n + (r + 1)))
    else if y = ei then
      u
    else
      G0.n + r + G0.edges.length + shiftDown i (y - (G0.n + (r + 1) + G0.edges.length))
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn]
  rw [protectedFn_attachLeaves_iff, protectedFn_attachLeaves_iff]
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (update (fun y => env (φ y)) xi true) u false v = env v := by
    intro v hv hvu
    simp [update, hvu, show v ≠ xi by omega, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (update (fun y => env (φ y)) xi true) u false (G0.n + (r + 1) + j) =
      env (G0.n + r + j) := by
    intro j hj
    have h1 : G0.n + (r + 1) + j ≠ u := by omega
    have h2 : G0.n + (r + 1) + j ≠ xi := by omega
    have h3 : ¬ (G0.n + (r + 1) + j < G0.n) := by omega
    have h4 : ¬ (G0.n + (r + 1) + j < G0.n + (r + 1)) := by omega
    have h5 : G0.n + (r + 1) + j < G0.n + (r + 1) + G0.edges.length := by omega
    simp [update, h1, h2, φ, h3, h4, h5]
  have hleaf_sw : ∀ k < r + 1, k ≠ i →
      update (update (fun y => env (φ y)) xi true) u false (G0.n + k) =
      env (G0.n + shiftDown i k) := by
    intro k hk hki
    have h1 : G0.n + k ≠ u := by omega
    have h2 : G0.n + k ≠ xi := by omega
    have h3 : ¬ (G0.n + k < G0.n) := by omega
    have h4 : G0.n + k < G0.n + (r + 1) := by omega
    simp [update, h1, h2, φ, h3, h4]
  have hleaf_ed_i :
      update (update (fun y => env (φ y)) xi true) u false ei = env u := by
    have h1 : ei ≠ u := by omega
    have h2 : ei ≠ xi := by omega
    have h3 : ¬ (ei < G0.n) := by omega
    have h4 : ¬ (ei < G0.n + (r + 1)) := by omega
    have h5 : ¬ (ei < G0.n + (r + 1) + G0.edges.length) := by omega
    simp [update, h1, h2, φ, h3, h4, h5]
  have hleaf_ed_ne : ∀ k < r + 1, k ≠ i →
      update (update (fun y => env (φ y)) xi true) u false (G0.n + (r + 1) + G0.edges.length + k) =
      env (G0.n + r + G0.edges.length + shiftDown i k) := by
    intro k hk hki
    have h1 : G0.n + (r + 1) + G0.edges.length + k ≠ u := by omega
    have h2 : G0.n + (r + 1) + G0.edges.length + k ≠ xi := by omega
    have h3 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n) := by omega
    have h4 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1)) := by omega
    have h5 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1) + G0.edges.length) := by omega
    have h6 : G0.n + (r + 1) + G0.edges.length + k ≠ ei := by omega
    simp [update, h1, h2, φ, h3, h4, h5, h6]
  constructor
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu] at hsw; exact Or.inl hsw
      · rw [hedge_old j hj] at henv; exact Or.inr ⟨j, hj, hinc, henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · rw [hedge_old j hj] at henv; exact Or.inr (Or.inl ⟨j, hj, hinc, henv⟩)
      · by_cases hki : k = i
        · subst hki; rw [hleaf_ed_i] at henv; exact Or.inl henv
        · rw [hleaf_ed_ne k hk hki] at henv
          exact Or.inr (Or.inr ⟨shiftDown i k, shiftDown_lt_pred hi hki hk, henv⟩)
    · intro k hk
      let k' := shiftUp i k
      have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
      have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
      have hsd : shiftDown i k' = k := by
        simp only [k', shiftDown, shiftUp]
        by_cases h : k < i
        · simp [h]
        · simp [h, show ¬ (k + 1 < i) by omega]
      rcases hleaf k' hk'_lt with hsw | henv
      · rw [hleaf_sw k' hk'_lt hk'_ne, hsd] at hsw; exact Or.inl hsw
      · rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd] at henv; exact Or.inr henv
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu]; exact Or.inl hsw
      · exact Or.inr ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · right; right; exact ⟨i, hi, by rw [hleaf_ed_i]; exact hsw⟩
      · right; left; exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
      · right; right
        let k' := shiftUp i k
        have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
        have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
        have hsd : shiftDown i k' = k := by
          simp only [k', shiftDown, shiftUp]
          by_cases h : k < i
          · simp [h]
          · simp [h, show ¬ (k + 1 < i) by omega]
        exact ⟨k', hk'_lt, by rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd]; exact henv⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; left; simp [update, show G0.n + k ≠ u by omega]
      · rcases hleaf (shiftDown i k) (shiftDown_lt_pred hi hki hk) with hsw | henv
        · left; rw [hleaf_sw k hk hki]; exact hsw
        · right; rw [hleaf_ed_ne k hk hki]; exact henv

/-- Helper: under `x_u = 0`, `e_i = 0`, `x_{w_i} = 1` in `attachLeaves G0 u hu (r+1)`,
    the remaining function is `attachLeaves G0 u hu r` restricted at `x_u = 0`! -/
theorem attachLeaves_restrict_leafEdge_false (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (r i : Nat) (hi : i < r + 1) :
    let G := attachLeaves G0 u hu (r + 1)
    let G' := attachLeaves G0 u hu r
    let xi := G0.n + i
    let ei := G0.n + (r + 1) + G0.edges.length + i
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (restrictFn (restrictFn (protectedFn G) u false) ei false) xi true (fun y => env (φ y)) =
      restrictFn (protectedFn G') u false env := by
  intro G G' xi ei
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y
    else if y < G0.n + (r + 1) then
      G0.n + shiftDown i (y - G0.n)
    else if y < G0.n + (r + 1) + G0.edges.length then
      G0.n + r + (y - (G0.n + (r + 1)))
    else
      G0.n + r + G0.edges.length + shiftDown i (y - (G0.n + (r + 1) + G0.edges.length))
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn]
  rw [protectedFn_attachLeaves_iff, protectedFn_attachLeaves_iff]
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false v =
      update env u false v := by
    intro v hv hvu
    simp [update, hvu, show v ≠ ei by omega, show v ≠ xi by omega, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (update (update (fun y => env (φ y)) xi true) ei false) u false (G0.n + (r + 1) + j) =
      update env u false (G0.n + r + j) := by
    intro j hj
    have h1 : G0.n + (r + 1) + j ≠ u := by omega
    have h2 : G0.n + (r + 1) + j ≠ ei := by omega
    have h3 : G0.n + (r + 1) + j ≠ xi := by omega
    have h4 : ¬ (G0.n + (r + 1) + j < G0.n) := by omega
    have h5 : ¬ (G0.n + (r + 1) + j < G0.n + (r + 1)) := by omega
    have h6 : G0.n + (r + 1) + j < G0.n + (r + 1) + G0.edges.length := by omega
    simp [update, h1, h2, h3, φ, h4, h5, h6, show G0.n + r + j ≠ u by omega]
  have hleaf_sw : ∀ k < r + 1, k ≠ i →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false (G0.n + k) =
      update env u false (G0.n + shiftDown i k) := by
    intro k hk hki
    have h1 : G0.n + k ≠ u := by omega
    have h2 : G0.n + k ≠ ei := by omega
    have h3 : G0.n + k ≠ xi := by omega
    have h4 : ¬ (G0.n + k < G0.n) := by omega
    have h5 : G0.n + k < G0.n + (r + 1) := by omega
    simp [update, h1, h2, h3, φ, h4, h5, show G0.n + shiftDown i k ≠ u by omega]
  have hleaf_ed_ne : ∀ k < r + 1, k ≠ i →
      update (update (update (fun y => env (φ y)) xi true) ei false) u false
        (G0.n + (r + 1) + G0.edges.length + k) =
      update env u false (G0.n + r + G0.edges.length + shiftDown i k) := by
    intro k hk hki
    have h1 : G0.n + (r + 1) + G0.edges.length + k ≠ u := by omega
    have h2 : G0.n + (r + 1) + G0.edges.length + k ≠ ei := by omega
    have h3 : G0.n + (r + 1) + G0.edges.length + k ≠ xi := by omega
    have h4 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n) := by omega
    have h5 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1)) := by omega
    have h6 : ¬ (G0.n + (r + 1) + G0.edges.length + k < G0.n + (r + 1) + G0.edges.length) := by omega
    simp [update, h1, h2, h3, φ, h4, h5, h6, show G0.n + r + G0.edges.length + shiftDown i k ≠ u by omega]
  constructor
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu] at hsw; exact Or.inl hsw
      · rw [hedge_old j hj] at henv; exact Or.inr ⟨j, hj, hinc, henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · rw [hedge_old j hj] at henv; exact Or.inr (Or.inl ⟨j, hj, hinc, henv⟩)
      · by_cases hki : k = i
        · subst hki
          have : G0.n + (r + 1) + G0.edges.length + k = ei := rfl
          rw [this] at henv
          simp [update, show ei ≠ u by omega] at henv
        · rw [hleaf_ed_ne k hk hki] at henv
          exact Or.inr (Or.inr ⟨shiftDown i k, shiftDown_lt_pred hi hki hk, henv⟩)
    · intro k hk
      let k' := shiftUp i k
      have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
      have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
      have hsd : shiftDown i k' = k := by
        simp only [k', shiftDown, shiftUp]
        by_cases h : k < i
        · simp [h]
        · simp [h, show ¬ (k + 1 < i) by omega]
      rcases hleaf k' hk'_lt with hsw | henv
      · rw [hleaf_sw k' hk'_lt hk'_ne, hsd] at hsw; exact Or.inl hsw
      · rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd] at henv; exact Or.inr henv
  · rintro ⟨hother, hu_cl, hleaf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · rw [hsw_old v hv hvu]; exact Or.inl hsw
      · exact Or.inr ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨k, hk, henv⟩
      · simp [update] at hsw
      · right; left; exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
      · right; right
        let k' := shiftUp i k
        have hk'_lt : k' < r + 1 := by simp only [k', shiftUp]; split <;> omega
        have hk'_ne : k' ≠ i := by simp only [k', shiftUp]; split <;> omega
        have hsd : shiftDown i k' = k := by
          simp only [k', shiftDown, shiftUp]
          by_cases h : k < i
          · simp [h]
          · simp [h, show ¬ (k + 1 < i) by omega]
        exact ⟨k', hk'_lt, by rw [hleaf_ed_ne k' hk'_lt hk'_ne, hsd]; exact henv⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; left; simp [update, xi, show G0.n + k ≠ u by omega, show G0.n + k ≠ ei by omega]
      · rcases hleaf (shiftDown i k) (shiftDown_lt_pred hi hki hk) with hsw | henv
        · left; rw [hleaf_sw k hk hki]; exact hsw
        · right; rw [hleaf_ed_ne k hk hki]; exact henv

/-- Partial assignment `σ` setting all leaf switches `x_i = false` and all leaf edges `e_i = true`. -/
def attachLeavesSigma (G0 : FinGraph) (r : Nat) : Nat → Option Bool :=
  fun y =>
    if G0.n ≤ y ∧ y < G0.n + r then some false
    else if G0.n + r + G0.edges.length ≤ y ∧ y < G0.n + r + G0.edges.length + r then some true
    else none

/-- Under `attachLeavesSigma G0 r` (`r ≥ 1`), `attachLeaves G0 u hu r |_{x_u = 0}` reduces
    to `restrictFn (protectedFn G0) u true`! -/
theorem attachLeaves_restrict_sigma (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    {r : Nat} (hr : 1 ≤ r) :
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictPartial (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false)
        (attachLeavesSigma G0 r) (fun y => env (φ y)) =
      restrictFn (protectedFn G0) u true env := by
  let φ : Nat → Nat := fun y =>
    if y < G0.n then y else G0.n + (y - (G0.n + r))
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictPartial, restrictFn]
  rw [protectedFn_attachLeaves_iff, protectedFn_iff]
  have hsw_old : ∀ v < G0.n, v ≠ u →
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false v =
      update env u true v := by
    intro v hv hvu
    have hnot1 : ¬ (G0.n ≤ v ∧ v < G0.n + r) := by omega
    have hnot2 : ¬ (G0.n + r + G0.edges.length ≤ v ∧ v < G0.n + r + G0.edges.length + r) := by omega
    simp [update, hvu, applyPartial, attachLeavesSigma, hnot1, hnot2, φ, hv]
  have hedge_old : ∀ j < G0.edges.length,
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false (G0.n + r + j) =
      update env u true (G0.n + j) := by
    intro j hj
    have h1 : G0.n + r + j ≠ u := by omega
    have hnot1 : ¬ (G0.n ≤ G0.n + r + j ∧ G0.n + r + j < G0.n + r) := by omega
    have hnot2 : ¬ (G0.edges.length ≤ j) := by omega
    have hnot3 : ¬ (G0.n + r + j < G0.n) := by omega
    simp [update, h1, applyPartial, attachLeavesSigma, hnot1, hnot2, φ, hnot3,
          show G0.n + j ≠ u by omega]
  have hleaf_ed : ∀ i < r,
      update (applyPartial (attachLeavesSigma G0 r) (fun y => env (φ y))) u false
        (G0.n + r + G0.edges.length + i) = true := by
    intro i hi
    have h1 : G0.n + r + G0.edges.length + i ≠ u := by omega
    have hnot1 : ¬ (G0.n ≤ G0.n + r + G0.edges.length + i ∧
                    G0.n + r + G0.edges.length + i < G0.n + r) := by omega
    have h2 : G0.n + r + G0.edges.length ≤ G0.n + r + G0.edges.length + i ∧
              G0.n + r + G0.edges.length + i < G0.n + r + G0.edges.length + r := by omega
    simp [update, h1, applyPartial, attachLeavesSigma, hnot1, h2]
  constructor
  · rintro ⟨hother, _, _⟩ v hv
    by_cases hvu : v = u
    · subst hvu; left; simp [update]
    · rcases hother v hv hvu with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_old v hv hvu] at hsw; exact hsw
      · right; rw [hedge_old j hj] at henv; exact ⟨j, hj, hinc, henv⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hvu
      rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_old v hv hvu]; exact hsw
      · right; exact ⟨j, hj, hinc, by rw [hedge_old j hj]; exact henv⟩
    · right; right; exact ⟨0, by omega, hleaf_ed 0 (by omega)⟩
    · intro i hi; right; exact hleaf_ed i hi

/-- Indicator for the `2 * m` fanout-1 gates `U = {g 0, ..., g (m-1), h 0, ..., h (m-1)}`. -/
def attachLeavesU (m : Nat) (g h : Nat → Nat) : Nat → Bool :=
  fun k => ((List.range m).map g ++ (List.range m).map h).contains k

/-- Indicator for the `m` leaf-edge gates `H = {h 0, ..., h (m-1)}`. -/
def attachLeavesH (m : Nat) (h : Nat → Nat) : Nat → Bool :=
  fun k => ((List.range m).map h).contains k

/-- **Shared U-Avoiding Wire-Counting Core Lemma** (drives BOTH Theorem 1 AND Lemma 4C!):
    Given `G := attachLeaves G0 u hu (r + 1)` with `r ≥ 1`, `F := restrictFn (protectedFn G) u false`,
    lower bounds `B0_pin + 1` on `attachLeaves G0 u hu r` and `B0_pin` on its `x_u = 0` pin,
    and a minimum circuit `C` for `F` of size `< B0_pin + 3`:
    extracts `2 * (r + 1)` pairwise distinct fanout-1 gates `g_i, h_i` and proves the
    exact `u_avoiding_wire_count` inequality under `attachLeavesSigma G0 (r + 1)`. -/
theorem attachLeaves_wire_count (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    {r : Nat} (hr : 1 ≤ r) {B0_pin : Nat}
    (hlb_full : FcLB (protectedFn (attachLeaves G0 u hu r)) (B0_pin + 1))
    (hlb_pin : FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false) B0_pin)
    (hnc_G0_true : NonConst (restrictFn (protectedFn G0) u true))
    {C : Circuit Nat}
    (hmin : IsMinCircuit C (restrictFn (protectedFn (attachLeaves G0 u hu (r + 1))) u false))
    (hsz : C.size < B0_pin + 3) :
    let G := attachLeaves G0 u hu (r + 1)
    let σ := attachLeavesSigma G0 (r + 1)
    ∃ g h : Nat → Nat,
      (∀ i < r + 1,
        g i < C.size ∧
        fanout C (.var (G0.n + i)) = 1 ∧
        C.out.wire ≠ .var (G0.n + i) ∧
        (C.gate (g i)).usesWire (.var (G0.n + i)) ∧
        (C.gate (g i)).ctrlOfWire (.var (G0.n + i)) = false) ∧
      (∀ i < r + 1,
        h i < C.size ∧
        fanout C (.var (G.n + G0.edges.length + i)) = 1 ∧
        C.out.wire ≠ .var (G.n + G0.edges.length + i) ∧
        (C.gate (h i)).usesWire (.var (G.n + G0.edges.length + i)) ∧
        (C.gate (h i)).ctrlOfWire (.var (G.n + G0.edges.length + i)) = true) ∧
      (∀ i < r + 1, ∀ j < r + 1, (i ≠ j → g i ≠ g j) ∧ (i ≠ j → h i ≠ h j) ∧ g i ≠ h j) ∧
      (let U := attachLeavesU (r + 1) g h
       let H := attachLeavesH (r + 1) h
       let S' : Nat → Bool := fun k => constUnder C σ k && !U k
       let Sstar : Nat → Bool := fun k => S' k && decide (ReachesOutAvoiding C U k)
       let Sdead : Nat → Bool := fun k => S' k && !decide (ReachesOutAvoiding C U k)
       let T : Nat → Bool := fun k => Sstar k || frontierUnder C σ k
       (∀ k < C.size, U k = true → constUnder C σ k = true) ∧
       3 * (r + 1) + countTrue Sdead C.size +
         sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size
         ≤ countTrue (deadUnder C σ) C.size) := by
  intro G σ
  let F := restrictFn (protectedFn G) u false
  let xi (i : Nat) := G0.n + i
  let ei (i : Nat) := G.n + G0.edges.length + i
  have hGn : G.n = G0.n + (r + 1) := rfl
  have hxi_ne_u : ∀ k, xi k ≠ u := fun k => by dsimp only [xi]; omega
  have hei_ne_u : ∀ k, ei k ≠ u := fun k => by dsimp only [ei, G, attachLeaves]; omega
  have hxi_ne_ei : ∀ a b, a < r + 1 → xi a ≠ ei b := fun a b ha => by dsimp only [xi, ei]; rw [hGn]; omega
  have hei_ne_xi : ∀ a b, b < r + 1 → ei a ≠ xi b := fun a b hb => by dsimp only [xi, ei]; rw [hGn]; omega
  have hv_ne_xi : ∀ v k, v < G0.n → v ≠ xi k := fun v k hv => by dsimp only [xi]; omega
  have hv_ne_ei : ∀ v k, v < G0.n → v ≠ ei k := fun v k hv => by dsimp only [ei, G, attachLeaves]; omega
  have hxi_inj : ∀ a b, a ≠ b → xi a ≠ xi b := fun a b hab => by dsimp only [xi]; omega
  have hei_inj : ∀ a b, a ≠ b → ei a ≠ ei b := fun a b hab => by dsimp only [ei, G, attachLeaves]; omega
  have hσ_xi : ∀ i < r + 1, σ (xi i) = some false := by
    intro i hi; dsimp only [σ, attachLeavesSigma, xi]; simp [hi]
  have hσ_ei : ∀ i < r + 1, σ (ei i) = some true := by
    intro i hi; dsimp only [σ, attachLeavesSigma, ei, G, attachLeaves]
    have h1 : ¬ (G0.n ≤ G0.n + (r + 1) + G0.edges.length + i ∧
                 G0.n + (r + 1) + G0.edges.length + i < G0.n + (r + 1)) := by omega
    have h2 : G0.n + (r + 1) + G0.edges.length ≤ G0.n + (r + 1) + G0.edges.length + i ∧
              G0.n + (r + 1) + G0.edges.length + i < G0.n + (r + 1) + G0.edges.length + (r + 1) := by omega
    simp [h1, h2]
  have hσ_old : ∀ v < G0.n, σ v = none := by
    intro v hv; dsimp only [σ, attachLeavesSigma]
    have h1 : ¬ (G0.n ≤ v ∧ v < G0.n + (r + 1)) := by omega
    have h2 : ¬ (G0.n + (r + 1) + G0.edges.length ≤ v ∧
                 v < G0.n + (r + 1) + G0.edges.length + (r + 1)) := by omega
    simp [h1, h2]
  -- Witness helper: `F` depends on `xi i` and `ei i`, and their restrictions are non-constant.
  have hF_dep_x : ∀ i < r + 1, DependsOn F (xi i) := by
    intro i hi
    let j0 := if i = 0 then 1 else 0
    have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
    have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
    let env : Nat → Bool := fun y => y != ei i
    refine ⟨env, ?_⟩
    simp only [F, restrictFn]
    have hf : protectedFn G (update (update env (xi i) false) u false) = false := by
      cases hc : protectedFn G (update (update env (xi i) false) u false)
      · rfl
      · exfalso
        have hleaf := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 i hi
        rcases hleaf with h1 | h2
        · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
          simp [update, hxi_ne_u i] at h1
        · have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hvar] at h2
          simp [update, env, hei_ne_u i, hei_ne_xi i i hi] at h2
    have ht : protectedFn G (update (update env (xi i) true) u false) = true := by
      apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
      refine ⟨fun v hv hvu => Or.inl (by simp [update, env, hvu, hv_ne_xi v i hv, hv_ne_ei v i hv]),
              Or.inr (Or.inr ⟨j0, hj0_lt, by
                have hvar : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl
                rw [hvar]; simp [update, env, hei_ne_u j0, hei_ne_xi j0 i hi, hei_inj j0 i hj0_ne]⟩),
              fun k hk => ?_⟩
      have hx : G0.n + k = xi k := rfl; rw [hx]
      by_cases hki : k = i
      · subst hki; left; simp [update, hxi_ne_u k]
      · left; simp [update, env, hxi_ne_u k, hxi_inj k i hki, hxi_ne_ei k i hk]
    rw [hf, ht]; simp
  have hF_dep_e : ∀ i < r + 1, DependsOn F (ei i) := by
    intro i hi
    let env : Nat → Bool := fun y => y != xi i
    refine ⟨env, ?_⟩
    simp only [F, restrictFn]
    have hf : protectedFn G (update (update env (ei i) false) u false) = false := by
      cases hc : protectedFn G (update (update env (ei i) false) u false)
      · rfl
      · exfalso
        have hleaf := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 i hi
        rcases hleaf with h1 | h2
        · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
          simp [update, env, hxi_ne_u i, hxi_ne_ei i i hi] at h1
        · have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hvar] at h2
          simp [update, hei_ne_u i] at h2
    have ht : protectedFn G (update (update env (ei i) true) u false) = true := by
      apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
      refine ⟨fun v hv hvu => Or.inl (by simp [update, env, hvu, hv_ne_ei v i hv, hv_ne_xi v i hv]),
              Or.inr (Or.inr ⟨i, hi, by
                have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl
                rw [hvar]; simp [update, hei_ne_u i]⟩),
              fun k hk => ?_⟩
      by_cases hki : k = i
      · subst hki; right
        have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
        rw [hvar]; simp [update, hei_ne_u k]
      · left; have hx : G0.n + k = xi k := rfl; rw [hx]
        simp [update, env, hxi_ne_u k, hxi_ne_ei k i hk, hxi_inj k i hki]
    rw [hf, ht]; simp
  -- NonConst of `protectedFn (attachLeaves G0 u hu r)` and its `x_u = 0` pin:
  have hnc_r : NonConst (protectedFn (attachLeaves G0 u hu r)) :=
    protectedFn_nonConst (by rw [attachLeaves_n]; omega)
  have hnc_r_pin : NonConst (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : protectedFn (attachLeaves G0 u hu r) (update (fun _ => false) u false) = false := by
      cases hc : protectedFn (attachLeaves G0 u hu r) (update (fun _ => false) u false)
      · rfl
      · exfalso
        have h0 := ((protectedFn_attachLeaves_iff G0 u hu r _).mp hc).2.2 0 (by omega)
        rcases h0 with h1 | h2
        · simp [update] at h1
        · simp [update] at h2
    have ht : protectedFn (attachLeaves G0 u hu r) (update (fun _ => true) u false) = true := by
      apply (protectedFn_attachLeaves_iff G0 u hu r _).mpr
      exact ⟨fun v _ hvu => Or.inl (by simp [update, hvu]),
             Or.inr (Or.inr ⟨0, by omega, by simp [update, show G0.n + r + G0.edges.length ≠ u by omega]⟩),
             fun k _ => Or.inl (by simp [update, show G0.n + k ≠ u by omega])⟩
    rw [hf, ht]; simp
  -- Step 1a: Extract `g_i` for each `i < r + 1`.
  have hg_ex : ∀ i, i < r + 1 →
      ∃ gi < C.size,
        fanout C (.var (xi i)) = 1 ∧
        C.out.wire ≠ .var (xi i) ∧
        (C.gate gi).usesWire (.var (xi i)) ∧
        (C.gate gi).ctrlOfWire (.var (xi i)) = false := by
    intro i hi
    rcases attachLeaves_restrict_leafSwitch_true G0 u hu r i hi with ⟨φ, hφ⟩
    have hnc_x1 : NonConst (restrictFn F (xi i) true) :=
      nonConst_of_var_equiv φ hnc_r hφ
    have hlb_x1 : FcLB (restrictFn F (xi i) true) (B0_pin + 1) :=
      fcLB_of_var_equiv φ hlb_full hφ
    exact fanout1_of_restrict_lb (need := B0_pin + 3) (a := false)
      hmin hsz (hF_dep_x i hi) hnc_x1 (by simpa using hlb_x1)
  -- Step 1b: Extract `h_i` for each `i < r + 1`.
  have hh_ex : ∀ i, i < r + 1 →
      ∃ hi_g < C.size,
        fanout C (.var (ei i)) = 1 ∧
        C.out.wire ≠ .var (ei i) ∧
        (C.gate hi_g).usesWire (.var (ei i)) ∧
        (C.gate hi_g).ctrlOfWire (.var (ei i)) = true := by
    intro i hi
    rcases attachLeaves_restrict_leafEdge_false G0 u hu r i hi with ⟨φ, hφ⟩
    have hdep_x_e0 : DependsOn (restrictFn F (ei i) false) (xi i) := by
      let j0 := if i = 0 then 1 else 0
      have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
      have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
      refine ⟨fun _ => true, ?_⟩
      simp only [F, restrictFn]
      have hf : protectedFn G (update (update (update (fun _ => true) (xi i) false) (ei i) false) u false) = false := by
        cases hc : protectedFn G (update (update (update (fun _ => true) (xi i) false) (ei i) false) u false)
        · rfl
        · exfalso
          have hleaf := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 i hi
          rcases hleaf with h1 | h2
          · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
            simp [update, hxi_ne_u i, hxi_ne_ei i i hi] at h1
          · have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hvar] at h2
            simp [update, hei_ne_u i] at h2
      have ht : protectedFn G (update (update (update (fun _ => true) (xi i) true) (ei i) false) u false) = true := by
        apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
        refine ⟨fun v hv hvu => Or.inl (by simp [update, hvu, hv_ne_ei v i hv, hv_ne_xi v i hv]),
                Or.inr (Or.inr ⟨j0, hj0_lt, by
                  have hvar : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl
                  rw [hvar]; simp [update, hei_ne_u j0, hei_inj j0 i hj0_ne, hei_ne_xi j0 i hi]⟩),
                fun k hk => Or.inl (by
                  have hx : G0.n + k = xi k := rfl; rw [hx]
                  by_cases hki : k = i
                  · subst hki; simp [update, hxi_ne_u k, hxi_ne_ei k k hk]
                  · simp [update, hxi_ne_u k, hxi_ne_ei k i hk, hxi_inj k i hki])⟩
      rw [hf, ht]; simp
    have hnc_e0x1 : NonConst (restrictFn (restrictFn F (ei i) false) (xi i) true) :=
      nonConst_of_var_equiv φ hnc_r_pin hφ
    have hlb_e0x1 : FcLB (restrictFn (restrictFn F (ei i) false) (xi i) true) B0_pin :=
      fcLB_of_var_equiv φ hlb_pin hφ
    have hlb_e0 : FcLB (restrictFn F (ei i) false) (B0_pin + 1) :=
      pin1_add hdep_x_e0 hnc_e0x1 hlb_e0x1
    have hnc_e0 : NonConst (restrictFn F (ei i) false) := dependsOn_nonConst hdep_x_e0
    exact fanout1_of_restrict_lb (need := B0_pin + 3) (a := true)
      hmin hsz (hF_dep_e i hi) hnc_e0 (by simpa using hlb_e0)
  let g : Nat → Nat := fun i => if h : i < r + 1 then Classical.choose (hg_ex i h) else 0
  let h : Nat → Nat := fun i => if h : i < r + 1 then Classical.choose (hh_ex i h) else 0
  have hg_spec : ∀ i < r + 1,
      g i < C.size ∧ fanout C (.var (xi i)) = 1 ∧ C.out.wire ≠ .var (xi i) ∧
      (C.gate (g i)).usesWire (.var (xi i)) ∧ (C.gate (g i)).ctrlOfWire (.var (xi i)) = false := by
    intro i hi; simp only [g, hi, dite_true]; exact Classical.choose_spec (hg_ex i hi)
  have hh_spec : ∀ i < r + 1,
      h i < C.size ∧ fanout C (.var (ei i)) = 1 ∧ C.out.wire ≠ .var (ei i) ∧
      (C.gate (h i)).usesWire (.var (ei i)) ∧ (C.gate (h i)).ctrlOfWire (.var (ei i)) = true := by
    intro i hi; simp only [h, hi, dite_true]; exact Classical.choose_spec (hh_ex i hi)
  -- Step 1c: Pairwise distinctness of `{g i, h i}` via `f1_pair_gates_ne`!
  have hpair_disj : ∀ i < r + 1, ∀ j < r + 1,
      (i ≠ j → g i ≠ g j) ∧ (i ≠ j → h i ≠ h j) ∧ g i ≠ h j := by
    intro i hi j hj
    have hgi := hg_spec i hi
    have hgj := hg_spec j hj
    have hhi := hh_spec i hi
    have hhj := hh_spec j hj
    refine ⟨?_, ?_, ?_⟩
    · intro hij
      have hdep : DependsOn (restrictFn F (xi i) false) (xi j) := by
        let env : Nat → Bool := fun y => y != ei j
        refine ⟨env, ?_⟩
        simp only [F, restrictFn]
        have hf : protectedFn G (update (update (update env (xi j) false) (xi i) false) u false) = false := by
          cases hc : protectedFn G (update (update (update env (xi j) false) (xi i) false) u false)
          · rfl
          · exfalso
            have hl := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 j hj
            rcases hl with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              simp [update, hxi_ne_u j, hxi_inj j i (Ne.symm hij)] at h1
            · have hvar : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hvar] at h2
              simp [update, env, hei_ne_u j, hei_ne_xi j i hi, hei_ne_xi j j hj] at h2
        have ht : protectedFn G (update (update (update env (xi j) true) (xi i) false) u false) = true := by
          apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
          refine ⟨fun v hv hvu => Or.inl (by simp [update, env, hvu, hv_ne_xi v i hv, hv_ne_xi v j hv, hv_ne_ei v j hv]),
                  Or.inr (Or.inr ⟨i, hi, by
                    have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl
                    rw [hvar]; simp [update, env, hei_ne_u i, hei_ne_xi i i hi, hei_ne_xi i j hj, hei_inj i j hij]⟩),
                  fun k hk => ?_⟩
          by_cases hki : k = i
          · subst hki; right
            have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
            rw [hvar]; simp [update, env, hei_ne_u k, hei_ne_xi k k hk, hei_ne_xi k j hj, hei_inj k j hij]
          · by_cases hkj : k = j
            · subst hkj; left; have hx : G0.n + k = xi k := rfl; rw [hx]
              simp [update, hxi_ne_u k, hxi_inj k i (Ne.symm hij)]
            · left; have hx : G0.n + k = xi k := rfl; rw [hx]
              simp [update, env, hxi_ne_u k, hxi_inj k i hki, hxi_inj k j hkj, hxi_ne_ei k j hk]
        rw [hf, ht]; simp
      exact f1_pair_gates_ne hmin hsz (hxi_inj i j hij)
        hgi.1 hgj.1 hgi.2.1 hgi.2.2.1 hgi.2.2.2.1 hgi.2.2.2.2
        hgj.2.1 hgj.2.2.1 hgj.2.2.2.1 hgj.2.2.2.2 (Or.inl (Or.inl hdep))
    · intro hij
      have hdep : DependsOn (restrictFn F (ei i) true) (ei j) := by
        let env : Nat → Bool := fun y => y != xi j
        refine ⟨env, ?_⟩
        simp only [F, restrictFn]
        have hf : protectedFn G (update (update (update env (ei j) false) (ei i) true) u false) = false := by
          cases hc : protectedFn G (update (update (update env (ei j) false) (ei i) true) u false)
          · rfl
          · exfalso
            have hl := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 j hj
            rcases hl with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              simp [update, env, hxi_ne_u j, hxi_ne_ei j i hj, hxi_ne_ei j j hj] at h1
            · have hvar : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hvar] at h2
              simp [update, hei_ne_u j, hei_inj j i (Ne.symm hij)] at h2
        have ht : protectedFn G (update (update (update env (ei j) true) (ei i) true) u false) = true := by
          apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
          refine ⟨fun v hv hvu => Or.inl (by simp [update, env, hvu, hv_ne_ei v i hv, hv_ne_ei v j hv, hv_ne_xi v j hv]),
                  Or.inr (Or.inr ⟨i, hi, by
                    have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl
                    rw [hvar]; simp [update, hei_ne_u i]⟩),
                  fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; right
            have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
            rw [hvar]; simp [update, hei_ne_u k, hei_inj k i (Ne.symm hij)]
          · left; have hx : G0.n + k = xi k := rfl; rw [hx]
            simp [update, env, hxi_ne_u k, hxi_ne_ei k i hk, hxi_ne_ei k j hk, hxi_inj k j hkj]
        rw [hf, ht]; simp
      exact f1_pair_gates_ne hmin hsz (hei_inj i j hij)
        hhi.1 hhj.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2.1 hhi.2.2.2.2
        hhj.2.1 hhj.2.2.1 hhj.2.2.2.1 hhj.2.2.2.2 (Or.inl (Or.inl hdep))
    · have hdep : DependsOn (restrictFn F (xi i) false) (ei j) := by
        let env : Nat → Bool := fun y => y != xi j
        refine ⟨env, ?_⟩
        simp only [F, restrictFn]
        have hf : protectedFn G (update (update (update env (ei j) false) (xi i) false) u false) = false := by
          cases hc : protectedFn G (update (update (update env (ei j) false) (xi i) false) u false)
          · rfl
          · exfalso
            have hl := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 j hj
            rcases hl with h1 | h2
            · have hx : G0.n + j = xi j := rfl; rw [hx] at h1
              by_cases hij : i = j
              · subst hij; simp [update, hxi_ne_u i] at h1
              · simp [update, env, hxi_ne_u j, hxi_inj j i (Ne.symm hij), hxi_ne_ei j j hj] at h1
            · have hvar : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl; rw [hvar] at h2
              simp [update, hei_ne_u j, hei_ne_xi j i hi] at h2
        have ht : protectedFn G (update (update (update env (ei j) true) (xi i) false) u false) = true := by
          apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
          refine ⟨fun v hv hvu => Or.inl (by simp [update, env, hvu, hv_ne_xi v i hv, hv_ne_ei v j hv, hv_ne_xi v j hv]),
                  Or.inr (Or.inr ⟨j, hj, by
                    have hvar : G0.n + (r + 1) + G0.edges.length + j = ei j := rfl
                    rw [hvar]; simp [update, hei_ne_u j, hei_ne_xi j i hi]⟩),
                  fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; right
            have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
            rw [hvar]; simp [update, hei_ne_u k, hei_ne_xi k i hi]
          · by_cases hki : k = i
            · subst hki; right
              have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
              rw [hvar]; simp [update, env, hei_ne_u k, hei_ne_xi k k hk, hei_inj k j hkj, hei_ne_xi k j hj]
            · left; have hx : G0.n + k = xi k := rfl; rw [hx]
              simp [update, env, hxi_ne_u k, hxi_inj k i hki, hxi_ne_ei k j hk, hxi_inj k j hkj]
        rw [hf, ht]; simp
      exact f1_pair_gates_ne hmin hsz (hxi_ne_ei i j hi)
        hgi.1 hhj.1 hgi.2.1 hgi.2.2.1 hgi.2.2.2.1 hgi.2.2.2.2
        hhj.2.1 hhj.2.2.1 hhj.2.2.2.1 hhj.2.2.2.2 (Or.inl (Or.inl hdep))
  -- Step 2: Set up `U`, `H`, verify `|U| = 2*(r+1)`, `|H| = r+1`, `U ⊆ constUnder C σ`, `H ⊆ ReachesOutAvoiding C U`.
  let U := attachLeavesU (r + 1) g h
  let H := attachLeavesH (r + 1) h
  have hL_g_nd : ((List.range (r + 1)).map g).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < r + 1) → (L.map g).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
        exact (hpair_disj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..))).1 hba hab
    exact haux _ List.nodup_range (fun i hi => List.mem_range.mp hi)
  have hL_h_nd : ((List.range (r + 1)).map h).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < r + 1) → (L.map h).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
        exact (hpair_disj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..))).2.1 hba hab
    exact haux _ List.nodup_range (fun i hi => List.mem_range.mp hi)
  have hL_U_nd : ((List.range (r + 1)).map g ++ (List.range (r + 1)).map h).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL_g_nd, hL_h_nd, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, hj, hgh⟩
    exact (hpair_disj i (List.mem_range.mp hi) j (List.mem_range.mp hj)).2.2 hgh.symm
  have hcount_U : countTrue U C.size = 2 * (r + 1) := by
    have hlt : ∀ x ∈ (List.range (r + 1)).map g ++ (List.range (r + 1)).map h, x < C.size := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hg_spec i (List.mem_range.mp hi)).1
      · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1
    have hc := countTrue_mem_nodup _ C.size hL_U_nd hlt
    simp only [List.length_append, List.length_map, List.length_range] at hc
    change countTrue (fun k => ((List.range (r + 1)).map g ++ (List.range (r + 1)).map h).contains k) C.size = _
    omega
  have hcount_H : countTrue H C.size = r + 1 := by
    have hlt : ∀ x ∈ (List.range (r + 1)).map h, x < C.size := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1
    have hc := countTrue_mem_nodup _ C.size hL_h_nd hlt
    simp only [List.length_map, List.length_range] at hc
    exact hc
  have hU_sub : ∀ k < C.size, U k = true → constUnder C σ k = true := by
    intro k _ hUk
    have hmem := List.contains_iff_mem.mp hUk
    rw [List.mem_append] at hmem
    rcases hmem with hmg | hmh
    · rcases List.mem_map.mp hmg with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      have hgi := hg_spec i hi'
      exact constUnder_of_ctrl_var hmin.1 σ hgi.1 hgi.2.2.2.1 (by rw [hσ_xi i hi', hgi.2.2.2.2])
    · rcases List.mem_map.mp hmh with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      have hhi := hh_spec i hi'
      exact constUnder_of_ctrl_var hmin.1 σ hhi.1 hhi.2.2.2.1 (by rw [hσ_ei i hi', hhi.2.2.2.2])
  have hH_sub : ∀ k < C.size, H k = true → U k = true := by
    intro k _ hHk
    have hmem := List.contains_iff_mem.mp hHk
    exact List.contains_iff_mem.mpr (List.mem_append_right _ hmem)
  have hH_path : ∀ k < C.size, H k = true → ReachesOutAvoiding C U k := by
    intro k _ hHk
    rcases List.mem_map.mp (List.contains_iff_mem.mp hHk) with ⟨i, hi, rfl⟩
    have hi' := List.mem_range.mp hi
    have hhi := hh_spec i hi'
    let τ : Nat → Option Bool := fun y => if y = ei i then none else σ y
    have hτ_free : τ (ei i) = none := by simp [τ]
    have honly : ∀ j < C.size, (C.gate j).usesWire (.var (ei i)) → j = h i :=
      fun j hj huse => unique_consumer_of_fanout_le_one (by omega) hj hhi.1 huse hhi.2.2.2.1
    have hU_const : ∀ m < C.size, U m = true → m ≠ h i → constUnder C τ m = true := by
      intro m _ hUm hne
      have hmem := List.contains_iff_mem.mp hUm
      rw [List.mem_append] at hmem
      rcases hmem with hmg | hmh
      · rcases List.mem_map.mp hmg with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj
        have hgj := hg_spec j hj'
        exact constUnder_of_ctrl_var hmin.1 τ hgj.1 hgj.2.2.2.1 (by
          simp only [τ, hxi_ne_ei j i hj', ite_false, hσ_xi j hj', hgj.2.2.2.2])
      · rcases List.mem_map.mp hmh with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj
        have hji : j ≠ i := fun e => hne (by rw [e])
        have hhj := hh_spec j hj'
        exact constUnder_of_ctrl_var hmin.1 τ hhj.1 hhj.2.2.2.1 (by
          simp only [τ, hei_inj j i hji, ite_false, hσ_ei j hj', hhj.2.2.2.2])
    have hdep_τ : DependsOn (restrictPartial F τ) (ei i) := by
      let j0 := if i = 0 then 1 else 0
      have hj0_lt : j0 < r + 1 := by unfold j0; split <;> omega
      have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
      refine ⟨fun _ => true, ?_⟩
      simp only [restrictPartial, F, restrictFn]
      have hf : protectedFn G (update (applyPartial τ (update (fun _ => true) (ei i) false)) u false) = false := by
        cases hc : protectedFn G (update (applyPartial τ (update (fun _ => true) (ei i) false)) u false)
        · rfl
        · exfalso
          have hl := ((protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mp hc).2.2 i hi'
          rcases hl with h1 | h2
          · have hx : G0.n + i = xi i := rfl; rw [hx] at h1
            simp [update, hxi_ne_u i, applyPartial, τ, hxi_ne_ei i i hi', hσ_xi i hi'] at h1
          · have hvar : G0.n + (r + 1) + G0.edges.length + i = ei i := rfl; rw [hvar] at h2
            simp [update, hei_ne_u i, applyPartial, τ] at h2
      have ht : protectedFn G (update (applyPartial τ (update (fun _ => true) (ei i) true)) u false) = true := by
        apply (protectedFn_attachLeaves_iff G0 u hu (r + 1) _).mpr
        refine ⟨fun v hv hvu => Or.inl (by
                  simp [update, hvu, applyPartial, τ, hv_ne_ei v i hv, hσ_old v hv]),
                Or.inr (Or.inr ⟨j0, hj0_lt, by
                  have hvar : G0.n + (r + 1) + G0.edges.length + j0 = ei j0 := rfl
                  rw [hvar]; simp [update, hei_ne_u j0, applyPartial, τ, hei_inj j0 i hj0_ne, hσ_ei j0 hj0_lt]⟩),
                fun k hk => ?_⟩
        by_cases hki : k = i
        · subst hki; right
          have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
          rw [hvar]; simp [update, hei_ne_u k, applyPartial, τ]
        · right
          have hvar : G0.n + (r + 1) + G0.edges.length + k = ei k := rfl
          rw [hvar]; simp [update, hei_ne_u k, applyPartial, τ, hei_inj k i hki, hσ_ei k hk]
      rw [hf, ht]; simp
    exact reachesOutAvoiding_of_dependsOn hmin.1 hmin.2.1 U τ hτ_free hhi.1 honly hhi.2.2.1 hU_const hdep_τ
  have hnc_σ : NonConst (restrictPartial F σ) := by
    rcases attachLeaves_restrict_sigma G0 u hu (r := r + 1) (by omega) with ⟨φ, hφ⟩
    exact nonConst_of_var_equiv φ hnc_G0_true hφ
  have hwc := u_avoiding_wire_count hmin σ hnc_σ U H hU_sub hH_sub hH_path
  refine ⟨g, h, hg_spec, hh_spec, hpair_disj, hU_sub, ?_⟩
  simp only [hcount_U, hcount_H] at hwc
  dsimp only [U, H] at hwc ⊢
  omega

/-! ## Section 3: Theorem 1 — Universal Protected Star-Attachment Theorem -/

/-- Attach a single new vertex `u = T0.n` to `p < T0.n` via edge `(p, T0.n)`. -/
def attachEdgeVertex (T0 : FinGraph) (p : Nat) (hp : p < T0.n) : FinGraph where
  n := T0.n + 1
  edges := T0.edges ++ [(p, T0.n)]
  wf_lt := by
    intro e he; rw [List.mem_append] at he
    rcases he with h0 | h1
    · have ⟨a, b, c⟩ := T0.wf_lt e h0; exact ⟨by omega, by omega, c⟩
    · simp only [List.mem_singleton] at h1; subst h1; exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨T0.wf_nodup, by simp, fun a ha b hb hab => ?_⟩
    subst hab; simp only [List.mem_singleton] at hb
    have hlt := (T0.wf_lt a ha).2.1
    rw [hb] at hlt; omega
  wf_no_rev := by
    intro e he hrev; rw [List.mem_append] at he hrev
    rcases he with h0 | h1 <;> rcases hrev with hr0 | hr1
    · exact T0.wf_no_rev e h0 hr0
    · simp only [List.mem_singleton] at hr1
      have h1 := (T0.wf_lt e h0).1; have : e.1 = T0.n := congrArg Prod.snd hr1; omega
    · simp only [List.mem_singleton] at h1; subst h1
      have h2 := (T0.wf_lt (T0.n, p) hr0).1; omega
    · simp only [List.mem_singleton] at h1 hr1; subst h1
      have : p = T0.n := congrArg Prod.snd hr1; omega

/-- `starAttach T0 p hp r` attaches a new vertex `u = T0.n` to `p < T0.n` and attaches
    `r` new leaf vertices `T0.n + 1 .. T0.n + r` to `u`. -/
def starAttach (T0 : FinGraph) (p : Nat) (hp : p < T0.n) (r : Nat) : FinGraph :=
  attachLeaves (attachEdgeVertex T0 p hp) T0.n (by simp [attachEdgeVertex]) r

theorem starAttach_n (T0 : FinGraph) (p : Nat) (hp : p < T0.n) (r : Nat) :
    (starAttach T0 p hp r).n = T0.n + 1 + r := rfl

theorem starAttach_edges_length (T0 : FinGraph) (p : Nat) (hp : p < T0.n) (r : Nat) :
    (starAttach T0 p hp r).edges.length = T0.edges.length + 1 + r := by
  simp [starAttach, attachLeaves_edges_length, attachEdgeVertex]

theorem attachEdgeVertex_deg_u (T0 : FinGraph) (p : Nat) (hp : p < T0.n) :
    (attachEdgeVertex T0 p hp).deg T0.n = 1 := by
  have haux : ∀ (es : List (Nat × Nat)) (idx : Nat),
      (∀ e ∈ es, e.1 < T0.n ∧ e.2 < T0.n) →
      (incidentEdgeIdxsAux (es ++ [(p, T0.n)]) idx T0.n).length = 1 := by
    intro es; induction es with
    | nil =>
      intro idx _; simp [incidentEdgeIdxsAux, edgeIncident]
    | cons e rest ih =>
      intro idx hlt
      have he := hlt e (List.mem_cons_self ..)
      have hni : edgeIncident e T0.n = false := by
        simp [edgeIncident, beq_false_of_ne (Nat.ne_of_lt he.1), beq_false_of_ne (Nat.ne_of_lt he.2)]
      simp only [List.cons_append, incidentEdgeIdxsAux, hni, Bool.false_eq_true, ite_false]
      exact ih (idx + 1) (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
  exact haux T0.edges 0 (fun e he => ⟨(T0.wf_lt e he).1, (T0.wf_lt e he).2.1⟩)

def attachEdgeVertex_deleteVertex_eq (T0 : FinGraph) (p : Nat) (hp : p < T0.n) :
    let G0 := attachEdgeVertex T0 p hp
    GraphIso T0 (G0.deleteVertex T0.n (by simp [G0, attachEdgeVertex])) := by
  intro G0
  have hdel_edges : (G0.deleteVertex T0.n (by simp [G0, attachEdgeVertex])).edges = T0.edges := by
    simp only [FinGraph.deleteVertex, deleteVertexEdges, G0, attachEdgeVertex]
    have hfilt : (T0.edges ++ [(p, T0.n)]).filter (fun e => !edgeIncident e T0.n) = T0.edges := by
      rw [List.filter_append]
      have h1 : T0.edges.filter (fun e => !edgeIncident e T0.n) = T0.edges := by
        apply List.filter_eq_self.mpr
        intro e he
        have hlt := T0.wf_lt e he
        simp [edgeIncident, beq_false_of_ne (Nat.ne_of_lt hlt.1), beq_false_of_ne (Nat.ne_of_lt hlt.2.1)]
      have h2 : [(p, T0.n)].filter (fun e => !edgeIncident e T0.n) = [] := by
        simp [edgeIncident]
      rw [h1, h2, List.append_nil]
    rw [hfilt]
    have hmap : ∀ (es : List (Nat × Nat)), (∀ e ∈ es, e.1 < T0.n ∧ e.2 < T0.n) →
        es.map (fun e => (shiftDownVert T0.n e.1, shiftDownVert T0.n e.2)) = es := by
      intro es; induction es with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hlt
        have he := hlt e (List.mem_cons_self ..)
        rw [List.map_cons, ih (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))]
        simp [shiftDownVert, he.1, he.2]
    exact hmap T0.edges (fun e he => ⟨(T0.wf_lt e he).1, (T0.wf_lt e he).2.1⟩)
  refine ⟨by simp [FinGraph.deleteVertex, G0, attachEdgeVertex],
          by rw [hdel_edges],
          id, id, id, id,
          fun v hv => by simp [FinGraph.deleteVertex, G0, attachEdgeVertex]; exact hv,
          fun v hv => by simp [FinGraph.deleteVertex, G0, attachEdgeVertex] at hv; exact hv,
          fun _ _ => rfl, fun _ _ => rfl,
          fun j hj => by rw [hdel_edges]; exact hj,
          fun j hj => by rw [hdel_edges] at hj; exact hj,
          fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro j hj v _
  simp only [id, hdel_edges]

theorem starAttach_nu (T0 : FinGraph) (p : Nat) (hp : p < T0.n) {r : Nat} (hr : 1 ≤ r) :
    (starAttach T0 p hp r).nu = T0.nu + 1 := by
  have h1 := attachLeaves_nu_of_deleteVertex (attachEdgeVertex T0 p hp) T0.n (by simp [attachEdgeVertex]) hr
  have h2 := graphIso_nu (attachEdgeVertex_deleteVertex_eq T0 p hp)
  exact h1.trans (by omega)

theorem starAttach_phi (T0 : FinGraph) (p : Nat) (hp : p < T0.n) {r : Nat} (hr : 1 ≤ r) :
    (starAttach T0 p hp r).phi = T0.phi + 3 * r + 2 := by
  unfold FinGraph.phi
  rw [starAttach_n, starAttach_edges_length, starAttach_nu T0 p hp hr]
  have hnu := two_mul_nu_le_n T0
  omega

theorem attachEdgeVertex_restrict_u_true_lb (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    {B_T : Nat} (hT : FcLB (protectedFn T0) B_T) :
    FcLB (restrictFn (protectedFn (attachEdgeVertex T0 p hp)) T0.n true) (B_T + 1) := by
  have hdel := fcLB_of_graphIso (attachEdgeVertex_deleteVertex_eq T0 p hp) hT
  have hlb := fcLB_restrict_switch_true_of_deleteVertex (G := attachEdgeVertex T0 p hp)
    (u := T0.n) (by simp [attachEdgeVertex]) hdel
  rw [attachEdgeVertex_deg_u T0 p hp] at hlb
  exact hlb

theorem attachEdgeVertex_restrict_u_true_nonConst (T0 : FinGraph) (p : Nat) (hp : p < T0.n) :
    NonConst (restrictFn (protectedFn (attachEdgeVertex T0 p hp)) T0.n true) := by
  let G0 := attachEdgeVertex T0 p hp
  -- Depends on edge `e_p` (index `T0.edges.length`, var `G0.n + T0.edges.length`)!
  refine ⟨fun y => decide (y < T0.n ∧ y ≠ p), fun _ => true, ?_⟩
  simp only [restrictFn]
  have hf : protectedFn G0 (update (fun y => decide (y < T0.n ∧ y ≠ p)) T0.n true) = false := by
    cases hc : protectedFn G0 (update (fun y => decide (y < T0.n ∧ y ≠ p)) T0.n true)
    · rfl
    · exfalso
      rcases (protectedFn_iff G0 _).mp hc p (by simp [G0, attachEdgeVertex]; omega) with h1 | ⟨j, hj, _, h2⟩
      · simp [update, show p ≠ T0.n by omega] at h1
      · simp [update, show G0.n + j ≠ T0.n by simp [G0, attachEdgeVertex]; omega,
              show ¬ (G0.n + j < T0.n) by simp [G0, attachEdgeVertex]; omega] at h2
  have ht : protectedFn G0 (update (fun _ => true) T0.n true) = true := by
    apply (protectedFn_iff G0 _).mpr
    intro v _; left; by_cases h : v = T0.n <;> simp [update, h]
  rw [hf, ht]; simp

/-- **Theorem 1 (Universal Protected Star-Attachment Theorem, Full `FC`):**
    For EVERY simple graph `T0`, vertex `p < T0.n`, and integer `r ≥ 1`,
    if `FcLB (protectedFn T0) B_T`, then:
      `FcLB (protectedFn (starAttach T0 p hp r)) (B_T + 3 * r + 2)` AND
      `FcLB (restrictFn (protectedFn (starAttach T0 p hp r)) T0.n false) (B_T + 3 * r + 1)`. -/
theorem theorem_1_star_attach (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (r : Nat) (hr : 1 ≤ r) (B_T : Nat) (hT : FcLB (protectedFn T0) B_T) :
    FcLB (protectedFn (starAttach T0 p hp r)) (B_T + 3 * r + 2) ∧
    FcLB (restrictFn (protectedFn (starAttach T0 p hp r)) T0.n false) (B_T + 3 * r + 1) := by
  let G0 := attachEdgeVertex T0 p hp
  have hu0 : T0.n < G0.n := by simp [G0, attachEdgeVertex]
  have hG0_lb : FcLB (restrictFn (protectedFn G0) T0.n true) (B_T + 1) :=
    attachEdgeVertex_restrict_u_true_lb T0 p hp hT
  have hG0_nc : NonConst (restrictFn (protectedFn G0) T0.n true) :=
    attachEdgeVertex_restrict_u_true_nonConst T0 p hp
  -- Helper: from `FcLB (restrictFn (protectedFn (starAttach T0 p hp m)) T0.n false) (B_T + 3*m + 1)`,
  -- `PIN_1(x_u = 0)` immediately gives `FcLB (protectedFn (starAttach T0 p hp m)) (B_T + 3*m + 2)`!
  have hlift : ∀ m ≥ 1,
      FcLB (restrictFn (protectedFn (starAttach T0 p hp m)) T0.n false) (B_T + 3 * m + 1) →
      FcLB (protectedFn (starAttach T0 p hp m)) (B_T + 3 * m + 2) := by
    intro m hm hpin
    have hdep_u : DependsOn (protectedFn (starAttach T0 p hp m)) T0.n :=
      protectedFn_dependsOn_switch (by rw [starAttach_n]; omega)
    have hnc_u0 : NonConst (restrictFn (protectedFn (starAttach T0 p hp m)) T0.n false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn]
      have hf : protectedFn (starAttach T0 p hp m) (update (fun _ => false) T0.n false) = false := by
        cases hc : protectedFn (starAttach T0 p hp m) (update (fun _ => false) T0.n false)
        · rfl
        · exfalso
          have h0 := ((protectedFn_attachLeaves_iff G0 T0.n hu0 m _).mp hc).2.2 0 (by omega)
          rcases h0 with h1 | h2
          · simp [update, G0, attachEdgeVertex] at h1
          · simp [update, G0, attachEdgeVertex] at h2
      have ht : protectedFn (starAttach T0 p hp m) (update (fun _ => true) T0.n false) = true := by
        apply (protectedFn_attachLeaves_iff G0 T0.n hu0 m _).mpr
        exact ⟨fun v _ hvu => Or.inl (by simp [update, hvu]),
               Or.inr (Or.inr ⟨0, by omega, by simp [update, G0, attachEdgeVertex,
                 show T0.n + 1 + m + (T0.edges.length + 1) ≠ T0.n by omega]⟩),
               fun k _ => Or.inl (by simp [update, G0, attachEdgeVertex, show T0.n + 1 + k ≠ T0.n by omega])⟩
      rw [hf, ht]; simp
    exact pin1_add hdep_u hnc_u0 hpin
  -- Induct on `r ≥ 1`!
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      -- Base case `r = 1`: `SPLIT_2(x_1)` on `F_1 := restrictFn (protectedFn (starAttach T0 p hp 1)) T0.n false`!
      let G1 := starAttach T0 p hp 1
      let F1 := restrictFn (protectedFn G1) T0.n false
      let x1 := T0.n + 1
      let ep := T0.n + 2 + T0.edges.length
      let e1 := T0.n + 2 + T0.edges.length + 1
      -- Notice `G0.n = T0.n + 1`, `G0.edges.length = T0.edges.length + 1`
      -- `G1.n = T0.n + 2`, `e_p` is edge index `T0.edges.length` (var `ep`), `e_1` is index `T0.edges.length + 1` (var `e1`).
      have hG0_edge_p : G0.edges[T0.edges.length]'(by simp [G0, attachEdgeVertex]) = (p, T0.n) := by
        simp [G0, attachEdgeVertex]
      have hG0_edge_old : ∀ (j : Nat) (hj : j < T0.edges.length) (hj' : j < G0.edges.length),
          G0.edges[j]'hj' = T0.edges[j]'hj := by
        intro j hj hj'; simp [G0, attachEdgeVertex, List.getElem_append_left hj]
      -- Semantic characterization of `F1 env`
      have hF1_iff : ∀ env, F1 env = true ↔
          (∀ v < T0.n, v ≠ p →
            env v = true ∨ ∃ (j : Nat) (hj : j < T0.edges.length),
              edgeIncident T0.edges[j] v = true ∧ env (T0.n + 2 + j) = true) ∧
          (env p = true ∨ env ep = true ∨
            ∃ (j : Nat) (hj : j < T0.edges.length),
              edgeIncident T0.edges[j] p = true ∧ env (T0.n + 2 + j) = true) ∧
          (env ep = true ∨ env e1 = true) ∧
          (env x1 = true ∨ env e1 = true) := by
        intro env
        simp only [F1, restrictFn, G1, starAttach]
        rw [protectedFn_attachLeaves_iff G0 T0.n hu0 1]
        have hG0n : G0.n = T0.n + 1 := rfl
        have hG0e : G0.edges.length = T0.edges.length + 1 := by simp [G0, attachEdgeVertex]
        constructor
        · rintro ⟨hother, hu_cl, hleaf⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro v hv hvp
            rcases hother v (by rw [hG0n]; omega) (by omega) with hsw | ⟨j, hj, hinc, henv⟩
            · left; simp [update, show v ≠ T0.n by omega] at hsw; exact hsw
            · by_cases hj0 : j < T0.edges.length
              · rw [hG0_edge_old j hj0 hj] at hinc
                right; refine ⟨j, hj0, hinc, ?_⟩
                simp [update, hG0n, show T0.n + 1 + 1 + j ≠ T0.n by omega] at henv
                simpa [Nat.add_assoc] using henv
              · exfalso
                have hjeq : j = T0.edges.length := by omega
                subst hjeq
                rw [hG0_edge_p, edgeIncident_iff] at hinc
                rcases hinc with h1 | h2; exact hvp h1.symm; omega
          · rcases hother p (by rw [hG0n]; omega) (by omega) with hsw | ⟨j, hj, hinc, henv⟩
            · left; simp [update, show p ≠ T0.n by omega] at hsw; exact hsw
            · by_cases hj0 : j < T0.edges.length
              · rw [hG0_edge_old j hj0 hj] at hinc
                right; right; refine ⟨j, hj0, hinc, ?_⟩
                simp [update, hG0n, show T0.n + 1 + 1 + j ≠ T0.n by omega] at henv
                simpa [Nat.add_assoc] using henv
              · have hjeq : j = T0.edges.length := by omega
                subst hjeq
                right; left
                simp [update, hG0n, show T0.n + 1 + 1 + T0.edges.length ≠ T0.n by omega] at henv
                simpa [ep, Nat.add_assoc] using henv
          · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨i, hi, henv⟩
            · simp [update] at hsw
            · by_cases hj0 : j < T0.edges.length
              · exfalso
                rw [hG0_edge_old j hj0 hj, edgeIncident_iff] at hinc
                have hlt := T0.wf_lt T0.edges[j] (List.getElem_mem hj0)
                rcases hinc with h1 | h2 <;> omega
              · have hjeq : j = T0.edges.length := by omega
                subst hjeq; left
                simp [update, hG0n, show T0.n + 1 + 1 + T0.edges.length ≠ T0.n by omega] at henv
                simpa [ep, Nat.add_assoc] using henv
            · have hi0 : i = 0 := by omega
              subst hi0; right
              simp [update, hG0n, hG0e] at henv
              simpa [e1, Nat.add_assoc] using henv
          · rcases hleaf 0 (by omega) with hsw | henv
            · left; simp [update, hG0n] at hsw; exact hsw
            · right; simp [update, hG0n, hG0e] at henv
              simpa [e1, Nat.add_assoc] using henv
        · rintro ⟨hother, hp_cl, hu_cl, hleaf⟩
          refine ⟨?_, ?_, ?_⟩
          · intro v hv hvu
            have hvT : v < T0.n := by omega
            by_cases hvp : v = p
            · subst hvp
              rcases hp_cl with hsw | hep | ⟨j, hj, hinc, henv⟩
              · left; simp [update, hvu, hsw]
              · right; refine ⟨T0.edges.length, by omega, by rw [hG0_edge_p]; simp [edgeIncident], ?_⟩
                simp [update, hG0n, show T0.n + 1 + 1 + T0.edges.length ≠ T0.n by omega]
                simpa [ep, Nat.add_assoc] using hep
              · right; refine ⟨j, by omega, by rw [hG0_edge_old j hj (by omega)]; exact hinc, ?_⟩
                simp [update, hG0n, show T0.n + 1 + 1 + j ≠ T0.n by omega]
                simpa [Nat.add_assoc] using henv
            · rcases hother v hvT hvp with hsw | ⟨j, hj, hinc, henv⟩
              · left; simp [update, hvu, hsw]
              · right; refine ⟨j, by omega, by rw [hG0_edge_old j hj (by omega)]; exact hinc, ?_⟩
                simp [update, hG0n, show T0.n + 1 + 1 + j ≠ T0.n by omega]
                simpa [Nat.add_assoc] using henv
          · rcases hu_cl with hep | he1
            · right; left; refine ⟨T0.edges.length, by omega, by rw [hG0_edge_p]; simp [edgeIncident], ?_⟩
              simp [update, hG0n, show T0.n + 1 + 1 + T0.edges.length ≠ T0.n by omega]
              simpa [ep, Nat.add_assoc] using hep
            · right; right; refine ⟨0, by omega, ?_⟩
              simp [update, hG0n, hG0e]
              simpa [e1, Nat.add_assoc] using he1
          · intro i hi
            have hi0 : i = 0 := by omega
            subst hi0
            rcases hleaf with hsw | he1
            · left; simp [update, hG0n, x1] at hsw ⊢; exact hsw
            · right; simp [update, hG0n, hG0e]
              simpa [e1, Nat.add_assoc] using he1
      -- Equivalence helper: when `e1 = true, ep = false`, `F1` is `protectedFn T0` (for both values of `x1`!)
      let φT : Nat → Nat := fun y => if y < T0.n then y else T0.n + (y - (T0.n + 2))
      have heq_T0_of : ∀ (b1 : Bool) (env : Nat → Bool),
          F1 (update (update (update (fun y => env (φT y)) ep false) e1 true) x1 b1) =
          protectedFn T0 env := by
        intro b1 env
        apply Bool.eq_iff_iff.mpr
        rw [hF1_iff, protectedFn_iff]
        have hsw : ∀ v < T0.n, update (update (update (fun y => env (φT y)) ep false) e1 true) x1 b1 v = env v := by
          intro v hv; simp [update, show v ≠ x1 by omega, show v ≠ e1 by omega, show v ≠ ep by omega, φT, hv]
        have hed : ∀ j < T0.edges.length,
            update (update (update (fun y => env (φT y)) ep false) e1 true) x1 b1 (T0.n + 2 + j) = env (T0.n + j) := by
          intro j hj
          simp [update, show T0.n + 2 + j ≠ x1 by omega, show T0.n + 2 + j ≠ e1 by omega,
                show T0.n + 2 + j ≠ ep by omega, φT, show ¬ (T0.n + 2 + j < T0.n) by omega]
        constructor
        · rintro ⟨hother, hp_cl, _, _⟩ v hv
          by_cases hvp : v = p
          · subst hvp
            rcases hp_cl with h1 | h2 | ⟨j, hj, hinc, h3⟩
            · rw [hsw v hv] at h1; exact Or.inl h1
            · simp [update, show ep ≠ x1 by omega, show ep ≠ e1 by omega] at h2
            · rw [hed j hj] at h3; exact Or.inr ⟨j, hj, hinc, h3⟩
          · rcases hother v hv hvp with h1 | ⟨j, hj, hinc, h3⟩
            · rw [hsw v hv] at h1; exact Or.inl h1
            · rw [hed j hj] at h3; exact Or.inr ⟨j, hj, hinc, h3⟩
        · intro h
          refine ⟨fun v hv _ => by
                    rcases h v hv with h1 | ⟨j, hj, hinc, h3⟩
                    · left; rw [hsw v hv]; exact h1
                    · right; exact ⟨j, hj, hinc, by rw [hed j hj]; exact h3⟩,
                  by rcases h p hp with h1 | ⟨j, hj, hinc, h3⟩
                     · left; rw [hsw p hp]; exact h1
                     · right; right; exact ⟨j, hj, hinc, by rw [hed j hj]; exact h3⟩,
                  Or.inr (by simp [update, show e1 ≠ x1 by omega]),
                  Or.inr (by simp [update, show e1 ≠ x1 by omega])⟩
      -- `F1` depends on `x1`:
      have hdep_x1 : DependsOn F1 x1 := by
        refine ⟨fun y => y != e1, ?_⟩
        have hf : F1 (update (fun y => y != e1) x1 false) = false := by
          cases hc : F1 (update (fun y => y != e1) x1 false)
          · rfl
          · exfalso
            rcases ((hF1_iff _).mp hc).2.2.2 with h1 | h2
            · simp [update] at h1
            · simp [update, show e1 ≠ x1 by omega] at h2
        have ht : F1 (update (fun y => y != e1) x1 true) = true := by
          apply (hF1_iff _).mpr
          exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega, show v ≠ e1 by omega]),
                 Or.inl (by simp [update, show p ≠ x1 by omega, show p ≠ e1 by omega]),
                 Or.inl (by simp [update, show ep ≠ x1 by omega, show ep ≠ e1 by omega]),
                 Or.inl (by simp [update])⟩
        rw [hf, ht]; simp
      -- Branch `x1 = false`: pin `e1 = true`, then `ep = false`, leaving `T0^+` (`≥ B_T + 2`)!
      have hbr0 : FcLB (restrictFn F1 x1 false) (B_T + 2) := by
        have hdep_e1 : DependsOn (restrictFn F1 x1 false) e1 := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : F1 (update (update (fun _ => true) e1 false) x1 false) = false := by
            cases hc : F1 (update (update (fun _ => true) e1 false) x1 false)
            · rfl
            · exfalso
              rcases ((hF1_iff _).mp hc).2.2.2 with h1 | h2
              · simp [update] at h1
              · simp [update, show e1 ≠ x1 by omega] at h2
          have ht : F1 (update (update (fun _ => true) e1 true) x1 false) = true := by
            apply (hF1_iff _).mpr
            exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega, show v ≠ e1 by omega]),
                   Or.inl (by simp [update, show p ≠ x1 by omega, show p ≠ e1 by omega]),
                   Or.inr (by simp [update, show e1 ≠ x1 by omega]),
                   Or.inr (by simp [update, show e1 ≠ x1 by omega])⟩
          rw [hf, ht]; simp
        have hdep_ep : DependsOn (restrictFn (restrictFn F1 x1 false) e1 true) ep := by
          refine ⟨fun y => decide (y < T0.n ∧ y ≠ p), ?_⟩
          simp only [restrictFn]
          have hf : F1 (update (update (update (fun y => decide (y < T0.n ∧ y ≠ p)) ep false) e1 true) x1 false) = false := by
            cases hc : F1 (update (update (update (fun y => decide (y < T0.n ∧ y ≠ p)) ep false) e1 true) x1 false)
            · rfl
            · exfalso
              rcases ((hF1_iff _).mp hc).2.1 with h1 | h2 | ⟨j, _, _, h3⟩
              · simp [update, show p ≠ x1 by omega, show p ≠ e1 by omega, show p ≠ ep by omega] at h1
              · simp [update, show ep ≠ x1 by omega, show ep ≠ e1 by omega] at h2
              · simp [update, show T0.n + 2 + j ≠ x1 by omega, show T0.n + 2 + j ≠ e1 by omega,
                      show T0.n + 2 + j ≠ ep by omega, show ¬ (T0.n + 2 + j < T0.n) by omega] at h3
          have ht : F1 (update (update (update (fun y => decide (y < T0.n ∧ y ≠ p)) ep true) e1 true) x1 false) = true := by
            apply (hF1_iff _).mpr
            exact ⟨fun v hv hvp => Or.inl (by simp [update, show v ≠ x1 by omega, show v ≠ e1 by omega, show v ≠ ep by omega, hv, hvp]),
                   Or.inr (Or.inl (by simp [update, show ep ≠ x1 by omega, show ep ≠ e1 by omega])),
                   Or.inr (by simp [update, show e1 ≠ x1 by omega]),
                   Or.inr (by simp [update, show e1 ≠ x1 by omega])⟩
          rw [hf, ht]; simp
        have hnc_T0 : NonConst (protectedFn T0) := protectedFn_nonConst (by omega)
        have hnc_ep0 : NonConst (restrictFn (restrictFn (restrictFn F1 x1 false) e1 true) ep false) :=
          nonConst_of_var_equiv φT hnc_T0 (heq_T0_of false)
        have hlb_ep0 : FcLB (restrictFn (restrictFn (restrictFn F1 x1 false) e1 true) ep false) B_T :=
          fcLB_of_var_equiv φT hT (heq_T0_of false)
        exact pin1_add hdep_e1 (dependsOn_nonConst hdep_ep) (pin1_add hdep_ep hnc_ep0 hlb_ep0)
      -- Branch `x1 = true`: pin `ep = false`, then `e1 = true`, leaving `T0^+` (`≥ B_T + 2`)!
      have hbr1 : FcLB (restrictFn F1 x1 true) (B_T + 2) := by
        have hdep_ep : DependsOn (restrictFn F1 x1 true) ep := by
          refine ⟨fun y => y != e1, ?_⟩
          simp only [restrictFn]
          have hf : F1 (update (update (fun y => y != e1) ep false) x1 true) = false := by
            cases hc : F1 (update (update (fun y => y != e1) ep false) x1 true)
            · rfl
            · exfalso
              rcases ((hF1_iff _).mp hc).2.2.1 with h1 | h2
              · simp [update, show ep ≠ x1 by omega] at h1
              · simp [update, show e1 ≠ x1 by omega, show e1 ≠ ep by omega] at h2
          have ht : F1 (update (update (fun y => y != e1) ep true) x1 true) = true := by
            apply (hF1_iff _).mpr
            exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega, show v ≠ ep by omega, show v ≠ e1 by omega]),
                   Or.inl (by simp [update, show p ≠ x1 by omega, show p ≠ ep by omega, show p ≠ e1 by omega]),
                   Or.inl (by simp [update, show ep ≠ x1 by omega]),
                   Or.inl (by simp [update])⟩
          rw [hf, ht]; simp
        have hdep_e1 : DependsOn (restrictFn (restrictFn F1 x1 true) ep false) e1 := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : F1 (update (update (update (fun _ => true) e1 false) ep false) x1 true) = false := by
            cases hc : F1 (update (update (update (fun _ => true) e1 false) ep false) x1 true)
            · rfl
            · exfalso
              rcases ((hF1_iff _).mp hc).2.2.1 with h1 | h2
              · simp [update, show ep ≠ x1 by omega] at h1
              · simp [update, show e1 ≠ x1 by omega, show e1 ≠ ep by omega] at h2
          have ht : F1 (update (update (update (fun _ => true) e1 true) ep false) x1 true) = true := by
            apply (hF1_iff _).mpr
            exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega, show v ≠ ep by omega, show v ≠ e1 by omega]),
                   Or.inl (by simp [update, show p ≠ x1 by omega, show p ≠ ep by omega, show p ≠ e1 by omega]),
                   Or.inr (by simp [update, show e1 ≠ x1 by omega, show e1 ≠ ep by omega]),
                   Or.inl (by simp [update])⟩
          rw [hf, ht]; simp
        have hcomm : restrictFn (restrictFn (restrictFn F1 x1 true) ep false) e1 true =
                     restrictFn (restrictFn (restrictFn F1 x1 true) e1 true) ep false :=
          restrictFn_comm (restrictFn F1 x1 true) (show ep ≠ e1 by omega) false true
        have hnc_T0 : NonConst (protectedFn T0) := protectedFn_nonConst (by omega)
        have hnc_e1 : NonConst (restrictFn (restrictFn (restrictFn F1 x1 true) ep false) e1 true) := by
          rw [hcomm]; exact nonConst_of_var_equiv φT hnc_T0 (heq_T0_of true)
        have hlb_e1 : FcLB (restrictFn (restrictFn (restrictFn F1 x1 true) ep false) e1 true) B_T := by
          rw [hcomm]; exact fcLB_of_var_equiv φT hT (heq_T0_of true)
        exact pin1_add hdep_ep (dependsOn_nonConst hdep_e1) (pin1_add hdep_e1 hnc_e1 hlb_e1)
      have hnc0 : NonConst (restrictFn F1 x1 false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : F1 (update (fun _ => false) x1 false) = false := by
          cases hc : F1 (update (fun _ => false) x1 false)
          · rfl
          · exfalso
            rcases ((hF1_iff _).mp hc).2.2.2 with h1 | h2
            · simp [update] at h1
            · simp [update, show e1 ≠ x1 by omega] at h2
        have ht : F1 (update (fun _ => true) x1 false) = true := by
          apply (hF1_iff _).mpr
          exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega]),
                 Or.inl (by simp [update, show p ≠ x1 by omega]),
                 Or.inl (by simp [update, show ep ≠ x1 by omega]),
                 Or.inr (by simp [update, show e1 ≠ x1 by omega])⟩
        rw [hf, ht]; simp
      have hnc1 : NonConst (restrictFn F1 x1 true) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : F1 (update (fun _ => false) x1 true) = false := by
          cases hc : F1 (update (fun _ => false) x1 true)
          · rfl
          · exfalso
            rcases ((hF1_iff _).mp hc).2.2.1 with h1 | h2
            · simp [update, show ep ≠ x1 by omega] at h1
            · simp [update, show e1 ≠ x1 by omega] at h2
        have ht : F1 (update (fun _ => true) x1 true) = true := by
          apply (hF1_iff _).mpr
          exact ⟨fun v _ _ => Or.inl (by simp [update, show v ≠ x1 by omega]),
                 Or.inl (by simp [update, show p ≠ x1 by omega]),
                 Or.inl (by simp [update, show ep ≠ x1 by omega]),
                 Or.inl (by simp [update])⟩
        rw [hf, ht]; simp
      have hpin1 : FcLB F1 (B_T + 4) := split2_add hdep_x1 hnc0 hnc1 hbr0 hbr1
      exact ⟨hlift 1 (by omega) hpin1, hpin1⟩
    | succ r'' =>
      -- Inductive step `r = r'' + 2 ≥ 2`: apply `attachLeaves_wire_count`!
      let r1 := r'' + 1
      have hr1 : 1 ≤ r1 := by omega
      rcases ih hr1 with ⟨ih_full, ih_pin⟩
      have hpin_succ : FcLB (restrictFn (protectedFn (starAttach T0 p hp (r1 + 1))) T0.n false)
                            (B_T + 3 * (r1 + 1) + 1) := by
        apply Classical.byContradiction
        intro hnot
        rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
        have hwc := attachLeaves_wire_count G0 T0.n hu0 hr1 (B0_pin := B_T + 3 * r1 + 1)
          (by simpa [starAttach, Nat.add_assoc] using ih_full)
          (by simpa [starAttach] using ih_pin)
          hG0_nc hmin (by omega)
        rcases hwc with ⟨_, _, _, _, _, _, hcount⟩
        rcases attachLeaves_restrict_sigma G0 T0.n hu0 (r := r1 + 1) (by omega) with ⟨φ, hφ⟩
        have hlb_σ : FcLB (restrictPartial (restrictFn (protectedFn (starAttach T0 p hp (r1 + 1))) T0.n false)
                                           (attachLeavesSigma G0 (r1 + 1))) (B_T + 1) :=
          fcLB_of_var_equiv φ hG0_lb hφ
        have hdead := deadUnder_lb hmin.1 hmin.2.1 (attachLeavesSigma G0 (r1 + 1)) hlb_σ
        omega
      exact ⟨hlift (r1 + 1) (by omega) hpin_succ, hpin_succ⟩

theorem theorem_1_star_attach_exact (T0 : FinGraph) (p : Nat) (hp : p < T0.n)
    (r : Nat) (hr : 1 ≤ r) (hT : FcLB (protectedFn T0) T0.phi) :
    ExactComplexity (protectedFn (starAttach T0 p hp r)) (starAttach T0 p hp r).phi := by
  apply exactComplexity_of_bounds
  · rw [starAttach_phi T0 p hp hr]
    exact (theorem_1_star_attach T0 p hp r hr T0.phi hT).1
  · exact protectedFn_monUB (by rw [starAttach_n]; omega)

/-! ## Section 4: Paths `pathGraph n` (`n ≥ 1`) -/

/-- Path graph `P_n` on vertices `0 - 1 - ... - (n - 1)` (`n - 1` edges). -/
def pathGraph (n : Nat) : FinGraph where
  n := n
  edges := if 2 ≤ n then (List.range (n - 1)).map (fun i => (i, i + 1)) else []
  wf_lt := by
    intro e he
    by_cases h2 : 2 ≤ n
    · simp only [h2, ite_true] at he
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact ⟨by omega, by omega, by omega⟩
    · simp [h2] at he
  wf_nodup := by
    by_cases h2 : 2 ≤ n
    · simp only [h2, ite_true]
      have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (i, i + 1))).Nodup := by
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
    · simp [h2]
  wf_no_rev := by
    intro e he hrev
    by_cases h2 : 2 ≤ n
    · simp only [h2, ite_true] at he hrev
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hrev with ⟨j, _, hp⟩
      have h1 : j = i + 1 := congrArg Prod.fst hp
      have h2' : j + 1 = i := congrArg Prod.snd hp
      omega
    · simp [h2] at he

theorem pathGraph_n (n : Nat) : (pathGraph n).n = n := rfl

theorem pathGraph_edges_length {n : Nat} (hn : 1 ≤ n) :
    (pathGraph n).edges.length = n - 1 := by
  by_cases h2 : 2 ≤ n
  · simp [pathGraph, h2]
  · have h1 : n = 1 := by omega
    subst h1; simp [pathGraph]

theorem pathGraph_edge {n j : Nat} (hj : j < n - 1) (hj' : j < (pathGraph n).edges.length) :
    (pathGraph n).edges[j]'hj' = (j, j + 1) := by
  have h2 : 2 ≤ n := by omega
  simp [pathGraph, h2]

theorem pathGraph_nu (n : Nat) : (pathGraph n).nu = n / 2 := by
  by_cases h2 : 2 ≤ n
  · let M := (List.range (n / 2)).map (fun i => 2 * i)
    have hM : (pathGraph n).IsMatching M := by
      refine ⟨?_, ?_, ?_⟩
      · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => 2 * i)).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a rest ih =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
            have : b = a := by omega
            exact hnd.1 (this ▸ hb)
        exact hmap _ List.nodup_range
      · intro j hj
        rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        rw [pathGraph_edges_length (by omega)]; omega
      · intro j1 hj1 j2 hj2 hne h1 h2'
        rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩
        rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
        rw [List.mem_range] at hi1 hi2
        rw [pathGraph_edge (by omega) h1, pathGraph_edge (by omega) h2']
        have hine : i1 ≠ i2 := fun e => hne (by rw [e])
        refine ⟨by omega, by omega, by omega, by omega⟩
    have hEq := nu_eq_of_half hM (by simp [M, pathGraph_n]; omega)
    simpa [M] using hEq
  · have hlen0 : (pathGraph n).edges = [] := by simp [pathGraph, h2]
    rcases exists_max_matching (pathGraph n) with ⟨M, hM, hlen⟩
    have hMnil : M = [] := by
      cases M with
      | nil => rfl
      | cons j _ => have := hM.2.1 j (List.mem_cons_self ..); rw [hlen0] at this; simp at this
    rw [hMnil] at hlen; simp at hlen; omega

theorem pathGraph_phi {n : Nat} (hn : 1 ≤ n) :
    (pathGraph n).phi = 3 * n - 3 - n / 2 := by
  unfold FinGraph.phi
  rw [pathGraph_n, pathGraph_edges_length hn, pathGraph_nu]
  omega

def pathGraph_starAttach_iso {n : Nat} (hn : 1 ≤ n) :
    GraphIso (starAttach (pathGraph n) (n - 1) (by rw [pathGraph_n]; omega) 1) (pathGraph (n + 2)) where
  vn := by simp [starAttach_n, pathGraph_n]
  en := by simp [starAttach_edges_length, pathGraph_edges_length hn, pathGraph_edges_length (by omega : 1 ≤ n + 2)]; omega
  vfwd := id
  vbwd := id
  efwd := id
  ebwd := id
  vfwd_lt := fun v hv => by simp only [id]; rw [starAttach_n, pathGraph_n] at hv; rw [pathGraph_n]; omega
  vbwd_lt := fun v hv => by simp only [id]; rw [starAttach_n, pathGraph_n]; rw [pathGraph_n] at hv; omega
  v_left := fun _ _ => rfl
  v_right := fun _ _ => rfl
  efwd_lt := fun j hj => by
    simp only [id]; rw [starAttach_edges_length, pathGraph_edges_length hn] at hj
    rw [pathGraph_edges_length (by omega)]; omega
  ebwd_lt := fun j hj => by
    simp only [id]; rw [starAttach_edges_length, pathGraph_edges_length hn]
    rw [pathGraph_edges_length (by omega)] at hj; omega
  e_left := fun _ _ => rfl
  e_right := fun _ _ => rfl
  inc_iff := fun j hj v _ => by
    simp only [id]
    have hSe : (starAttach (pathGraph n) (n - 1) (by rw [pathGraph_n]; omega) 1).edges.length = n + 1 := by
      simp [starAttach_edges_length, pathGraph_edges_length hn]; omega
    have hPe : (pathGraph (n + 2)).edges.length = n + 1 := by
      rw [pathGraph_edges_length (by omega)]; omega
    have hj_lt : j < n + 1 := by omega
    have hS_edge : (starAttach (pathGraph n) (n - 1) (by rw [pathGraph_n]; omega) 1).edges[j]'hj = (j, j + 1) := by
      let A := attachEdgeVertex (pathGraph n) (n - 1) (by rw [pathGraph_n]; omega)
      have huA : (pathGraph n).n < A.n := Nat.lt_succ_self _
      have hAe : A.edges.length = n := by
        simp only [A, attachEdgeVertex, List.length_append, List.length_singleton, pathGraph_edges_length hn]; omega
      by_cases h1 : j < n - 1
      · have hj0 : j < A.edges.length := by omega
        change (attachLeaves A (pathGraph n).n huA 1).edges[j]'hj = (j, j + 1)
        rw [attachLeaves_edge_old A (pathGraph n).n huA 1 j hj0 hj]
        simp only [A, attachEdgeVertex]
        rw [List.getElem_append_left (by rw [pathGraph_edges_length hn]; omega)]
        exact pathGraph_edge h1 (by rw [pathGraph_edges_length hn]; omega)
      · by_cases h2 : j = n - 1
        · subst j
          have hj0 : n - 1 < A.edges.length := by omega
          change (attachLeaves A (pathGraph n).n huA 1).edges[n - 1]'hj = (n - 1, n - 1 + 1)
          rw [attachLeaves_edge_old A (pathGraph n).n huA 1 (n - 1) hj0 hj]
          simp only [A, attachEdgeVertex]
          rw [List.getElem_append_right (by rw [pathGraph_edges_length hn]; omega)]
          simp only [pathGraph_edges_length hn, Nat.sub_self, List.getElem_cons_zero, pathGraph_n]
          exact Prod.ext rfl (by omega)
        · have hj_eq : j = n := by omega
          subst j
          have hidx_lt : A.edges.length + 0 < (attachLeaves A (pathGraph n).n huA 1).edges.length := by
            rw [attachLeaves_edges_length]; omega
          have heq := attachLeaves_edge_new A (pathGraph n).n huA 1 0 (by omega) hidx_lt
          change (attachLeaves A (pathGraph n).n huA 1).edges[n]'hj = (n, n + 1)
          have hget : (attachLeaves A (pathGraph n).n huA 1).edges[n]'hj =
                      (attachLeaves A (pathGraph n).n huA 1).edges[A.edges.length + 0]'hidx_lt := by
            congr 1; omega
          rw [hget, heq]; simp [A, attachEdgeVertex, pathGraph_n]
    rw [hS_edge, pathGraph_edge (by omega) (by omega)]

/-- **Exact `FC` Complexity of ALL Paths `P_n` (`n ≥ 1`):**
    `B(f_{P_n^+}) = C(f_{P_n^+}) = B_mon(f_{P_n^+}) = Φ(P_n) = 3n - 3 - ⌊n/2⌋`. -/
theorem pathGraph_exact (n : Nat) (hn : 1 ≤ n) :
    ExactComplexity (protectedFn (pathGraph n)) (pathGraph n).phi := by
  have hlb : FcLB (protectedFn (pathGraph n)) (pathGraph n).phi := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases h1 : n = 1
      · subst h1; rw [pathGraph_phi (by omega)]; exact fcLB_zero _
      · by_cases h2 : n = 2
        · subst h2
          rw [pathGraph_phi (by omega)]
          have hess := ess_rule (f := protectedFn (pathGraph 2)) (vars := [0, 1, 2]) (by decide) (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact protectedFn_dependsOn_switch (G := pathGraph 2) (by decide)
            · exact protectedFn_dependsOn_switch (G := pathGraph 2) (by decide)
            · exact protectedFn_dependsOn_edge (G := pathGraph 2) (j := 0) (by decide))
          simpa using hess
        · have hn3 : 3 ≤ n := by omega
          have hsub := ih (n - 2) (by omega) (by omega)
          have hstar := (theorem_1_star_attach (pathGraph (n - 2)) (n - 2 - 1)
            (by rw [pathGraph_n]; omega) 1 (by omega) (pathGraph (n - 2)).phi hsub).1
          have hiso := pathGraph_starAttach_iso (n := n - 2) (by omega)
          have hidx : n - 2 + 2 = n := by omega
          rw [hidx] at hiso
          have hphi_eq : (pathGraph n).phi = (pathGraph (n - 2)).phi + 3 * 1 + 2 := by
            rw [pathGraph_phi (by omega), pathGraph_phi (by omega)]; omega
          rw [hphi_eq]
          exact fcLB_of_graphIso hiso hstar
  exact exactComplexity_of_bounds hlb (protectedFn_monUB hn)

/-- **Pinned Path Bound (used in Lemma 4A):**
    For `n ≥ 3`, pinning vertex `n - 2` (adjacent to leaf `n - 1`) of `P_n` to `false` has
    `FcLB ≥ Φ(P_{n - 2}) + 4`! -/
theorem pathGraph_pin_penultimate (n : Nat) (hn : 3 ≤ n) :
    FcLB (restrictFn (protectedFn (pathGraph n)) (n - 2) false) ((pathGraph (n - 2)).phi + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hstar := (theorem_1_star_attach (pathGraph m) (m - 1)
    (by rw [pathGraph_n]; omega) 1 (by omega) (pathGraph m).phi (pathGraph_exact m hm).1).2
  let hiso := pathGraph_starAttach_iso hm
  have hres := fcLB_restrict_switch_of_graphIso hiso (u := m) (by rw [starAttach_n, pathGraph_n]; omega) false
    (by simpa [pathGraph_n] using hstar)
  simpa [hiso, pathGraph_starAttach_iso, Nat.add_sub_cancel] using hres

end FcKernel
