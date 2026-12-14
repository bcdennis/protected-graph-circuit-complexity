/-
  FcKernel/Theorem9.lean
  Formalization of **Theorem 9 (ALL Protected Roses + Hub Tree & ALL Protected Barbells)**:
    1. **ALL Protected Roses with arbitrary Hub Tree** (`theorem_9_rose_tree_exact`,
       `theorem_9_rose_rooted_tree_exact`, `theorem_9_rose_exact`):
       For every `ms : List Nat` (`1 ≤ ms.length`, `∀ m ∈ ms, 3 ≤ m`) and every valid rooted
       tree `ps` attached to hub `0` (`ValidTreeParents (roseN ms) ps`),
         `ExactComplexity (protectedFn (roseTreeGraph ms hm3 ps hv)) (roseTreeGraph ms hm3 ps hv).phi`
       and
         `ExactComplexity (restrictFn (protectedFn (roseTreeGraph ms hm3 ps hv)) 0 false)
                          ((roseTreeGraph ms hm3 ps hv).phi - 1)`.
    2. **ALL Protected Barbells** (`theorem_9_barbell_exact`):
       For every `m, n ≥ 3`,
         `ExactComplexity (protectedFn (barbellGraph m n hm hn)) (barbellGraph m n hm hn).phi`.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.T78910_T9Helpers

namespace FcKernel

open Classical

/-! ## Section 1: Small Transport, Pinning, and Base-Case Helpers -/

/-- Transport `FcLB (pinSwitches (protectedFn G1) S1) k` across any `GraphIso G1 G2`. -/
theorem fcLB_pinSwitches_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2)
    {S1 S2 : List Nat} {k : Nat}
    (hS1_lt : ∀ v ∈ S1, v < G1.n)
    (hS_iff : ∀ w < G2.n, w ∈ S2 ↔ iso.vbwd w ∈ S1)
    (hS2_lt : ∀ w ∈ S2, w < G2.n)
    (hlb : FcLB (pinSwitches (protectedFn G1) S1) k) :
    FcLB (pinSwitches (protectedFn G2) S2) k := by
  have h1 := fcLB_conj_pin_of_graphIso iso (h := fun _ => true)
    (fun _ _ ⟨_, hne⟩ => hne rfl) hS1_lt hS_iff hS2_lt
    (fcLB_of_eq hlb (fun env => by simp [conj]))
  exact fcLB_of_eq h1 (fun env => by simp [conj])

/-- `pinSwitches f S1 = pinSwitches f S2` whenever `S1` and `S2` have the same members. -/
theorem pinSwitches_eq_of_mem_iff (f : BoolFn Nat) {S1 S2 : List Nat}
    (hiff : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    pinSwitches f S1 = pinSwitches f S2 := by
  funext env
  simp only [pinSwitches_eval]
  congr 1; funext y
  by_cases h1 : y ∈ S1
  · simp [h1, (hiff y).mp h1]
  · simp [h1, show y ∉ S2 from fun h2 => h1 ((hiff y).mpr h2)]

/-- `pinSwitches f [u] = restrictFn f u false`. -/
theorem pinSwitches_singleton (f : BoolFn Nat) (u : Nat) :
    pinSwitches f [u] = restrictFn f u false := by
  rw [pinSwitches_cons_restrict, pinSwitches_nil]

/-- `pinSwitches f S` does NOT depend on any `x ∈ S`. -/
theorem pinSwitches_not_dependsOn_mem (f : BoolFn Nat) {S : List Nat} {x : Nat} (hx : x ∈ S) :
    ¬ DependsOn (pinSwitches f S) x := by
  rintro ⟨env, hne⟩; apply hne
  simp only [pinSwitches_eval]; congr 1; funext y
  by_cases hyx : y = x
  · subst hyx; simp [hx]
  · simp [update, hyx]

/-- `G.phi ≥ 2 * G.edges.length` is not always true, but whenever `1 ≤ G.n` and `2 ≤ G.edges.length`,
    we have `2 ≤ G.phi` (in fact `G.phi ≥ 4`!). -/
theorem phi_ge_two_of_edges_ge_two {G : FinGraph} (_hn : 1 ≤ G.n) (he : 2 ≤ G.edges.length) :
    2 ≤ G.phi := by
  have h2 := two_mul_nu_le_n G
  unfold FinGraph.phi; omega

theorem graphIso_vfwd_inj {G1 G2 : FinGraph} (iso : GraphIso G1 G2) {a b : Nat}
    (ha : a < G1.n) (hb : b < G1.n) (h : iso.vfwd a = iso.vfwd b) : a = b := by
  have := congrArg iso.vbwd h
  rw [iso.v_left a ha, iso.v_left b hb] at this
  exact this

theorem graphIso_vbwd_eq_of_vfwd {G1 G2 : FinGraph} (iso : GraphIso G1 G2) {a b : Nat}
    (ha : a < G1.n) (h : iso.vfwd a = b) : iso.vbwd b = a := by
  rw [← h, iso.v_left a ha]

theorem deleteEdge_edges_length (G : FinGraph) (j : Nat) (hj : j < G.edges.length) :
    (G.deleteEdge j).edges.length + 1 = G.edges.length :=
  removeAt_length G.edges j hj

theorem deleteEdge_deg_ge (G : FinGraph) (j : Nat) (hj : j < G.edges.length) (v : Nat) :
    G.deg v ≤ (G.deleteEdge j).deg v + 1 := by
  rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
  let e := G.edges[j]'hj
  have hne_e : e.1 ≠ e.2 := (G.wf_lt e (List.getElem_mem hj)).2.2
  let other := if v = e.1 then e.2 else e.1
  have hsub : ∀ w ∈ G.neighbors v, w ∈ other :: (G.deleteEdge j).neighbors v := by
    intro w hw
    rw [mem_neighbors_iff] at hw
    rw [List.mem_cons, mem_neighbors_iff, deleteEdge_adj_iff hj]
    by_cases h1 : e = (v, w)
    · left; have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
      dsimp only [other]; simp [h1a, h1b]
    · by_cases h2 : e = (w, v)
      · left; have h2a := congrArg Prod.fst h2; have h2b := congrArg Prod.snd h2
        dsimp only [other]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact h2a.symm
      · right; exact ⟨hw, h1, h2⟩
  have hle := nodup_length_le_of_subset (neighbors_nodup G v) hsub
  simpa using hle

theorem deleteVertex_deg_eq_of_not_adj {G : FinGraph} {u : Nat} (hu : u < G.n) {v : Nat}
    (hne : v ≠ u) (hnadj : ¬ G.adj u v) :
    (G.deleteVertex u hu).deg (shiftDownVert u v) = G.deg v := by
  rw [deg_eq_neighbors_length, deg_eq_neighbors_length]
  have hne_nb : ∀ w ∈ G.neighbors v, w ≠ u := fun w hw e => by
    rw [e] at hw; exact hnadj (adj_symm ((mem_neighbors_iff G v u).mp hw))
  have hmap_nd : ((G.neighbors v).map (shiftDownVert u)).Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ w ∈ L, w ≠ u) → (L.map (shiftDownVert u)).Nodup := by
      intro L; induction L with | nil => intro _ _; exact List.nodup_nil | cons a r ih =>
        intro hL hnu; rw [List.nodup_cons] at hL; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL.2 (fun z hz => hnu z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have := shiftDown_inj (hnu b (List.mem_cons_of_mem _ hb)) (hnu a (List.mem_cons_self ..)) hba
        exact hL.1 (this ▸ hb)
    exact haux _ (neighbors_nodup G v) hne_nb
  have hiff : ∀ w', w' ∈ (G.deleteVertex u hu).neighbors (shiftDownVert u v) ↔
      w' ∈ (G.neighbors v).map (shiftDownVert u) := by
    intro w'; rw [mem_neighbors_iff, deleteVertex_adj_iff hu, shiftUpVert_shiftDownVert hne, List.mem_map]
    constructor
    · rintro ⟨hv_lt, hw'_lt, hadj⟩
      exact ⟨shiftUpVert u w', (mem_neighbors_iff G v _).mpr hadj, shiftDownVert_shiftUpVert u w'⟩
    · rintro ⟨w, hw, rfl⟩
      have hadj := (mem_neighbors_iff G v w).mp hw
      have hlt := adj_lt hadj
      exact ⟨shiftDownVert_lt hu hlt.1 hne, shiftDownVert_lt hu hlt.2 (hne_nb w hw),
             by rw [shiftUpVert_shiftDownVert (hne_nb w hw)]; exact hadj⟩
  have hlen := nodup_length_eq (neighbors_nodup _ _) hmap_nd hiff
  rw [List.length_map] at hlen; exact hlen

/-- Helper: `attachLeaves (cycleGraph m) 0 _ r` (`3 ≤ m`) is a pseudoforest! -/
theorem attachLeaves_cycleGraph_isPseudoforest {m : Nat} (hm : 3 ≤ m) (r : Nat) :
    IsPseudoforest (attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r) := by
  let H := attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r
  have hHn : H.n = m + r := by rw [attachLeaves_n, cycleGraph_n]
  have hHe : H.edges.length = m + r := by rw [attachLeaves_edges_length, cycleGraph_edges_length hm]
  have hreach0 : ∀ v < m + r, Reachable H 0 v := by
    intro v hv
    by_cases hvm : v < m
    · have hcyc : ∀ t < m, Reachable H 0 t := by
        intro t; induction t with
        | zero => intro _; exact reachable_refl (by rw [hHn]; omega)
        | succ t' ih =>
          intro ht; apply reachable_trans (ih (by omega))
          apply reachable_of_adj; left; apply List.mem_append_left
          simp only [cycleGraph, hm, ite_true, List.mem_map, List.mem_range]
          exact ⟨t', by omega, by rw [Nat.mod_eq_of_lt ht]⟩
      exact hcyc v hvm
    · apply reachable_of_adj; left; apply List.mem_append_right
      simp only [List.mem_map, List.mem_range, cycleGraph_n]
      exact ⟨v - m, by omega, Prod.ext rfl (by omega)⟩
  intro u hu
  rw [hHn] at hu
  have hlen : (compVerts H u).length = H.n := by
    have hiff : ∀ v, v ∈ compVerts H u ↔ v ∈ List.range H.n := fun v => by
      rw [compVerts_mem_iff, List.mem_range]
      exact ⟨fun h => h.2.1, fun hv => reachable_trans (reachable_symm (hreach0 u hu)) (hreach0 v (by rw [hHn] at hv; exact hv))⟩
    have := nodup_length_eq (compVerts_nodup H u) List.nodup_range hiff
    rwa [List.length_range] at this
  rcases inducedSubgraph_full_iso (compVerts_nodup H u) (compVerts_lt H u) hlen with ⟨iso, _⟩
  change (compGraph H u).edges.length ≤ (compGraph H u).n
  have h1 : (compGraph H u).n = H.n := iso.vn
  have h2 : (compGraph H u).edges.length = H.edges.length := iso.en
  omega

/-- Helper: if `G` has `1 ≤ G.n`, `2 ≤ G.deg 0`, and `FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1)`,
    then `FcLB (protectedFn G) G.phi`! -/
theorem fcLB_unpinned_of_pin0 {G : FinGraph} (hn : 1 ≤ G.n) (hdeg0 : 2 ≤ G.deg 0)
    (hpin : FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1)) :
    FcLB (protectedFn G) G.phi := by
  have hdep0 : DependsOn (protectedFn G) 0 := by
    have h := pinSwitches_dependsOn_switch_of_deg2 (G := G) (S := []) (by simp) (by simp) (by omega : 0 < G.n) (by simp)
    rwa [pinSwitches_nil] at h
  have hnc0 : NonConst (restrictFn (protectedFn G) 0 false) := by
    have h := pinSwitches_nonConst_of_deg1 (G := G) (S := [0])
      (fun s hs => by simp at hs; subst hs; omega)
      (fun s hs => by simp at hs; subst hs; omega) hn
    rwa [pinSwitches_singleton] at h
  have hphi_pos : 1 ≤ G.phi := by
    have h2 := two_mul_nu_le_n G
    have he : 1 ≤ G.edges.length := by
      rcases exists_edge_incident_of_deg_pos G 0 (by omega) with ⟨j, hj, _⟩; omega
    unfold FinGraph.phi; omega
  exact fcLB_mono (pin1_add (a := false) hdep0 hnc0 hpin) (by omega)

/-! ## Section 2: Part 1 — ALL Protected Roses + Hub Tree -/

/-- **Lifting Lemma (`roseTree_of_leaves_lb`):**
    For fixed petal list `ms` (`1 ≤ ms.length`, `∀ m ∈ ms, 3 ≤ m`), once `roseLeavesGraph ms hm3 r`
    satisfies both unpinned (`phi`) and hub-pinned (`phi - 1`) lower bounds for all `r : Nat`,
    the EXACT SAME bounds hold for EVERY `roseTreeGraph ms hm3 ps hv` (any hub tree `ps`)! -/
theorem roseTree_of_leaves_lb {ms : List Nat} (hk : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (hleaves : ∀ r : Nat,
      FcLB (protectedFn (roseLeavesGraph ms hm3 r)) (roseLeavesGraph ms hm3 r).phi ∧
      FcLB (restrictFn (protectedFn (roseLeavesGraph ms hm3 r)) 0 false) ((roseLeavesGraph ms hm3 r).phi - 1)) :
    ∀ (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps),
      FcLB (protectedFn (roseTreeGraph ms hm3 ps hv)) (roseTreeGraph ms hm3 ps hv).phi ∧
      FcLB (restrictFn (protectedFn (roseTreeGraph ms hm3 ps hv)) 0 false) ((roseTreeGraph ms hm3 ps hv).phi - 1) := by
  have hmain : ∀ (len : Nat) (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps), ps.length = len →
      FcLB (protectedFn (roseTreeGraph ms hm3 ps hv)) (roseTreeGraph ms hm3 ps hv).phi ∧
      FcLB (restrictFn (protectedFn (roseTreeGraph ms hm3 ps hv)) 0 false) ((roseTreeGraph ms hm3 ps hv).phi - 1) := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      intro ps hv hlen
      by_cases hall0 : ∀ (i : Nat) (hi : i < ps.length), ps[i]'hi = 0
      · have heq := roseTreeGraph_all_zero_eq ms hm3 ps hv hall0
        rw [heq]; exact hleaves ps.length
      · have hex : ∃ (i : Nat) (hi : i < ps.length), ps[i]'hi ≠ 0 := by
          apply Classical.byContradiction; intro hno
          exact hall0 (fun i hi => Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩)
        rcases roseTreeGraph_peel_star hm3 hv hex with
          ⟨ps', hv', p', hp', r, hlt_len, hr1, iso, hvf0, _, _⟩
        let T0 := roseTreeGraph ms hm3 ps' hv'
        let G := roseTreeGraph ms hm3 ps hv
        let Gstar := starAttach T0 p' hp' r
        have hIH := ih ps'.length (by omega) ps' hv' rfl
        have hphi_star : Gstar.phi = T0.phi + 3 * r + 2 := starAttach_phi T0 p' hp' hr1
        have hphi_iso : Gstar.phi = G.phi := phi_eq_of_graphIso iso
        have hT0_n : 1 ≤ T0.n := by rw [roseTreeGraph_n]; unfold roseN; omega
        have hT0_deg0 : 2 ≤ T0.deg 0 := by
          have := roseTreeGraph_deg_0_ge hk hm3 ps' hv'; change 2 * ms.length ≤ T0.deg 0 at this; omega
        have hT0_phi_pos : 1 ≤ T0.phi := by
          have h2 := two_mul_nu_le_n T0
          have he : 1 ≤ T0.edges.length := by
            rcases exists_edge_incident_of_deg_pos T0 0 (by omega) with ⟨j, hj, _⟩; omega
          unfold FinGraph.phi; omega
        have hdisj_true : ∀ M, ∀ x < M, ¬ DependsOn (fun _ : Nat → Bool => true) x :=
          fun _ _ _ ⟨_, h⟩ => h rfl
        -- 1. Unpinned lower bound: `star_attach_conj_pin_lb.1` with `S0 = []`!
        have hunp : FcLB (protectedFn G) G.phi := by
          have hHp := attachEdgeVertex_Hp_of_not_mem_S0 (h := fun _ => true)
            (M := T0.n + T0.edges.length + 2 * r + 2) (B_T0 := T0.phi)
            T0 p' hp' [] (by simp) (by simp) (by omega) (hdisj_true _) ⟨fun _ => true, rfl⟩
            (fcLB_of_eq hIH.1 (fun env => by simp [T0, conj, pinSwitches_nil]))
          have hst := (star_attach_conj_pin_lb (h := fun _ => true)
            (M := T0.n + T0.edges.length + 2 * r + 2) (B_Hp := T0.phi + 1)
            T0 p' hp' [] (by simp) r hr1 (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩
            hHp.1 hHp.2).1
          have hst' : FcLB (protectedFn Gstar) Gstar.phi :=
            fcLB_mono (fcLB_of_eq hst (fun env => by simp [Gstar, conj, pinSwitches_nil])) (by omega)
          rw [← hphi_iso]
          exact fcLB_of_graphIso iso hst'
        -- 2. Hub-pinned (`x_0 = 0`) lower bound: `star_attach_conj_pin_lb.1` with `S0 = [0]`!
        have hpin0 : FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1) := by
          have hS0_deg : ∀ v ∈ ([0] : List Nat), v < T0.n ∧ 2 ≤ T0.deg v := fun v hv => by
            simp at hv; subst hv; exact ⟨by omega, hT0_deg0⟩
          have hS0_deg1 : ∀ v ∈ ([0] : List Nat), v < T0.n ∧ 1 ≤ T0.deg v := fun v hv =>
            ⟨(hS0_deg v hv).1, by have := (hS0_deg v hv).2; omega⟩
          have hHp_both : FcLB (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 p' hp')) [0])) T0.n true) T0.phi ∧
              NonConst (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 p' hp')) [0])) T0.n true) := by
            by_cases hp0 : p' = 0
            · have hpS : p' ∈ ([0] : List Nat) := by simp [hp0]
              rcases attachEdgeVertex_Hp_of_mem_S0 (h := fun _ => true) (M := T0.n + T0.edges.length + 2)
                T0 p' hp' [0] (by simp) (fun v hv => (hS0_deg v hv).1) hpS (Nat.le_refl _) (hdisj_true _) with ⟨φ, hφ⟩
              have her : ([0] : List Nat).erase p' = [] := by simp [hp0]
              have hnc_T0 : NonConst (conj (fun _ => true) (pinSwitches (protectedFn T0) (([0] : List Nat).erase p'))) := by
                rw [her, pinSwitches_nil]
                have h := pinSwitches_nonConst_of_deg1 (G := T0) (S := []) (by simp) (by simp) hT0_n
                rw [pinSwitches_nil] at h
                rcases h with ⟨e1, e2, hne⟩; exact ⟨e1, e2, by simpa [conj] using hne⟩
              have hlb_T0 : FcLB (conj (fun _ => true) (pinSwitches (protectedFn T0) (([0] : List Nat).erase p'))) T0.phi := by
                rw [her, pinSwitches_nil]; exact fcLB_of_eq hIH.1 (fun env => by simp [T0, conj])
              exact ⟨fcLB_of_var_equiv φ hlb_T0 hφ, nonConst_of_var_equiv φ hnc_T0 hφ⟩
            · have hpNotS : p' ∉ ([0] : List Nat) := by simp [hp0]
              have hHp := attachEdgeVertex_Hp_of_not_mem_S0 (h := fun _ => true)
                (M := T0.n + T0.edges.length + 2) (B_T0 := T0.phi - 1)
                T0 p' hp' [0] hS0_deg hpNotS (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩
                (fcLB_of_eq hIH.2 (fun env => by simp [T0, conj, pinSwitches_singleton]))
              exact ⟨fcLB_mono hHp.1 (by omega), hHp.2⟩
          have hst := (star_attach_conj_pin_lb (h := fun _ => true)
            (M := T0.n + T0.edges.length + 2 * r + 2) (B_Hp := T0.phi)
            T0 p' hp' [0] hS0_deg1 r hr1 (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩
            hHp_both.1 hHp_both.2).1
          have hst' : FcLB (pinSwitches (protectedFn Gstar) [0]) (Gstar.phi - 1) :=
            fcLB_mono (fcLB_of_eq hst (fun env => by simp [Gstar, conj])) (by omega)
          rw [← pinSwitches_singleton, ← hphi_iso]
          exact fcLB_pinSwitches_of_graphIso iso (S1 := [0]) (S2 := [0])
            (fun v hv => by simp at hv; subst hv; rw [starAttach_n]; omega)
            (fun w hw => by
              simp only [List.mem_singleton]
              constructor
              · rintro rfl; exact graphIso_vbwd_eq_of_vfwd iso (by rw [starAttach_n]; omega) hvf0
              · intro h; have := congrArg iso.vfwd h; rw [iso.v_right w hw, hvf0] at this; exact this)
            (fun w hw => by simp at hw; subst hw; rw [roseTreeGraph_n]; unfold roseN; omega)
            hst'
        exact ⟨hunp, hpin0⟩
  intro ps hv
  exact hmain ps.length ps hv rfl

/-- **Base case `k = 1` of Theorem 9(1):** `roseLeavesGraph [m] _ r` (`m ≥ 3`, ANY `r ≥ 0`)
    has `FcLB (protectedFn G) G.phi` AND `FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1)`! -/
theorem roseLeavesGraph_single_both {m : Nat} (hm : 3 ≤ m) (r : Nat) :
    let hm1 : ∀ x ∈ [m], 3 ≤ x := fun x hx => by simp at hx; subst hx; exact hm
    let G := roseLeavesGraph [m] hm1 r
    FcLB (protectedFn G) G.phi ∧ FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1) := by
  intro hm1 G
  have hGn : 1 ≤ G.n := by rw [roseLeavesGraph_n]; unfold roseN; omega
  have hdeg0 : 2 ≤ G.deg 0 := by rw [roseLeavesGraph_deg_0]; simp
  have hpin0 : FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1) := by
    let iso := roseLeavesGraph_single_iso hm r
    have hphi := phi_eq_of_graphIso iso
    have hvf0 : iso.vfwd 0 = 0 := by simp [iso, roseLeavesGraph_single_iso, graphIso_of_vertBij]
    let H := attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) r
    have hH_pin : FcLB (restrictFn (protectedFn H) 0 false) (H.phi - 1) := by
      cases r with
      | zero =>
        have hHeq : H = cycleGraph m := by
          apply FinGraph.ext
          · simp [H, attachLeaves]
          · simp [H, attachLeaves]
        rw [hHeq]
        have hcm_n : (cycleGraph m).n = m := cycleGraph_n m
        have hcm_e : (cycleGraph m).edges.length = m := cycleGraph_edges_length hm
        have hcm_nu : (cycleGraph m).nu = m / 2 := by
          have h1 := roseLeavesGraph_nu hm1 0
          have h2 : (roseLeavesGraph [m] hm1 0).nu = (cycleGraph m).nu := by
            have := nu_eq_of_graphIso (roseLeavesGraph_single_iso hm 0); change _ = H.nu at this; rwa [hHeq] at this
          rw [← h2, h1]; by_cases hev : m % 2 = 0
          · have hc : 1 ≤ 0 ∨ ∃ x ∈ ([m] : List Nat), x % 2 = 0 := Or.inr ⟨m, by simp, hev⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; simp; omega
          · have hc : ¬ (1 ≤ 0 ∨ ∃ x ∈ ([m] : List Nat), x % 2 = 0) := by rintro (h | ⟨x, hx, he⟩); omega; simp at hx; subst hx; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; simp; omega
        have hcm_phi : (cycleGraph m).phi = 3 * m - m / 2 - 1 := by
          unfold FinGraph.phi; rw [hcm_n, hcm_e, hcm_nu]; omega
        by_cases hev : m % 2 = 0
        · have hm2 : m = 2 * (m / 2) := by omega
          have hk2 : 2 ≤ m / 2 := by omega
          have h4A := lemma_4A_even_cycle_pin (k := m / 2) hk2
          rw [← hm2] at h4A
          exact fcLB_mono h4A (by omega)
        · have hm2 : m = 2 * (m / 2) + 1 := by omega
          have hk1 : 1 ≤ m / 2 := by omega
          have hodd := t6_cycleGraph_odd_pin0_lb (m / 2) hk1
          rw [← hm2] at hodd
          exact fcLB_mono hodd (by omega)
      | succ r' =>
        have hps := attachLeaves_cycleGraph_isPseudoforest hm (r' + 1)
        have hHn : 1 ≤ H.n := by rw [attachLeaves_n, cycleGraph_n]; omega
        have hval : ValidPinnedSet H [0] := by
          refine ⟨by simp, fun v hv => ?_⟩
          simp at hv; subst hv
          refine ⟨by omega, ?_, ⟨m, by rw [attachLeaves_n, cycleGraph_n]; omega, ?_, ?_⟩⟩
          · have h1 := attachLeaves_deg_u (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) (r' + 1)
            have h2 := cycleGraph_deg hm (v := 0) (by omega)
            change H.deg 0 = (cycleGraph m).deg 0 + (r' + 1) at h1; omega
          · left; apply List.mem_append_right; simp only [List.mem_map, List.mem_range, cycleGraph_n]
            exact ⟨0, by omega, by simp⟩
          · have h1 := attachLeaves_deg_leaf (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) (r' + 1) 0 (by omega)
            simpa [H, cycleGraph_n] using h1
        have h8 := (theorem_8_pinned_pseudoforest_exact hHn hps hval).1
        rw [pinSwitches_singleton] at h8; simpa using h8
    rw [← pinSwitches_singleton, hphi]
    rw [← pinSwitches_singleton] at hH_pin
    exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0]) (S2 := [0])
      (fun v hv => by simp at hv; subst hv; rw [attachLeaves_n, cycleGraph_n]; omega)
      (fun w hw => by
        simp only [List.mem_singleton, graphIso_symm]
        constructor
        · rintro rfl; exact hvf0
        · intro h; exact graphIso_vfwd_inj iso hw (by change 0 < G.n; omega) (h.trans hvf0.symm))
      (fun w hw => by simp at hw; subst hw; change 0 < G.n; omega)
      hH_pin
  exact ⟨fcLB_unpinned_of_pin0 hGn hdeg0 hpin0, hpin0⟩

/-- **Case 2 First-Gate Kill for `roseLeavesGraph ms hm3 r` (`k ≥ 2`, all even OR all odd with `r = 0`):**
    Proves `FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1)` from:
    - `hIH_k`: both bounds for EVERY `roseLeavesGraph ms' _ r'` with `1 ≤ ms'.length < ms.length`;
    - `hIH_r`: both bounds for `roseLeavesGraph ms hm3 (r - 1)` when `1 ≤ r`! -/
theorem roseLeavesGraph_case2_pin0_lb {ms : List Nat} (hk2 : 2 ≤ ms.length)
    (hm3 : ∀ m ∈ ms, 3 ≤ m) (r : Nat)
    (hcase2 : (∀ m ∈ ms, m % 2 = 0) ∨ (r = 0 ∧ ∀ m ∈ ms, m % 2 = 1))
    (hIH_k : ∀ (ms' : List Nat) (hm3' : ∀ m ∈ ms', 3 ≤ m),
      1 ≤ ms'.length → ms'.length < ms.length → ∀ r' : Nat,
        FcLB (protectedFn (roseLeavesGraph ms' hm3' r')) (roseLeavesGraph ms' hm3' r').phi ∧
        FcLB (restrictFn (protectedFn (roseLeavesGraph ms' hm3' r')) 0 false) ((roseLeavesGraph ms' hm3' r').phi - 1))
    (hIH_r : 1 ≤ r →
      FcLB (protectedFn (roseLeavesGraph ms hm3 (r - 1))) (roseLeavesGraph ms hm3 (r - 1)).phi ∧
      FcLB (restrictFn (protectedFn (roseLeavesGraph ms hm3 (r - 1))) 0 false) ((roseLeavesGraph ms hm3 (r - 1)).phi - 1)) :
    FcLB (restrictFn (protectedFn (roseLeavesGraph ms hm3 r)) 0 false)
         ((roseLeavesGraph ms hm3 r).phi - 1) := by
  let G := roseLeavesGraph ms hm3 r
  let F := pinSwitches (protectedFn G) [0]
  have hGn : G.n = roseN ms + r := roseLeavesGraph_n ms hm3 r
  have hGe : G.edges.length = ms.sum + r := roseLeavesGraph_edges_length ms hm3 r
  have hsum_ge6 : 6 ≤ ms.sum := by
    have h0 := hm3 _ (List.getElem_mem (by omega : 0 < ms.length))
    have h1 := hm3 _ (List.getElem_mem (by omega : 1 < ms.length))
    cases ms with | nil => simp at hk2 | cons a t => cases t with | nil => simp at hk2 | cons b s =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1; simp; omega
  have hGn_pos : 1 ≤ G.n := by rw [hGn]; unfold roseN; omega
  have hdeg0 : G.deg 0 = 2 * ms.length + r := roseLeavesGraph_deg_0 hm3 r
  have hS_lt : ∀ v ∈ ([0] : List Nat), v < G.n := fun v hv => by simp at hv; subst hv; omega
  have hS_deg3 : ∀ v ∈ ([0] : List Nat), 3 ≤ G.deg v := fun v hv => by simp at hv; subst hv; omega
  have hS_deg2 : ∀ v ∈ ([0] : List Nat), 2 ≤ G.deg v := fun v hv => by have := hS_deg3 v hv; omega
  have hdeg1 : ∀ v < G.n, 1 ≤ G.deg v := fun v hv => by
    by_cases hv0 : v = 0
    · subst hv0; omega
    · by_cases hvi : v < roseN ms
      · have := roseLeavesGraph_deg_internal hm3 r (by omega) hvi; change G.deg v = 2 at this; omega
      · have hq : v - roseN ms < r := by omega
        have := roseLeavesGraph_deg_leaf hm3 r hq
        change G.deg (roseN ms + (v - roseN ms)) = 1 at this
        rw [show roseN ms + (v - roseN ms) = v by omega] at this; omega
  have hleaf_hub : ∀ v < G.n, G.deg v = 1 → ∀ u, G.adj u v → u ∈ ([0] : List Nat) := by
    intro v hv hdv u huv
    have hv_ge : roseN ms ≤ v := by
      apply Classical.byContradiction; intro hlt
      by_cases hv0 : v = 0
      · subst hv0; omega
      · have := roseLeavesGraph_deg_internal hm3 r (v := v) (by omega) (by omega); change G.deg v = 2 at this; omega
    simp only [G, roseLeavesGraph, FinGraph.adj, attachLeaves, roseGraph, List.mem_append, List.mem_map, List.mem_range] at huv
    rcases huv with (h | ⟨k, _, he⟩) | (h | ⟨k, _, he⟩)
    · have := ((roseGraph ms hm3).wf_lt (u, v) h).2.1; change v < roseN ms at this; omega
    · simp [(Prod.mk.inj he).1]
    · have := ((roseGraph ms hm3).wf_lt (v, u) h).1; change v < roseN ms at this; omega
    · have := (Prod.mk.inj he).1; unfold roseN at hv_ge; omega
  rw [← pinSwitches_singleton]
  apply first_gate_kill_of_bounds (f := F) (N := G.phi - 1)
  · refine ⟨G.n + 0, G.n + 1, by omega,
            pinSwitches_dependsOn_edge_of_deg3 hS_lt hS_deg3 (by omega),
            pinSwitches_dependsOn_edge_of_deg3 hS_lt hS_deg3 (by omega)⟩
  · exact pinSwitches_no_three_cof hS_lt hdeg1 hS_deg3 hleaf_hub
  · intro x hx_dep
    have hx_lt : x < G.n + G.edges.length :=
      Classical.byContradiction fun hge => pinSwitches_not_dependsOn_ge G hS_lt (by omega) hx_dep
    have hx_ne0 : x ≠ 0 := fun e => by subst e; exact pinSwitches_not_dependsOn_mem (protectedFn G) (by simp) hx_dep
    by_cases hx_v : x < G.n
    · by_cases hx_int : x < roseN ms
      · -- Case A: Internal cycle switch `1 ≤ x < roseN ms` (`G.deg x = 2`)!
        have hdx2 : G.deg x = 2 := roseLeavesGraph_deg_internal hm3 r (by omega) hx_int
        -- Helper: for ANY internal vertex `w` (`1 ≤ w < roseN ms`), `G.deleteVertex w` is isomorphic to a roseTreeGraph with `k - 1` petals!
        have hdel_int : ∀ (w : Nat) (hw1 : 1 ≤ w) (hw2 : w < roseN ms) (hw : w < G.n),
            FcLB (protectedFn (G.deleteVertex w hw)) (G.deleteVertex w hw).phi ∧
            FcLB (pinSwitches (protectedFn (G.deleteVertex w hw)) [shiftDownVert w 0]) ((G.deleteVertex w hw).phi - 1) := by
          intro w hw1 hw2 hw
          rcases roseLeavesGraph_deleteVertex_internal_iso hm3 r hw1 hw2 with ⟨i, hi, a, b, hab, iso, hvf0⟩
          have hms'_len : (removeAt ms i).length + 1 = ms.length := removeAt_length ms i hi
          have hT := roseTree_of_leaves_lb (ms := removeAt ms i) (by omega)
            (fun m hm => hm3 m (mem_removeAt_imp ms i m hm))
            (hIH_k (removeAt ms i) (fun m hm => hm3 m (mem_removeAt_imp ms i m hm)) (by omega) (by omega))
            (twoPathsParentsAt (roseN (removeAt ms i)) 0 a b r)
            (twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl))
          have hphi_eq := phi_eq_of_graphIso iso
          have hsd0 : shiftDownVert w 0 < (G.deleteVertex w hw).n := shiftDownVert_lt hw (by omega) (by omega)
          refine ⟨by rw [hphi_eq]; exact fcLB_of_graphIso (graphIso_symm iso) hT.1, ?_⟩
          rw [hphi_eq]
          have hT2 := hT.2; rw [← pinSwitches_singleton] at hT2
          have hsd0_eq : shiftDownVert w 0 = 0 := by simp [shiftDownVert, show 0 < w by omega]
          exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0]) (S2 := [shiftDownVert w 0])
            (fun v hv => by simp at hv; subst hv; rw [roseTreeGraph_n]; unfold roseN; omega)
            (fun z hz => by
              simp only [List.mem_singleton, graphIso_symm, hsd0_eq]
              constructor
              · rintro rfl; exact hvf0
              · intro hz0; exact graphIso_vfwd_inj iso hz (by rw [← hsd0_eq]; exact hsd0) (hz0.trans hvf0.symm))
            (fun z hz => by simp at hz; subst hz; exact hsd0)
            hT2
        -- Branch `x = true`: unpinning switch-true gives `G.phi - 4 = N - 3`!
        have hnc_1 : NonConst (restrictFn F x true) := by
          refine ⟨fun _ => false, fun _ => true, ?_⟩
          simp only [restrictFn, F, pinSwitches_eval]
          have hf : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (fun _ => false) x true y) = false := by
            cases hc : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (fun _ => false) x true y)
            · rfl
            · exfalso
              rcases (protectedFn_iff G _).mp hc 0 (by omega) with h1 | ⟨k, hk, _, h2⟩
              · simp at h1
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at h2; simp [update, show G.n + k ≠ x by omega] at h2
          have ht : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (fun _ => true) x true y) = true := by
            apply (protectedFn_iff G _).mpr; intro v hv
            by_cases hv0 : v = 0
            · subst hv0; rcases exists_edge_incident_of_deg_pos G 0 (by omega) with ⟨k, hk, hinc⟩
              right; refine ⟨k, hk, hinc, ?_⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp [update, show G.n + k ≠ x by omega]
            · left; simp [hv0, update]
          rw [hf, ht]; simp
        have hlb_1 : FcLB (restrictFn F x true) (G.phi - 1 - 3) := by
          have hdel := hdel_int x (by omega) hx_int hx_v
          have hphi_del := deleteVertex_phi_ge_of_deg2 hx_v hdx2
          have hpriv : ∀ v ∈ ([0] : List Nat), ¬ G.adj x v → ∀ w, G.adj x w → w ∉ ([0] : List Nat) →
              ∃ (j : Nat) (hj : j < G.edges.length),
                edgeIncident (G.edges[j]'hj) v = true ∧ edgeIncident (G.edges[j]'hj) x = false ∧ edgeIncident (G.edges[j]'hj) w = false := by
            intro v hv _ w _ hwS; simp at hv; subst hv
            exact exists_edge_inc_not_two_of_deg3 (by omega) (Ne.symm hx_ne0) (fun e => hwS (by simp [e]))
          have hH_n : 1 ≤ (G.deleteVertex x hx_v).n := by change 1 ≤ G.n - 1; rw [hGn]; unfold roseN at *; omega
          by_cases hadj : G.adj x 0
          · have hfilt : ([0] : List Nat).filter (fun v => !decide (G.adj x v)) = [] := by simp [hadj]
            have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex x hx_v)) (([0] : List Nat).filter (fun v => !decide (G.adj x v)) |>.map (shiftDownVert x))) := by
              rw [hfilt]; simp only [List.map_nil, pinSwitches_nil]
              have := pinSwitches_nonConst_of_deg1 (G := G.deleteVertex x hx_v) (S := []) (by simp) (by simp) hH_n
              rwa [pinSwitches_nil] at this
            have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex x hx_v)) (([0] : List Nat).filter (fun v => !decide (G.adj x v)) |>.map (shiftDownVert x))) (G.deleteVertex x hx_v).phi := by
              rw [hfilt]; simp only [List.map_nil, pinSwitches_nil]; exact hdel.1
            have hres := fcLB_restrict_switch_true_pin_unpin hx_v (by simp) hS_lt (by simp [hx_ne0]) hpriv hnc_d hlb_d
            rw [hfilt] at hres; simp only [List.length_nil, List.length_singleton] at hres
            exact fcLB_mono hres (by omega)
          · have hfilt : ([0] : List Nat).filter (fun v => !decide (G.adj x v)) = [0] := by simp [hadj]
            have hdeg0_del : 1 ≤ (G.deleteVertex x hx_v).deg (shiftDownVert x 0) := by
              rw [deleteVertex_deg_eq_of_not_adj hx_v (by omega) hadj]; omega
            have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex x hx_v)) (([0] : List Nat).filter (fun v => !decide (G.adj x v)) |>.map (shiftDownVert x))) := by
              rw [hfilt]; simp only [List.map_cons, List.map_nil]
              exact pinSwitches_nonConst_of_deg1
                (fun s hs => by simp at hs; subst hs; exact shiftDownVert_lt hx_v (by omega) (by omega))
                (fun s hs => by simp at hs; subst hs; exact hdeg0_del) hH_n
            have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex x hx_v)) (([0] : List Nat).filter (fun v => !decide (G.adj x v)) |>.map (shiftDownVert x))) ((G.deleteVertex x hx_v).phi - 1) := by
              rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdel.2
            have hres := fcLB_restrict_switch_true_pin_unpin hx_v (by simp) hS_lt (by simp [hx_ne0]) hpriv hnc_d hlb_d
            rw [hfilt] at hres; simp only [List.length_singleton] at hres
            have hphi_pos : 1 ≤ (G.deleteVertex x hx_v).phi := by
              have h2 := two_mul_nu_le_n (G.deleteVertex x hx_v)
              have he : 1 ≤ (G.deleteVertex x hx_v).edges.length := by
                rcases exists_edge_incident_of_deg_pos _ _ hdeg0_del with ⟨j, hj, _⟩; omega
              unfold FinGraph.phi; omega
            exact fcLB_mono hres (by omega)
        -- Branch `x = false`: `Sx = [x, 0]`, pick internal petal neighbor `v ≠ 0` of `x`, `PIN_1(x_v = true)` gives `G.phi - 4 = N - 3`!
        have hnc_0 : NonConst (restrictFn F x false) := by
          dsimp only [F]; rw [← pinSwitches_cons_restrict]
          exact pinSwitches_nonConst_of_deg1
            (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega)
            (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega) hGn_pos
        have hlb_0 : FcLB (restrictFn F x false) (G.phi - 1 - 3) := by
          dsimp only [F]; rw [← pinSwitches_cons_restrict]
          rcases rose_locate_vertex (by omega : 1 ≤ x) hx_int with ⟨i, hi, hx_lo, hx_hi⟩
          have hmi := hm3 _ (List.getElem_mem hi)
          let b := roseOffset ms i
          have hb1 : 1 ≤ b := by unfold b roseOffset; omega
          let v := if x = b then x + 1 else x - 1
          have hv1 : 1 ≤ v := by dsimp only [v]; split <;> omega
          have hv2 : v < roseN ms := by
            have h1 := roseOffset_succ hi; have h2 := roseOffset_mono (ms := ms) (i := i + 1) (j := ms.length) (by omega) (Nat.le_refl _)
            rw [roseOffset_len] at h2; dsimp only [v]; split <;> omega
          have hv_lt : v < G.n := by omega
          have hvx : v ≠ x := by dsimp only [v]; split <;> omega
          have hv0 : v ≠ 0 := by omega
          have hdv2 : G.deg v = 2 := roseLeavesGraph_deg_internal hm3 r hv1 hv2
          have hadj_vx : G.adj v x := by
            have he_p : (if x = b then (x, x + 1) else (x - 1, x)) ∈ petalEdges b (ms[i]'hi) := by
              rw [mem_petalEdges_iff hmi]
              by_cases hxb : x = b
              · simp only [hxb, ite_true]; right; left; exact ⟨0, by omega, by simp [b]⟩
              · simp only [hxb, ite_false]; right; left; exact ⟨x - 1 - b, by omega, Prod.ext (by omega) (by omega)⟩
            have he_r : (if x = b then (x, x + 1) else (x - 1, x)) ∈ roseEdges ms := (mem_roseEdges_iff _).mpr ⟨i, hi, he_p⟩
            by_cases hxb : x = b
            · simp only [hxb, ite_true] at he_r; simp only [v, hxb, ite_true]
              exact Or.inr (List.mem_append_left _ he_r)
            · simp only [hxb, ite_false] at he_r; simp only [v, hxb, ite_false]
              exact Or.inl (List.mem_append_left _ he_r)
          have hSx_nd : ([x, 0] : List Nat).Nodup := by simp [hx_ne0]
          have hSx_lt : ∀ s ∈ ([x, 0] : List Nat), s < G.n := fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega
          have hSx_deg2 : ∀ s ∈ ([x, 0] : List Nat), 2 ≤ G.deg s := fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega
          have hdep_v := pinSwitches_dependsOn_switch_of_deg2 hSx_lt hSx_deg2 hv_lt (by simp [hvx, hv0])
          have hpriv : ∀ s ∈ ([x, 0] : List Nat), ¬ G.adj v s → ∀ w, G.adj v w → w ∉ ([x, 0] : List Nat) →
              ∃ (j : Nat) (hj : j < G.edges.length),
                edgeIncident (G.edges[j]'hj) s = true ∧ edgeIncident (G.edges[j]'hj) v = false ∧ edgeIncident (G.edges[j]'hj) w = false := by
            intro s hs hns w _ hwS; simp at hs
            rcases hs with rfl | rfl
            · exact (hns hadj_vx).elim
            · exact exists_edge_inc_not_two_of_deg3 (by omega) (Ne.symm hv0) (fun e => hwS (by simp [e]))
          have hdel := hdel_int v hv1 hv2 hv_lt
          have hphi_del := deleteVertex_phi_ge_of_deg2 hv_lt hdv2
          have hH_n : 1 ≤ (G.deleteVertex v hv_lt).n := by change 1 ≤ G.n - 1; rw [hGn]; unfold roseN at *; omega
          have hlb_v1 : FcLB (restrictFn (pinSwitches (protectedFn G) [x, 0]) v true) (G.phi - 5) := by
            by_cases hadj0 : G.adj v 0
            · have hfilt : ([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) = [] := by simp [hadj_vx, hadj0]
              have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex v hv_lt)) (([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) |>.map (shiftDownVert v))) := by
                rw [hfilt]; simp only [List.map_nil, pinSwitches_nil]
                have := pinSwitches_nonConst_of_deg1 (G := G.deleteVertex v hv_lt) (S := []) (by simp) (by simp) hH_n
                rwa [pinSwitches_nil] at this
              have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex v hv_lt)) (([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) |>.map (shiftDownVert v))) (G.deleteVertex v hv_lt).phi := by
                rw [hfilt]; simp only [List.map_nil, pinSwitches_nil]; exact hdel.1
              have hres := fcLB_restrict_switch_true_pin_unpin hv_lt hSx_nd hSx_lt (by simp [hvx, hv0]) hpriv hnc_d hlb_d
              rw [hfilt] at hres; simp only [List.length_nil, List.length_cons] at hres
              exact fcLB_mono hres (by omega)
            · have hfilt : ([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) = [0] := by simp [hadj_vx, hadj0]
              have hdeg0_del : 1 ≤ (G.deleteVertex v hv_lt).deg (shiftDownVert v 0) := by
                rw [deleteVertex_deg_eq_of_not_adj hv_lt (by omega) hadj0]; omega
              have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex v hv_lt)) (([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) |>.map (shiftDownVert v))) := by
                rw [hfilt]; simp only [List.map_cons, List.map_nil]
                exact pinSwitches_nonConst_of_deg1
                  (fun s hs => by simp at hs; subst hs; exact shiftDownVert_lt hv_lt (by omega) (by omega))
                  (fun s hs => by simp at hs; subst hs; exact hdeg0_del) hH_n
              have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex v hv_lt)) (([x, 0] : List Nat).filter (fun s => !decide (G.adj v s)) |>.map (shiftDownVert v))) ((G.deleteVertex v hv_lt).phi - 1) := by
                rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdel.2
              have hres := fcLB_restrict_switch_true_pin_unpin hv_lt hSx_nd hSx_lt (by simp [hvx, hv0]) hpriv hnc_d hlb_d
              rw [hfilt] at hres; simp only [List.length_cons, List.length_nil] at hres
              have hphi_pos : 1 ≤ (G.deleteVertex v hv_lt).phi := by
                have h2 := two_mul_nu_le_n (G.deleteVertex v hv_lt)
                have he : 1 ≤ (G.deleteVertex v hv_lt).edges.length := by
                  rcases exists_edge_incident_of_deg_pos _ _ hdeg0_del with ⟨j, hj, _⟩; omega
                unfold FinGraph.phi; omega
              exact fcLB_mono hres (by omega)
          have hnc_v1 : NonConst (restrictFn (pinSwitches (protectedFn G) [x, 0]) v true) := by
            refine ⟨fun _ => false, fun _ => true, ?_⟩
            simp only [restrictFn, pinSwitches_eval]
            have hf : protectedFn G (fun y => if y ∈ ([x, 0] : List Nat) then false else update (fun _ => false) v true y) = false := by
              cases hc : protectedFn G (fun y => if y ∈ ([x, 0] : List Nat) then false else update (fun _ => false) v true y)
              · rfl
              · exfalso; rcases (protectedFn_iff G _).mp hc 0 (by omega) with h1 | ⟨k, hk, _, h2⟩
                · simp at h1
                · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at h2; simp [update, show G.n + k ≠ v by omega] at h2
            have ht : protectedFn G (fun y => if y ∈ ([x, 0] : List Nat) then false else update (fun _ => true) v true y) = true := by
              apply (protectedFn_iff G _).mpr; intro z hz
              by_cases hzS : z ∈ ([x, 0] : List Nat)
              · rcases exists_edge_incident_of_deg_pos G z (by have := hSx_deg2 z hzS; omega) with ⟨k, hk, hinc⟩
                right; refine ⟨k, hk, hinc, ?_⟩
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp [update, show G.n + k ≠ v by omega]
              · left; simp [hzS, update]
            rw [hf, ht]; simp
          exact fcLB_mono (pin1_add (a := true) hdep_v hnc_v1 hlb_v1) (by omega)
        right; exact ⟨hnc_0, hnc_1, Or.inl ⟨hlb_0, fcLB_mono hlb_1 (by omega)⟩⟩
      · -- Case B: Leaf switch `x = roseN ms + q` (`q < r`)!
        have hr1 : 1 ≤ r := by omega
        have hall_ev : ∀ m ∈ ms, m % 2 = 0 := by rcases hcase2 with h | ⟨hr0, _⟩; exact h; omega
        let r' := r - 1
        have hreq : r = r' + 1 := by omega
        let q := x - roseN ms
        have hq : q < r' + 1 := by omega
        have hxq : x = (roseGraph ms hm3).n + q := by change x = roseN ms + q; omega
        have hG0 := attachLeavesPinFn_restrict_leafSwitch_true (h := fun _ => true)
          (M := (roseGraph ms hm3).n + (roseGraph ms hm3).edges.length + 2 * (r' + 1))
          (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) [] (by simp) r' q hq
          (Nat.le_refl _) (fun _ _ ⟨_, h⟩ => h rfl)
        rcases hG0 with ⟨φ, hφ⟩
        have hphi_r' : (roseLeavesGraph ms hm3 (r - 1)).phi + 3 = G.phi := by
          have hnu1 := roseLeavesGraph_nu hm3 r; have hnu2 := roseLeavesGraph_nu hm3 (r - 1)
          have hev_ex : ∃ m ∈ ms, m % 2 = 0 := ⟨ms[0]'(by omega), List.getElem_mem _, hall_ev _ (List.getElem_mem _)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hev_ex))] at hnu1 hnu2
          have hn1 := roseLeavesGraph_n ms hm3 r; have hn2 := roseLeavesGraph_n ms hm3 (r - 1)
          have he1 := roseLeavesGraph_edges_length ms hm3 r; have he2 := roseLeavesGraph_edges_length ms hm3 (r - 1)
          have h21 := two_mul_nu_le_n (roseLeavesGraph ms hm3 r)
          have h22 := two_mul_nu_le_n (roseLeavesGraph ms hm3 (r - 1))
          change (roseLeavesGraph ms hm3 (r - 1)).phi + 3 = (roseLeavesGraph ms hm3 r).phi
          unfold FinGraph.phi; rw [hn1, hn2, he1, he2, hnu1, hnu2] at *; omega
        have hlb_r' := (hIH_r hr1).1
        have hnc_r' : NonConst (protectedFn (roseLeavesGraph ms hm3 r')) := by
          have := pinSwitches_nonConst_of_deg1 (G := roseLeavesGraph ms hm3 r') (S := []) (by simp) (by simp)
            (by rw [roseLeavesGraph_n]; unfold roseN; omega)
          rwa [pinSwitches_nil] at this
        have hφ' : ∀ env, restrictFn F x true (fun y => env (φ y)) = protectedFn (roseLeavesGraph ms hm3 r') env := by
          intro env; have h1 := hφ env
          simp only [attachLeavesPinFn0, attachLeavesPinFn, pinSwitches_nil] at h1
          have h2 : attachLeaves (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) (r' + 1) = G := by
            simp only [G, roseLeavesGraph, ← hreq]
          have h3 : attachLeaves (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r' = roseLeavesGraph ms hm3 r' := rfl
          rw [h2, h3, ← pinSwitches_singleton, ← hxq] at h1; exact h1
        left; exact ⟨true, nonConst_of_var_equiv φ hnc_r' hφ', fcLB_mono (fcLB_of_var_equiv φ hlb_r' hφ') (by omega)⟩
    · -- Edge variable `x = G.n + j` (`j < G.edges.length = ms.sum + r`)!
      let j := x - G.n
      have hj : j < G.edges.length := by omega
      have hxj : x = G.n + j := by omega
      by_cases hcyc : j < ms.sum
      · -- Case C: Cycle edge `j < ms.sum`: `G.deleteEdge j` preserves `nu` and is isomorphic to `roseTreeGraph` with `k - 1` petals!
        have hnu_eq : (G.deleteEdge j).nu = G.nu := roseLeavesGraph_case2_edge_preserves_nu hk2 hm3 r hcase2 hj hcyc
        have hphi_del : (G.deleteEdge j).phi + 2 = G.phi := by
          have he := deleteEdge_edges_length G j hj
          have hn : (G.deleteEdge j).n = G.n := rfl
          have h2 := two_mul_nu_le_n (G.deleteEdge j)
          have h2G := two_mul_nu_le_n G
          unfold FinGraph.phi; omega
        rcases roseLeavesGraph_deleteEdge_cycle_iso hm3 r hj hcyc with ⟨i, hi, a, b, hab, iso, hvf0⟩
        have hms'_len : (removeAt ms i).length + 1 = ms.length := removeAt_length ms i hi
        have hT := (roseTree_of_leaves_lb (ms := removeAt ms i) (by omega)
          (fun m hm => hm3 m (mem_removeAt_imp ms i m hm))
          (hIH_k (removeAt ms i) (fun m hm => hm3 m (mem_removeAt_imp ms i m hm)) (by omega) (by omega))
          (twoPathsParentsAt (roseN (removeAt ms i)) 0 a b r)
          (twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl))).2
        have hphi_iso := phi_eq_of_graphIso iso
        rw [← pinSwitches_singleton] at hT
        have hdel_lb : FcLB (pinSwitches (protectedFn (G.deleteEdge j)) [0]) ((G.deleteEdge j).phi - 1) := by
          rw [hphi_iso]
          exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0]) (S2 := [0])
            (fun v hv => by simp at hv; subst hv; rw [roseTreeGraph_n]; unfold roseN; omega)
            (fun w hw => by
              simp only [List.mem_singleton, graphIso_symm]
              constructor
              · rintro rfl; exact hvf0
              · intro hw0; exact graphIso_vfwd_inj iso hw (by change 0 < G.n; omega) (hw0.trans hvf0.symm))
            (fun w hw => by simp at hw; subst hw; change 0 < G.n; omega)
            hT
        have hdel_nc : NonConst (pinSwitches (protectedFn (G.deleteEdge j)) [0]) := by
          have hdeg0_del : 1 ≤ (G.deleteEdge j).deg 0 := by
            have := deleteEdge_deg_ge G j hj 0; omega
          exact pinSwitches_nonConst_of_deg1
            (fun s hs => by simp at hs; subst hs; change 0 < G.n; omega)
            (fun s hs => by simp at hs; subst hs; exact hdeg0_del)
            (by change 1 ≤ G.n; omega)
        left; refine ⟨false, ?_, ?_⟩
        · rw [hxj]; exact nonConst_restrict_edge_false_pin hj hS_lt hdel_nc
        · rw [hxj]; exact fcLB_mono (fcLB_restrict_edge_false_pin hj hS_lt hdel_lb) (by omega)
      · -- Case D: Leaf edge `j = ms.sum + q` (`q < r`)!
        have hr1 : 1 ≤ r := by omega
        have hall_ev : ∀ m ∈ ms, m % 2 = 0 := by rcases hcase2 with h | ⟨hr0, _⟩; exact h; omega
        let r' := r - 1
        have hreq : r = r' + 1 := by omega
        let q := j - ms.sum
        have hq : q < r' + 1 := by omega
        have hxe : x = (roseGraph ms hm3).n + (r' + 1) + (roseGraph ms hm3).edges.length + q := by
          change x = roseN ms + (r' + 1) + (roseEdges ms).length + q
          rw [roseEdges_length hm3]; omega
        let xq := (roseGraph ms hm3).n + q
        rcases attachLeavesPinFn_restrict_leafEdge_false (h := fun _ => true)
          (M := (roseGraph ms hm3).n + (roseGraph ms hm3).edges.length + 2 * (r' + 1))
          (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) [] (by simp) r' q hq
          (Nat.le_refl _) (fun _ _ ⟨_, h⟩ => h rfl) with ⟨φ, hφ⟩
        have hφ' : ∀ env, restrictFn (restrictFn F x false) xq true (fun y => env (φ y)) =
            restrictFn (protectedFn (roseLeavesGraph ms hm3 r')) 0 false env := by
          intro env; have h1 := hφ env
          simp only [attachLeavesPinFn0, attachLeavesPinFn, pinSwitches_nil] at h1
          have h2 : attachLeaves (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) (r' + 1) = G := by
            simp only [G, roseLeavesGraph, ← hreq]
          have h3 : attachLeaves (roseGraph ms hm3) 0 (by change 0 < roseN ms; unfold roseN; omega) r' = roseLeavesGraph ms hm3 r' := rfl
          rw [h2, h3, ← pinSwitches_singleton, ← hxe] at h1; exact h1
        have hphi_r' : (roseLeavesGraph ms hm3 (r - 1)).phi + 3 = G.phi := by
          have hnu1 := roseLeavesGraph_nu hm3 r; have hnu2 := roseLeavesGraph_nu hm3 (r - 1)
          have hev_ex : ∃ m ∈ ms, m % 2 = 0 := ⟨ms[0]'(by omega), List.getElem_mem _, hall_ev _ (List.getElem_mem _)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hev_ex))] at hnu1 hnu2
          have hn1 := roseLeavesGraph_n ms hm3 r; have hn2 := roseLeavesGraph_n ms hm3 (r - 1)
          have he1 := roseLeavesGraph_edges_length ms hm3 r; have he2 := roseLeavesGraph_edges_length ms hm3 (r - 1)
          have h21 := two_mul_nu_le_n (roseLeavesGraph ms hm3 r)
          have h22 := two_mul_nu_le_n (roseLeavesGraph ms hm3 (r - 1))
          change (roseLeavesGraph ms hm3 (r - 1)).phi + 3 = (roseLeavesGraph ms hm3 r).phi
          unfold FinGraph.phi; rw [hn1, hn2, he1, he2, hnu1, hnu2] at *; omega
        have hlb_r' := (hIH_r hr1).2
        have hnc_r' : NonConst (restrictFn (protectedFn (roseLeavesGraph ms hm3 r')) 0 false) := by
          rw [← pinSwitches_singleton]
          exact pinSwitches_nonConst_of_deg1
            (fun s hs => by simp at hs; subst hs; rw [roseLeavesGraph_n]; unfold roseN; omega)
            (fun s hs => by simp at hs; subst hs; rw [roseLeavesGraph_deg_0]; omega)
            (by rw [roseLeavesGraph_n]; unfold roseN; omega)
        -- `restrictFn F x false` depends on `xq` (`G.edges[j] = (0, xq)` is set to `false`, so leaf `xq` has ONLY switch `xq`!)
        have hdep_xq : DependsOn (restrictFn F x false) xq := by
          refine ⟨fun _ => true, ?_⟩
          simp only [restrictFn, F, pinSwitches_eval]
          have hedge_j : G.edges[j]'hj = (0, xq) := by
            simp only [G, roseLeavesGraph, attachLeaves, roseGraph]
            rw [List.getElem_append_right (by rw [roseEdges_length hm3]; omega)]
            simp [roseEdges_length hm3, roseGraph_n, xq, q]
          have hxq_lt : xq < G.n := by change roseN ms + q < G.n; omega
          have hf : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (update (fun _ => true) xq false) x false y) = false := by
            cases hc : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (update (fun _ => true) xq false) x false y)
            · rfl
            · exfalso
              rcases (protectedFn_iff G _).mp hc xq hxq_lt with h1 | ⟨k, hk, hinc, h2⟩
              · simp [show xq ≠ 0 by change roseN ms + q ≠ 0; unfold roseN; omega, update, show xq ≠ x by omega] at h1
              · have hkj : k = j := by
                  have hleaf1 : G.deg xq = 1 := roseLeavesGraph_deg_leaf hm3 r (by omega)
                  rcases deg_eq_one_elim hleaf1 with ⟨j0, _, _, hall0⟩
                  have hinc_j : edgeIncident (G.edges[j]'hj) xq = true := by rw [hedge_j]; simp [edgeIncident]
                  exact (hall0 k hk hinc).trans (hall0 j hj hinc_j).symm
                subst hkj
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at h2
                simp [← hxj, update] at h2
          have ht : protectedFn G (fun y => if y ∈ ([0] : List Nat) then false else update (update (fun _ => true) xq true) x false y) = true := by
            apply (protectedFn_iff G _).mpr; intro v hv
            by_cases hv0 : v = 0
            · subst hv0
              have h01 : (0, 1) ∈ roseEdges ms := by
                rw [mem_roseEdges_iff]
                refine ⟨0, by omega, ?_⟩
                rw [mem_petalEdges_iff (hm3 _ (List.getElem_mem (by omega : 0 < ms.length)))]
                left; rw [roseOffset_zero]
              rcases List.getElem_of_mem h01 with ⟨j0, hj0_r, hget0⟩
              have hj0 : j0 < G.edges.length := by rw [hGe]; rw [roseEdges_length hm3] at hj0_r; omega
              have hinc0 : edgeIncident (G.edges[j0]'hj0) 0 = true := by
                have he0 : G.edges[j0]'hj0 = (roseEdges ms)[j0]'hj0_r := by
                  simp only [G, roseLeavesGraph, attachLeaves, roseGraph]; exact List.getElem_append_left hj0_r
                rw [he0, hget0]; simp [edgeIncident]
              have hj0_ne : G.n + j0 ≠ x := by rw [roseEdges_length hm3] at hj0_r; omega
              right; refine ⟨j0, hj0, hinc0, ?_⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp [update, hj0_ne]
            · left; simp [hv0, update, show v ≠ x by omega]
          rw [hf, ht]; simp
        have hlb_e0 := pin1_add (a := true) hdep_xq (nonConst_of_var_equiv φ hnc_r' hφ') (fcLB_of_var_equiv φ hlb_r' hφ')
        left; exact ⟨false, dependsOn_nonConst hdep_xq, fcLB_mono hlb_e0 (by omega)⟩

/-- **Complete Rose-with-Leaves Theorem (`roseLeavesGraph_both`):**
    By double induction on `(ms.length, r)` (`1 ≤ ms.length`, `∀ m ∈ ms, 3 ≤ m`),
    EVERY `roseLeavesGraph ms hm3 r` satisfies BOTH unpinned (`phi`) and hub-pinned (`phi - 1`) lower bounds! -/
theorem roseLeavesGraph_both :
    ∀ (k : Nat), 1 ≤ k → ∀ (ms : List Nat) (hm3 : ∀ m ∈ ms, 3 ≤ m), ms.length = k →
      ∀ r : Nat,
        FcLB (protectedFn (roseLeavesGraph ms hm3 r)) (roseLeavesGraph ms hm3 r).phi ∧
        FcLB (restrictFn (protectedFn (roseLeavesGraph ms hm3 r)) 0 false) ((roseLeavesGraph ms hm3 r).phi - 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro hk1 ms hm3 hlen r
    induction r using Nat.strongRecOn with
    | ind r ih_r =>
      by_cases hk1_eq : k = 1
      · cases ms with
        | nil => simp at hlen; omega
        | cons m rest =>
          cases rest with
          | nil =>
            have hm : 3 ≤ m := hm3 m (List.mem_cons_self ..)
            exact roseLeavesGraph_single_both hm r
          | cons _ _ => simp at hlen; omega
      · have hk2 : 2 ≤ ms.length := by omega
        let G := roseLeavesGraph ms hm3 r
        have hGn : 1 ≤ G.n := by rw [roseLeavesGraph_n]; unfold roseN; omega
        have hdeg0 : 2 ≤ G.deg 0 := by rw [roseLeavesGraph_deg_0]; omega
        have hpin0 : FcLB (restrictFn (protectedFn G) 0 false) (G.phi - 1) := by
          by_cases hcase1 : (∃ (i : Nat) (hi : i < ms.length), ms[i]'hi % 2 = 1) ∧ (1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0)
          · -- Case 1: Odd petal + matching-drop edge `j < ms.sum` → `PIN_1(e_j = false)`!
            rcases hcase1 with ⟨⟨i, hi, hodd⟩, hcond⟩
            rcases roseLeavesGraph_case1_edge_drop_nu hm3 r hi hodd hcond with ⟨j, hj, hcyc, hnu_drop⟩
            have hnu_drop' : (G.deleteEdge j).nu + 1 = G.nu := hnu_drop
            have hphi_del : (G.deleteEdge j).phi + 1 = G.phi := by
              have he := deleteEdge_edges_length G j hj
              have hn : (G.deleteEdge j).n = G.n := rfl
              have h2 := two_mul_nu_le_n (G.deleteEdge j)
              have h2G := two_mul_nu_le_n G
              unfold FinGraph.phi; omega
            rcases roseLeavesGraph_deleteEdge_cycle_iso hm3 r hj hcyc with ⟨i0, hi0, a, b, hab, iso, hvf0⟩
            have hms'_len : (removeAt ms i0).length + 1 = ms.length := removeAt_length ms i0 hi0
            have hT := (roseTree_of_leaves_lb (ms := removeAt ms i0) (by omega)
              (fun m hm => hm3 m (mem_removeAt_imp ms i0 m hm))
              (ih_k (removeAt ms i0).length (by omega) (by omega) (removeAt ms i0)
                (fun m hm => hm3 m (mem_removeAt_imp ms i0 m hm)) rfl)
              (twoPathsParentsAt (roseN (removeAt ms i0)) 0 a b r)
              (twoPathsParentsAt_valid (Or.inl rfl) (by unfold roseN; omega) (Or.inl rfl))).2
            have hphi_iso := phi_eq_of_graphIso iso
            rw [← pinSwitches_singleton] at hT
            have hdel_lb : FcLB (pinSwitches (protectedFn (G.deleteEdge j)) [0]) ((G.deleteEdge j).phi - 1) := by
              rw [hphi_iso]
              exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0]) (S2 := [0])
                (fun v hv => by simp at hv; subst hv; rw [roseTreeGraph_n]; unfold roseN; omega)
                (fun w hw => by
                  simp only [List.mem_singleton, graphIso_symm]
                  constructor
                  · rintro rfl; exact hvf0
                  · intro hw0; exact graphIso_vfwd_inj iso hw (by change 0 < G.n; omega) (hw0.trans hvf0.symm))
                (fun w hw => by simp at hw; subst hw; change 0 < G.n; omega)
                hT
            have hS_lt : ∀ v ∈ ([0] : List Nat), v < G.n := fun v hv => by simp at hv; subst hv; omega
            have hS_deg3 : ∀ v ∈ ([0] : List Nat), 3 ≤ G.deg v := fun v hv => by
              simp at hv; subst hv; rw [roseLeavesGraph_deg_0]; omega
            have hdep_j := pinSwitches_dependsOn_edge_of_deg3 hS_lt hS_deg3 hj
            have hdeg0_del : 1 ≤ (G.deleteEdge j).deg 0 := by
              have := deleteEdge_deg_ge G j hj 0; rw [roseLeavesGraph_deg_0] at this; omega
            have hdel_nc : NonConst (pinSwitches (protectedFn (G.deleteEdge j)) [0]) :=
              pinSwitches_nonConst_of_deg1
                (fun s hs => by simp at hs; subst hs; change 0 < G.n; omega)
                (fun s hs => by simp at hs; subst hs; exact hdeg0_del) (by change 1 ≤ G.n; omega)
            rw [← pinSwitches_singleton]
            have hres := pin1_add (a := false) hdep_j
              (nonConst_restrict_edge_false_pin hj hS_lt hdel_nc)
              (fcLB_restrict_edge_false_pin hj hS_lt hdel_lb)
            have hphi_pos : 1 ≤ (G.deleteEdge j).phi := by
              have h2 := two_mul_nu_le_n (G.deleteEdge j)
              have he : 1 ≤ (G.deleteEdge j).edges.length := by
                rcases exists_edge_incident_of_deg_pos _ _ hdeg0_del with ⟨e0, he0, _⟩; omega
              unfold FinGraph.phi; omega
            exact fcLB_mono hres (by omega)
          · -- Case 2: All cycles even, OR (`r = 0` and all cycles odd)!
            have hcase2 : (∀ m ∈ ms, m % 2 = 0) ∨ (r = 0 ∧ ∀ m ∈ ms, m % 2 = 1) := by
              by_cases hall_ev : ∀ m ∈ ms, m % 2 = 0
              · exact Or.inl hall_ev
              · right
                have hex_odd : ∃ (i : Nat) (hi : i < ms.length), ms[i]'hi % 2 = 1 := by
                  apply Classical.byContradiction; intro hno
                  apply hall_ev; intro m hm
                  rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
                  have : ¬ (ms[i]'hi % 2 = 1) := fun h => hno ⟨i, hi, h⟩
                  omega
                have hnot_cond : ¬ (1 ≤ r ∨ ∃ m ∈ ms, m % 2 = 0) := fun hc => hcase1 ⟨hex_odd, hc⟩
                refine ⟨by omega, fun m hm => ?_⟩
                have : ¬ (m % 2 = 0) := fun hev => hnot_cond (Or.inr ⟨m, hm, hev⟩)
                omega
            exact roseLeavesGraph_case2_pin0_lb hk2 hm3 r hcase2
              (fun ms' hm3' h1 hlt r' => ih_k ms'.length (by omega) h1 ms' hm3' rfl r')
              (fun hr1 => ih_r (r - 1) (by omega))
        exact ⟨fcLB_unpinned_of_pin0 hGn hdeg0 hpin0, hpin0⟩

/-- **Theorem 9(1) — ALL Protected Roses with Hub Tree (`theorem_9_rose_tree_exact`):** -/
theorem theorem_9_rose_tree_exact {ms : List Nat} (hk : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps) :
    ExactComplexity (protectedFn (roseTreeGraph ms hm3 ps hv)) (roseTreeGraph ms hm3 ps hv).phi := by
  have hlb := (roseTree_of_leaves_lb hk hm3 (roseLeavesGraph_both ms.length hk ms hm3 rfl) ps hv).1
  have hub := protectedFn_monUB (G := roseTreeGraph ms hm3 ps hv) (by rw [roseTreeGraph_n]; unfold roseN; omega)
  exact exactComplexity_of_bounds hlb hub

/-- **Theorem 9(1) — Hub-Pinned Rose with Hub Tree (`theorem_9_rose_tree_pin0_exact`):** -/
theorem theorem_9_rose_tree_pin0_exact {ms : List Nat} (hk : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (ps : List Nat) (hv : ValidTreeParents (roseN ms) ps) :
    ExactComplexity (restrictFn (protectedFn (roseTreeGraph ms hm3 ps hv)) 0 false)
                    ((roseTreeGraph ms hm3 ps hv).phi - 1) := by
  have hlb := (roseTree_of_leaves_lb hk hm3 (roseLeavesGraph_both ms.length hk ms hm3 rfl) ps hv).2
  have hdeg0 : 2 ≤ (roseTreeGraph ms hm3 ps hv).deg 0 := by
    have := roseTreeGraph_deg_0_ge hk hm3 ps hv; omega
  have hub := monUB_restrict_switch_false_of_deg2 (G := roseTreeGraph ms hm3 ps hv) (u := 0)
    (by rw [roseTreeGraph_n]; unfold roseN; omega) (by rw [roseTreeGraph_n]; unfold roseN; omega) hdeg0
  exact exactComplexity_of_bounds hlb hub

/-- **Theorem 9(1) — `RootedTree` Form (`theorem_9_rose_rooted_tree_exact`):** -/
theorem theorem_9_rose_rooted_tree_exact {ms : List Nat} (hk : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m)
    (T : RootedTree) :
    ExactComplexity (protectedFn (roseRootedTreeGraph ms hm3 T)) (roseRootedTreeGraph ms hm3 T).phi :=
  theorem_9_rose_tree_exact hk hm3 _ _

/-- **Theorem 9(1) — Pure Rose (`theorem_9_rose_exact`):** -/
theorem theorem_9_rose_exact {ms : List Nat} (hk : 1 ≤ ms.length) (hm3 : ∀ m ∈ ms, 3 ≤ m) :
    ExactComplexity (protectedFn (roseGraph ms hm3)) (roseGraph ms hm3).phi := by
  have hv : ValidTreeParents (roseN ms) [] := fun _ hi => by simp at hi
  have heq : roseTreeGraph ms hm3 [] hv = roseGraph ms hm3 := by
    apply FinGraph.ext
    · simp [roseTreeGraph, roseGraph]
    · simp [roseTreeGraph, roseGraph]
  rw [← heq]
  exact theorem_9_rose_tree_exact hk hm3 [] hv

/-! ## Section 3: Part 2 — ALL Protected Barbells `C_m - e^* - C_n` (`m, n ≥ 3`) -/

/-- **Barbell-Cut Two-Pin Lemma (`barbellCut_pin2_lb`):**
    For `3 ≤ n`, `rest : List Nat` (`1 ≤ rest.length`), `hv : ValidTreeParents (roseN [n]) (0 :: rest)`,
    and `∀ k, n ≤ rest[k]` (so vertex `n` is joined to cycle `C_n` by bridge `(0, n)` and has a
    nonempty tree `rest` rooted at `n`),
      `FcLB (pinSwitches (protectedFn (roseTreeGraph [n] _ (0 :: rest) hv)) [0, n]) (G.phi - 2)`! -/
theorem barbellCut_pin2_lb {n : Nat} (hn : 3 ≤ n) :
    let hm_n : ∀ k ∈ [n], 3 ≤ k := fun k hk => by simp at hk; subst hk; exact hn
    ∀ (len : Nat), 1 ≤ len → ∀ (rest : List Nat), rest.length = len →
      ∀ (hv : ValidTreeParents (roseN [n]) (0 :: rest)),
        (∀ (k : Nat) (hk : k < rest.length), n ≤ rest[k]'hk) →
        FcLB (pinSwitches (protectedFn (roseTreeGraph [n] hm_n (0 :: rest) hv)) [0, n])
             ((roseTreeGraph [n] hm_n (0 :: rest) hv).phi - 2) := by
  intro hm_n len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro hlen1 rest hlen hv hrest_ge
    let G := roseTreeGraph [n] hm_n (0 :: rest) hv
    have hN : roseN [n] = n := by simp [roseN]; omega
    have hGn : G.n = n + 1 + rest.length := by rw [roseTreeGraph_n, hN]; simp; omega
    have hdisj_true : ∀ M, ∀ x < M, ¬ DependsOn (fun _ : Nat → Bool => true) x :=
      fun _ _ _ ⟨_, h⟩ => h rfl
    by_cases hall_n : ∀ (k : Nat) (hk : k < rest.length), rest[k]'hk = n
    · -- Base case: `rest = List.replicate len n` (leaf star of `len ≥ 1` leaves at bridge vertex `n`)!
      have hrest_eq : rest = List.replicate len n := by
        apply List.ext_getElem (by simp [hlen])
        intro k hk1 hk2; simp only [List.getElem_replicate]; exact hall_n k hk1
      subst hrest_eq
      let T0 := roseGraph [n] hm_n
      have h0_lt : 0 < T0.n := by rw [roseGraph_n, hN]; omega
      let iso := roseTreeGraph_bridge_leaves_iso hn len hm_n hv
      let Gstar := starAttach T0 0 h0_lt len
      have hphi_star : Gstar.phi = T0.phi + 3 * len + 2 := starAttach_phi T0 0 h0_lt hlen1
      have hphi_iso : Gstar.phi = G.phi := phi_eq_of_graphIso iso
      have hT0_lb : FcLB (protectedFn T0) T0.phi := (theorem_9_rose_exact (ms := [n]) (by simp) hm_n).1
      have hT0_nc : NonConst (protectedFn T0) := by
        have := pinSwitches_nonConst_of_deg1 (G := T0) (S := []) (by simp) (by simp) (by omega)
        rwa [pinSwitches_nil] at this
      have hT0_deg0 : 1 ≤ T0.deg 0 := by rw [roseGraph_deg_0 hm_n]; simp
      rcases attachEdgeVertex_Hp_of_mem_S0 (h := fun _ => true) (M := T0.n + T0.edges.length + 2)
        T0 0 h0_lt [0] (by simp) (fun v hv => by simp at hv; subst hv; exact h0_lt) (by simp)
        (Nat.le_refl _) (hdisj_true _) with ⟨φ, hφ⟩
      have hHp_lb : FcLB (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 0 h0_lt)) [0])) T0.n true) T0.phi :=
        fcLB_of_var_equiv φ (fcLB_of_eq hT0_lb (fun env => by simp [conj, pinSwitches_nil])) hφ
      have hHp_nc : NonConst (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 0 h0_lt)) [0])) T0.n true) :=
        nonConst_of_var_equiv φ (by rcases hT0_nc with ⟨e1, e2, hne⟩; exact ⟨e1, e2, by simpa [conj, pinSwitches_nil] using hne⟩) hφ
      have hst := (star_attach_conj_pin_lb (h := fun _ => true)
        (M := T0.n + T0.edges.length + 2 * len + 2) (B_Hp := T0.phi)
        T0 0 h0_lt [0] (fun v hv => by simp at hv; subst hv; exact ⟨h0_lt, hT0_deg0⟩)
        len hlen1 (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩ hHp_lb hHp_nc).2
      have hst' : FcLB (pinSwitches (protectedFn Gstar) [n, 0]) (Gstar.phi - 2) := by
        have hT0n : T0.n = n := by rw [roseGraph_n, hN]
        have h1 : FcLB (restrictFn (pinSwitches (protectedFn Gstar) [0]) n false) (Gstar.phi - 2) := by
          rw [← hT0n]
          exact fcLB_mono (fcLB_of_eq hst (fun env => by simp [Gstar, restrictFn, conj])) (by omega)
        rwa [← pinSwitches_cons_restrict] at h1
      rw [← hphi_iso]
      exact fcLB_pinSwitches_of_graphIso iso (S1 := [n, 0]) (S2 := [0, n])
        (fun v hv => by simp at hv; rw [starAttach_n, roseGraph_n, hN]; rcases hv with rfl | rfl <;> omega)
        (fun w hw => by
          have hvb : iso.vbwd w = w := by simp [iso, roseTreeGraph_bridge_leaves_iso, graphIso_of_vertBij]
          rw [hvb]; simp; exact or_comm)
        (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          change w < G.n; rw [hGn, List.length_replicate]; rcases hw with rfl | hwn <;> omega)
        hst'
    · -- Step case: `∃ k, rest[k] ≠ n` → peel deepest star via `roseTreeGraph_peel_star`!
      have hex_ne_n : ∃ (k : Nat) (hk : k < rest.length), rest[k]'hk ≠ n := by
        apply Classical.byContradiction; intro hno
        exact hall_n (fun k hk => Classical.byContradiction fun hne => hno ⟨k, hk, hne⟩)
      have hex_nz : ∃ (i : Nat) (hi : i < (0 :: rest).length), (0 :: rest)[i]'hi ≠ 0 := by
        rcases hex_ne_n with ⟨k, hk, _⟩
        refine ⟨k + 1, by simp; omega, ?_⟩
        have := hrest_ge k hk; simp; omega
      rcases roseTreeGraph_peel_star hm_n hv hex_nz with
        ⟨ps', hv', p', hp', r, hlt_ps', hr1, iso, hvf0, _, hbridge⟩
      rcases hbridge rest rfl (by intro k hk; rw [hN]; exact hrest_ge k hk)
        (by rcases hex_ne_n with ⟨k, hk, hne⟩; exact ⟨k, hk, by rw [hN]; exact hne⟩) with
        ⟨rest', hps'_eq, hrest'_ge, hp'_ge, hvfn⟩
      rw [hN] at hrest'_ge hp'_ge hvfn
      let T0 := roseTreeGraph [n] hm_n ps' hv'
      let Gstar := starAttach T0 p' hp' r
      have hT0_n : T0.n = n + 1 + rest'.length := by rw [roseTreeGraph_n, hN, hps'_eq]; simp; omega
      have hphi_star : Gstar.phi = T0.phi + 3 * r + 2 := starAttach_phi T0 p' hp' hr1
      have hphi_iso : Gstar.phi = G.phi := phi_eq_of_graphIso iso
      have hT0_deg0 : 2 ≤ T0.deg 0 := by have := roseTreeGraph_deg_0_ge (ms := [n]) (by simp) hm_n ps' hv'; omega
      have hT0_deg_n_1 : 1 ≤ T0.deg n := by
        have hadj : T0.adj 0 n := by
          left; apply List.mem_append_right; rw [List.mem_map]
          refine ⟨0, List.mem_range.mpr (by rw [hps'_eq]; simp), ?_⟩
          simp [hps'_eq, hN]
        rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he⟩
        have hinc : edgeIncident (T0.edges[j]'hj) n = true := by rcases he with h | h <;> simp [edgeIncident, h]
        have hm := (mem_incidentEdgeIdxs_iff T0.edges n j).mpr ⟨hj, hinc⟩
        unfold FinGraph.deg; cases hl : incidentEdgeIdxs T0.edges n with
        | nil => rw [hl] at hm; simp at hm
        | cons _ _ => simp
      have hS0_nd : ([0, n] : List Nat).Nodup := by simp; omega
      have hS0_lt : ∀ v ∈ ([0, n] : List Nat), v < T0.n := fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega
      have hS0_deg1 : ∀ v ∈ ([0, n] : List Nat), v < T0.n ∧ 1 ≤ T0.deg v := fun v hv => by
        simp at hv; rcases hv with rfl | rfl; exact ⟨by omega, by omega⟩; exact ⟨by omega, hT0_deg_n_1⟩
      have hT0_phi_ge2 : 2 ≤ T0.phi := phi_ge_two_of_edges_ge_two (by omega)
        (by change 2 ≤ (roseTreeGraph [n] hm_n ps' hv').edges.length; rw [roseTreeGraph_edges_length [n] hm_n ps' hv']; simp; omega)
      -- Bound `H_p` by splitting on `p' = n` vs `p' > n`!
      have hHp_both : FcLB (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 p' hp')) [0, n])) T0.n true) (T0.phi - 1) ∧
          NonConst (restrictFn (conj (fun _ => true) (pinSwitches (protectedFn (attachEdgeVertex T0 p' hp')) [0, n])) T0.n true) := by
        by_cases hpn : p' = n
        · -- `p' = n ∈ [0, n]`: unpins `n`, leaving `[0]` on `T0`, solved by `theorem_9_rose_tree_pin0_exact`!
          have hpS : p' ∈ ([0, n] : List Nat) := by simp [hpn]
          rcases attachEdgeVertex_Hp_of_mem_S0 (h := fun _ => true) (M := T0.n + T0.edges.length + 2)
            T0 p' hp' [0, n] hS0_nd hS0_lt hpS (Nat.le_refl _) (hdisj_true _) with ⟨φ, hφ⟩
          have her : ([0, n] : List Nat).erase p' = [0] := by simp [hpn, show (0 : Nat) ≠ n by omega]
          have hT0_pin0 := (theorem_9_rose_tree_pin0_exact (ms := [n]) (by simp) hm_n ps' hv').1
          have hlb_er : FcLB (conj (fun _ => true) (pinSwitches (protectedFn T0) (([0, n] : List Nat).erase p'))) (T0.phi - 1) := by
            rw [her, pinSwitches_singleton]; exact fcLB_of_eq hT0_pin0 (fun env => by simp [T0, conj])
          have hnc_er : NonConst (conj (fun _ => true) (pinSwitches (protectedFn T0) (([0, n] : List Nat).erase p'))) := by
            rw [her]
            have h := pinSwitches_nonConst_of_deg1 (G := T0) (S := [0])
              (fun s hs => by simp at hs; subst hs; omega)
              (fun s hs => by simp at hs; subst hs; omega) (by omega)
            rcases h with ⟨e1, e2, hne⟩; exact ⟨e1, e2, by simpa [conj] using hne⟩
          exact ⟨fcLB_of_var_equiv φ hlb_er hφ, nonConst_of_var_equiv φ hnc_er hφ⟩
        · -- `p' > n` (`p' ∉ [0, n]`): `1 ≤ rest'.length`, `rest'[0] = n` gives `2 ≤ T0.deg n`, use IH on `rest'`!
          have hp_gt : n < p' := by omega
          have hrest'_pos : 1 ≤ rest'.length := by have : p' < T0.n := hp'; omega
          have hrest'_lt : rest'.length < len := by
            simp only [hps'_eq, List.length_cons] at hlt_ps'; omega
          have hrest'0 : rest'[0]'(by omega) = n := by
            have h1 := hrest'_ge 0 (by omega)
            have h2 := (hv' 1 (by rw [hps'_eq]; simp; omega)).1
            have h3 : ps'[1]'(by rw [hps'_eq]; simp; omega) = rest'[0]'(by omega) := by simp [hps'_eq]
            rw [hN, h3] at h2; omega
          have hT0_deg_n_2 : 2 ≤ T0.deg n := by
            rw [deg_eq_neighbors_length]
            have hsub : ∀ z ∈ ([0, n + 1] : List Nat), z ∈ T0.neighbors n := fun z hz => by
              rw [mem_neighbors_iff]; simp at hz; rcases hz with rfl | rfl
              · right; apply List.mem_append_right; rw [List.mem_map]
                refine ⟨0, List.mem_range.mpr (by rw [hps'_eq]; simp), ?_⟩
                simp [hps'_eq, hN]
              · left; apply List.mem_append_right; rw [List.mem_map]
                refine ⟨1, List.mem_range.mpr (by rw [hps'_eq]; simp; omega), ?_⟩
                rw [getD_eq_getElem ps' 1 0 (by rw [hps'_eq]; simp; omega)]
                have h3 : ps'[1]'(by rw [hps'_eq]; simp; omega) = n := by simp [hps'_eq, hrest'0]
                rw [h3, hN]
            have hle := nodup_length_le_of_subset (by simp : ([0, n + 1] : List Nat).Nodup) hsub
            simpa using hle
          have hS0_deg2 : ∀ v ∈ ([0, n] : List Nat), v < T0.n ∧ 2 ≤ T0.deg v := fun v hv => by
            simp at hv; rcases hv with rfl | rfl; exact ⟨by omega, hT0_deg0⟩; exact ⟨by omega, hT0_deg_n_2⟩
          have hpNotS : p' ∉ ([0, n] : List Nat) := by simp; omega
          have hv_rest' : ValidTreeParents (roseN [n]) (0 :: rest') := by rw [← hps'_eq]; exact hv'
          have hIH_T0 := ih rest'.length hrest'_lt hrest'_pos rest' rfl hv_rest' hrest'_ge
          have hT0_eq : roseTreeGraph [n] hm_n (0 :: rest') hv_rest' = T0 := by
            apply FinGraph.ext
            · simp [T0, roseTreeGraph, hps'_eq]
            · simp [T0, roseTreeGraph, hps'_eq]
          rw [hT0_eq] at hIH_T0
          have hHp := attachEdgeVertex_Hp_of_not_mem_S0 (h := fun _ => true)
            (M := T0.n + T0.edges.length + 2) (B_T0 := T0.phi - 2)
            T0 p' hp' [0, n] hS0_deg2 hpNotS (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩
            (fcLB_of_eq hIH_T0 (fun env => by simp [conj]))
          exact ⟨fcLB_mono hHp.1 (by omega), hHp.2⟩
      have hst := (star_attach_conj_pin_lb (h := fun _ => true)
        (M := T0.n + T0.edges.length + 2 * r + 2) (B_Hp := T0.phi - 1)
        T0 p' hp' [0, n] hS0_deg1 r hr1 (Nat.le_refl _) (hdisj_true _) ⟨fun _ => true, rfl⟩
        hHp_both.1 hHp_both.2).1
      have hst' : FcLB (pinSwitches (protectedFn Gstar) [0, n]) (Gstar.phi - 2) :=
        fcLB_mono (fcLB_of_eq hst (fun env => by simp [Gstar, conj])) (by omega)
      rw [← hphi_iso]
      exact fcLB_pinSwitches_of_graphIso iso (S1 := [0, n]) (S2 := [0, n])
        (fun v hv => by simp at hv; rw [starAttach_n]; rcases hv with rfl | rfl <;> omega)
        (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (hw0 | hwn)
            · left; rw [hw0]; exact graphIso_vbwd_eq_of_vfwd iso (by rw [starAttach_n]; omega) hvf0
            · right; rw [hwn]; exact graphIso_vbwd_eq_of_vfwd iso (by rw [starAttach_n]; omega) hvfn
          · rintro (h | h)
            · left; have := congrArg iso.vfwd h; rw [iso.v_right w hw, hvf0] at this; exact this
            · right; have := congrArg iso.vfwd h; rw [iso.v_right w hw, hvfn] at this; exact this)
        (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          change w < G.n; rw [hGn]; rcases hw with rfl | hwn <;> omega)
        hst'

/-- Helper: Deleting ANY left cycle edge `j < m` from `barbellGraph m n` (when `m % 2 = 0 ∨ n % 2 = 0`)
    gives `FcLB (restrictFn (pinSwitches (protectedFn G) [0, m]) (G.n + j) false) (G.phi - 4)`! -/
theorem barbell_left_cycle_edge_kill {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (heven : m % 2 = 0 ∨ n % 2 = 0)
    {j : Nat} (hj : j < (barbellGraph m n hm hn).edges.length) (hleft : j < m) :
    let G := barbellGraph m n hm hn
    NonConst (restrictFn (pinSwitches (protectedFn G) [0, m]) (G.n + j) false) ∧
    FcLB (restrictFn (pinSwitches (protectedFn G) [0, m]) (G.n + j) false) (G.phi - 4) := by
  intro G
  have hS_lt : ∀ v ∈ ([0, m] : List Nat), v < G.n := fun v hv => by
    rw [barbellGraph_n]; simp at hv; rcases hv with rfl | rfl <;> omega
  have hnu_eq : (G.deleteEdge j).nu = G.nu := barbellGraph_deleteCycleEdge_nu hm hn heven hj hleft
  have hphi_del : (G.deleteEdge j).phi + 2 = G.phi := by
    have he := deleteEdge_edges_length G j hj
    have hGn : G.n = m + n := barbellGraph_n hm hn
    have hn' : (G.deleteEdge j).n = G.n := rfl
    have h2 := two_mul_nu_le_n (G.deleteEdge j); have h2G := two_mul_nu_le_n G
    unfold FinGraph.phi; omega
  rcases barbellGraph_deleteCycleEdge_iso hm hn hj hleft with ⟨a, b, hab, iso, hvfm, hvf0⟩
  have hphi_iso := phi_eq_of_graphIso iso
  have hcut := barbellCut_pin2_lb hn (a + b) (by omega)
    (twoPathsParentsAt (n + 1) n a b 0) (by rw [twoPathsParentsAt_length]; omega)
    (bridge_twoPaths_valid n a b hn) (bridge_twoPaths_ge_n n a b)
  have hdel_lb : FcLB (pinSwitches (protectedFn (G.deleteEdge j)) [0, m]) ((G.deleteEdge j).phi - 2) := by
    rw [hphi_iso]
    exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0, n]) (S2 := [0, m])
      (fun v hv => by simp at hv; rw [roseTreeGraph_n]; simp [roseN, twoPathsParentsAt_length]; rcases hv with rfl | rfl <;> omega)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, graphIso_symm]
        constructor
        · rintro (rfl | rfl); exact Or.inr hvf0; exact Or.inl hvfm
        · rintro (h | h)
          · right; exact graphIso_vfwd_inj iso hw (by change m < m + n; omega) (h.trans hvfm.symm)
          · left; exact graphIso_vfwd_inj iso hw (by change 0 < m + n; omega) (h.trans hvf0.symm))
      (fun w hw => by simp at hw; change w < m + n; rcases hw with rfl | rfl <;> omega)
      hcut
  have hdel_nc : NonConst (pinSwitches (protectedFn (G.deleteEdge j)) [0, m]) := by
    exact pinSwitches_nonConst_of_deg1
      (fun s hs => by simp at hs; change s < m + n; rcases hs with rfl | rfl <;> omega)
      (fun s hs => by
        simp at hs; have h1 := deleteEdge_deg_ge G j hj s
        rcases hs with rfl | rfl <;> rw [barbellGraph_deg hm hn (by omega)] at h1 <;> simp at h1 <;> omega)
      (by change 1 ≤ m + n; omega)
  exact ⟨nonConst_restrict_edge_false_pin hj hS_lt hdel_nc,
         fcLB_mono (fcLB_restrict_edge_false_pin hj hS_lt hdel_lb) (by omega)⟩

/-- Helper: Deleting ANY non-hub left cycle vertex `w` (`1 ≤ w < m`) from `barbellGraph m n`
    gives BOTH `x_w = true` and `x_w = false` bounds `≥ G.phi - 5`! -/
theorem barbell_left_switch_kill {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {w : Nat} (hw1 : 1 ≤ w) (hwm : w < m) :
    let G := barbellGraph m n hm hn
    let F := pinSwitches (protectedFn G) [0, m]
    NonConst (restrictFn F w false) ∧ NonConst (restrictFn F w true) ∧
    FcLB (restrictFn F w false) (G.phi - 5) ∧ FcLB (restrictFn F w true) (G.phi - 5) := by
  intro G F
  have hGn : G.n = m + n := barbellGraph_n hm hn
  have hS_nd : ([0, m] : List Nat).Nodup := by simp; omega
  have hS_lt : ∀ v ∈ ([0, m] : List Nat), v < G.n := fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega
  have hdeg0 : G.deg 0 = 3 := by rw [barbellGraph_deg hm hn (by omega)]; simp
  have hdegm : G.deg m = 3 := by rw [barbellGraph_deg hm hn (by omega)]; simp
  -- Shared helper for ANY non-hub left vertex `z` (`1 ≤ z < m`):
  have hdel_z : ∀ (z : Nat) (hz1 : 1 ≤ z) (hzm : z < m) (hz : z < G.n),
      FcLB (pinSwitches (protectedFn (G.deleteVertex z hz)) [shiftDownVert z m]) ((G.deleteVertex z hz).phi - 1) ∧
      (¬ G.adj z 0 →
        FcLB (pinSwitches (protectedFn (G.deleteVertex z hz)) [shiftDownVert z 0, shiftDownVert z m]) ((G.deleteVertex z hz).phi - 2)) := by
    intro z hz1 hzm hz
    rcases barbellGraph_deleteVertex_left_iso hm hn hz1 hzm with ⟨a, b, hab, iso, hvfm, hvf0⟩
    have hphi_iso := phi_eq_of_graphIso iso
    have hsdm : shiftDownVert z m < (G.deleteVertex z hz).n := shiftDownVert_lt hz (by omega) (by omega)
    have hsd0 : shiftDownVert z 0 < (G.deleteVertex z hz).n := shiftDownVert_lt hz (by omega) (by omega)
    constructor
    · have h9 := (theorem_9_rose_tree_pin0_exact (ms := [n]) (by simp)
        (fun k hk => by simp at hk; subst hk; exact hn)
        (0 :: twoPathsParentsAt (n + 1) n a b 0) (bridge_twoPaths_valid n a b hn)).1
      rw [← pinSwitches_singleton] at h9
      rw [hphi_iso]
      exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0]) (S2 := [shiftDownVert z m])
        (fun v hv => by simp at hv; subst hv; rw [roseTreeGraph_n]; simp [roseN]; omega)
        (fun u hu => by
          simp only [List.mem_singleton, graphIso_symm]
          constructor
          · rintro rfl; exact hvfm
          · intro h; exact graphIso_vfwd_inj iso hu hsdm (h.trans hvfm.symm))
        (fun u hu => by simp at hu; subst hu; exact hsdm)
        h9
    · intro hnot0
      have hm4 : 4 ≤ m := by
        apply Classical.byContradiction; intro hlt
        have hm3 : m = 3 := by omega
        apply hnot0; rw [barbellGraph_adj_iff hm hn]; left; refine ⟨by omega, by omega, ?_⟩
        by_cases hz1' : z = 1
        · right; rw [hz1', Nat.mod_eq_of_lt (by omega)]
        · left; rw [show z = 2 by omega, show 2 + 1 = m by omega, Nat.mod_self]
      have hcut := barbellCut_pin2_lb hn (a + b) (by omega)
        (twoPathsParentsAt (n + 1) n a b 0) (by rw [twoPathsParentsAt_length]; omega)
        (bridge_twoPaths_valid n a b hn) (bridge_twoPaths_ge_n n a b)
      rw [hphi_iso]
      exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso) (S1 := [0, n]) (S2 := [shiftDownVert z 0, shiftDownVert z m])
        (fun v hv => by simp at hv; rw [roseTreeGraph_n]; simp [roseN, twoPathsParentsAt_length]; rcases hv with rfl | rfl <;> omega)
        (fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, graphIso_symm]
          constructor
          · rintro (rfl | rfl); exact Or.inr hvf0; exact Or.inl hvfm
          · rintro (h | h)
            · right; exact graphIso_vfwd_inj iso hu hsdm (h.trans hvfm.symm)
            · left; exact graphIso_vfwd_inj iso hu hsd0 (h.trans hvf0.symm))
        (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hsd0; exact hsdm)
        hcut
  have hw_lt : w < G.n := by omega
  have hdw2 : G.deg w = 2 := by rw [barbellGraph_deg hm hn (by omega)]; simp [show w ≠ 0 by omega, show w ≠ m by omega]
  have hnot_wm : ¬ G.adj w m := by
    rw [barbellGraph_adj_iff hm hn]; rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  -- 1. Branch `x_w = true`:
  have hnc_1 : NonConst (restrictFn F w true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn, F, pinSwitches_eval]
    have hf : protectedFn G (fun y => if y ∈ ([0, m] : List Nat) then false else update (fun _ => false) w true y) = false := by
      cases hc : protectedFn G (fun y => if y ∈ ([0, m] : List Nat) then false else update (fun _ => false) w true y)
      · rfl
      · exfalso; rcases (protectedFn_iff G _).mp hc 0 (by omega) with h1 | ⟨k, hk, _, h2⟩
        · simp at h1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at h2; simp [update, show G.n + k ≠ w by omega] at h2
    have ht : protectedFn G (fun y => if y ∈ ([0, m] : List Nat) then false else update (fun _ => true) w true y) = true := by
      apply (protectedFn_iff G _).mpr; intro v hv
      by_cases hvS : v ∈ ([0, m] : List Nat)
      · rcases exists_edge_incident_of_deg_pos G v (by simp at hvS; rcases hvS with rfl | rfl <;> omega) with ⟨k, hk, hinc⟩
        right; refine ⟨k, hk, hinc, ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp [update, show G.n + k ≠ w by omega]
      · left; simp [hvS, update]
    rw [hf, ht]; simp
  have hlb_1 : FcLB (restrictFn F w true) (G.phi - 5) := by
    have hdz := hdel_z w hw1 hwm hw_lt
    have hphi_del := deleteVertex_phi_ge_of_deg2 hw_lt hdw2
    have hpriv : ∀ v ∈ ([0, m] : List Nat), ¬ G.adj w v → ∀ z, G.adj w z → z ∉ ([0, m] : List Nat) →
        ∃ (j : Nat) (hj : j < G.edges.length),
          edgeIncident (G.edges[j]'hj) v = true ∧ edgeIncident (G.edges[j]'hj) w = false ∧ edgeIncident (G.edges[j]'hj) z = false := by
      intro v hv _ z _ hzS; simp at hv
      rcases hv with rfl | rfl
      · exact exists_edge_inc_not_two_of_deg3 (by omega) (by omega) (fun e => hzS (by simp [e]))
      · exact exists_edge_inc_not_two_of_deg3 (by omega) (by omega) (fun e => hzS (by simp [e]))
    have hH_n : 1 ≤ (G.deleteVertex w hw_lt).n := by change 1 ≤ G.n - 1; omega
    have hdegm_del : 2 ≤ (G.deleteVertex w hw_lt).deg (shiftDownVert w m) := by
      rw [deleteVertex_deg_eq_of_not_adj hw_lt (by omega) hnot_wm]; omega
    by_cases hadj0 : G.adj w 0
    · have hfilt : ([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) = [m] := by simp [hadj0, hnot_wm]
      have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex w hw_lt)) (([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) |>.map (shiftDownVert w))) := by
        rw [hfilt]; simp only [List.map_cons, List.map_nil]
        exact pinSwitches_nonConst_of_deg1
          (fun s hs => by simp at hs; subst hs; exact shiftDownVert_lt hw_lt (by omega) (by omega))
          (fun s hs => by simp at hs; subst hs; omega) hH_n
      have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex w hw_lt)) (([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) |>.map (shiftDownVert w))) ((G.deleteVertex w hw_lt).phi - 1) := by
        rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdz.1
      have hres := fcLB_restrict_switch_true_pin_unpin hw_lt hS_nd hS_lt (by simp; omega) hpriv hnc_d hlb_d
      rw [hfilt] at hres; simp only [List.length_cons, List.length_nil] at hres
      have hphi_pos : 1 ≤ (G.deleteVertex w hw_lt).phi := by
        have h2 := two_mul_nu_le_n (G.deleteVertex w hw_lt)
        have he : 1 ≤ (G.deleteVertex w hw_lt).edges.length := by
          rcases exists_edge_incident_of_deg_pos _ _ (by omega : 0 < (G.deleteVertex w hw_lt).deg (shiftDownVert w m)) with ⟨j, hj, _⟩; omega
        unfold FinGraph.phi; omega
      exact fcLB_mono hres (by omega)
    · have hfilt : ([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) = [0, m] := by simp [hadj0, hnot_wm]
      have hdeg0_del : 2 ≤ (G.deleteVertex w hw_lt).deg (shiftDownVert w 0) := by
        rw [deleteVertex_deg_eq_of_not_adj hw_lt (by omega) hadj0]; omega
      have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex w hw_lt)) (([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) |>.map (shiftDownVert w))) := by
        rw [hfilt]; simp only [List.map_cons, List.map_nil]
        exact pinSwitches_nonConst_of_deg1
          (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> exact shiftDownVert_lt hw_lt (by omega) (by omega))
          (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega) hH_n
      have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex w hw_lt)) (([0, m] : List Nat).filter (fun v => !decide (G.adj w v)) |>.map (shiftDownVert w))) ((G.deleteVertex w hw_lt).phi - 2) := by
        rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdz.2 hadj0
      have hres := fcLB_restrict_switch_true_pin_unpin hw_lt hS_nd hS_lt (by simp; omega) hpriv hnc_d hlb_d
      rw [hfilt] at hres; simp only [List.length_cons, List.length_nil] at hres
      have hphi_ge2 : 2 ≤ (G.deleteVertex w hw_lt).phi := by
        have he := deleteVertex_edges_length G w hw_lt
        have hGe : G.edges.length = m + n + 1 := barbellGraph_edges_length hm hn
        exact phi_ge_two_of_edges_ge_two hH_n (by omega)
      exact fcLB_mono hres (by omega)
  -- 2. Branch `x_w = false` (`Sw = [w, 0, m]`): pick cycle neighbor `w'` of `w`, `PIN_1(x_{w'} = true)` gives `G.phi - 5`!
  have hnc_0 : NonConst (restrictFn F w false) := by
    dsimp only [F]; rw [← pinSwitches_cons_restrict]
    exact pinSwitches_nonConst_of_deg1
      (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> omega)
      (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> omega) (by omega)
  have hlb_0 : FcLB (restrictFn F w false) (G.phi - 5) := by
    dsimp only [F]; rw [← pinSwitches_cons_restrict]
    let w' := if w + 1 < m then w + 1 else w - 1
    have hw'1 : 1 ≤ w' := by dsimp only [w']; split <;> omega
    have hw'm : w' < m := by dsimp only [w']; split <;> omega
    have hw'_lt : w' < G.n := by omega
    have hw'_ne_w : w' ≠ w := by dsimp only [w']; split <;> omega
    have hdw'2 : G.deg w' = 2 := by rw [barbellGraph_deg hm hn (by omega)]; simp [show w' ≠ 0 by omega, show w' ≠ m by omega]
    have hadj_w'w : G.adj w' w := by
      rw [barbellGraph_adj_iff hm hn]; left; refine ⟨hw'm, hwm, ?_⟩
      dsimp only [w']; by_cases hlt : w + 1 < m
      · simp only [hlt, ite_true]; right; rw [Nat.mod_eq_of_lt hlt]
      · simp only [hlt, ite_false]; left; rw [show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hwm]
    have hnot_w'm : ¬ G.adj w' m := by
      rw [barbellGraph_adj_iff hm hn]; rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have hSw_nd : ([w, 0, m] : List Nat).Nodup := by simp; omega
    have hSw_lt : ∀ s ∈ ([w, 0, m] : List Nat), s < G.n := fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> omega
    have hSw_deg2 : ∀ s ∈ ([w, 0, m] : List Nat), 2 ≤ G.deg s := fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> omega
    have hdep_w' := pinSwitches_dependsOn_switch_of_deg2 hSw_lt hSw_deg2 hw'_lt (by simp [hw'_ne_w, show w' ≠ 0 by omega, show w' ≠ m by omega])
    have hpriv : ∀ s ∈ ([w, 0, m] : List Nat), ¬ G.adj w' s → ∀ z, G.adj w' z → z ∉ ([w, 0, m] : List Nat) →
        ∃ (j : Nat) (hj : j < G.edges.length),
          edgeIncident (G.edges[j]'hj) s = true ∧ edgeIncident (G.edges[j]'hj) w' = false ∧ edgeIncident (G.edges[j]'hj) z = false := by
      intro s hs hns z _ hzS; simp at hs
      rcases hs with rfl | rfl | rfl
      · exact (hns hadj_w'w).elim
      · exact exists_edge_inc_not_two_of_deg3 (by omega) (by omega) (fun e => hzS (by simp [e]))
      · exact exists_edge_inc_not_two_of_deg3 (by omega) (by omega) (fun e => hzS (by simp [e]))
    have hdz := hdel_z w' hw'1 hw'm hw'_lt
    have hphi_del := deleteVertex_phi_ge_of_deg2 hw'_lt hdw'2
    have hH_n : 1 ≤ (G.deleteVertex w' hw'_lt).n := by change 1 ≤ G.n - 1; omega
    have hdegm_del : 2 ≤ (G.deleteVertex w' hw'_lt).deg (shiftDownVert w' m) := by
      rw [deleteVertex_deg_eq_of_not_adj hw'_lt (by omega) hnot_w'm]; omega
    have hlb_w'1 : FcLB (restrictFn (pinSwitches (protectedFn G) [w, 0, m]) w' true) (G.phi - 6) := by
      by_cases hadj0 : G.adj w' 0
      · have hfilt : ([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) = [m] := by simp [hadj_w'w, hadj0, hnot_w'm]
        have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex w' hw'_lt)) (([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) |>.map (shiftDownVert w'))) := by
          rw [hfilt]; simp only [List.map_cons, List.map_nil]
          exact pinSwitches_nonConst_of_deg1
            (fun s hs => by simp at hs; subst hs; exact shiftDownVert_lt hw'_lt (by omega) (by omega))
            (fun s hs => by simp at hs; subst hs; omega) hH_n
        have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex w' hw'_lt)) (([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) |>.map (shiftDownVert w'))) ((G.deleteVertex w' hw'_lt).phi - 1) := by
          rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdz.1
        have hres := fcLB_restrict_switch_true_pin_unpin hw'_lt hSw_nd hSw_lt (by simp [hw'_ne_w, show w' ≠ 0 by omega, show w' ≠ m by omega]) hpriv hnc_d hlb_d
        rw [hfilt] at hres; simp only [List.length_cons, List.length_nil] at hres
        exact fcLB_mono hres (by omega)
      · have hfilt : ([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) = [0, m] := by simp [hadj_w'w, hadj0, hnot_w'm]
        have hdeg0_del : 2 ≤ (G.deleteVertex w' hw'_lt).deg (shiftDownVert w' 0) := by
          rw [deleteVertex_deg_eq_of_not_adj hw'_lt (by omega) hadj0]; omega
        have hnc_d : NonConst (pinSwitches (protectedFn (G.deleteVertex w' hw'_lt)) (([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) |>.map (shiftDownVert w'))) := by
          rw [hfilt]; simp only [List.map_cons, List.map_nil]
          exact pinSwitches_nonConst_of_deg1
            (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> exact shiftDownVert_lt hw'_lt (by omega) (by omega))
            (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega) hH_n
        have hlb_d : FcLB (pinSwitches (protectedFn (G.deleteVertex w' hw'_lt)) (([w, 0, m] : List Nat).filter (fun s => !decide (G.adj w' s)) |>.map (shiftDownVert w'))) ((G.deleteVertex w' hw'_lt).phi - 2) := by
          rw [hfilt]; simp only [List.map_cons, List.map_nil]; exact hdz.2 hadj0
        have hres := fcLB_restrict_switch_true_pin_unpin hw'_lt hSw_nd hSw_lt (by simp [hw'_ne_w, show w' ≠ 0 by omega, show w' ≠ m by omega]) hpriv hnc_d hlb_d
        rw [hfilt] at hres; simp only [List.length_cons, List.length_nil] at hres
        have hphi_ge2 : 2 ≤ (G.deleteVertex w' hw'_lt).phi := by
          have he := deleteVertex_edges_length G w' hw'_lt
          have hGe : G.edges.length = m + n + 1 := barbellGraph_edges_length hm hn
          exact phi_ge_two_of_edges_ge_two hH_n (by omega)
        exact fcLB_mono hres (by omega)
    have hnc_w'1 : NonConst (restrictFn (pinSwitches (protectedFn G) [w, 0, m]) w' true) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn, pinSwitches_eval]
      have hf : protectedFn G (fun y => if y ∈ ([w, 0, m] : List Nat) then false else update (fun _ => false) w' true y) = false := by
        cases hc : protectedFn G (fun y => if y ∈ ([w, 0, m] : List Nat) then false else update (fun _ => false) w' true y)
        · rfl
        · exfalso; rcases (protectedFn_iff G _).mp hc 0 (by omega) with h1 | ⟨k, hk, _, h2⟩
          · simp at h1
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at h2; simp [update, show G.n + k ≠ w' by omega] at h2
      have ht : protectedFn G (fun y => if y ∈ ([w, 0, m] : List Nat) then false else update (fun _ => true) w' true y) = true := by
        apply (protectedFn_iff G _).mpr; intro z hz
        by_cases hzS : z ∈ ([w, 0, m] : List Nat)
        · rcases exists_edge_incident_of_deg_pos G z (by have := hSw_deg2 z hzS; omega) with ⟨k, hk, hinc⟩
          right; refine ⟨k, hk, hinc, ?_⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]; simp [update, show G.n + k ≠ w' by omega]
        · left; simp [hzS, update]
      rw [hf, ht]; simp
    have hG_phi_ge6 : 6 ≤ G.phi := by
      have hGe : G.edges.length = m + n + 1 := barbellGraph_edges_length hm hn
      have h2 := two_mul_nu_le_n G; unfold FinGraph.phi; omega
    exact fcLB_mono (pin1_add (a := true) hdep_w' hnc_w'1 hlb_w'1) (by omega)
  exact ⟨hnc_0, hnc_1, hlb_0, hlb_1⟩

/-- **Even-Barbell Two-Pin Theorem (`barbell_even_pin2_lb`):**
    When `m % 2 = 0` (`3 ≤ m`, `3 ≤ n`), `FcLB (pinSwitches (protectedFn (barbellGraph m n hm hn)) [0, m]) (G.phi - 2)`! -/
theorem barbell_even_pin2_lb {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmev : m % 2 = 0) :
    let G := barbellGraph m n hm hn
    FcLB (pinSwitches (protectedFn G) [0, m]) (G.phi - 2) := by
  intro G
  let F := pinSwitches (protectedFn G) [0, m]
  have hGn : G.n = m + n := barbellGraph_n hm hn
  have hGe : G.edges.length = m + n + 1 := barbellGraph_edges_length hm hn
  have hS_lt : ∀ v ∈ ([0, m] : List Nat), v < G.n := fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega
  have hS_deg3 : ∀ v ∈ ([0, m] : List Nat), 3 ≤ G.deg v := fun v hv => by
    simp at hv; rcases hv with rfl | rfl <;> rw [barbellGraph_deg hm hn (by omega)] <;> simp
  have hdeg1 : ∀ v < G.n, 1 ≤ G.deg v := fun v hv => by
    rw [barbellGraph_deg hm hn (by omega)]; split <;> omega
  have hleaf_hub : ∀ v < G.n, G.deg v = 1 → ∀ u, G.adj u v → u ∈ ([0, m] : List Nat) := fun v hv hdv => by
    rw [barbellGraph_deg hm hn (by omega)] at hdv; split at hdv <;> omega
  let hswap := barbellGraph_swap_iso hm hn
  have hswap_phi : (barbellGraph n m hn hm).phi = G.phi := (phi_eq_of_graphIso hswap).symm
  -- Explicit swap variable map `φ_swap` transporting `pinSwitches (protectedFn G) [0, m]` ↔ `pinSwitches (protectedFn G') [0, n]`!
  let G_sw := barbellGraph n m hn hm
  let iso_sw := graphIso_symm hswap
  let φ_swap : Nat → Nat := fun y =>
    if y < G.n then iso_sw.vbwd y
    else if y < G.n + G.edges.length then G_sw.n + iso_sw.ebwd (y - G.n)
    else y
  have hswap_equiv : ∀ env : Nat → Bool,
      F (fun y => env (φ_swap y)) = pinSwitches (protectedFn G_sw) [0, n] env := by
    intro env
    have hM : G_sw.n + G_sw.edges.length = G.n + G.edges.length := by rw [iso_sw.vn, iso_sw.en]
    have hS_iff : ∀ w < G.n, w ∈ ([0, m] : List Nat) ↔ iso_sw.vbwd w ∈ ([0, n] : List Nat) := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, iso_sw, graphIso_symm, hswap, barbellGraph_swap_iso, graphIso_of_vertBij]
      by_cases hwm : w < m
      · simp only [hwm, ite_true]; constructor
        · rintro (rfl | h); right; simp; omega
        · rintro (h | h); omega; left; omega
      · simp only [hwm, ite_false]; constructor
        · rintro (h | rfl); omega; left; omega
        · rintro (h | h); right; omega; omega
    apply Bool.eq_iff_iff.mpr; simp only [F, pinSwitches_eval]
    rw [protectedFn_iff G, protectedFn_iff G_sw]
    have hge_notS : ∀ y, G.n ≤ y → y ∉ ([0, m] : List Nat) := fun y hy hm' => by have := hS_lt y hm'; omega
    have hge_notS' : ∀ y, G_sw.n ≤ y → y ∉ ([0, n] : List Nat) := fun y hy hm' => by simp at hm'; rw [barbellGraph_n] at hy; rcases hm' with rfl | rfl <;> omega
    constructor
    · intro hall v hv
      have hw : iso_sw.vfwd v < G.n := iso_sw.vfwd_lt v hv
      rcases hall (iso_sw.vfwd v) hw with h1 | ⟨k, hk, hinc, h2⟩
      · left; have hiff := hS_iff (iso_sw.vfwd v) hw; rw [iso_sw.v_left v hv] at hiff
        by_cases hvS : v ∈ ([0, n] : List Nat)
        · simp [hiff.mpr hvS] at h1
        · simp only [hvS, ite_false]
          have hnot : iso_sw.vfwd v ∉ ([0, m] : List Nat) := fun h => hvS (hiff.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at h1
          dsimp only [φ_swap] at h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw), iso_sw.v_left v hv] at h1; exact h1
      · right; refine ⟨iso_sw.ebwd k, iso_sw.ebwd_lt k hk, ?_, ?_⟩
        · have := iso_sw.inc_iff (iso_sw.ebwd k) (iso_sw.ebwd_lt k hk) v hv
          simp only [iso_sw.e_right k hk] at this; rw [this]; exact hinc
        · simp only [hge_notS' (G_sw.n + iso_sw.ebwd k) (by omega), ite_false]
          simp only [hge_notS (G.n + k) (by omega), ite_false, φ_swap, show ¬ (G.n + k < G.n) by omega,
                     show G.n + k < G.n + G.edges.length by omega, ite_false, ite_true, Nat.add_sub_cancel_left] at h2
          exact h2
    · intro hall w hw
      have hv := iso_sw.vbwd_lt w hw
      rcases hall (iso_sw.vbwd w) hv with h1 | ⟨j, hj, hinc, h2⟩
      · left; have hiff := hS_iff w hw
        by_cases hwS : w ∈ ([0, m] : List Nat)
        · simp [hiff.mp hwS] at h1
        · simp only [hwS, ite_false, φ_swap, hw, ite_true]
          simp only [show iso_sw.vbwd w ∉ ([0, n] : List Nat) from fun h => hwS (hiff.mpr h), ite_false] at h1; exact h1
      · right
        have he_lt : iso_sw.efwd j < G.edges.length := iso_sw.efwd_lt j hj
        refine ⟨iso_sw.efwd j, he_lt, ?_, ?_⟩
        · have := iso_sw.inc_iff j hj (iso_sw.vbwd w) hv
          simp only [iso_sw.v_right w hw] at this; rw [← this]; exact hinc
        · simp only [hge_notS (G.n + iso_sw.efwd j) (by omega), ite_false, φ_swap,
                     show ¬ (G.n + iso_sw.efwd j < G.n) by omega,
                     show G.n + iso_sw.efwd j < G.n + G.edges.length by omega,
                     ite_false, ite_true, Nat.add_sub_cancel_left, iso_sw.e_left j hj]
          simp only [hge_notS' (G_sw.n + j) (by omega), ite_false] at h2; exact h2
  apply first_gate_kill_of_bounds (f := F) (N := G.phi - 2)
  · exact ⟨G.n + 0, G.n + 1, by omega,
           pinSwitches_dependsOn_edge_of_deg3 hS_lt hS_deg3 (by omega),
           pinSwitches_dependsOn_edge_of_deg3 hS_lt hS_deg3 (by omega)⟩
  · exact pinSwitches_no_three_cof hS_lt hdeg1 hS_deg3 hleaf_hub
  · intro x hx_dep
    have hx_lt : x < G.n + G.edges.length :=
      Classical.byContradiction fun hge => pinSwitches_not_dependsOn_ge G hS_lt (by omega) hx_dep
    have hx_notS : x ∉ ([0, m] : List Nat) := fun hm' => pinSwitches_not_dependsOn_mem (protectedFn G) hm' hx_dep
    by_cases hx_v : x < G.n
    · -- Non-hub vertex `x ∉ {0, m}`!
      by_cases hxm : x < m
      · -- Left cycle `1 ≤ x < m`:
        have hx1 : 1 ≤ x := by simp at hx_notS; omega
        have hkill := barbell_left_switch_kill hm hn hx1 hxm
        change NonConst (restrictFn F x false) ∧ NonConst (restrictFn F x true) ∧
               FcLB (restrictFn F x false) (G.phi - 5) ∧ FcLB (restrictFn F x true) (G.phi - 5) at hkill
        right; exact ⟨hkill.1, hkill.2.1, Or.inl ⟨fcLB_mono hkill.2.2.1 (by omega), fcLB_mono hkill.2.2.2 (by omega)⟩⟩
      · -- Right cycle `m < x < m + n`: transport via `φ_swap` to `1 ≤ x - m < n` on `barbellGraph n m`!
        let x' := x - m
        have hx'1 : 1 ≤ x' := by simp at hx_notS; omega
        have hx'n : x' < n := by omega
        have hkill := barbell_left_switch_kill hn hm hx'1 hx'n
        have htr : ∀ b : Bool, ∀ env : Nat → Bool,
            restrictFn F x b (fun y => env (φ_swap y)) =
            restrictFn (pinSwitches (protectedFn G_sw) [0, n]) x' b env := by
          intro b env
          have hφ_x : φ_swap x = x' := by simp [φ_swap, hx_v, iso_sw, graphIso_symm, hswap, barbellGraph_swap_iso, graphIso_of_vertBij, hxm, x']
          have hφ_inj : ∀ y, φ_swap y = x' ↔ y = x := fun y => by
            constructor
            · intro hy; dsimp only [φ_swap] at hy
              by_cases h1 : y < G.n
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hy
                have := congrArg iso_sw.vfwd hy; rw [iso_sw.v_right y h1] at this
                have hx_vf : iso_sw.vfwd x' = x := by rw [← hφ_x]; simp [φ_swap, hx_v, iso_sw.v_right x hx_v]
                exact this.trans hx_vf
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hy
                by_cases h2 : y < G.n + G.edges.length
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hy; rw [barbellGraph_n] at hy; omega
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hy; omega
            · rintro rfl; exact hφ_x
          have hupd : update (fun y => env (φ_swap y)) x b = fun y => update env x' b (φ_swap y) := by
            funext y; by_cases hy : y = x
            · subst hy; simp [update, hφ_x]
            · simp [update, hy, show φ_swap y ≠ x' from fun h => hy ((hφ_inj y).mp h)]
          simp only [restrictFn, hupd]
          exact hswap_equiv (update env x' b)
        right; exact ⟨nonConst_of_var_equiv φ_swap hkill.1 (htr false), nonConst_of_var_equiv φ_swap hkill.2.1 (htr true),
          Or.inl ⟨fcLB_mono (fcLB_of_var_equiv φ_swap hkill.2.2.1 (htr false)) (by omega),
                  fcLB_mono (fcLB_of_var_equiv φ_swap hkill.2.2.2 (htr true)) (by omega)⟩⟩
    · -- Edge variable `x = G.n + j` (`j < m + n + 1`):
      let j := x - G.n
      have hj : j < G.edges.length := by omega
      have hxj : x = G.n + j := by omega
      by_cases hj_br : j = m + n
      · -- Bridge `j = m + n`: `barbellGraph_deleteBridge_props` + `t6_disjoint_lemma_4A`!
        rcases barbellGraph_deleteBridge_props hm hn with ⟨_, hHnu, φ_br, hφ_br⟩
        let H := G.deleteEdge (m + n)
        have hG_phi : G.phi = 3 * m + 3 * n - m / 2 - n / 2 + 1 := by
          have hnu := barbellGraph_nu hm hn
          have hnot : ¬ (m % 2 = 1 ∧ n % 2 = 1) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), Nat.add_zero] at hnu
          unfold FinGraph.phi; rw [hGn, hGe, hnu]; omega
        -- Bound `h := shiftFn (2 * m) (restrictFn (protectedFn (cycleGraph n)) 0 false)`!
        let hR := shiftFn (2 * m) (restrictFn (protectedFn (cycleGraph n)) 0 false)
        have hhR_disj : ∀ z < 4 * (m / 2), ¬ DependsOn hR z := fun z hz =>
          shiftFn_not_dependsOn_lt (2 * m) _ (by omega)
        have hhR_nc : NonConst hR := by
          have h0 : NonConst (restrictFn (protectedFn (cycleGraph n)) 0 false) := by
            rw [← pinSwitches_singleton]
            exact pinSwitches_nonConst_of_deg1
              (fun s hs => by simp at hs; subst hs; rw [cycleGraph_n]; omega)
              (fun s hs => by simp at hs; subst hs; rw [cycleGraph_deg hn (by omega)]; omega)
              (by rw [cycleGraph_n]; omega)
          exact shiftFn_nonConst h0
        have hB_n : FcLB hR (3 * n - n / 2 - 2) := by
          have hcn_lb : FcLB (restrictFn (protectedFn (cycleGraph n)) 0 false) (3 * n - n / 2 - 2) := by
            by_cases hnev : n % 2 = 0
            · have hn2 : n = 2 * (n / 2) := by omega
              have h4A := lemma_4A_even_cycle_pin (k := n / 2) (by omega)
              rw [← hn2] at h4A; exact fcLB_mono h4A (by omega)
            · have hn2 : n = 2 * (n / 2) + 1 := by omega
              have hodd := t6_cycleGraph_odd_pin0_lb (n / 2) (by omega)
              rw [← hn2] at hodd; exact fcLB_mono hodd (by omega)
          exact shiftFn_fcLB hcn_lb
        have h4A_conj := t6_disjoint_lemma_4A (k := m / 2) (M := 4 * (m / 2))
          (beta_h := (3 * n - n / 2 - 2) + 1) (by omega) (Nat.le_refl _) hhR_disj
          (Or.inr ⟨3 * n - n / 2 - 2, hhR_nc, hB_n, rfl⟩)
        have hm2 : 2 * (m / 2) = m := by omega
        rw [hm2] at h4A_conj
        have hH_lb : FcLB (pinSwitches (protectedFn H) [0, m]) (G.phi - 4) :=
          fcLB_mono (fcLB_of_var_equiv φ_br h4A_conj hφ_br) (by omega)
        have hH_nc : NonConst (pinSwitches (protectedFn H) [0, m]) := by
          have hnc_conj : NonConst (conj hR (restrictFn (protectedFn (cycleGraph m)) 0 false)) := by
            refine ⟨fun _ => false, fun _ => true, ?_⟩
            simp only [conj, hR, shiftFn, restrictFn]
            have hf : protectedFn (cycleGraph m) (update (fun _ => false) 0 false) = false := by
              cases hc : protectedFn (cycleGraph m) (update (fun _ => false) 0 false)
              · rfl
              · exfalso; rcases (protectedFn_iff _ _).mp hc 0 (by rw [cycleGraph_n]; omega) with h1 | ⟨_, _, _, h2⟩
                · simp [update] at h1
                · simp [update] at h2
            have ht1 : protectedFn (cycleGraph n) (update (fun _ => true) 0 false) = true := by
              apply (protectedFn_iff _ _).mpr; intro v hv
              by_cases hv0 : v = 0
              · subst hv0; rcases exists_edge_incident_of_deg_pos (cycleGraph n) 0 (by rw [cycleGraph_deg hn (by omega)]; omega) with ⟨k, hk, hinc⟩
                right; exact ⟨k, hk, hinc, by dsimp only [update]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [cycleGraph_n]; omega))]⟩
              · left; simp [update, hv0]
            have ht2 : protectedFn (cycleGraph m) (update (fun _ => true) 0 false) = true := by
              apply (protectedFn_iff _ _).mpr; intro v hv
              by_cases hv0 : v = 0
              · subst hv0; rcases exists_edge_incident_of_deg_pos (cycleGraph m) 0 (by rw [cycleGraph_deg hm (by omega)]; omega) with ⟨k, hk, hinc⟩
                right; exact ⟨k, hk, hinc, by dsimp only [update]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [cycleGraph_n]; omega))]⟩
              · left; simp [update, hv0]
            rw [hf, ht1, ht2]; simp
          exact nonConst_of_var_equiv φ_br hnc_conj hφ_br
        left; refine ⟨false, ?_, ?_⟩
        · rw [hxj, hj_br]; exact nonConst_restrict_edge_false_pin (by omega) hS_lt hH_nc
        · rw [hxj, hj_br]; exact fcLB_mono (fcLB_restrict_edge_false_pin (by omega) hS_lt hH_lb) (by omega)
      · by_cases hleft : j < m
        · -- Left cycle edge `j < m`:
          have hkill := barbell_left_cycle_edge_kill hm hn (Or.inl hmev) hj hleft
          change NonConst (restrictFn F (G.n + j) false) ∧ FcLB (restrictFn F (G.n + j) false) (G.phi - 4) at hkill
          left; rw [hxj]; exact ⟨false, hkill.1, fcLB_mono hkill.2 (by omega)⟩
        · -- Right cycle edge `m ≤ j < m + n`: swap via `barbellGraph_swap_iso` to left cycle edge `j - m < n` on `barbellGraph n m`!
          let G' := barbellGraph n m hn hm
          let j' := j - m
          have hj' : j' < G'.edges.length := by rw [barbellGraph_edges_length hn hm]; omega
          -- Show `G.deleteEdge j ≅ G'.deleteEdge j'` via `hswap` (matching edges `(m + j', m + (j'+1)%n) ↦ (j', (j'+1)%n)`):
          let hdel_iso : GraphIso (G.deleteEdge j) (G'.deleteEdge j') := by
            have hedge_G : G.edges[j]'hj = (m + j', m + (j' + 1) % n) := by
              simp only [G, barbellGraph]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp [j']
            have hedge_G' : G'.edges[j']'hj' = (j', (j' + 1) % n) := by
              simp only [G', barbellGraph]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
              simp
            exact graphIso_of_vertBij (by change m + n = n + m; omega) hswap.vfwd hswap.vbwd
              (fun v hv => hswap.vfwd_lt v hv) (fun w hw => hswap.vbwd_lt w hw)
              (fun v hv => hswap.v_left v hv) (fun w hw => hswap.v_right w hw)
              (fun u v hu hv => by
                rw [deleteEdge_adj_iff hj, deleteEdge_adj_iff hj', hedge_G, hedge_G', graphIso_adj_iff hswap hu hv]
                have hvf_R : ∀ t < n, hswap.vfwd (m + t) = t := fun t _ => by
                  simp [hswap, barbellGraph_swap_iso, graphIso_of_vertBij, show ¬ (m + t < m) by omega]
                have hvinj : ∀ a b, a < m + n → b < m + n → hswap.vfwd a = hswap.vfwd b → a = b := fun a b ha hb e => by
                  have := congrArg hswap.vbwd e; rw [hswap.v_left a ha, hswap.v_left b hb] at this; exact this
                have hlt_mod := Nat.mod_lt (j' + 1) (by omega : 0 < n)
                have hne_iff : ∀ a b, a < m + n → b < m + n →
                    ((m + j', m + (j' + 1) % n) ≠ (a, b) ↔ (j', (j' + 1) % n) ≠ (hswap.vfwd a, hswap.vfwd b)) := fun a b ha hb => by
                  constructor <;> intro hne he <;> apply hne
                  · exact Prod.ext (hvinj _ a (by omega) ha ((hvf_R j' (by omega)).trans (congrArg Prod.fst he)))
                                   (hvinj _ b (by omega) hb ((hvf_R _ hlt_mod).trans (congrArg Prod.snd he)))
                  · exact Prod.ext ((hvf_R j' (by omega)).symm.trans (congrArg hswap.vfwd (congrArg Prod.fst he)))
                                   ((hvf_R _ hlt_mod).symm.trans (congrArg hswap.vfwd (congrArg Prod.snd he)))
                rw [hne_iff u v hu hv, hne_iff v u hv hu])
          have hdel_G'_lb : FcLB (pinSwitches (protectedFn (G'.deleteEdge j')) [0, n]) (G.phi - 4) := by
            have hnu_eq' : (G'.deleteEdge j').nu = G'.nu := barbellGraph_deleteCycleEdge_nu hn hm (Or.inr hmev) hj' (by omega : j' < n)
            have hphi_del' : (G'.deleteEdge j').phi + 2 = G'.phi := by
              have he := deleteEdge_edges_length G' j' hj'
              have hGn' : G'.n = n + m := barbellGraph_n hn hm
              have hn' : (G'.deleteEdge j').n = G'.n := rfl
              have h2 := two_mul_nu_le_n (G'.deleteEdge j'); have h2G := two_mul_nu_le_n G'
              unfold FinGraph.phi; omega
            have hG'_phi : G'.phi = G.phi := hswap_phi
            rcases barbellGraph_deleteCycleEdge_iso hn hm hj' (by omega : j' < n) with ⟨a, b, hab, iso', hvfn', hvf0'⟩
            have hcut := barbellCut_pin2_lb hm (a + b) (by omega)
              (twoPathsParentsAt (m + 1) m a b 0) (by rw [twoPathsParentsAt_length]; omega)
              (bridge_twoPaths_valid m a b hm) (bridge_twoPaths_ge_n m a b)
            have hlb' : FcLB (pinSwitches (protectedFn (G'.deleteEdge j')) [0, n]) ((G'.deleteEdge j').phi - 2) := by
              rw [phi_eq_of_graphIso iso']
              exact fcLB_pinSwitches_of_graphIso (graphIso_symm iso') (S1 := [0, m]) (S2 := [0, n])
                (fun v hv => by simp at hv; rw [roseTreeGraph_n]; simp [roseN, twoPathsParentsAt_length]; rcases hv with rfl | rfl <;> omega)
                (fun w hw => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, graphIso_symm]
                  constructor
                  · rintro (rfl | rfl); exact Or.inr hvf0'; exact Or.inl hvfn'
                  · rintro (h | h)
                    · right; exact graphIso_vfwd_inj iso' hw (by change n < n + m; omega) (h.trans hvfn'.symm)
                    · left; exact graphIso_vfwd_inj iso' hw (by change 0 < n + m; omega) (h.trans hvf0'.symm))
                (fun w hw => by simp at hw; change w < n + m; rcases hw with rfl | rfl <;> omega)
                hcut
            exact fcLB_mono hlb' (by omega)
          have hdel_G_lb : FcLB (pinSwitches (protectedFn (G.deleteEdge j)) [0, m]) (G.phi - 4) :=
            fcLB_pinSwitches_of_graphIso (graphIso_symm hdel_iso) (S1 := [0, n]) (S2 := [0, m])
              (fun v hv => by simp at hv; change v < n + m; rcases hv with rfl | rfl <;> omega)
              (fun w hw => by
                change w < m + n at hw
                simp only [List.mem_cons, List.not_mem_nil, or_false, graphIso_symm, hdel_iso, graphIso_of_vertBij, hswap, barbellGraph_swap_iso]
                by_cases hwm : w < m
                · simp only [hwm, ite_true]; constructor
                  · rintro (rfl | h); right; simp; omega
                  · rintro (h | h); omega; left; omega
                · simp only [hwm, ite_false]; constructor
                  · rintro (h | rfl); omega; left; omega
                  · rintro (h | h); right; omega; omega)
              (fun w hw => by simp at hw; change w < m + n; rcases hw with rfl | rfl <;> omega)
              hdel_G'_lb
          have hdel_G_nc : NonConst (pinSwitches (protectedFn (G.deleteEdge j)) [0, m]) :=
            pinSwitches_nonConst_of_deg1
              (fun s hs => by simp at hs; change s < m + n; rcases hs with rfl | rfl <;> omega)
              (fun s hs => by
                simp at hs; have h1 := deleteEdge_deg_ge G j hj s
                rcases hs with rfl | rfl <;> rw [barbellGraph_deg hm hn (by omega)] at h1 <;> simp at h1 <;> omega)
              (by change 1 ≤ m + n; omega)
          left; refine ⟨false, ?_, ?_⟩
          · rw [hxj]; exact nonConst_restrict_edge_false_pin hj hS_lt hdel_G_nc
          · rw [hxj]; exact fcLB_mono (fcLB_restrict_edge_false_pin hj hS_lt hdel_G_lb) (by omega)

/-- **Theorem 9(2) — ALL Protected Barbells `C_m - e^* - C_n` (`m, n ≥ 3`, `theorem_9_barbell_exact`):** -/
theorem theorem_9_barbell_exact {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ExactComplexity (protectedFn (barbellGraph m n hm hn)) (barbellGraph m n hm hn).phi := by
  let G := barbellGraph m n hm hn
  have hGn : G.n = m + n := barbellGraph_n hm hn
  have hGe : G.edges.length = m + n + 1 := barbellGraph_edges_length hm hn
  have hub := protectedFn_monUB (G := G) (by omega)
  apply exactComplexity_of_bounds _ hub
  by_cases hoo : m % 2 = 1 ∧ n % 2 = 1
  · -- Odd-Odd: deleting the bridge `e^* = m + n` drops `nu` by 1, so `H.phi = G.phi - 1` (`H = C_m ⊔ C_n` pseudoforest)!
    rcases barbellGraph_deleteBridge_props hm hn with ⟨hH_pseudo, hH_nu, _⟩
    let H := G.deleteEdge (m + n)
    have hH_nu' : H.nu = m / 2 + n / 2 := hH_nu
    have hG_nu : G.nu = m / 2 + n / 2 + 1 := by
      have := barbellGraph_nu hm hn; rw [ite_eq_left_of_eq_true _ _ (eq_true hoo)] at this; exact this
    have hH_phi : H.phi + 1 = G.phi := by
      have he : H.edges.length + 1 = G.edges.length := deleteEdge_edges_length G (m + n) (by omega)
      have hHn : H.n = G.n := rfl
      have h2H := two_mul_nu_le_n H; have h2G := two_mul_nu_le_n G
      unfold FinGraph.phi; omega
    have hH_lb := (theorem_8_pseudoforest_exact (G := H) (by change 1 ≤ m + n; omega) hH_pseudo).1
    have hH_nc : NonConst (protectedFn H) := by
      have := pinSwitches_nonConst_of_deg1 (G := H) (S := []) (by simp) (by simp) (by change 1 ≤ m + n; omega)
      rwa [pinSwitches_nil] at this
    have hdep := protectedFn_dependsOn_edge (G := G) (j := m + n) (by omega)
    have hlb_res : FcLB (restrictFn (protectedFn G) (G.n + (m + n)) false) H.phi := by
      have h := fcLB_restrict_edge_false_pin (G := G) (j := m + n) (S := []) (by omega) (by simp) (by rwa [pinSwitches_nil])
      rwa [pinSwitches_nil] at h
    have hnc_res : NonConst (restrictFn (protectedFn G) (G.n + (m + n)) false) := by
      have h := nonConst_restrict_edge_false_pin (G := G) (j := m + n) (S := []) (by omega) (by simp) (by rwa [pinSwitches_nil])
      rwa [pinSwitches_nil] at h
    exact fcLB_mono (pin1_add (a := false) hdep hnc_res hlb_res) (by omega)
  · -- Even-Even or Even-Odd: WLOG `m % 2 = 0` (swap if `n % 2 = 0`)!
    have hlift : ∀ {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b), a % 2 = 0 →
        FcLB (protectedFn (barbellGraph a b ha hb)) (barbellGraph a b ha hb).phi := by
      intro a b ha hb haev
      let B := barbellGraph a b ha hb
      have hBn : B.n = a + b := barbellGraph_n ha hb
      have hBe : B.edges.length = a + b + 1 := barbellGraph_edges_length ha hb
      have hB_phi : 2 ≤ B.phi := phi_ge_two_of_edges_ge_two (by omega) (by omega)
      have hpin2 : FcLB (pinSwitches (protectedFn B) [0, a]) (B.phi - 2) := barbell_even_pin2_lb ha hb haev
      have hdeg0 : 2 ≤ B.deg 0 := by rw [barbellGraph_deg ha hb (by omega)]; simp
      have hdega : 2 ≤ B.deg a := by rw [barbellGraph_deg ha hb (by omega)]; simp
      have hdep0 : DependsOn (pinSwitches (protectedFn B) [a]) 0 :=
        pinSwitches_dependsOn_switch_of_deg2 (fun s hs => by simp at hs; subst hs; omega)
          (fun s hs => by simp at hs; subst hs; exact hdega) (by omega) (by simp; omega)
      have hnc2 : NonConst (pinSwitches (protectedFn B) [0, a]) :=
        pinSwitches_nonConst_of_deg1 (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega)
          (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> omega) (by omega)
      rw [pinSwitches_cons_restrict] at hpin2 hnc2
      have hpin1 : FcLB (pinSwitches (protectedFn B) [a]) (B.phi - 1) :=
        fcLB_mono (pin1_add (a := false) hdep0 hnc2 hpin2) (by omega)
      have hdepa : DependsOn (protectedFn B) a := by
        have := pinSwitches_dependsOn_switch_of_deg2 (G := B) (S := []) (by simp) (by simp) (by omega : a < B.n) (by simp)
        rwa [pinSwitches_nil] at this
      have hnc1 : NonConst (pinSwitches (protectedFn B) [a]) :=
        pinSwitches_nonConst_of_deg1 (fun s hs => by simp at hs; subst hs; omega)
          (fun s hs => by simp at hs; subst hs; omega) (by omega)
      rw [pinSwitches_singleton] at hpin1 hnc1
      change FcLB (protectedFn B) B.phi
      exact fcLB_mono (pin1_add (a := false) hdepa hnc1 hpin1) (by omega)
    by_cases hmev : m % 2 = 0
    · exact hlift hm hn hmev
    · have hnev : n % 2 = 0 := by omega
      have hsw := barbellGraph_swap_iso hm hn
      rw [phi_eq_of_graphIso hsw]
      exact fcLB_of_graphIso (graphIso_symm hsw) (hlift hn hm hnev)

end FcKernel
