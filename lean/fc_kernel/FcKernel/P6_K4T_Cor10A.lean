import FcKernel.PriorCerts
import FcKernel.Theorem3
import FcKernel.Theorem4
import FcKernel.Theorem10
import FcKernel.Certs.P6A_K4_4w0_x0
import FcKernel.Certs.P6A_K4_5w0_x0

namespace FcKernel.P6_K4T_Cor10A

open FcKernel FcKernel.P4 FcKernel.Certs FcKernel.Landmarks FcKernel.PriorCerts

/-!
# Phase 6A Deliverable 1: Full Corollary 10A — Exact Complexity of ALL `K_4 · T` in Pure Lean 4

100% pure Lean 4.36.0 trusted-kernel verification (`Init`/`Std` only, standard Lean
foundations only, pure proof terms without kernel bypasses):

1. Replays `K4_4w0_x0.cert` (35,613 original steps → 319 compressed steps via `cnf_relabel`)
   and `K4_5w0_x0.cert` (136,204 original steps → 392 compressed steps via `cnf_relabel`),
   bridging them directly to:
   - `B_K4_4w0_x0_ge_24 : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 _ 4)) 0 false) 24`
   - `B_K4_5w0_x0_ge_27 : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 _ 5)) 0 false) 27`
2. Lifts `r = 1, 2, 3` (from `PriorCerts`), `r = 4`, and `r = 5` via `pin1_add` on switch `x_0 = 0`,
   proves `K_4 - 0 ≅ K_3` exact via `theorem_3_delta_le_2`, and invokes `theorem_10_multi_leaf_stability`
   (`d = 3`, `4d - 7 = 5`) to settle ALL `r : Nat`:
   - `K4_attachLeaves_exact_all_r`: `ExactComplexity (protectedFn (attachLeaves graph_K4 0 _ r)) Φ`
   - `K4_attachLeaves_exact_formula`: `ExactComplexity (protectedFn (attachLeaves graph_K4 0 _ r)) (13 + 3 * r)`
3. Generalizes deepest-star peeling (`theorem_1_star_attach_exact`) to arbitrary base graph `G0` +
   arbitrary rooted tree `T` (`attachTreeGraph` / `attachRootedTreeGraph`) and proves **Corollary 10A**:
   - `corollary_10A_K4_tree_exact`: for EVERY finite rooted tree `T : RootedTree`,
     `B(f_{(K_4 · T)^+}) = C(f_{(K_4 · T)^+}) = B_mon(f_{(K_4 · T)^+}) = Φ(K_4 · T)`!
   - `corollary_10A_K4_tree_any_vertex_exact`: same for attaching `T` to ANY vertex `u < 4` of `K_4`!
-/

/-! ## Section 1: Pure-Kernel Bridges for `K4_4w0_x0`, `K4_5w0_x0`, and `K_4 - 0 = K_3` -/

/-- `K_4 + 4` leaves attached at hub `0`, restricted at `x_0 = 0`: `B ≥ 24 = Φ - 1` (35,613 steps). -/
theorem B_K4_4w0_x0_ge_24 :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 4)) 0 false) 24 :=
  fcLB_restrict_protected_of_cnf
    [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] rfl rfl rfl cert_P6A_K4_4w0_x0

/-- `K_4 + 5` leaves attached at hub `0`, restricted at `x_0 = 0`: `B ≥ 27 = Φ - 1` (136,204 steps). -/
theorem B_K4_5w0_x0_ge_27 :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 5)) 0 false) 27 :=
  fcLB_restrict_protected_of_cnf
    [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] rfl rfl rfl cert_P6A_K4_5w0_x0

/-- `K_4 - 0` is `K_3`, whose maximum degree is `2`; hence `FcLB` meets `Φ(K_4 - 0)` by Theorem 3. -/
theorem K4_deleteVertex_0_fcLB :
    FcLB (protectedFn (graph_K4.deleteVertex 0 (by decide)))
         (graph_K4.deleteVertex 0 (by decide)).phi := by
  have hdeg : ∀ v < (graph_K4.deleteVertex 0 (by decide)).n,
      (graph_K4.deleteVertex 0 (by decide)).deg v ≤ 2 := by
    intro v hv
    match v with
    | 0 => exact le_of_ble (rfl : Nat.ble ((graph_K4.deleteVertex 0 (by decide)).deg 0) 2 = true)
    | 1 => exact le_of_ble (rfl : Nat.ble ((graph_K4.deleteVertex 0 (by decide)).deg 1) 2 = true)
    | 2 => exact le_of_ble (rfl : Nat.ble ((graph_K4.deleteVertex 0 (by decide)).deg 2) 2 = true)
    | _ + 3 =>
      have hn3 : (graph_K4.deleteVertex 0 (by decide)).n = 3 := rfl
      omega
  exact (theorem_3_delta_le_2 (graph_K4.deleteVertex 0 (by decide)) (by decide) hdeg).1

/-- Exact matching number `ν(K_4 - 0) = 1` (`K_3`). -/
theorem K4_deleteVertex_0_nu : (graph_K4.deleteVertex 0 (by decide)).nu = 1 := by
  have hle : 2 * (graph_K4.deleteVertex 0 (by decide)).nu ≤ 3 :=
    two_mul_nu_le_n (graph_K4.deleteVertex 0 (by decide))
  have hge : 1 ≤ (graph_K4.deleteVertex 0 (by decide)).nu :=
    matching_le_nu (G := graph_K4.deleteVertex 0 (by decide)) (M := [0]) (isMatching_of_check rfl)
  omega

/-- Exact potential `Φ(K_4 - 0) = 7` (`K_3`). -/
theorem K4_deleteVertex_0_phi : (graph_K4.deleteVertex 0 (by decide)).phi = 7 := by
  unfold FinGraph.phi
  rw [K4_deleteVertex_0_nu]
  rfl

/-- Exact matching number `ν(K_4) = 2`. -/
theorem K4_nu : graph_K4.nu = 2 := by
  have hle : 2 * graph_K4.nu ≤ 4 := two_mul_nu_le_n graph_K4
  have hge : 2 ≤ graph_K4.nu :=
    matching_le_nu (G := graph_K4) (M := [0, 5]) (isMatching_of_check rfl)
  omega

/-- Exact potential `Φ(K_4) = 13`. -/
theorem K4_phi : graph_K4.phi = 13 := by
  unfold FinGraph.phi
  rw [K4_nu]
  rfl

/-- `attachLeaves graph_K4 0 _ 0 = graph_K4`. -/
theorem K4_attachLeaves_zero : attachLeaves graph_K4 0 (by decide) 0 = graph_K4 := by
  apply FinGraph.ext
  · rfl
  · simp [attachLeaves]

/-- Closed-form potential formula `Φ(K_4 + r w_0) = 13 + 3r` for EVERY `r : Nat`. -/
theorem K4_attachLeaves_phi (r : Nat) :
    (attachLeaves graph_K4 0 (by decide) r).phi = 13 + 3 * r := by
  cases r with
  | zero =>
    rw [K4_attachLeaves_zero, K4_phi]
  | succ r' =>
    rw [attachLeaves_phi_of_deg graph_K4 0 (by decide) (by decide) (by omega), K4_deleteVertex_0_phi]
    have hdeg0 : graph_K4.deg 0 = 3 := rfl
    rw [hdeg0]
    omega

/-- Lift any `x_0 = 0` pin lower bound on `K_4 + r w_0` (`r ≥ 1`) to the unpinned lower bound via `pin1_add`. -/
theorem K4_attachLeaves_lift_of_pin0 {r : Nat} (hr : 1 ≤ r)
    (hpin : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) r)) 0 false)
                 ((attachLeaves graph_K4 0 (by decide) r).phi - 1)) :
    FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) r))
         (attachLeaves graph_K4 0 (by decide) r).phi := by
  have hphi := K4_attachLeaves_phi r
  have hdep : DependsOn (protectedFn (attachLeaves graph_K4 0 (by decide) r)) 0 :=
    protectedFn_dependsOn_switch (by rw [attachLeaves_n]; have : graph_K4.n = 4 := rfl; omega)
  have hnc : NonConst (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) r)) 0 false) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simp only [restrictFn]
    have hf : protectedFn (attachLeaves graph_K4 0 (by decide) r) (update (fun _ => false) 0 false) = false := by
      cases hc : protectedFn (attachLeaves graph_K4 0 (by decide) r) (update (fun _ => false) 0 false)
      · rfl
      · exfalso
        rcases ((protectedFn_attachLeaves_iff graph_K4 0 (by decide) r _).mp hc).2.2 0 (by omega) with h1 | h2
        · have hne : graph_K4.n + 0 ≠ 0 := by decide
          rw [update_other _ hne] at h1; cases h1
        · have hne : graph_K4.n + r + graph_K4.edges.length + 0 ≠ 0 := by
            have : graph_K4.n = 4 := rfl; omega
          rw [update_other _ hne] at h2; cases h2
    have ht : protectedFn (attachLeaves graph_K4 0 (by decide) r) (update (fun _ => true) 0 false) = true := by
      apply (protectedFn_attachLeaves_iff graph_K4 0 (by decide) r _).mpr
      refine ⟨fun v _ hvu => Or.inl (by rw [update_other _ hvu]),
              Or.inr (Or.inr ⟨0, by omega, by
                have hne : graph_K4.n + r + graph_K4.edges.length + 0 ≠ 0 := by
                  have : graph_K4.n = 4 := rfl; omega
                rw [update_other _ hne]⟩),
              fun k _ => Or.inl (by
                have hne : graph_K4.n + k ≠ 0 := by
                  have : graph_K4.n = 4 := rfl; omega
                rw [update_other _ hne])⟩
    rw [hf, ht]; simp
  exact fcLB_mono (pin1_add hdep hnc hpin) (by omega)

/-- Unpinned lower bound `B((K_4 + 4 w_0)^+) ≥ 25 = Φ`. -/
theorem B_K4_4w0_ge_25 :
    FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) 4)) 25 := by
  have hphi := K4_attachLeaves_phi 4
  have hpin : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 4)) 0 false)
                   ((attachLeaves graph_K4 0 (by decide) 4).phi - 1) := by
    rw [hphi]; exact B_K4_4w0_x0_ge_24
  have h := K4_attachLeaves_lift_of_pin0 (r := 4) (by decide) hpin
  rwa [hphi] at h

/-- Unpinned lower bound `B((K_4 + 5 w_0)^+) ≥ 28 = Φ` via `pin1_add` on `x_0 = 0`. -/
theorem B_K4_5w0_ge_28 :
    FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) 5)) 28 := by
  have hphi := K4_attachLeaves_phi 5
  have hpin : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) 5)) 0 false)
                   ((attachLeaves graph_K4 0 (by decide) 5).phi - 1) := by
    rw [hphi]; exact B_K4_5w0_x0_ge_27
  have h := K4_attachLeaves_lift_of_pin0 (r := 5) (by decide) hpin
  rwa [hphi] at h

/-! ## Section 2: Exact Complexity of `K_4 + r w_0` for ALL `r : Nat` via Theorem 10 -/

/-- Theorem 10 (`d = 3`, `4d - 7 = 5`) gives BOTH unpinned and `x_0 = 0`-pinned lower bounds
    for ALL `r ≥ 5`! -/
theorem K4_attachLeaves_ge5 :
    ∀ r ≥ 5,
      FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) r))
           (attachLeaves graph_K4 0 (by decide) r).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) r)) 0 false)
           ((attachLeaves graph_K4 0 (by decide) r).phi - 1) := by
  have hr0 : 4 * graph_K4.deg 0 - 7 = 5 := rfl
  have hbase_full : FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) (4 * graph_K4.deg 0 - 7)))
                         (attachLeaves graph_K4 0 (by decide) (4 * graph_K4.deg 0 - 7)).phi := by
    rw [hr0, K4_attachLeaves_phi 5]; exact B_K4_5w0_ge_28
  have hbase_pin : FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) (4 * graph_K4.deg 0 - 7))) 0 false)
                        ((attachLeaves graph_K4 0 (by decide) (4 * graph_K4.deg 0 - 7)).phi - 1) := by
    rw [hr0, K4_attachLeaves_phi 5]; exact B_K4_5w0_x0_ge_27
  have hmain := theorem_10_multi_leaf_stability graph_K4 0 (by decide) (by decide)
    K4_deleteVertex_0_fcLB hbase_full hbase_pin
  intro r hr
  exact hmain r (by rw [hr0]; exact hr)

/-- Hub-pinned (`x_0 = 0`) lower bound `B((K_4 + r w_0)^+ |_{x_0 = 0}) ≥ Φ - 1` for ALL `r ≥ 1`. -/
theorem K4_attachLeaves_pin0_all_r {r : Nat} (hr : 1 ≤ r) :
    FcLB (restrictFn (protectedFn (attachLeaves graph_K4 0 (by decide) r)) 0 false)
         ((attachLeaves graph_K4 0 (by decide) r).phi - 1) := by
  match r with
  | 0 => omega
  | 1 => rw [K4_attachLeaves_phi 1]; exact B_K4_1w0_x0_ge_15
  | 2 => rw [K4_attachLeaves_phi 2]; exact B_K4_2w0_x0_ge_18
  | 3 => rw [K4_attachLeaves_phi 3]; exact B_K4_3w0_x0_ge_21
  | 4 => rw [K4_attachLeaves_phi 4]; exact B_K4_4w0_x0_ge_24
  | r' + 5 => exact (K4_attachLeaves_ge5 (r' + 5) (by omega)).2

/-- Full-`FC` lower bound `B((K_4 + r w_0)^+) ≥ Φ(K_4 + r w_0)` for ALL `r : Nat`. -/
theorem K4_attachLeaves_fcLB_all_r (r : Nat) :
    FcLB (protectedFn (attachLeaves graph_K4 0 (by decide) r))
         (attachLeaves graph_K4 0 (by decide) r).phi := by
  cases r with
  | zero =>
    rw [K4_attachLeaves_zero, K4_phi]
    exact lb_B_K4_plus_eq_13
  | succ r' =>
    exact K4_attachLeaves_lift_of_pin0 (r := r' + 1) (by omega)
      (K4_attachLeaves_pin0_all_r (r := r' + 1) (by omega))

/-- **Exact Complexity of ALL Multi-Pendant `K_4 + r w_0` (`r : Nat`):**
    Simultaneous exact complexity `B = C = B_mon = Φ(K_4 + r w_0)` for EVERY `r : Nat`,
    combining `r = 0` (`Landmarks`), `r = 1, 2, 3` (`PriorCerts`), `r = 4` (`P6A_K4_4w0_x0`),
    and `r ≥ 5` (`P6A_K4_5w0_x0` + `theorem_10_multi_leaf_stability`). -/
theorem K4_attachLeaves_exact_all_r (r : Nat) :
    ExactComplexity (protectedFn (attachLeaves graph_K4 0 (by decide) r))
                    (attachLeaves graph_K4 0 (by decide) r).phi :=
  exactComplexity_of_bounds (K4_attachLeaves_fcLB_all_r r)
    (protectedFn_monUB (by rw [attachLeaves_n]; have : graph_K4.n = 4 := rfl; omega))

/-- Explicit closed-form exact complexity `B = C = B_mon = 13 + 3r` for ALL `r : Nat`. -/
theorem K4_attachLeaves_exact_formula (r : Nat) :
    ExactComplexity (protectedFn (attachLeaves graph_K4 0 (by decide) r)) (13 + 3 * r) := by
  rw [← K4_attachLeaves_phi r]
  exact K4_attachLeaves_exact_all_r r

/-! ## Section 3: Universal Hub-Tree Attachment (`attachTreeGraph`) & Star-Peeling Lifting -/

/-- Attach an arbitrary finite tree given by a `ValidTreeParents G0.n parents` array onto hub `0`
    of ANY simple graph `G0` with `0 < G0.n`. -/
def attachTreeGraph (G0 : FinGraph) (_h0 : 0 < G0.n)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents) : FinGraph where
  n := G0.n + parents.length
  edges := G0.edges ++ (List.range parents.length).map (fun i => (parents.getD i 0, G0.n + i))
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he0 | heT
    · have ⟨h1, h2, hne⟩ := G0.wf_lt e he0
      exact ⟨by omega, by omega, hne⟩
    · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [getD_eq_getElem parents i 0 hi]
      have hv := (hvalid i hi).1
      exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨G0.wf_nodup, ?_, ?_⟩
    · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (parents.getD i 0, G0.n + i))).Nodup := by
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
      have hlt := (G0.wf_lt a ha).2.1
      rcases List.mem_map.mp hb with ⟨i, _, hp⟩
      have : a.2 = G0.n + i := congrArg Prod.snd hp.symm
      omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with he0 | heT <;> rcases hrev with hr0 | hrT
    · exact G0.wf_no_rev e he0 hr0
    · have hlt := (G0.wf_lt e he0).1
      rcases List.mem_map.mp hrT with ⟨i, _, hp⟩
      have : e.1 = G0.n + i := congrArg Prod.snd hp.symm
      omega
    · have hlt := (G0.wf_lt (e.2, e.1) hr0).1
      rcases List.mem_map.mp heT with ⟨i, _, rfl⟩
      dsimp only at hlt; omega
    · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hrT with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj
      have h1 : parents.getD j 0 = G0.n + i := congrArg Prod.fst hp
      have h2 : G0.n + j = parents.getD i 0 := congrArg Prod.snd hp
      rw [getD_eq_getElem parents j 0 hj] at h1
      rw [getD_eq_getElem parents i 0 hi] at h2
      have hvi := (hvalid i hi).1
      have hvj := (hvalid j hj).1
      omega

theorem attachTreeGraph_n (G0 : FinGraph) (h0 : 0 < G0.n)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents) :
    (attachTreeGraph G0 h0 parents hvalid).n = G0.n + parents.length := rfl

theorem attachTreeGraph_edges_length (G0 : FinGraph) (h0 : 0 < G0.n)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents) :
    (attachTreeGraph G0 h0 parents hvalid).edges.length = G0.edges.length + parents.length := by
  simp [attachTreeGraph]

theorem attachTreeGraph_edge_old (G0 : FinGraph) (h0 : 0 < G0.n)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents)
    {j : Nat} (hj : j < G0.edges.length)
    (hj' : j < (attachTreeGraph G0 h0 parents hvalid).edges.length) :
    (attachTreeGraph G0 h0 parents hvalid).edges[j]'hj' = G0.edges[j]'hj := by
  simp only [attachTreeGraph]
  exact List.getElem_append_left hj

theorem attachTreeGraph_edge_tree (G0 : FinGraph) (h0 : 0 < G0.n)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents)
    {i : Nat} (hi : i < parents.length)
    (hidx : G0.edges.length + i < (attachTreeGraph G0 h0 parents hvalid).edges.length) :
    (attachTreeGraph G0 h0 parents hvalid).edges[G0.edges.length + i]'hidx =
      (parents[i]'hi, G0.n + i) := by
  simp only [attachTreeGraph]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, getD_eq_getElem parents i 0 hi]

/-- Attach an arbitrary inductive `RootedTree` onto hub `0` of `G0`. -/
def attachRootedTreeGraph (G0 : FinGraph) (h0 : 0 < G0.n) (T : RootedTree) : FinGraph :=
  attachTreeGraph G0 h0 (T.toParents G0.n) (RootedTree.toParents_valid (by omega) T)

/-- Parameterized forward bijection on `[0, base + ps.length)` moving `keep`, `i_u`, `children`
    into their original tree indices (used for both vertices `base = G0.n` and edges `base = G0.edges.length`). -/
private def treePermFwd (base : Nat) (keep children : List Nat) (i_u x : Nat) : Nat :=
  if x < base then x
  else if x < base + keep.length then base + keep.getD (x - base) 0
  else if x = base + keep.length then base + i_u
  else base + children.getD (x - (base + keep.length + 1)) 0

/-- Inverse of `treePermFwd`. -/
private def treePermBwd (base : Nat) (ps keep children : List Nat) (u i_u y : Nat) : Nat :=
  if y < base then y
  else if y - base = i_u then base + keep.length
  else if ps.getD (y - base) 0 == u then base + keep.length + 1 + findPosAux children 0 (y - base)
  else base + findPosAux keep 0 (y - base)

/-- Deepest-star peeling isomorphism `starAttach (attachTreeGraph G0 h0 ps' hv') p' hp' children.length ≅ attachTreeGraph G0 h0 ps hv`. -/
private def attachTreeGraph_starAttach_iso
    (G0 : FinGraph) (h0 : 0 < G0.n)
    (ps : List Nat) (hv : ValidTreeParents G0.n ps)
    (ps' : List Nat) (hv' : ValidTreeParents G0.n ps')
    (p' : Nat) (hp' : p' < (attachTreeGraph G0 h0 ps' hv').n)
    (u i_u : Nat) (hi_u : i_u < ps.length) (hu_eq : u = G0.n + i_u)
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
        if w < G0.n then w else G0.n + findPosAux keep 0 (w - G0.n))
    (hp'_eq : p' = let w := ps[i_u]'hi_u; if w < G0.n then w else G0.n + findPosAux keep 0 (w - G0.n))
    (hpar_lt_u : ∀ a (ha : a < keep.length), ps[keep[a]'ha]'(hkeep_lt a ha) < u)
    (hlt_u_in_keep : ∀ w, G0.n ≤ w → w < u → w - G0.n ∈ keep) :
    GraphIso (starAttach (attachTreeGraph G0 h0 ps' hv') p' hp' children.length)
             (attachTreeGraph G0 h0 ps hv) :=
  let m := G0.n
  let e0 := G0.edges.length
  let T0 := attachTreeGraph G0 h0 ps' hv'
  let S := starAttach T0 p' hp' children.length
  let G := attachTreeGraph G0 h0 ps hv
  let vfwd := treePermFwd m keep children i_u
  let vbwd := treePermBwd m ps keep children u i_u
  let efwd := treePermFwd e0 keep children i_u
  let ebwd := treePermBwd e0 ps keep children u i_u
  have hp_u_lt : ps[i_u]'hi_u < u := by have := (hv i_u hi_u).1; omega
  have hSn : S.n = m + ps.length := by
    rw [starAttach_n, attachTreeGraph_n, hps'_len]; omega
  have hSe : S.edges.length = e0 + ps.length := by
    rw [starAttach_edges_length, attachTreeGraph_edges_length, hps'_len]; omega
  have hGn : G.n = m + ps.length := rfl
  have hGe : G.edges.length = e0 + ps.length := attachTreeGraph_edges_length G0 h0 ps hv
  have hfwd_lt : ∀ base x, x < base + ps.length → treePermFwd base keep children i_u x < base + ps.length := by
    intro base x hx
    unfold treePermFwd
    split
    · omega
    · split
      · next _ h2 =>
        have ha : x - base < keep.length := by omega
        rw [getD_eq_getElem keep (x - base) 0 ha]; have := hkeep_lt (x - base) ha; omega
      · split
        · omega
        · next _ _ _ =>
          have hd : x - (base + keep.length + 1) < children.length := by omega
          rw [getD_eq_getElem children _ 0 hd]; have := hchild_lt _ hd; omega
  have hbwd_lt : ∀ base y, y < base + ps.length → treePermBwd base ps keep children u i_u y < base + ps.length := by
    intro base y hy
    unfold treePermBwd
    split
    · omega
    · split
      · omega
      · split
        · next _ _ h3 =>
          have hmem : y - base ∈ children := hmem_child (y - base) (by omega) (beq_iff_eq.mp h3)
          rcases List.getElem_of_mem hmem with ⟨d, hd, hdeq⟩
          have hp := findPosAux_get hchild_nd 0 d hd
          rw [hdeq, Nat.zero_add] at hp; omega
        · next _ h2 h3 =>
          have hmem : y - base ∈ keep := hmem_keep (y - base) (by omega) h2 (fun heq => h3 (beq_iff_eq.mpr heq))
          rcases List.getElem_of_mem hmem with ⟨a, ha, haeq⟩
          have hp := findPosAux_get hkeep_nd 0 a ha
          rw [haeq, Nat.zero_add] at hp; omega
  have h_left : ∀ base x, x < base + ps.length →
      treePermBwd base ps keep children u i_u (treePermFwd base keep children i_u x) = x := by
    intro base x hx
    by_cases h1 : x < base
    · simp [treePermFwd, treePermBwd, h1]
    · by_cases h2 : x < base + keep.length
      · have ha : x - base < keep.length := by omega
        have hf : treePermFwd base keep children i_u x = base + keep[x - base]'ha := by
          simp only [treePermFwd, h1, h2, ite_false, ite_true, getD_eq_getElem keep (x - base) 0 ha]
        rw [hf]
        have hks := hkeep_spec (x - base) ha
        have hlt := hkeep_lt (x - base) ha
        have hnc : (ps.getD (keep[x - base]'ha) 0 == u) = false := by
          rw [getD_eq_getElem ps _ 0 hlt]; exact beq_false_of_ne hks.2
        have hp := findPosAux_get hkeep_nd 0 (x - base) ha
        simp only [treePermBwd, show ¬ (base + keep[x - base]'ha < base) by omega, ite_false,
          Nat.add_sub_cancel_left, hks.1, hnc, Bool.false_eq_true, hp, Nat.zero_add]
        omega
      · by_cases h3 : x = base + keep.length
        · subst h3
          simp [treePermFwd, treePermBwd, show ¬ (base + keep.length < base) by omega,
            show ¬ (base + i_u < base) by omega]
        · have hd : x - (base + keep.length + 1) < children.length := by omega
          have hf : treePermFwd base keep children i_u x = base + children[x - (base + keep.length + 1)]'hd := by
            simp only [treePermFwd, h1, h2, h3, ite_false, getD_eq_getElem children _ 0 hd]
          rw [hf]
          have hclt := hchild_lt _ hd
          have hcpar := hchild_par _ hd
          have hne_iu : children[x - (base + keep.length + 1)]'hd ≠ i_u := by
            intro heq
            have : ps[i_u]'hi_u = u := by
              rw [← hcpar]; exact list_getElem_congr hi_u hclt heq.symm
            omega
          have hc_eq : (ps.getD (children[x - (base + keep.length + 1)]'hd) 0 == u) = true := by
            rw [getD_eq_getElem ps _ 0 hclt, hcpar]; simp
          have hp := findPosAux_get hchild_nd 0 (x - (base + keep.length + 1)) hd
          simp only [treePermBwd, show ¬ (base + children[x - (base + keep.length + 1)]'hd < base) by omega,
            ite_false, Nat.add_sub_cancel_left, hne_iu, hc_eq, ite_true, hp, Nat.zero_add]
          omega
  have h_right : ∀ base y, y < base + ps.length →
      treePermFwd base keep children i_u (treePermBwd base ps keep children u i_u y) = y := by
    intro base y hy
    by_cases h1 : y < base
    · simp [treePermBwd, treePermFwd, h1]
    · by_cases h2 : y - base = i_u
      · simp only [treePermBwd, h1, ite_false, h2, ite_true, treePermFwd,
          show ¬ (base + keep.length < base) by omega, Nat.lt_irrefl]
        omega
      · by_cases h3 : (ps.getD (y - base) 0 == u) = true
        · have hmem : y - base ∈ children := hmem_child (y - base) (by omega) (beq_iff_eq.mp h3)
          rcases List.getElem_of_mem hmem with ⟨d, hd, hdeq⟩
          have hp := findPosAux_get hchild_nd 0 d hd
          rw [hdeq, Nat.zero_add] at hp
          have hb : treePermBwd base ps keep children u i_u y = base + keep.length + 1 + d := by
            dsimp only [treePermBwd]; simp only [h1, h2, h3, ite_false, ite_true, hp]
          rw [hb]
          simp only [treePermFwd, show ¬ (base + keep.length + 1 + d < base) by omega,
            show ¬ (base + keep.length + 1 + d < base + keep.length) by omega,
            show base + keep.length + 1 + d ≠ base + keep.length by omega, ite_false,
            Nat.add_sub_cancel_left, getD_eq_getElem children d 0 hd, hdeq]
          omega
        · have hmem : y - base ∈ keep := hmem_keep (y - base) (by omega) h2 (fun heq => h3 (beq_iff_eq.mpr heq))
          rcases List.getElem_of_mem hmem with ⟨a, ha, haeq⟩
          have hp := findPosAux_get hkeep_nd 0 a ha
          rw [haeq, Nat.zero_add] at hp
          have hb : treePermBwd base ps keep children u i_u y = base + a := by
            have h3f : (ps.getD (y - base) 0 == u) = false := Bool.eq_false_iff.mpr h3
            dsimp only [treePermBwd]; simp only [h1, h2, h3f, Bool.false_eq_true, ite_false, hp]
          rw [hb]
          simp only [treePermFwd, show ¬ (base + a < base) by omega, ite_false,
            show base + a < base + keep.length by omega, ite_true,
            Nat.add_sub_cancel_left, getD_eq_getElem keep a 0 ha, haeq]
          omega
  have hvfwd_reidx : ∀ w, (w = 0 ∨ (m ≤ w ∧ w < u)) →
      vfwd (if w < m then w else m + findPosAux keep 0 (w - m)) = w := by
    intro w hw
    rcases hw with rfl | ⟨hmw, hwu⟩
    · have hm0 : 0 < m := h0
      simp [vfwd, treePermFwd, hm0]
    · rcases List.getElem_of_mem (hlt_u_in_keep w hmw hwu) with ⟨b, hb, hbeq⟩
      have hp : findPosAux keep 0 (w - m) = b := by
        have h0' := findPosAux_get hkeep_nd 0 b hb
        rw [hbeq, Nat.zero_add] at h0'; exact h0'
      simp only [show ¬ (w < m) by omega, ite_false, hp]
      simp only [vfwd, treePermFwd, show ¬ (m + b < m) by omega, show m + b < m + keep.length by omega,
        ite_false, ite_true, Nat.add_sub_cancel_left, getD_eq_getElem keep b 0 hb, hbeq]
      omega
  have hedge_fwd : ∀ (j : Nat) (hjS : j < S.edges.length) (hjG : efwd j < G.edges.length),
      G.edges[efwd j]'hjG = (vfwd (S.edges[j]'hjS).1, vfwd (S.edges[j]'hjS).2) := by
    intro j hjS hjG
    let A := attachEdgeVertex T0 p' hp'
    have huA : T0.n < A.n := Nat.lt_succ_self _
    have hT0n : T0.n = m + keep.length := by rw [attachTreeGraph_n, hps'_len]
    have hT0e : T0.edges.length = e0 + keep.length := by rw [attachTreeGraph_edges_length, hps'_len]
    have hAe : A.edges.length = e0 + keep.length + 1 := by
      simp only [A, attachEdgeVertex, List.length_append, List.length_singleton, hT0e]
    by_cases h1 : j < e0
    · have hjA : j < A.edges.length := by omega
      have hjT0 : j < T0.edges.length := by omega
      have hSej : S.edges[j]'hjS = G0.edges[j]'h1 := by
        change (attachLeaves A T0.n huA children.length).edges[j]'hjS = _
        rw [attachLeaves_edge_old A T0.n huA children.length j hjA hjS]
        simp only [A, attachEdgeVertex]
        rw [List.getElem_append_left hjT0]
        exact attachTreeGraph_edge_old G0 h0 ps' hv' h1 hjT0
      have hfj : efwd j = j := by simp [efwd, treePermFwd, h1]
      have hGej : G.edges[efwd j]'hjG = G0.edges[j]'h1 := by
        rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
        exact attachTreeGraph_edge_old G0 h0 ps hv h1 (by rw [← hfj]; exact hjG)
      rw [hGej, hSej]
      have hwf := G0.wf_lt (G0.edges[j]'h1) (List.getElem_mem h1)
      have hwf1 : (G0.edges[j]'h1).1 < m := hwf.1
      have hwf2 : (G0.edges[j]'h1).2 < m := hwf.2.1
      simp only [vfwd, treePermFwd, hwf1, hwf2, ite_true]
    · by_cases h2 : j < e0 + keep.length
      · have ha : j - e0 < keep.length := by omega
        have hjA : j < A.edges.length := by omega
        have hjT0 : j < T0.edges.length := by omega
        have hidx : e0 + (j - e0) = j := by omega
        have hSej : S.edges[j]'hjS = (ps'[j - e0]'(by rw [hps'_len]; exact ha), m + (j - e0)) := by
          change (attachLeaves A T0.n huA children.length).edges[j]'hjS = _
          rw [attachLeaves_edge_old A T0.n huA children.length j hjA hjS]
          simp only [A, attachEdgeVertex]
          rw [List.getElem_append_left hjT0]
          rw [list_getElem_congr hjT0 (by rw [hidx]; exact hjT0) hidx.symm]
          exact attachTreeGraph_edge_tree G0 h0 ps' hv' (i := j - e0) (by rw [hps'_len]; exact ha) (by rw [hidx]; exact hjT0)
        have hfj : efwd j = e0 + keep[j - e0]'ha := by
          simp only [efwd, treePermFwd, h1, h2, ite_false, ite_true, getD_eq_getElem keep (j - e0) 0 ha]
        have hka : keep[j - e0]'ha < ps.length := hkeep_lt (j - e0) ha
        have hGej : G.edges[efwd j]'hjG = (ps[keep[j - e0]'ha]'hka, m + keep[j - e0]'ha) := by
          rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
          exact attachTreeGraph_edge_tree G0 h0 ps hv hka (by rw [← hfj]; exact hjG)
        rw [hGej, hSej]; dsimp only
        have hv2 : vfwd (m + (j - e0)) = m + keep[j - e0]'ha := by
          simp only [vfwd, treePermFwd, show ¬ (m + (j - e0) < m) by omega,
            show m + (j - e0) < m + keep.length by omega, ite_false, ite_true,
            Nat.add_sub_cancel_left, getD_eq_getElem keep (j - e0) 0 ha]
        rw [hv2]; congr 1
        rw [hreidx_get (j - e0) ha]; dsimp only
        symm; apply hvfwd_reidx
        rcases (hv _ hka).2 with h0' | hm_le
        · exact Or.inl h0'
        · exact Or.inr ⟨hm_le, hpar_lt_u (j - e0) ha⟩
      · by_cases h3 : j = e0 + keep.length
        · subst j
          have hjA : e0 + keep.length < A.edges.length := by omega
          have hSej : S.edges[e0 + keep.length]'hjS = (p', m + keep.length) := by
            change (attachLeaves A T0.n huA children.length).edges[e0 + keep.length]'hjS = _
            rw [attachLeaves_edge_old A T0.n huA children.length (e0 + keep.length) hjA hjS]
            simp only [A, attachEdgeVertex]
            rw [List.getElem_append_right (by omega)]
            simp only [hT0e, hT0n, Nat.sub_self, List.getElem_cons_zero]
          have hfj : efwd (e0 + keep.length) = e0 + i_u := by
            simp only [efwd, treePermFwd, h1, h2, ite_false, ite_true]
          have hGej : G.edges[efwd (e0 + keep.length)]'hjG = (ps[i_u]'hi_u, m + i_u) := by
            rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
            exact attachTreeGraph_edge_tree G0 h0 ps hv hi_u (by rw [← hfj]; exact hjG)
          rw [hGej, hSej]; dsimp only
          have hv2 : vfwd (m + keep.length) = m + i_u := by
            simp only [vfwd, treePermFwd, show ¬ (m + keep.length < m) by omega, Nat.lt_irrefl, ite_false, ite_true]
          rw [hv2]; congr 1
          rw [hp'_eq]; dsimp only
          symm; apply hvfwd_reidx
          rcases (hv i_u hi_u).2 with h0' | hm_le
          · exact Or.inl h0'
          · exact Or.inr ⟨hm_le, hp_u_lt⟩
        · have hd : j - (e0 + keep.length + 1) < children.length := by omega
          have hidxA : A.edges.length + (j - (e0 + keep.length + 1)) = j := by omega
          have hSej : S.edges[j]'hjS = (m + keep.length, m + keep.length + 1 + (j - (e0 + keep.length + 1))) := by
            have hjS' : j < (attachLeaves A T0.n huA children.length).edges.length := hjS
            change (attachLeaves A T0.n huA children.length).edges[j]'hjS' = _
            rw [list_getElem_congr hjS' (by rw [hidxA]; exact hjS') hidxA.symm]
            rw [attachLeaves_edge_new A T0.n huA children.length (j - (e0 + keep.length + 1)) hd (by rw [hidxA]; exact hjS')]
            have hAn : A.n = m + keep.length + 1 := by simp only [A, attachEdgeVertex, hT0n]
            rw [hT0n, hAn]
          have hfj : efwd j = e0 + children[j - (e0 + keep.length + 1)]'hd := by
            simp only [efwd, treePermFwd, h1, h2, h3, ite_false, getD_eq_getElem children _ 0 hd]
          have hcd : children[j - (e0 + keep.length + 1)]'hd < ps.length := hchild_lt _ hd
          have hGej : G.edges[efwd j]'hjG = (u, m + children[j - (e0 + keep.length + 1)]'hd) := by
            rw [list_getElem_congr hjG (by rw [← hfj]; exact hjG) hfj]
            rw [attachTreeGraph_edge_tree G0 h0 ps hv hcd (by rw [← hfj]; exact hjG), hchild_par _ hd]
          rw [hGej, hSej]; dsimp only
          have hv1 : vfwd (m + keep.length) = u := by
            simp only [vfwd, treePermFwd, show ¬ (m + keep.length < m) by omega, Nat.lt_irrefl, ite_false, ite_true]
            omega
          have hv2 : vfwd (m + keep.length + 1 + (j - (e0 + keep.length + 1))) =
              m + children[j - (e0 + keep.length + 1)]'hd := by
            simp only [vfwd, treePermFwd,
              show ¬ (m + keep.length + 1 + (j - (e0 + keep.length + 1)) < m) by omega,
              show ¬ (m + keep.length + 1 + (j - (e0 + keep.length + 1)) < m + keep.length) by omega,
              show m + keep.length + 1 + (j - (e0 + keep.length + 1)) ≠ m + keep.length by omega,
              ite_false, Nat.add_sub_cancel_left, getD_eq_getElem children _ 0 hd]
          rw [hv1, hv2]
  { vn := by rw [hSn, hGn]
    en := by rw [hSe, hGe]
    vfwd := vfwd
    vbwd := vbwd
    efwd := efwd
    ebwd := ebwd
    vfwd_lt := fun v hv0 => by rw [hGn]; exact hfwd_lt m v (by rw [← hSn]; exact hv0)
    vbwd_lt := fun w hw0 => by rw [hSn]; exact hbwd_lt m w (by rw [← hGn]; exact hw0)
    v_left := fun v hv0 => h_left m v (by rw [← hSn]; exact hv0)
    v_right := fun w hw0 => h_right m w (by rw [← hGn]; exact hw0)
    efwd_lt := fun j hj0 => by rw [hGe]; exact hfwd_lt e0 j (by rw [← hSe]; exact hj0)
    ebwd_lt := fun j hj0 => by rw [hSe]; exact hbwd_lt e0 j (by rw [← hGe]; exact hj0)
    e_left := fun j hj0 => h_left e0 j (by rw [← hSe]; exact hj0)
    e_right := fun j hj0 => h_right e0 j (by rw [← hGe]; exact hj0)
    inc_iff := fun j hj v hv0 => by
      have hjG : efwd j < G.edges.length := by rw [hGe]; exact hfwd_lt e0 j (by rw [← hSe]; exact hj)
      rw [hedge_fwd j hj hjG]
      have hwf := S.wf_lt (S.edges[j]'hj) (List.getElem_mem hj)
      have hinj : ∀ a b, a < m + ps.length → b < m + ps.length → (vfwd a == vfwd b) = (a == b) := by
        intro a b ha hb
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun heq => by
                 have hEq := congrArg vbwd heq
                 dsimp only [vbwd, vfwd] at hEq
                 rw [h_left m a ha, h_left m b hb] at hEq
                 exact hEq,
               fun heq => by rw [heq]⟩
      simp only [edgeIncident]
      rw [hinj _ _ (by rw [← hSn]; exact hwf.1) (by rw [← hSn]; exact hv0),
          hinj _ _ (by rw [← hSn]; exact hwf.2.1) (by rw [← hSn]; exact hv0)] }

/-- **Universal Hub-Tree Lifting Theorem (`attachTreeGraph_exact_of_leaves`):**
    For ANY simple graph `G0` (`0 < G0.n`), if `attachLeaves G0 0 h0 r` has exact protected complexity
    `Φ` for ALL `r : Nat`, then `attachTreeGraph G0 h0 parents hvalid` has exact protected complexity
    `Φ` for EVERY finite tree attached at hub `0` (via deepest-star peeling + Theorem 1)! -/
theorem attachTreeGraph_exact_of_leaves (G0 : FinGraph) (h0 : 0 < G0.n)
    (hleaves : ∀ r : Nat, ExactComplexity (protectedFn (attachLeaves G0 0 h0 r))
                                          (attachLeaves G0 0 h0 r).phi)
    (parents : List Nat) (hvalid : ValidTreeParents G0.n parents) :
    ExactComplexity (protectedFn (attachTreeGraph G0 h0 parents hvalid))
                    (attachTreeGraph G0 h0 parents hvalid).phi := by
  let m := G0.n
  suffices hstrong : ∀ (t : Nat) (ps : List Nat) (hv : ValidTreeParents G0.n ps), ps.length = t →
      ExactComplexity (protectedFn (attachTreeGraph G0 h0 ps hv))
                      (attachTreeGraph G0 h0 ps hv).phi from
    hstrong parents.length parents hvalid rfl
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ps hv hlen
    by_cases hall0 : ∀ (i : Nat) (hi : i < ps.length), ps[i]'hi = 0
    · have heqG : attachTreeGraph G0 h0 ps hv = attachLeaves G0 0 h0 ps.length := by
        apply FinGraph.ext
        · rfl
        · simp only [attachTreeGraph, attachLeaves]
          congr 1
          apply List.map_congr_left
          intro i hi
          rw [List.mem_range] at hi
          rw [getD_eq_getElem ps i 0 hi, hall0 i hi]
      rw [heqG]
      exact hleaves ps.length
    · have hex_nz : ∃ (i : Nat) (hi : i < ps.length), ps[i]'hi ≠ 0 := by
        apply Classical.byContradiction
        intro hno; exact hall0 (fun i hi => Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩)
      rcases hex_nz with ⟨i0, hi0, hnz0⟩
      have hge_m0 : m ≤ ps[i0]'hi0 := (hv i0 hi0).2.resolve_left hnz0
      let u := ps.foldl max 0
      have hu_ge_all : ∀ (i : Nat) (hi : i < ps.length), ps[i]'hi ≤ u :=
        fun i hi => foldl_max_ge_mem ps 0 (ps[i]'hi) (List.getElem_mem hi)
      have hu_ge_m : m ≤ u := Nat.le_trans hge_m0 (hu_ge_all i0 hi0)
      have hu_mem : u ∈ ps := by
        rcases foldl_max_mem_or_init ps 0 with h0' | hmem
        · omega
        · exact hmem
      rcases List.getElem_of_mem hu_mem with ⟨ic0, hic0, hic0_eq⟩
      have hu_lt_n : u < m + ps.length := by have := (hv ic0 hic0).1; omega
      let i_u := u - m
      have hi_u : i_u < ps.length := by dsimp only [i_u]; omega
      have hu_eq : u = m + i_u := by dsimp only [i_u]; omega
      let p_u := ps[i_u]'hi_u
      have hp_u_lt : p_u < u := by have := (hv i_u hi_u).1; omega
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
      have hvalid' : ValidTreeParents G0.n ps' := by
        intro a ha
        have ha' : a < keep.length := by rw [hps'_len] at ha; exact ha
        have hja : keep[a]'ha' < ps.length := hkeep_lt a ha'
        have hget : ps'[a]'ha = reidx (ps[keep[a]'ha']'hja) := by
          simp only [ps', List.getElem_map, getD_eq_getElem ps _ 0 hja]
        rw [hget]
        have hpar_spec := hv (keep[a]'ha') hja
        have hpar_ne_u := (hkeep_spec a ha').2
        have hpar_le_u := hu_ge_all (keep[a]'ha') hja
        rcases hpar_spec.2 with h0' | hm_le
        · rw [h0']; simp [reidx, show 0 < m by omega]; omega
        · have hpar_lt_u : ps[keep[a]'ha']'hja < u := by omega
          refine ⟨?_, Or.inr (by dsimp only [reidx, m]; simp only [show ¬ (ps[keep[a]'ha']'hja < G0.n) by omega, ite_false]; omega)⟩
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
      let T0 := attachTreeGraph G0 h0 ps' hvalid'
      have hIH : ExactComplexity (protectedFn T0) T0.phi :=
        ih ps'.length (by rw [hps'_len]; omega) ps' hvalid' rfl
      let p' := reidx p_u
      have hp'_lt : p' < T0.n := by
        rw [attachTreeGraph_n, hps'_len]
        apply hreidx_lt
        rcases (hv i_u hi_u).2 with h0' | hm_le
        · exact Or.inl h0'
        · exact Or.inr ⟨hm_le, hp_u_lt⟩
      let S := starAttach T0 p' hp'_lt children.length
      have hS_exact : ExactComplexity (protectedFn S) S.phi :=
        theorem_1_star_attach_exact T0 p' hp'_lt children.length hchild_pos hIH.1
      let hiso := attachTreeGraph_starAttach_iso G0 h0 ps hv ps' hvalid' p' hp'_lt u i_u hi_u hu_eq
        keep children hkeep_nd hchild_nd hps'_len hpart_len hkeep_lt hchild_lt hchild_par hkeep_spec
        (fun k hk heq => by rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, by simp only [isChild, heq, beq_self_eq_true]⟩)
        (fun k hk hne1 hne2 => by
          rw [List.mem_filter]; refine ⟨List.mem_range.mpr hk, ?_⟩
          simp only [isKeep, Bool.and_eq_true, bne_iff_ne]; exact ⟨hne1, hne2⟩)
        (fun a ha => by dsimp only [ps', reidx, m]; simp only [List.getElem_map, getD_eq_getElem ps _ 0 (hkeep_lt a ha)])
        rfl
        (fun a ha => by have := hu_ge_all _ (hkeep_lt a ha); have := (hkeep_spec a ha).2; omega)
        hlt_u_in_keep
      exact graphIso_exact hiso (by rw [starAttach_n, attachTreeGraph_n]; omega) hS_exact

/-- Inductive `RootedTree` form of the universal hub-tree lifting theorem. -/
theorem attachRootedTreeGraph_exact_of_leaves (G0 : FinGraph) (h0 : 0 < G0.n)
    (hleaves : ∀ r : Nat, ExactComplexity (protectedFn (attachLeaves G0 0 h0 r))
                                          (attachLeaves G0 0 h0 r).phi)
    (T : RootedTree) :
    ExactComplexity (protectedFn (attachRootedTreeGraph G0 h0 T))
                    (attachRootedTreeGraph G0 h0 T).phi :=
  attachTreeGraph_exact_of_leaves G0 h0 hleaves (T.toParents G0.n) (RootedTree.toParents_valid (by omega) T)

/-! ## Section 4: Full Corollary 10A — ALL `K_4 · T` (Rooted Tree Attached to `K_4`) -/

/-- `K_4 · T` given by a valid parent array `parents` rooted at vertex `0` of `graph_K4`. -/
abbrev K4TreeGraph (parents : List Nat) (hvalid : ValidTreeParents graph_K4.n parents) : FinGraph :=
  attachTreeGraph graph_K4 (by decide) parents hvalid

/-- `K_4 · T` given directly by an inductive finite rooted tree `T : RootedTree` glued at vertex `0` of `graph_K4`. -/
abbrev K4RootedTreeGraph (T : RootedTree) : FinGraph :=
  attachRootedTreeGraph graph_K4 (by decide) T

/-- **Corollary 10A (Parent-Array Form):**
    For EVERY finite tree attached to vertex `0` of `K_4`,
      `B(f_{(K_4 · T)^+}) = C(f_{(K_4 · T)^+}) = B_mon(f_{(K_4 · T)^+}) = Φ(K_4 · T)`. -/
theorem corollary_10A_K4_tree_parents_exact
    (parents : List Nat) (hvalid : ValidTreeParents graph_K4.n parents) :
    ExactComplexity (protectedFn (K4TreeGraph parents hvalid))
                    (K4TreeGraph parents hvalid).phi :=
  attachTreeGraph_exact_of_leaves graph_K4 (by decide) K4_attachLeaves_exact_all_r parents hvalid

/-- **Corollary 10A (Full `RootedTree` Form — ALL `K_4 · T`):**
    For EVERY finite rooted tree `T : RootedTree` attached to vertex `0` of `K_4`,
      `B(f_{(K_4 · T)^+}) = C(f_{(K_4 · T)^+}) = B_mon(f_{(K_4 · T)^+}) = Φ(K_4 · T)`! -/
theorem corollary_10A_K4_tree_exact (T : RootedTree) :
    ExactComplexity (protectedFn (K4RootedTreeGraph T))
                    (K4RootedTreeGraph T).phi :=
  attachRootedTreeGraph_exact_of_leaves graph_K4 (by decide) K4_attachLeaves_exact_all_r T

/-! ### Section 4b: Vertex-Transitivity — Attaching `T` to ANY Vertex `u < 4` of `K_4` -/

/-- Attach an arbitrary `RootedTree` `T` to ANY chosen vertex `u < G0.n` of `G0`
    (mapping root `0 ↦ u` and leaving all non-root tree vertices `≥ G0.n` fixed). -/
def attachRootedTreeAt (G0 : FinGraph) (u : Nat) (hu : u < G0.n) (T : RootedTree) : FinGraph :=
  let ps := T.toParents G0.n
  let hvalid : ValidTreeParents G0.n ps := RootedTree.toParents_valid (by omega) T
  let mapP (p : Nat) : Nat := if p = 0 then u else p
  { n := G0.n + ps.length
    edges := G0.edges ++ (List.range ps.length).map (fun i => (mapP (ps.getD i 0), G0.n + i))
    wf_lt := by
      intro e he
      rw [List.mem_append] at he
      rcases he with he0 | heT
      · have ⟨h1, h2, hne⟩ := G0.wf_lt e he0
        exact ⟨by omega, by omega, hne⟩
      · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        rw [getD_eq_getElem ps i 0 hi]
        have hv := hvalid i hi
        dsimp only [mapP]; split <;> omega
    wf_nodup := by
      rw [List.nodup_append]
      refine ⟨G0.wf_nodup, ?_, ?_⟩
      · have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => (mapP (ps.getD i 0), G0.n + i))).Nodup := by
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
        have hlt := (G0.wf_lt a ha).2.1
        rcases List.mem_map.mp hb with ⟨i, _, hp⟩
        have : a.2 = G0.n + i := congrArg Prod.snd hp.symm
        omega
    wf_no_rev := by
      intro e he hrev
      rw [List.mem_append] at he hrev
      rcases he with he0 | heT <;> rcases hrev with hr0 | hrT
      · exact G0.wf_no_rev e he0 hr0
      · have hlt := (G0.wf_lt e he0).1
        rcases List.mem_map.mp hrT with ⟨i, _, hp⟩
        have : e.1 = G0.n + i := congrArg Prod.snd hp.symm
        omega
      · have hlt := (G0.wf_lt (e.2, e.1) hr0).1
        rcases List.mem_map.mp heT with ⟨i, _, rfl⟩
        dsimp only at hlt; omega
      · rcases List.mem_map.mp heT with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hrT with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 : mapP (ps.getD j 0) = G0.n + i := congrArg Prod.fst hp
        have h2 : G0.n + j = mapP (ps.getD i 0) := congrArg Prod.snd hp
        rw [getD_eq_getElem ps j 0 hj] at h1
        rw [getD_eq_getElem ps i 0 hi] at h2
        have hvi := (hvalid i hi).1
        have hvj := (hvalid j hj).1
        dsimp only [mapP] at h1 h2
        split at h1 <;> split at h2 <;> omega }

/-- Automorphism of `graph_K4` sending vertex `0 ↦ u`. -/
private def K4_auto_0_to (u : Nat) (hu : u < graph_K4.n) :
    { iso : GraphIso graph_K4 graph_K4 // iso.vfwd 0 = u } :=
  match u with
  | 0 => ⟨graphIso_of_check (G1 := graph_K4) (G2 := graph_K4) (vfwd := [0, 1, 2, 3]) (vbwd := [0, 1, 2, 3]) (efwd := [0, 1, 2, 3, 4, 5]) (ebwd := [0, 1, 2, 3, 4, 5]) rfl, rfl⟩
  | 1 => ⟨graphIso_of_check (G1 := graph_K4) (G2 := graph_K4) (vfwd := [1, 0, 2, 3]) (vbwd := [1, 0, 2, 3]) (efwd := [0, 3, 4, 1, 2, 5]) (ebwd := [0, 3, 4, 1, 2, 5]) rfl, rfl⟩
  | 2 => ⟨graphIso_of_check (G1 := graph_K4) (G2 := graph_K4) (vfwd := [2, 1, 0, 3]) (vbwd := [2, 1, 0, 3]) (efwd := [3, 1, 5, 0, 4, 2]) (ebwd := [3, 1, 5, 0, 4, 2]) rfl, rfl⟩
  | 3 => ⟨graphIso_of_check (G1 := graph_K4) (G2 := graph_K4) (vfwd := [3, 1, 2, 0]) (vbwd := [3, 1, 2, 0]) (efwd := [4, 5, 2, 3, 0, 1]) (ebwd := [4, 5, 2, 3, 0, 1]) rfl, rfl⟩
  | _ + 4 => absurd hu (by have hn4 : graph_K4.n = 4 := rfl; omega)

/-- Lift any base-graph automorphism `iso : GraphIso G0 G0` sending `0 ↦ u` to
    `GraphIso (attachRootedTreeGraph G0 h0 T) (attachRootedTreeAt G0 u hu T)`. -/
private def attachRootedTree_iso_of_auto (G0 : FinGraph) (h0 : 0 < G0.n)
    (u : Nat) (hu : u < G0.n) (iso : GraphIso G0 G0) (hiso0 : iso.vfwd 0 = u) (T : RootedTree) :
    GraphIso (attachRootedTreeGraph G0 h0 T) (attachRootedTreeAt G0 u hu T) :=
  let ps := T.toParents G0.n
  let hv : ValidTreeParents G0.n ps := RootedTree.toParents_valid (by omega) T
  let G1 := attachRootedTreeGraph G0 h0 T
  let G2 := attachRootedTreeAt G0 u hu T
  have h1n : G1.n = G0.n + ps.length := rfl
  have h2n : G2.n = G0.n + ps.length := rfl
  have h1e : G1.edges.length = G0.edges.length + ps.length := by simp [G1, attachRootedTreeGraph, attachTreeGraph, ps]
  have h2e : G2.edges.length = G0.edges.length + ps.length := by simp [G2, attachRootedTreeAt, ps]
  let vf (x : Nat) : Nat := if x < G0.n then iso.vfwd x else x
  let vb (x : Nat) : Nat := if x < G0.n then iso.vbwd x else x
  let ef (j : Nat) : Nat := if j < G0.edges.length then iso.efwd j else j
  let eb (j : Nat) : Nat := if j < G0.edges.length then iso.ebwd j else j
  { vn := rfl
    en := by rw [h1e, h2e]
    vfwd := vf
    vbwd := vb
    efwd := ef
    ebwd := eb
    vfwd_lt := fun v hv1 => by
      change vf v < G2.n
      rw [h2n]
      dsimp only [vf]; split
      · next h => have := iso.vfwd_lt v h; omega
      · exact hv1
    vbwd_lt := fun w hw2 => by
      change vb w < G1.n
      rw [h1n]
      dsimp only [vb]; split
      · next h => have := iso.vbwd_lt w h; omega
      · exact hw2
    v_left := fun v hv1 => by
      dsimp only [vf, vb]; split
      · next h =>
        have hlt := iso.vfwd_lt v h
        simp only [hlt, ite_true, iso.v_left v h]
      · next _ => rfl
    v_right := fun w hw2 => by
      dsimp only [vf, vb]; split
      · next h =>
        have hlt := iso.vbwd_lt w h
        simp only [hlt, ite_true, iso.v_right w h]
      · next _ => rfl
    efwd_lt := fun j hj1 => by
      rw [h1e] at hj1; rw [h2e]
      dsimp only [ef]; split
      · next h => have := iso.efwd_lt j h; omega
      · exact hj1
    ebwd_lt := fun j hj2 => by
      rw [h2e] at hj2; rw [h1e]
      dsimp only [eb]; split
      · next h => have := iso.ebwd_lt j h; omega
      · exact hj2
    e_left := fun j hj1 => by
      dsimp only [ef, eb]; split
      · next h =>
        have hlt := iso.efwd_lt j h
        simp only [hlt, ite_true, iso.e_left j h]
      · next _ => rfl
    e_right := fun j hj2 => by
      dsimp only [ef, eb]; split
      · next h =>
        have hlt := iso.ebwd_lt j h
        simp only [hlt, ite_true, iso.e_right j h]
      · next _ => rfl
    inc_iff := fun j hj v hv1 => by
      by_cases hje : j < G0.edges.length
      · have hjef : iso.efwd j < G0.edges.length := iso.efwd_lt j hje
        have he1 : G1.edges[j]'hj = G0.edges[j]'hje := by
          simp only [G1, attachRootedTreeGraph, attachTreeGraph]; exact List.getElem_append_left hje
        have he2 : G2.edges[ef j]'(by rw [h2e]; dsimp only [ef]; simp only [hje, ite_true]; omega) =
            G0.edges[iso.efwd j]'hjef := by
          have hef_eq : ef j = iso.efwd j := by simp [ef, hje]
          rw [list_getElem_congr (by rw [h2e]; omega) (by rw [h2e]; omega) hef_eq]
          simp only [G2, attachRootedTreeAt]; exact List.getElem_append_left hjef
        rw [he1, he2]
        by_cases hvn : v < G0.n
        · simp only [vf, hvn, ite_true]
          exact iso.inc_iff j hje v hvn
        · simp only [vf, hvn, ite_false]
          have hwf1 := G0.wf_lt (G0.edges[j]'hje) (List.getElem_mem hje)
          have hwf2 := G0.wf_lt (G0.edges[iso.efwd j]'hjef) (List.getElem_mem hjef)
          have hf1 : edgeIncident (G0.edges[j]'hje) v = false := by
            simp [edgeIncident, show (G0.edges[j]'hje).1 ≠ v by omega, show (G0.edges[j]'hje).2 ≠ v by omega]
          have hf2 : edgeIncident (G0.edges[iso.efwd j]'hjef) v = false := by
            simp [edgeIncident, show (G0.edges[iso.efwd j]'hjef).1 ≠ v by omega,
                  show (G0.edges[iso.efwd j]'hjef).2 ≠ v by omega]
          rw [hf1, hf2]
      · have hi : j - G0.edges.length < ps.length := by rw [h1e] at hj; omega
        have he1 : G1.edges[j]'hj = (ps[j - G0.edges.length]'hi, G0.n + (j - G0.edges.length)) := by
          simp only [G1, attachRootedTreeGraph, attachTreeGraph]
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_map, List.getElem_range]
          exact Prod.ext (getD_eq_getElem ps (j - G0.edges.length) 0 hi) rfl
        have hef_eq : ef j = j := by simp [ef, hje]
        have he2 : G2.edges[ef j]'(by rw [h2e, hef_eq]; rw [h1e] at hj; exact hj) =
            ((if ps[j - G0.edges.length]'hi = 0 then u else ps[j - G0.edges.length]'hi),
             G0.n + (j - G0.edges.length)) := by
          rw [list_getElem_congr (by rw [h2e, hef_eq]; rw [h1e] at hj; exact hj) (by rw [h2e]; rw [h1e] at hj; exact hj) hef_eq]
          simp only [G2, attachRootedTreeAt]
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_map, List.getElem_range]
          exact Prod.ext (by rw [getD_eq_getElem ps (j - G0.edges.length) 0 hi]) rfl
        rw [he1, he2]
        have hinj : ∀ a b, a < G0.n + ps.length → b < G0.n + ps.length → (vf a == vf b) = (a == b) := by
          intro a b ha hb
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro heq
            have hvb := congrArg vb heq
            have hl : ∀ x, x < G0.n + ps.length → vb (vf x) = x := fun x _ => by
              dsimp only [vf, vb]; split
              · next h => simp only [iso.vfwd_lt x h, ite_true, iso.v_left x h]
              · next _ => rfl
            rw [hl a ha, hl b hb] at hvb; exact hvb
          · intro heq; rw [heq]
        have hp_map : vf (ps[j - G0.edges.length]'hi) =
            if ps[j - G0.edges.length]'hi = 0 then u else ps[j - G0.edges.length]'hi := by
          rcases (hv (j - G0.edges.length) hi).2 with hp0 | hpm
          · rw [hp0]; simp [vf, h0, hiso0]
          · simp [vf, show ¬ (ps[j - G0.edges.length]'hi < G0.n) by omega,
                  show ps[j - G0.edges.length]'hi ≠ 0 by omega]
        have hleaf_map : vf (G0.n + (j - G0.edges.length)) = G0.n + (j - G0.edges.length) := by
          simp only [vf, show ¬ (G0.n + (j - G0.edges.length) < G0.n) by omega, ite_false]
        have hp_lt : ps[j - G0.edges.length]'hi < G0.n + ps.length := by
          have := (hv (j - G0.edges.length) hi).1; omega
        simp only [edgeIncident]
        have hL : ((if ps[j - G0.edges.length]'hi = 0 then u else ps[j - G0.edges.length]'hi) == vf v) =
            (ps[j - G0.edges.length]'hi == v) := by
          simpa only [hp_map] using hinj (ps[j - G0.edges.length]'hi) v hp_lt hv1
        have hR : (G0.n + (j - G0.edges.length) == vf v) = (G0.n + (j - G0.edges.length) == v) := by
          simpa only [hleaf_map] using hinj (G0.n + (j - G0.edges.length)) v (by omega) hv1
        rw [hL, hR] }

/-- **Corollary 10A (Arbitrary Attachment Vertex on `K_4`):**
    For EVERY vertex `u < 4` of `K_4` and EVERY finite rooted tree `T : RootedTree`,
    attaching `T` at vertex `u` of `K_4` has exact simultaneous complexity
      `B = C = B_mon = Φ(K_4 ·_u T)`! -/
theorem corollary_10A_K4_tree_any_vertex_exact (u : Nat) (hu : u < graph_K4.n) (T : RootedTree) :
    ExactComplexity (protectedFn (attachRootedTreeAt graph_K4 u hu T))
                    (attachRootedTreeAt graph_K4 u hu T).phi := by
  let a := K4_auto_0_to u hu
  let hiso := attachRootedTree_iso_of_auto graph_K4 (by decide) u hu a.1 a.2 T
  exact graphIso_exact hiso
    (by have : (attachRootedTreeGraph graph_K4 (by decide) T).n = 4 + (T.toParents 4).length := rfl; omega)
    (corollary_10A_K4_tree_exact T)

end FcKernel.P6_K4T_Cor10A
