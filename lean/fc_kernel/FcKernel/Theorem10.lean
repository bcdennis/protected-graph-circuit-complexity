/-
  FcKernel/Theorem10.lean
  Formalization of **Theorem 10 (Universal Arbitrary-Degree Multi-Leaf Stability Theorem, d ≥ 2 / d ≥ 3 Hubs)**:
    For any simple graph `G0` and vertex `u < G0.n` of degree `d := G0.deg u ≥ 2` such that
    `FcLB (protectedFn (G0.deleteVertex u hu)) (G0.deleteVertex u hu).phi`, if at `r0 = 4 * d - 7`
    both `attachLeaves G0 u hu r0` and its `x_u = 0` restriction meet `Φ(H_{r0})` and `Φ(H_{r0}) - 1`,
    then for ALL `r ≥ 4 * d - 7` (in particular for `d ≥ 3` and ALL `r ≥ 4 * d - 6`):
      `FcLB (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧`
      `FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false) ((attachLeaves G0 u hu r).phi - 1)`
    (and `ExactComplexity` for `protectedFn (attachLeaves G0 u hu r)`).

  Proof: General wire-counting (`|G_out| ≤ 2d - 4`) + slot-counting (`≥ 2` fanout-1 `g_i` into `h_i`)
  + DAG-cycle contradiction (`h i2 < g i1 < h i1 < g i2 < h i2`).

  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.StarAttach
import FcKernel.Theorem4

namespace FcKernel

open Classical

/-! ## Section 1: Counting & Degree Helpers for Theorem 10 -/

theorem countTrue_add_not (P : Nat → Bool) (n : Nat) :
    countTrue P n + countTrue (fun i => !P i) n = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countTrue]
    by_cases hPm : P m = true
    · simp only [hPm, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; omega
    · have hPf : P m = false := Bool.eq_false_iff.mpr hPm
      simp only [hPf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega

theorem countTrue_eq_add_of_imp {P Q : Nat → Bool} {n : Nat}
    (himp : ∀ i < n, Q i = true → P i = true) :
    countTrue P n = countTrue Q n + countTrue (fun i => P i && !Q i) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countTrue]
    have hih := ih (fun i hi => himp i (by omega))
    have hm := himp m (Nat.lt_succ_self m)
    by_cases hPm : P m = true <;> by_cases hQm : Q m = true
    · simp only [hPm, hQm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · have hQf : Q m = false := Bool.eq_false_iff.mpr hQm
      simp only [hPm, hQf, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_true, ite_false]; omega
    · exact (hPm (hm hQm)).elim
    · have hPf : P m = false := Bool.eq_false_iff.mpr hPm
      have hQf : Q m = false := Bool.eq_false_iff.mpr hQm
      simp only [hPf, hQf, Bool.not_false, Bool.false_and, Bool.false_eq_true, ite_false]; omega

theorem sumNat_two_mul (f : Nat → Nat) (n : Nat) :
    sumNat (fun i => 2 * f i) n = 2 * sumNat f n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem exists_two_true_of_countTrue_ge_two {P : Nat → Bool} {n : Nat}
    (h : 2 ≤ countTrue P n) :
    ∃ i1 < n, ∃ i2 < n, i1 ≠ i2 ∧ P i1 = true ∧ P i2 = true := by
  induction n with
  | zero => simp [countTrue] at h
  | succ m ih =>
    simp only [countTrue] at h
    cases hPm : P m
    · rw [hPm] at h
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
      rcases ih h with ⟨i1, h1, i2, h2, hne, hp1, hp2⟩
      exact ⟨i1, by omega, i2, by omega, hne, hp1, hp2⟩
    · rw [hPm] at h
      simp only [ite_true] at h
      have hpos : 0 < countTrue P m := by omega
      rcases exists_min_true hpos with ⟨i1, h1, hp1, _⟩
      exact ⟨i1, by omega, m, by omega, by omega, hp1, hPm⟩

theorem countTrue_le_sumNat_of_inj {N M : Nat} (P : Nat → Bool) (f : Nat → Nat) (w : Nat → Nat)
    (hf_lt : ∀ i < N, P i = true → f i < M)
    (hf_inj : ∀ i < N, ∀ j < N, P i = true → P j = true → f i = f j → i = j)
    (hw : ∀ i < N, P i = true → 1 ≤ w (f i)) :
    countTrue P N ≤ sumNat w M := by
  have h1 : countTrue P N =
      sumNat (fun i => sumNat (fun k => if P i = true ∧ f i = k then 1 else 0) M) N := by
    rw [← sumNat_eq_countTrue]
    have haux : ∀ n, n ≤ N →
        sumNat (fun i => if P i = true then 1 else 0) n =
        sumNat (fun i => sumNat (fun k => if P i = true ∧ f i = k then 1 else 0) M) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumNat, ih (by omega)]
        congr 1
        cases hPm : P m
        · simp only [Bool.false_eq_true, false_and, ite_false]
          exact (sumNat_zero M).symm
        · simp only [ite_true, true_and]
          have hlt := hf_lt m (by omega) hPm
          have h2 : sumNat (fun k => if f m = k then 1 else 0) M =
              sumNat (fun k => if (fun _ => true) k then (if f m = k then 1 else 0) else 0) M := rfl
          rw [h2, sumNat_indicator_eq]
          simp [hlt]
    exact haux N (Nat.le_refl N)
  rw [h1, sumNat_swap]
  apply sumNat_le
  intro k hk
  by_cases hex : ∃ i < N, P i = true ∧ f i = k
  · rcases hex with ⟨i0, hi0, hPi0, hfi0⟩
    have hle1 : sumNat (fun i => if P i = true ∧ f i = k then 1 else 0) N ≤ 1 := by
      apply sumNat_ind_le_one (fun i => P i = true ∧ f i = k) N
      intro a ha b hb hPa hPb
      exact hf_inj a ha b hb hPa.1 hPb.1 (hPa.2.trans hPb.2.symm)
    have hwk : 1 ≤ w k := hfi0 ▸ hw i0 hi0 hPi0
    omega
  · have hzero : sumNat (fun i => if P i = true ∧ f i = k then 1 else 0) N = 0 := by
      rw [sumNat_eq_zero_iff]; intro i hi
      have hnot : ¬ (P i = true ∧ f i = k) := fun h => hex ⟨i, hi, h⟩
      simp [hnot]
    omega

theorem deleteVertex_n_pos_of_deg_pos (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hpos : 0 < G0.deg u) : 1 ≤ (G0.deleteVertex u hu).n := by
  rcases exists_edge_incident_of_deg_pos G0 u hpos with ⟨j, hj, _⟩
  have ⟨h1, h2, hne⟩ := G0.wf_lt (G0.edges[j]'hj) (List.getElem_mem hj)
  change 1 ≤ G0.n - 1
  omega

/-- Exact potential formula for attaching `r ≥ 1` leaves to any vertex `u` of arbitrary degree `d`. -/
theorem attachLeaves_phi_of_deg (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hdel_n : 1 ≤ (G0.deleteVertex u hu).n) {r : Nat} (hr : 1 ≤ r) :
    (attachLeaves G0 u hu r).phi = (G0.deleteVertex u hu).phi + 3 * r + 2 * G0.deg u := by
  unfold FinGraph.phi
  rw [attachLeaves_n, attachLeaves_edges_length, attachLeaves_nu_of_deleteVertex G0 u hu hr]
  have hdel_n_eq : (G0.deleteVertex u hu).n = G0.n - 1 := rfl
  have hdel_e : (G0.deleteVertex u hu).edges.length + G0.deg u = G0.edges.length :=
    deleteVertex_edges_length G0 u hu
  have hnu_del : 2 * (G0.deleteVertex u hu).nu ≤ (G0.deleteVertex u hu).n :=
    two_mul_nu_le_n (G0.deleteVertex u hu)
  omega

/-! ## Section 2: Theorem 10 — Universal Arbitrary-Degree Multi-Leaf Stability -/

/-- **Theorem 10 (Universal Arbitrary-Degree Multi-Leaf Stability Theorem, Full `FC`):**
    Let `G0` be any simple graph and `u < G0.n` a vertex of degree `d := G0.deg u ≥ 2` such that
    `FcLB (protectedFn (G0 - u)) Φ(G0 - u)`. Set `r0 := 4 * d - 7` (note `r0 ≥ 1`).
    If `H_{r0} := attachLeaves G0 u hu r0` satisfies both `FcLB (protectedFn H_{r0}) Φ(H_{r0})`
    and `FcLB (restrictFn (protectedFn H_{r0}) u false) (Φ(H_{r0}) - 1)`, then for EVERY `r ≥ 4 * d - 7`:
      `FcLB (protectedFn H_r) Φ(H_r) ∧ FcLB (restrictFn (protectedFn H_r) u false) (Φ(H_r) - 1)`. -/
theorem theorem_10_multi_leaf_stability (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hd : 2 ≤ G0.deg u)
    (hdel_lb : FcLB (protectedFn (G0.deleteVertex u hu)) (G0.deleteVertex u hu).phi)
    (hbase_full : FcLB (protectedFn (attachLeaves G0 u hu (4 * G0.deg u - 7)))
                       (attachLeaves G0 u hu (4 * G0.deg u - 7)).phi)
    (hbase_pin : FcLB (restrictFn (protectedFn (attachLeaves G0 u hu (4 * G0.deg u - 7))) u false)
                      ((attachLeaves G0 u hu (4 * G0.deg u - 7)).phi - 1)) :
    ∀ r ≥ 4 * G0.deg u - 7,
      FcLB (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false)
           ((attachLeaves G0 u hu r).phi - 1) := by
  let d := G0.deg u
  let r0 := 4 * d - 7
  have hr0_ge1 : 1 ≤ r0 := by dsimp only [r0, d]; omega
  have hdel_n : 1 ≤ (G0.deleteVertex u hu).n := deleteVertex_n_pos_of_deg_pos G0 u hu (by omega)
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
  have hlb_G0_true : FcLB (restrictFn (protectedFn G0) u true) ((G0.deleteVertex u hu).phi + d) :=
    fcLB_restrict_switch_true_of_deleteVertex (G := G0) (u := u) hu hdel_lb
  rcases exists_edge_incident_of_deg_pos G0 u (by omega) with ⟨j0, hj0_lt, hj0_inc⟩
  -- Helper: from `x_u = 0` pin LB, `PIN_1(x_u = 0)` lifts to the full LB!
  have hlift : ∀ m ≥ 1,
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu m)) u false)
           ((attachLeaves G0 u hu m).phi - 1) →
      FcLB (protectedFn (attachLeaves G0 u hu m)) (attachLeaves G0 u hu m).phi := by
    intro m hm hpin
    have hphi_eq := attachLeaves_phi_of_deg G0 u hu hdel_n hm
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
  -- Induct on `k := r - r0`!
  suffices hshift : ∀ k,
      FcLB (protectedFn (attachLeaves G0 u hu (r0 + k))) (attachLeaves G0 u hu (r0 + k)).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu (r0 + k))) u false)
           ((attachLeaves G0 u hu (r0 + k)).phi - 1) by
    intro r hr
    have hEq : r0 + (r - r0) = r := by omega
    simpa [hEq] using hshift (r - r0)
  intro k
  induction k with
  | zero =>
    simpa [r0, d] using And.intro hbase_full hbase_pin
  | succ k' ih =>
    rcases ih with ⟨hlb_r_full, hlb_r_pin⟩
    let r1 := r0 + k'
    have hr1 : 1 ≤ r1 := by dsimp only [r1]; omega
    let N := r1 + 1
    have hN_eq : r0 + (k' + 1) = N := by dsimp only [N, r1]; omega
    rw [hN_eq]
    have hN_ge : 4 * d - 6 ≤ N := by dsimp only [N, r1, r0, d]; omega
    have hN2 : 2 ≤ N := by omega
    let G := attachLeaves G0 u hu N
    let F := restrictFn (protectedFn G) u false
    let σ := attachLeavesSigma G0 N
    let xi (i : Nat) := G0.n + i
    let ei (i : Nat) := G.n + G0.edges.length + i
    have hGn : G.n = G0.n + N := rfl
    have hphi_r := attachLeaves_phi_of_deg G0 u hu hdel_n hr1
    have hphi_N := attachLeaves_phi_of_deg G0 u hu hdel_n (by omega : 1 ≤ N)
    let B0_pin := (attachLeaves G0 u hu r1).phi - 1
    have hB0_eq : B0_pin = (G0.deleteVertex u hu).phi + 3 * r1 + 2 * d - 1 := by
      dsimp only [B0_pin, d]; rw [hphi_r]
    have hGphi_sub : G.phi - 1 = B0_pin + 3 := by
      dsimp only [G]; rw [hphi_N, hB0_eq]; dsimp only [N, d]; omega
    -- Prove `FcLB F (G.phi - 1)` by contradiction!
    suffices hpinN : FcLB F (G.phi - 1) from ⟨hlift N (by omega) hpinN, hpinN⟩
    apply Classical.byContradiction
    intro hnot
    rw [hGphi_sub] at hnot
    rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
    -- Step 1: Shared U-Avoiding Wire-Counting Core (`attachLeaves_wire_count`)!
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
    -- Step 2: Under `σ`, `F|_σ ≅ restrictFn (protectedFn G0) u true` has `FcLB ≥ Φ(G0 - u) + d`,
    -- leaving total slack `≤ d - 2`!
    rcases attachLeaves_restrict_sigma G0 u hu (by omega : 1 ≤ N) with ⟨φσ, hφσ⟩
    have hnc_Fσ : NonConst (restrictPartial F σ) := nonConst_of_var_equiv φσ hnc_G0_true hφσ
    have hlb_Fσ : FcLB (restrictPartial F σ) ((G0.deleteVertex u hu).phi + d) :=
      fcLB_of_var_equiv φσ hlb_G0_true hφσ
    have hdead_lb : (G0.deleteVertex u hu).phi + d + countTrue (deadUnder C σ) C.size ≤ C.size :=
      deadUnder_lb hmin.1 hmin.2.1 σ hlb_Fσ
    have hdead_cap : countTrue (deadUnder C σ) C.size ≤ 3 * N + (d - 2) := by
      dsimp only [N, d] at hsz hB0_eq ⊢; omega
    have hslack_cap :
        countTrue Sdead C.size +
        sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size ≤ d - 2 := by
      omega
    have hU_gi : ∀ i < N, U (g i) = true := fun i hi =>
      List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    have hH_gi : ∀ i < N, H (g i) = false := by
      intro i hi
      cases hHg : H (g i)
      · rfl
      · exfalso
        rcases List.mem_map.mp (List.contains_iff_mem.mp hHg) with ⟨k, hk, hkg⟩
        exact (hpair_disj i hi k (List.mem_range.mp hk)).2.2 hkg.symm
    have honly_xi : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (xi i)) → j = g i :=
      fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hg_spec i hi).2.1; omega)
        hj (hg_spec i hi).1 hu' (hg_spec i hi).2.2.2.1
    have honly_ei : ∀ i < N, ∀ j < C.size, (C.gate j).usesWire (.var (ei i)) → j = h i :=
      fun i hi j hj hu' => unique_consumer_of_fanout_le_one (by have := (hh_spec i hi).2.1; omega)
        hj (hh_spec i hi).1 hu' (hh_spec i hi).2.2.2.1
    -- Step 3: Partition `{0..N-1}` into `G_out` (some consumer outside `U`) and `G_in` (all consumers in `U`),
    -- and prove `|G_out| ≤ 2 * d - 4`!
    let isGout (i : Nat) : Bool :=
      decide (∃ v < C.size, U v = false ∧ (C.gate v).usesWire (.gate (g i)))
    let isGoutT (i : Nat) : Bool :=
      decide (∃ v < C.size, U v = false ∧ T v = true ∧ (C.gate v).usesWire (.gate (g i)))
    let isGoutD (i : Nat) : Bool := isGout i && !isGoutT i
    have hGout_split : countTrue isGout N = countTrue isGoutT N + countTrue isGoutD N := by
      apply countTrue_eq_add_of_imp
      intro i _ hT
      simp only [isGoutT, decide_eq_true_eq] at hT
      rcases hT with ⟨v, hv, hUv, _, huse⟩
      simp only [isGout, decide_eq_true_eq]
      exact ⟨v, hv, hUv, huse⟩
    -- Part A: `countTrue isGoutT N ≤ sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size`
    have hGoutT_le :
        countTrue isGoutT N ≤
        sumNat (fun k => if U k && !H k then fanoutInto C T k else 0) C.size := by
      apply countTrue_le_sumNat_of_inj isGoutT g
        (fun k => if U k && !H k then fanoutInto C T k else 0)
      · intro i hi _; exact (hg_spec i hi).1
      · intro i hi j hj _ _ heq
        apply Classical.byContradiction
        intro hne; exact (hpair_disj i hi j hj).1 hne heq
      · intro i hi hTi
        simp only [isGoutT, decide_eq_true_eq] at hTi
        rcases hTi with ⟨v, hv, _, hTv, huse⟩
        simp only [hU_gi i hi, hH_gi i hi, Bool.not_false, Bool.and_true, ite_true]
        have hslot : 1 ≤ (if T v then slotUses (C.gate v) (.gate (g i)) else 0) := by
          simp only [hTv, ite_true, slotUses]
          rcases huse with hl | hr
          · simp [hl]
          · simp [hr]
        exact Nat.le_trans hslot (sumNat_ge_of_elem
          (f := fun w => if T w then slotUses (C.gate w) (.gate (g i)) else 0) hv)
    -- Part B: `countTrue isGoutD N ≤ 2 * countTrue Sdead C.size` (each `v ∈ Sdead` has ≤ 2 input slots!)
    have hGoutD_le : countTrue isGoutD N ≤ 2 * countTrue Sdead C.size := by
      have h1 : countTrue isGoutD N ≤
          sumNat (fun i => sumNat (fun v => if Sdead v then slotUses (C.gate v) (.gate (g i)) else 0) C.size) N := by
        rw [← sumNat_eq_countTrue]
        apply sumNat_le
        intro i hi
        cases hDi : isGoutD i
        · simp
        · simp only [ite_true]
          simp only [isGoutD, Bool.and_eq_true, Bool.not_eq_true', isGout, isGoutT,
                     decide_eq_true_eq, decide_eq_false_iff_not] at hDi
          rcases hDi with ⟨⟨v, hv, hUv, huse⟩, hnoT⟩
          have hTv : T v = false := by
            cases htv : T v
            · rfl
            · exact (hnoT ⟨v, hv, hUv, htv, huse⟩).elim
          have hgi_lt := (hg_spec i hi).1
          have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi_lt (hU_gi i hi)
          have hcv : constUnder C σ v = true := by
            cases hc : constUnder C σ v
            · exfalso
              have hfr : frontierUnder C σ v = true := by
                simp only [frontierUnder, hc, Bool.not_false, Bool.true_and, Bool.or_eq_true]
                rcases huse with hl | hr
                · left; simp [hl, wireConstUnder, hgi_lt, hcgi]
                · right; simp [hr, wireConstUnder, hgi_lt, hcgi]
              have : T v = true := by simp [T, hfr]
              rw [hTv] at this; cases this
            · rfl
          have hS'v : S' v = true := by simp [S', hcv, hUv]
          have hSstar_f : Sstar v = false := by
            cases hs : Sstar v
            · rfl
            · have : T v = true := by simp [T, hs]
              rw [hTv] at this; cases this
          have hSdv : Sdead v = true := by
            simp only [Sstar, hS'v, Bool.true_and] at hSstar_f
            simp [Sdead, hS'v, hSstar_f]
          have hslot : 1 ≤ (if Sdead v then slotUses (C.gate v) (.gate (g i)) else 0) := by
            simp only [hSdv, ite_true, slotUses]
            rcases huse with hl | hr
            · simp [hl]
            · simp [hr]
          exact Nat.le_trans hslot (sumNat_ge_of_elem
            (f := fun w => if Sdead w then slotUses (C.gate w) (.gate (g i)) else 0) hv)
      rw [sumNat_swap] at h1
      have h2 :
          sumNat (fun v => sumNat (fun i => if Sdead v then slotUses (C.gate v) (.gate (g i)) else 0) N) C.size ≤
          sumNat (fun v => 2 * (if Sdead v then 1 else 0)) C.size := by
        apply sumNat_le
        intro v hv
        cases hSdv : Sdead v
        · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero]
          rw [sumNat_zero]; exact Nat.le_refl 0
        · simp only [ite_true, Nat.mul_one]
          unfold slotUses
          rw [sumNat_add]
          have hL : sumNat (fun i => if (C.gate v).lhs.wire = .gate (g i) then 1 else 0) N ≤ 1 := by
            apply sumNat_ind_le_one (fun i => (C.gate v).lhs.wire = .gate (g i)) N
            intro a ha b hb h1' h2'
            have hgeq : g a = g b := Wire.gate.inj (h1'.symm.trans h2')
            apply Classical.byContradiction
            intro hne; exact (hpair_disj a ha b hb).1 hne hgeq
          have hR : sumNat (fun i => if (C.gate v).rhs.wire = .gate (g i) then 1 else 0) N ≤ 1 := by
            apply sumNat_ind_le_one (fun i => (C.gate v).rhs.wire = .gate (g i)) N
            intro a ha b hb h1' h2'
            have hgeq : g a = g b := Wire.gate.inj (h1'.symm.trans h2')
            apply Classical.byContradiction
            intro hne; exact (hpair_disj a ha b hb).1 hne hgeq
          omega
      rw [sumNat_two_mul, sumNat_eq_countTrue] at h2
      exact Nat.le_trans h1 h2
    have hGout_cap : countTrue isGout N ≤ 2 * d - 4 := by omega
    -- Step 4: NO `g i` feeds ANY `g j`! (Same proof as Lemma 4C Step 5!)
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
      · have hcgj : constUnder C (assign1 (xi i) false) (g j) = true := by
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
      · let env0 : Nat → Bool := fun y => (y != ei i) && (y != ei j)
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
        have hA_indep_xi : ∀ env b, C.evalLit (update env (xi i) b) litA_i = C.evalLit env litA_i :=
          fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
            (fun m hm hlt hu' => by have := honly_xi i hi m hlt hu'; omega)
            (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xi
        have hA_indep_xj : ∀ env b, C.evalLit (update env (xi j) b) litA_i = C.evalLit env litA_i :=
          fun env b => evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
            (fun m hm hlt hu' => by have := honly_xi j hj m hlt hu'; omega)
            (fun y hy => update_other env hy b) hlitA_lt hlitA_ne_xj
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
    -- Step 5: Slot-counting on `G_in` yields ≥ 2 distinct indices `i1 ≠ i2` with `fo(g i) = 1` into `h i`!
    let isGin (i : Nat) : Bool := !isGout i
    have hcons_gin_in_H : ∀ i < N, isGin i = true → ∀ v < C.size,
        (C.gate v).usesWire (.gate (g i)) → ∃ k < N, v = h k := by
      intro i hi hGin v hv huse
      simp only [isGin, Bool.not_eq_true', isGout, decide_eq_false_iff_not] at hGin
      have hUv : U v = true := by
        cases huv : U v
        · exact (hGin ⟨v, hv, huv, huse⟩).elim
        · rfl
      have hmem := List.contains_iff_mem.mp hUv
      rw [List.mem_append] at hmem
      rcases hmem with hmg | hmh
      · rcases List.mem_map.mp hmg with ⟨j, hj, rfl⟩
        exact (hno_g_to_g i hi j (List.mem_range.mp hj) huse).elim
      · rcases List.mem_map.mp hmh with ⟨k, hk, rfl⟩
        exact ⟨k, List.mem_range.mp hk, rfl⟩
    let ind (i k : Nat) : Nat := if (C.gate (h k)).usesWire (.gate (g i)) then 1 else 0
    let degH (i : Nat) : Nat := sumNat (ind i) N
    have hgin_deg_ge1 : ∀ i < N, isGin i = true → 1 ≤ degH i := by
      intro i hi hGin
      have hgi_lt := (hg_spec i hi).1
      have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi_lt (hU_gi i hi)
      rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi_lt hcgi with ⟨v, _, hv_lt, huse⟩
      rcases hcons_gin_in_H i hi hGin v hv_lt huse with ⟨k, hk, rfl⟩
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
    have hsum_degH_le : sumNat degH N ≤ N := by
      dsimp only [degH]
      rw [sumNat_swap]
      have h1 := sumNat_le (f := fun k => sumNat (fun i => ind i k) N) (g := fun _ => 1) hcol_le
      rw [sumNat_const_one] at h1; exact h1
    let isGood (i : Nat) : Bool := isGin i && decide (degH i = 1)
    have hgood_bound : 2 * countTrue isGin N ≤ sumNat degH N + countTrue isGood N := by
      rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_two_mul, ← sumNat_add]
      apply sumNat_le
      intro i hi
      cases hGin : isGin i
      · simp
      · have h1 := hgin_deg_ge1 i hi hGin
        by_cases hdeg1 : degH i = 1
        · simp [isGood, hGin, hdeg1]
        · simp only [isGood, hGin, hdeg1, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
          omega
    have hgin_plus_gout : countTrue isGout N + countTrue isGin N = N := countTrue_add_not isGout N
    have hgood_ge2 : 2 ≤ countTrue isGood N := by omega
    rcases exists_two_true_of_countTrue_ge_two hgood_ge2 with ⟨i1, hi1, i2, hi2, hi12, hgood1, hgood2⟩
    -- Step 6: For each `i < N` with `isGood i = true`, `h i` is the UNIQUE consumer of `g i`,
    -- giving the exact algebraic formula for `h i` and `g i < h i`!
    let litA (i : Nat) : Lit Nat := ((C.gate (g i)).otherLit (.var (xi i))).flip (C.gate (g i)).op.ctrlVal
    have hgi_eval : ∀ i < N, ∀ env,
        C.evalGate env (g i) = xor (env (xi i) && C.evalLit env (litA i)) (C.gate (g i)).op.ctrlVal :=
      fun i hi => evalGate_of_ctrl_false hmin.1 (hg_spec i hi).1 (hg_spec i hi).2.2.2.1 (hg_spec i hi).2.2.2.2
    have hgood_spec : ∀ i < N, isGood i = true →
        g i < h i ∧
        ∀ env, C.evalGate env (h i) =
          xor (env (ei i) || (env (xi i) && C.evalLit env (litA i))) (!(C.gate (h i)).op.ctrlVal) := by
      intro i hi hgood
      simp only [isGood, Bool.and_eq_true, decide_eq_true_eq] at hgood
      rcases hgood with ⟨hGin, hdeg1⟩
      have hgi := hg_spec i hi
      have hcgi : constUnder C σ (g i) = true := hU_sub (g i) hgi.1 (hU_gi i hi)
      rcases exists_consumer_of_constUnder hmin σ hnc_Fσ hgi.1 hcgi with ⟨v0, _, hv0_lt, huse0⟩
      rcases hcons_gin_in_H i hi hGin v0 hv0_lt huse0 with ⟨k, hk, rfl⟩
      have honly_gi : ∀ v < C.size, (C.gate v).usesWire (.gate (g i)) → v = h k := by
        intro v hv husev
        rcases hcons_gin_in_H i hi hGin v hv husev with ⟨k', hk', rfl⟩
        by_cases hkk' : k' = k
        · rw [hkk']
        · exfalso
          have hge2 := sumNat_ge_two_of_ne (ind i) hk hk' (Ne.symm hkk')
            (by simp [ind, huse0]) (by simp [ind, husev])
          change degH i = 1 at hdeg1
          dsimp only [degH] at hdeg1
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
      subst k
      have hhi := hh_spec i hi
      refine ⟨gate_lt_of_uses_gate hmin.1 hhi.1 huse0, ?_⟩
      have hoth_w : ((C.gate (h i)).otherLit (.var (ei i))).wire = .gate (g i) :=
        Gate.otherLit_wire_eq hhi.2.2.2.1 huse0 (by simp)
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
    -- Step 7: For any `i` with `isGood i = true` and any `j ≠ i`, prove `h j < g i` → DAG cycle!
    have hhj_lt_gi : ∀ i < N, isGood i = true → ∀ j < N, i ≠ j → h j < g i := by
      intro i hi hgoodi j hj hij
      rcases hgood_spec i hi hgoodi with ⟨hgi_lt_hi, hhi_eval⟩
      have hgi := hg_spec i hi
      have hhi := hh_spec i hi
      have hlitA_lt : (litA i).wire.lt (g i) := Gate.otherLit_lt (hmin.1.1 (g i) hgi.1) (.var (xi i))
      have hlitA_ne_xi : (litA i).wire ≠ .var (xi i) :=
        Gate.otherLit_wire_ne (min_distinct_inputs hmin hgi.1) hgi.2.2.2.1
      have hlitA_ne_e : ∀ t < N, (litA i).wire ≠ .var (ei t) := fun t ht heq => by
        have huse_et : (C.gate (g i)).usesWire (.var (ei t)) := by
          dsimp only [litA, Lit.flip] at heq; unfold Gate.otherLit at heq
          split at heq
          · exact Or.inr heq
          · exact Or.inl heq
        exact (hpair_disj i hi t ht).2.2 (honly_ei t ht (g i) hgi.1 huse_et)
      let base (b : Bool) : Nat → Bool := fun y => decide (y < G.n ∧ y ≠ u) || decide (y = ei j ∧ b = true)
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
                    fun t ht' => Or.inl (by
                      have hx : G0.n + t = xi t := rfl; rw [hx]; dsimp only [et]
                      rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ u)]
                      by_cases hti : t = i
                      · subst hti; rw [update_same]
                      · rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ xi i)]
                        simp [base, show xi t < G.n by dsimp only [xi]; rw [hGn]; omega,
                              show xi t ≠ u by dsimp only [xi]; omega])⟩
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
              rcases ((protectedFn_attachLeaves_iff G0 u hu N _).mp hc).2.1 with h1 | ⟨e, _, _, h2⟩ | ⟨t, _, h3⟩
              · simp [update] at h1
              · dsimp only [ef] at h2
                rw [update_other _ (by omega : G0.n + N + e ≠ u),
                    update_other _ (by dsimp only [ei]; rw [hGn]; omega : G0.n + N + e ≠ ei i)] at h2
                simp [base, show ¬ (G0.n + N + e < G.n) by rw [hGn]; omega] at h2
              · have he : G0.n + N + G0.edges.length + t = ei t := rfl; rw [he] at h3; dsimp only [ef] at h3
                rw [update_other _ (by dsimp only [ei]; rw [hGn]; omega : ei t ≠ u)] at h3
                by_cases hti : t = i
                · subst hti; rw [update_same] at h3; cases h3
                · rw [update_other _ (by dsimp only [ei]; omega : ei t ≠ ei i)] at h3
                  simp [base, show ¬ (ei t < G.n) by dsimp only [ei]; omega] at h3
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
                    fun t ht' => Or.inl (by
                      have hx : G0.n + t = xi t := rfl; rw [hx]; dsimp only [et]
                      rw [update_other _ (by dsimp only [xi]; omega : xi t ≠ u),
                          update_other _ (by dsimp only [xi, ei]; rw [hGn]; omega : xi t ≠ ei i)]
                      simp [base, show xi t < G.n by dsimp only [xi]; rw [hGn]; omega,
                            show xi t ≠ u by dsimp only [xi]; omega])⟩
          have hA_ind : ∀ b, C.evalLit (update (base false) (ei i) b) (litA i) = true := fun b => by
            refine Eq.trans ?_ hA
            exact evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
              (fun m hm hlt hu' => by have := honly_ei i hi m hlt hu'; omega)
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
            rw [hhi_eval ef, hhi_eval et, hA_ind false, hA_ind true, hxi_ef, hxi_et]; simp
          have hev_eq : C.eval ef = C.eval et :=
            evalLit_eq_of_unique_var_agree hmin.1 (honly_ei i hi)
              (fun y hy => by simp [ef, et, update, hy]) hhi_eq hmin.1.2 hhi.2.2.1
          rw [hmin.2.1] at hev_eq; change F ef = F et at hev_eq
          rw [hF_ef, hF_et] at hev_eq; cases hev_eq
      apply Classical.byContradiction
      intro hnot_lt
      have heq_lit : C.evalLit (base false) (litA i) = C.evalLit (base true) (litA i) :=
        evalLit_eq_below_of_no_var hmin.1 (Nat.le_of_lt hgi.1)
          (fun m hm hlt hu' => by have := honly_ei j hj m hlt hu'; omega)
          (fun y hy => by simp [base, hy]) hlitA_lt (hlitA_ne_e j hj)
      rw [hA_false, hA_true] at heq_lit; cases heq_lit
    -- Contradiction from the directed 4-cycle `h i2 < g i1 < h i1 < g i2 < h i2`!
    have h1 : h i2 < g i1 := hhj_lt_gi i1 hi1 hgood1 i2 hi2 hi12
    have h2 : g i1 < h i1 := (hgood_spec i1 hi1 hgood1).1
    have h3 : h i1 < g i2 := hhj_lt_gi i2 hi2 hgood2 i1 hi1 (Ne.symm hi12)
    have h4 : g i2 < h i2 := (hgood_spec i2 hi2 hgood2).1
    omega

/-- **Theorem 10 (`d ≥ 3` Exact-Complexity Corollary):**
    For any graph `G0` and vertex `u < G0.n` of degree `d := G0.deg u ≥ 3` with
    `FcLB (protectedFn (G0 - u)) Φ(G0 - u)` and base bounds for `1 ≤ r ≤ 4 * d - 7`,
    for ALL `r ≥ 4 * d - 6`:
      `ExactComplexity (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧`
      `FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false) ((attachLeaves G0 u hu r).phi - 1)`. -/
theorem theorem_10_hub_multi_leaf_stability (G0 : FinGraph) (u : Nat) (hu : u < G0.n)
    (hd : 3 ≤ G0.deg u)
    (hdel_lb : FcLB (protectedFn (G0.deleteVertex u hu)) (G0.deleteVertex u hu).phi)
    (hbase : ∀ r, 1 ≤ r → r ≤ 4 * G0.deg u - 7 →
      FcLB (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false)
           ((attachLeaves G0 u hu r).phi - 1)) :
    ∀ r ≥ 4 * G0.deg u - 6,
      ExactComplexity (protectedFn (attachLeaves G0 u hu r)) (attachLeaves G0 u hu r).phi ∧
      FcLB (restrictFn (protectedFn (attachLeaves G0 u hu r)) u false)
           ((attachLeaves G0 u hu r).phi - 1) := by
  have hb0 := hbase (4 * G0.deg u - 7) (by omega) (Nat.le_refl _)
  have hmain := theorem_10_multi_leaf_stability G0 u hu (by omega) hdel_lb hb0.1 hb0.2
  intro r hr
  have ⟨hfull, hpin⟩ := hmain r (by omega)
  exact ⟨exactComplexity_of_bounds hfull (protectedFn_monUB (by rw [attachLeaves_n]; omega)), hpin⟩

end FcKernel
