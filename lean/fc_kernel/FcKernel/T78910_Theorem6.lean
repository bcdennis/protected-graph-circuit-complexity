/-
  FcKernel/T78910_Theorem6.lean
  Self-contained Theorem 6 & First-Gate Kill infrastructure for Theorems 8 and 9:
    1. `first_gate_kill_of_bounds` & `no_three_cof_of_either_dep`:
       Universal Lemma P2 + Lemma P4 first-gate contradiction engine (any `f : BoolFn Nat`, `N`).
    2. `isForest_pathGraph`, `validPinnedSet_pathGraph_penultimate`,
       `conj_pathGraph_lb`, `conj_pathGraph_pin_penultimate_lb`.
    3. `t6_disjoint_KF1_lb`: 6-line `SPLIT_2(t)` + `SPLIT_2(x_1)` proof of
       `FcLB (conj h (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false)) (beta + 7)`.
    4. `t6_disjoint_lemma_4A_claim1`, `t6_disjoint_lemma_4A`, `t6_disjoint_even_cycle_lb`:
       Disjoint lifting of Lemma 4A (`beta + 5k - 2`) for all `k ≥ 2`.
    5. `t6_disjoint_lemma_4B`:
       Disjoint lifting of Lemma 4B (`beta + 5k + 1`) for all `k ≥ 2` (needed for Theorem 8 Step 3.2).
    6. `t6_Qm`, `t6_Qm_even_lb`, `t6_Qm_odd_lb`, `t6_cover_odd_cycle_lb`, `t6_cycleGraph_odd_pin0_lb`:
       Exact `COVER(C_{2k+1}) ≥ 3k + 1` and `C_{2k+1}^+|_{x_0=0} ≥ 5k + 1` (needed for Theorem 9).
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.Theorem7

namespace FcKernel

open Classical

/-! ## Section 1: Universal Lemma P2 + Lemma P4 First-Gate Kill Engine -/

/-- Sufficient condition for the `lemma_P2_general` no-3-equal-cofactors hypothesis:
    if for every `(a, b) : Bool × Bool`, EITHER `f|_{p = a}` depends on `q`
    OR `f|_{q = b}` depends on `p`, then no 3 of the 4 cofactors on `(p, q)` can coincide! -/
theorem no_three_cof_of_either_dep {f : BoolFn Nat} {p q : Nat} (hpq : p ≠ q)
    (heither : ∀ a b : Bool, DependsOn (restrictFn f p a) q ∨ DependsOn (restrictFn f q b) p) :
    ∀ a b : Bool,
      ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
         restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b) := by
  intro a b ⟨h1, h2⟩
  rcases heither a b with ⟨env, hne⟩ | ⟨env, hne⟩
  · apply hne
    have := congrFun h1 env
    simpa [restrictFn] using this
  · apply hne
    have h2' := congrFun h2 env
    simp only [restrictFn] at h2' ⊢
    rw [update_comm env hpq false b, update_comm env hpq true b]
    cases a
    · exact h2'
    · exact h2'.symm

/-- **Universal First-Gate Kill Engine (`first_gate_kill_of_bounds`):**
    For any `f : BoolFn Nat` with at least two essential variables, if:
    1. Every pair of distinct essential variables `(p, q)` has no 3 equal cofactors;
    2. Every essential variable `x` satisfies either `∃ b, NonConst f|_{x=b} ∧ FcLB f|_{x=b} (N - 2)`
       OR both `f|_{x=0}, f|_{x=1}` non-constant with `{FcLB} ≥ {N - 3, N - 4}`;
    then **`FcLB f N`**! -/
theorem first_gate_kill_of_bounds {f : BoolFn Nat} {N : Nat}
    (htwo : ∃ x y : Nat, x ≠ y ∧ DependsOn f x ∧ DependsOn f y)
    (h3cof : ∀ p q : Nat, p ≠ q → DependsOn f p → DependsOn f q →
      ∀ a b : Bool,
        ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
           restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b))
    (hkill : ∀ x : Nat, DependsOn f x →
      (∃ b : Bool, NonConst (restrictFn f x b) ∧ FcLB (restrictFn f x b) (N - 2)) ∨
      (NonConst (restrictFn f x false) ∧ NonConst (restrictFn f x true) ∧
       ((FcLB (restrictFn f x false) (N - 3) ∧ FcLB (restrictFn f x true) (N - 4)) ∨
        (FcLB (restrictFn f x true) (N - 3) ∧ FcLB (restrictFn f x false) (N - 4))))) :
    FcLB f N := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    cases hC : C.size with
    | zero =>
      exfalso
      rcases htwo with ⟨x, y, hxy, hdx, hdy⟩
      have hno_g : ∀ z, ∀ i < C.size, ¬ (C.gate i).usesWire (.var z) := fun _ i hi => by omega
      cases ho : C.out.wire with
      | const _ =>
        exact not_dependsOn_of_not_used hmin.1 (hno_g x) (by rw [ho]; simp) (by rw [hmin.2.1]; exact hdx)
      | gate j =>
        have hwf2 := hmin.1.2; rw [ho, hC] at hwf2; exact Nat.not_lt_zero j hwf2
      | var z =>
        by_cases hz : z = x
        · subst hz
          exact not_dependsOn_of_not_used hmin.1 (hno_g y) (by rw [ho]; intro h; exact hxy (Wire.var.inj h))
            (by rw [hmin.2.1]; exact hdy)
        · exact not_dependsOn_of_not_used hmin.1 (hno_g x) (by rw [ho]; intro h; exact hz (Wire.var.inj h))
            (by rw [hmin.2.1]; exact hdx)
    | succ _ => omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hp_ess : DependsOn f p := min_var_in_gate_essential hmin hpos (Or.inl hlp)
  have hq_ess : DependsOn f q := min_var_in_gate_essential hmin hpos (Or.inr hrq)
  have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) (h3cof p q hpq hp_ess hq_ess)
  have hkill_one : ∀ x y : Nat, x ≠ y → DependsOn f x →
      (C.gate 0).usesWire (.var x) → (C.gate 0).usesWire (.var y) →
      2 ≤ fanout C (.var x) → False := by
    intro x y hxy hdx hux huy hfo2
    rcases hkill x hdx with ⟨b, hnc, hlb⟩ | ⟨hnc0, hnc1, hpair⟩
    · exact no_fo2_of_restrict_N_sub_2 hmin hsz hnc hlb hfo2
    · exact lemma_P4_both hmin hsz hpos hxy hux huy hfo2 hnc0 hnc1 hpair
  rcases hfo with hfop | hfoq
  · exact hkill_one p q hpq hp_ess (Or.inl hlp) (Or.inr hrq) hfop
  · exact hkill_one q p (Ne.symm hpq) hq_ess (Or.inr hrq) (Or.inl hlp) hfoq

/-! ## Section 2: Path Graphs as Forests + Theorem 7 Wrappers -/

/-- Exact adjacency characterization of `pathGraph L`. -/
theorem pathGraph_adj_iff {L a b : Nat} :
    (pathGraph L).adj a b ↔
      2 ≤ L ∧ ((a + 1 = b ∧ b < L) ∨ (b + 1 = a ∧ a < L)) := by
  simp only [FinGraph.adj, pathGraph]
  by_cases h2 : 2 ≤ L
  · simp only [h2, ite_true, List.mem_map, List.mem_range, true_and]
    constructor
    · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, by omega⟩
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, by omega⟩
    · rintro (⟨rfl, hlt⟩ | ⟨rfl, hlt⟩)
      · exact Or.inl ⟨a, by omega, rfl⟩
      · exact Or.inr ⟨b, by omega, rfl⟩
  · simp [h2]

/-- Every `pathGraph L` is a forest (`IsForest (pathGraph L)`). -/
theorem isForest_pathGraph (L : Nat) : IsForest (pathGraph L) := by
  rintro ⟨u, v, xs, hlen3, hsp, hhead, hlast, hadj_end⟩
  have hstep : ∀ (p : List Nat), IsSimplePath (pathGraph L) p →
      (∀ (i : Nat) (hi : i + 1 < p.length), p[i]'(by omega) + 1 = p[i + 1]'hi) ∨
      (∀ (i : Nat) (hi : i + 1 < p.length), p[i + 1]'hi + 1 = p[i]'(by omega)) := by
    intro p
    induction p with
    | nil => intro _; left; intro i hi; simp at hi
    | cons a r ih =>
      intro hsp'
      cases r with
      | nil => left; intro i hi; simp at hi
      | cons b t =>
        have hsp_r : IsSimplePath (pathGraph L) (b :: t) :=
          ⟨(List.nodup_cons.mp hsp'.1).2, fun w hw => hsp'.2.1 w (List.mem_cons_of_mem _ hw),
           hsp'.2.2.2⟩
        have hadj_ab := (pathGraph_adj_iff.mp hsp'.2.2.1).2
        rcases ih hsp_r with hinc | hdec
        · rcases hadj_ab with ⟨hab, _⟩ | ⟨hba, _⟩
          · left; intro i hi
            cases i with
            | zero => exact hab
            | succ i' => exact hinc i' (by simp at hi ⊢; omega)
          · cases t with
            | nil =>
              right; intro i hi
              cases i with
              | zero => exact hba
              | succ i' => simp at hi; omega
            | cons c rest =>
              have hbc := hinc 0 (by simp)
              simp at hbc
              have hca : c = a := by omega
              exact ((List.nodup_cons.mp hsp'.1).1 (hca ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
        · rcases hadj_ab with ⟨hab, _⟩ | ⟨hba, _⟩
          · cases t with
            | nil =>
              left; intro i hi
              cases i with
              | zero => exact hab
              | succ i' => simp at hi; omega
            | cons c rest =>
              have hcb := hdec 0 (by simp)
              simp at hcb
              have hca : c = a := by omega
              exact ((List.nodup_cons.mp hsp'.1).1 (hca ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
          · right; intro i hi
            cases i with
            | zero => exact hba
            | succ i' => exact hdec i' (by simp at hi ⊢; omega)
  have hsum_inc : ∀ (k : Nat) (hk : k < xs.length),
      (∀ (i : Nat) (hi : i + 1 < xs.length), xs[i]'(by omega) + 1 = xs[i + 1]'hi) →
      xs[0]'(by omega) + k = xs[k]'hk := by
    intro k; induction k with
    | zero => intro _ _; omega
    | succ k' ih =>
      intro hk hinc
      have h1 := ih (by omega) hinc
      have h2 := hinc k' hk
      omega
  have hsum_dec : ∀ (k : Nat) (hk : k < xs.length),
      (∀ (i : Nat) (hi : i + 1 < xs.length), xs[i + 1]'hi + 1 = xs[i]'(by omega)) →
      xs[k]'hk + k = xs[0]'(by omega) := by
    intro k; induction k with
    | zero => intro _ _; omega
    | succ k' ih =>
      intro hk hdec
      have h1 := ih (by omega) hdec
      have h2 := hdec k' hk
      omega
  have hu_eq : xs[0]'(by omega) = u := by
    have h0 : xs[0]? = some u := by simpa [List.head?_eq_getElem?] using hhead
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  have hv_eq : xs[xs.length - 1]'(by omega) = v := by
    have := @List.getLast?_eq_getElem? _ xs
    rw [hlast, List.getElem?_eq_getElem (by omega)] at this
    exact (Option.some.inj this).symm
  rcases (pathGraph_adj_iff.mp hadj_end).2 with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
  · rcases hstep xs hsp with hinc | hdec
    · have := hsum_inc (xs.length - 1) (by omega) hinc; rw [hu_eq, hv_eq] at this; omega
    · have := hsum_dec (xs.length - 1) (by omega) hdec; rw [hu_eq, hv_eq] at this; omega

/-- Helper: exact degree of vertices in `pathGraph L` (`L ≥ 2`). -/
theorem pathGraph_deg_end {L : Nat} (hL : 2 ≤ L) :
    (pathGraph L).deg (L - 1) = 1 := by
  unfold FinGraph.deg
  have hnd := incidentEdgeIdxs_nodup (pathGraph L).edges (L - 1)
  have hiff : ∀ j, j ∈ incidentEdgeIdxs (pathGraph L).edges (L - 1) ↔ j ∈ [L - 2] := by
    intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_singleton]
    constructor
    · rintro ⟨hj, hinc⟩
      have hj' : j < L - 1 := by rw [pathGraph_edges_length (by omega)] at hj; exact hj
      rw [pathGraph_edge hj' hj, edgeIncident_iff] at hinc; dsimp only at hinc; omega
    · rintro rfl
      refine ⟨by rw [pathGraph_edges_length (by omega)]; omega, ?_⟩
      rw [pathGraph_edge (by omega), edgeIncident_iff]; right; dsimp only; omega
  have hlen := nodup_length_eq hnd (by simp) hiff
  simpa using hlen

theorem pathGraph_deg_interior {L v : Nat} (hL : 3 ≤ L) (hv1 : 1 ≤ v) (hv2 : v + 1 < L) :
    (pathGraph L).deg v = 2 := by
  unfold FinGraph.deg
  have hnd := incidentEdgeIdxs_nodup (pathGraph L).edges v
  have hiff : ∀ j, j ∈ incidentEdgeIdxs (pathGraph L).edges v ↔ j ∈ [v - 1, v] := by
    intro j; rw [mem_incidentEdgeIdxs_iff, List.mem_cons, List.mem_singleton]
    constructor
    · rintro ⟨hj, hinc⟩
      have hj' : j < L - 1 := by rw [pathGraph_edges_length (by omega)] at hj; exact hj
      rw [pathGraph_edge hj' hj, edgeIncident_iff] at hinc; dsimp only at hinc; omega
    · rintro (rfl | rfl)
      · refine ⟨by rw [pathGraph_edges_length (by omega)]; omega, ?_⟩
        rw [pathGraph_edge (by omega), edgeIncident_iff]; right; dsimp only; omega
      · refine ⟨by rw [pathGraph_edges_length (by omega)]; omega, ?_⟩
        rw [pathGraph_edge (by omega), edgeIncident_iff]; left; rfl
  have hlen := nodup_length_eq hnd (by simp; omega) hiff
  simpa using hlen

theorem validPinnedSet_pathGraph_penultimate {L : Nat} (hL : 3 ≤ L) :
    ValidPinnedSet (pathGraph L) [L - 2] := by
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_singleton] at hv; subst hv
  refine ⟨by rw [pathGraph_n]; omega,
          by rw [pathGraph_deg_interior hL (by omega) (by omega)]; exact Nat.le_refl 2,
          L - 1, by rw [pathGraph_n]; omega,
          pathGraph_adj_iff.mpr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩,
          pathGraph_deg_end (by omega)⟩

/-- Theorem 7 wrapper for unpinned `pathGraph L` conjoined with disjoint `h`. -/
theorem conj_pathGraph_lb {L M beta_h : Nat} (hL : 1 ≤ L) {h : BoolFn Nat}
    (hM : 2 * L - 1 ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (protectedFn (pathGraph L))) (beta_h + (pathGraph L).phi) := by
  have hM' : (pathGraph L).n + (pathGraph L).edges.length ≤ M := by
    rw [pathGraph_n, pathGraph_edges_length hL]; omega
  have h7 := theorem_7_pinned_forest_conj_beta (T := pathGraph L) (by rw [pathGraph_n]; exact hL)
    (isForest_pathGraph L) (validPinnedSet_nil _) hM' hdisj h_spec
  simpa [pinSwitches, restrictFalseList] using h7

/-- Theorem 7 wrapper for penultimate-pinned `pathGraph L` (`L ≥ 3`) conjoined with disjoint `h`. -/
theorem conj_pathGraph_pin_penultimate_lb {L M beta_h : Nat} (hL : 3 ≤ L) {h : BoolFn Nat}
    (hM : 2 * L - 1 ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (restrictFn (protectedFn (pathGraph L)) (L - 2) false)) (beta_h + (pathGraph L).phi - 1) := by
  have hM' : (pathGraph L).n + (pathGraph L).edges.length ≤ M := by
    rw [pathGraph_n, pathGraph_edges_length (by omega)]; omega
  have h7 := theorem_7_pinned_forest_conj_beta (T := pathGraph L) (by rw [pathGraph_n]; omega)
    (isForest_pathGraph L) (validPinnedSet_pathGraph_penultimate hL) hM' hdisj h_spec
  simpa [pinSwitches, restrictFalseList] using h7

/-! ## Section 3: Theorem 6(1) — Elementary 6-Line Disjoint `K(F_1)` Bound (`beta + 7`) -/

/-- Helper: `FcLB (conj h (fun env => env x || env y)) (beta_h + 1)` under unified `h_spec`. -/
theorem conj_clause2_lb {x y M beta_h : Nat} (hxy : x ≠ y) (hxM : x < M) (hyM : y < M)
    {h : BoolFn Nat} (hdisj : ∀ z < M, ¬ DependsOn h z)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (fun env => env x || env y)) (beta_h + 1) := by
  rcases h_spec with ⟨rfl, rfl⟩ | ⟨B_h, hnc_h, hlb_h, rfl⟩
  · apply fcLB_of_eq (f := fun env => env x || env y) _ (fun env => by simp [conj])
    intro C hwf hev
    have hnd : [x, y].Nodup := by simp [hxy]
    have hess : ∀ z ∈ [x, y], DependsOn (fun env => env x || env y) z := by
      intro z hz; simp at hz
      rcases hz with rfl | rfl
      · exact ⟨fun _ => false, by simp [update]⟩
      · exact ⟨fun _ => false, by simp [update]⟩
    have := ess_rule hnd hess C hwf hev; simp at this; exact this
  · exact fcLB_mono (lemma_P1_clause hxy hnc_h (hdisj x hxM) (hdisj y hyM) hlb_h) (by omega)

/-- Helper: `FcLB (conj h (fun env => (env x || env e) && (env y || env e))) (beta_h + 2)` under unified `h_spec`. -/
theorem conj_K2_clause_lb {x y e M beta_h : Nat} (hxy : x ≠ y) (hxe : x ≠ e) (hye : y ≠ e)
    (hxM : x < M) (hyM : y < M) (heM : e < M)
    {h : BoolFn Nat} (hdisj : ∀ z < M, ¬ DependsOn h z)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (fun env => (env x || env e) && (env y || env e))) (beta_h + 2) := by
  rcases h_spec with ⟨rfl, rfl⟩ | ⟨B_h, hnc_h, hlb_h, rfl⟩
  · apply fcLB_of_eq (f := fun env => (env x || env e) && (env y || env e)) _ (fun env => by simp [conj])
    intro C hwf hev
    have hnd : [x, y, e].Nodup := by simp [hxy, hxe, hye]
    have hess : ∀ z ∈ [x, y, e], DependsOn (fun env => (env x || env e) && (env y || env e)) z := by
      intro z hz; simp at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨fun w => w == y, by simp [update, Ne.symm hxy, Ne.symm hxe, Ne.symm hye]⟩
      · exact ⟨fun w => w == x, by simp [update, hxy, Ne.symm hxe, Ne.symm hye]⟩
      · exact ⟨fun _ => false, by simp [update, hxe, hye]⟩
    have := ess_rule hnd hess C hwf hev; simp at this; exact this
  · have hres := lemma_P1_K2 hxy hxe hye hnc_h (hdisj x hxM) (hdisj y hyM) (hdisj e heM) hlb_h
    apply fcLB_of_eq (fcLB_mono hres (by omega))
    intro env; simp [conj, Bool.and_assoc]

/-- **Theorem 6(1) (`t6_disjoint_KF1_lb`):**
    Elementary 6-line `SPLIT_2(t)` + `SPLIT_2(x_1)` proof (NO `NON_RO`!) of
    `FcLB (conj h (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false)) (beta_h + 7)`! -/
theorem t6_disjoint_KF1_lb {h : BoolFn Nat} {M beta_h : Nat}
    (hM : 8 ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false)) (beta_h + 7) := by
  have hh_sat : ∃ env_h, h env_h = true := by
    rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
    · exact ⟨fun _ => true, rfl⟩
    · exact exists_true_of_nonConst hnc
  rcases hh_sat with ⟨env_h, henv_h⟩
  -- Step 1: `Q env := h env && (env 5 || env 4) && (env 4 || env 7) && (env 3 || env 7)` has `FcLB ≥ beta_h + 4`!
  let Q : BoolFn Nat := conj h (fun env => (env 5 || env 4) && ((env 4 || env 7) && (env 3 || env 7)))
  have hlb_Q : FcLB Q (beta_h + 4) := by
    have hdep5 : DependsOn Q 5 := by
      let env := patchEnv env_h M (fun y => y == 7 || y == 3)
      refine ⟨env, ?_⟩
      simp only [Q, conj]
      rw [eval_h_update_lt hdisj env (by omega : 5 < M) false,
          eval_h_update_lt hdisj env (by omega : 5 < M) true,
          eval_h_patchEnv hdisj, henv_h]
      simp [env, update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
    -- `Q|_{5 = false}`: `PIN_1(4 = true)` leaves `conj h (env 3 || env 7)` (`≥ beta_h + 1`) → `≥ beta_h + 2`!
    have hQ0 : FcLB (restrictFn Q 5 false) (beta_h + 2) := by
      have hdep4 : DependsOn (restrictFn Q 5 false) 4 := by
        let env := patchEnv env_h M (fun y => y == 7 || y == 3)
        refine ⟨env, ?_⟩
        simp only [restrictFn, Q, conj]
        rw [eval_h_update_lt hdisj _ (by omega : 5 < M) false,
            eval_h_update_lt hdisj _ (by omega : 5 < M) false,
            eval_h_update_lt hdisj env (by omega : 4 < M) false,
            eval_h_update_lt hdisj env (by omega : 4 < M) true,
            eval_h_patchEnv hdisj, henv_h]
        simp [env, update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
              patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
      have heq0 : restrictFn (restrictFn Q 5 false) 4 true = conj h (fun env => env 3 || env 7) := by
        funext env; simp only [restrictFn, Q, conj]
        rw [eval_h_update_lt hdisj _ (by omega : 5 < M) false,
            eval_h_update_lt hdisj env (by omega : 4 < M) true]
        simp [update]
      have hnc0 : NonConst (conj h (fun env => env 3 || env 7)) := by
        refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
        simp only [conj, eval_h_patchEnv hdisj, henv_h,
                   patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
                   patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
        simp
      have hlb0 := conj_clause2_lb (x := 3) (y := 7) (by omega) (by omega) (by omega) hdisj h_spec
      exact pin1_add hdep4 (by rw [heq0]; exact hnc0) (by rw [heq0]; exact hlb0)
    -- `Q|_{5 = true}` = `conj h ((env 4 || env 7) && (env 3 || env 7))` (`≥ beta_h + 2`)!
    have heq1 : restrictFn Q 5 true = conj h (fun env => (env 4 || env 7) && (env 3 || env 7)) := by
      funext env; simp only [restrictFn, Q, conj]
      rw [eval_h_update_lt hdisj env (by omega : 5 < M) true]; simp [update]
    have hQ1 : FcLB (restrictFn Q 5 true) (beta_h + 2) := by
      rw [heq1]; exact conj_K2_clause_lb (x := 4) (y := 3) (e := 7) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hdisj h_spec
    have hncQ0 : NonConst (restrictFn Q 5 false) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [restrictFn, Q, conj, eval_h_update_lt hdisj _ (by omega : 5 < M) false,
                 eval_h_patchEnv hdisj, henv_h]
      simp [update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
    have hncQ1 : NonConst (restrictFn Q 5 true) := by
      rw [heq1]
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [conj, eval_h_patchEnv hdisj, henv_h,
                 patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
                 patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
                 patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
      simp
    exact fcLB_mono (split2_add hdep5 hncQ0 hncQ1 hQ0 hQ1) (by omega)
  -- Step 2: Characterize `H := conj h (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false)`!
  let H := conj h (restrictFn (restrictFn (protectedFn (cycleGraph 4)) 0 false) 1 false)
  have hH_eq : H = conj h (fun env => (env 4 || env 7) && (env 5 || env 4) && (env 2 || env 6 || env 5) && (env 3 || env 7 || env 6)) := by
    funext env; simp only [H, conj]; congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [restrictFn, Bool.and_eq_true, Bool.or_eq_true]
    rw [protectedFn_cycleGraph_iff (by omega)]
    constructor
    · intro hc
      have c0 := hc 0 (by omega); have c1 := hc 1 (by omega)
      have c2 := hc 2 (by omega); have c3 := hc 3 (by omega)
      simp [update] at c0 c1 c2 c3
      refine ⟨⟨⟨c0, ?_⟩, ?_⟩, ?_⟩
      · rcases c1 with a | b; exact Or.inl a; exact Or.inr b
      · rcases c2 with a | b | c; exact Or.inl (Or.inl a); exact Or.inl (Or.inr b); exact Or.inr c
      · rcases c3 with a | b | c; exact Or.inl (Or.inl a); exact Or.inl (Or.inr b); exact Or.inr c
    · rintro ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ v hv
      have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv4 with rfl | rfl | rfl | rfl
      · rcases c0 with a | b; exact Or.inr (Or.inl (by simp [update, a])); exact Or.inr (Or.inr (by simp [update, b]))
      · rcases c1 with a | b; exact Or.inr (Or.inl (by simp [update, a])); exact Or.inr (Or.inr (by simp [update, b]))
      · rcases c2 with (a | b) | c
        · exact Or.inl (by simp [update, a])
        · exact Or.inr (Or.inl (by simp [update, b]))
        · exact Or.inr (Or.inr (by simp [update, c]))
      · rcases c3 with (a | b) | c
        · exact Or.inl (by simp [update, a])
        · exact Or.inr (Or.inl (by simp [update, b]))
        · exact Or.inr (Or.inr (by simp [update, c]))
  -- Apply `SPLIT_2(2)` on `H`!
  change FcLB H (beta_h + 7)
  rw [hH_eq]
  let H' := conj h (fun env => (env 4 || env 7) && (env 5 || env 4) && (env 2 || env 6 || env 5) && (env 3 || env 7 || env 6))
  change FcLB H' (beta_h + 7)
  have hdep2 : DependsOn H' 2 := by
    let env := patchEnv env_h M (fun y => y == 4 || y == 3 || y == 7)
    refine ⟨env, ?_⟩
    simp only [H', conj]
    rw [eval_h_update_lt hdisj env (by omega : 2 < M) false,
        eval_h_update_lt hdisj env (by omega : 2 < M) true,
        eval_h_patchEnv hdisj, henv_h]
    simp [env, update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (6 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
  have hncQ : NonConst Q := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [Q, conj, eval_h_patchEnv hdisj, henv_h,
               patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
               patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
               patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
               patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
    simp
  -- Branch `2 = true`: `PIN_1(6 = false)` leaves `Q` (`≥ beta_h + 4`) → `≥ beta_h + 5`!
  have hH1 : FcLB (restrictFn H' 2 true) (beta_h + 5) := by
    have hdep6 : DependsOn (restrictFn H' 2 true) 6 := by
      let env := patchEnv env_h M (fun y => y == 4)
      refine ⟨env, ?_⟩
      simp only [restrictFn, H', conj]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) true,
          eval_h_update_lt hdisj _ (by omega : 2 < M) true,
          eval_h_update_lt hdisj env (by omega : 6 < M) false,
          eval_h_update_lt hdisj env (by omega : 6 < M) true,
          eval_h_patchEnv hdisj, henv_h]
      simp [env, update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
    have heq : restrictFn (restrictFn H' 2 true) 6 false = Q := by
      funext env; simp only [restrictFn, H', Q, conj]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) true,
          eval_h_update_lt hdisj env (by omega : 6 < M) false]
      simp [update]
      cases env 4 <;> cases env 5 <;> cases env 7 <;> cases env 3 <;> rfl
    exact pin1_add hdep6 (by rw [heq]; exact hncQ) (by rw [heq]; exact hlb_Q)
  -- Branch `2 = false`: `PIN_1(3 = true)` leaves `Q` under swap `φ` (`5 ↔ 7, 3 ↔ 6`) (`≥ beta_h + 4`) → `≥ beta_h + 5`!
  have hH0 : FcLB (restrictFn H' 2 false) (beta_h + 5) := by
    have hdep3 : DependsOn (restrictFn H' 2 false) 3 := by
      let env := patchEnv env_h M (fun y => y == 4 || y == 5)
      refine ⟨env, ?_⟩
      simp only [restrictFn, H', conj]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
          eval_h_update_lt hdisj _ (by omega : 2 < M) false,
          eval_h_update_lt hdisj env (by omega : 3 < M) false,
          eval_h_update_lt hdisj env (by omega : 3 < M) true,
          eval_h_patchEnv hdisj, henv_h]
      simp [env, update, patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (6 : Nat) < M by omega),
            patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
    let φ : Nat → Nat := fun y =>
      if y = 5 then 7 else if y = 7 then 5 else if y = 6 then 3 else if y = 3 then 6 else y
    have heq : ∀ env, restrictFn (restrictFn H' 2 false) 3 true (fun y => env (φ y)) = Q env := by
      intro env; simp only [restrictFn, H', Q, conj]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
          eval_h_update_lt hdisj _ (by omega : 3 < M) true]
      have hh : h (fun y => env (φ y)) = h env :=
        eq_of_agree_ge M hdisj (fun y => env (φ y)) env (fun y hy => by simp [φ, show y ≠ 5 by omega, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 3 by omega])
      rw [hh]; congr 1
      simp [update, φ]
      cases env 4 <;> cases env 5 <;> cases env 7 <;> cases env 3 <;> rfl
    exact pin1_add hdep3 (nonConst_of_var_equiv φ hncQ heq) (fcLB_of_var_equiv φ hlb_Q heq)
  have hnc0 : NonConst (restrictFn H' 2 false) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [restrictFn, H', conj, eval_h_update_lt hdisj _ (by omega : 2 < M) false,
               eval_h_patchEnv hdisj, henv_h]
    simp [update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (6 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
  have hnc1 : NonConst (restrictFn H' 2 true) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [restrictFn, H', conj, eval_h_update_lt hdisj _ (by omega : 2 < M) true,
               eval_h_patchEnv hdisj, henv_h]
    simp [update, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (4 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (5 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (6 : Nat) < M by omega),
          patchEnv_lt env_h M _ (show (7 : Nat) < M by omega)]
  exact fcLB_mono (split2_add hdep2 hnc0 hnc1 hH0 hH1) (by omega)

/-! ## Section 4: Theorem 6(3) — Disjoint Lemma 4A & Even Cycle Conjunction (`k ≥ 2`) -/

/-- Helper: `h (fun y => env (φ y)) = h env` when `φ` is identity on `y ≥ M`. -/
theorem eval_h_comp_id_ge {h : BoolFn Nat} {M : Nat} (hdisj : ∀ x < M, ¬ DependsOn h x)
    {φ : Nat → Nat} (hid : ∀ y, M ≤ y → φ y = y) (env : Nat → Bool) :
    h (fun y => env (φ y)) = h env :=
  eq_of_agree_ge M hdisj (fun y => env (φ y)) env (fun y hy => by rw [hid y hy])

/-- Disjoint lifting of Lemma 4A Claim 1:
    `FcLB (conj h (restrictFn (restrictFn (protectedFn (cycleGraph (2*k))) 0 false) 1 false)) (beta_h + 5*k - 4)`. -/
theorem t6_disjoint_lemma_4A_claim1 {k M beta_h : Nat} (hk : 2 ≤ k) {h : BoolFn Nat}
    (hM : 4 * k ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (restrictFn (restrictFn (protectedFn (cycleGraph (2 * k))) 0 false) 1 false))
      (beta_h + 5 * k - 4) := by
  by_cases hk2 : k = 2
  · subst hk2; exact fcLB_mono (t6_disjoint_KF1_lb (by omega) hdisj h_spec) (by omega)
  · have hk3 : 3 ≤ k := by omega
    have hh_sat : ∃ env_h, h env_h = true := by
      rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
      · exact ⟨fun _ => true, rfl⟩
      · exact exists_true_of_nonConst hnc
    rcases hh_sat with ⟨env_h, henv_h⟩
    let m := 2 * k
    have hm6 : 6 ≤ m := by omega
    have hm_ne : ∀ a < 5, ∀ b, m + b ≠ a := fun a ha b => by omega
    let C_fn := restrictFn (restrictFn (protectedFn (cycleGraph m)) 0 false) 1 false
    let L_k := conj h C_fn
    -- Helper: `h` commutes with updates at `< M`!
    have hdep_x2 : DependsOn L_k 2 := by
      let env := patchEnv env_h M (fun y => y != m + 1 && y != m + 2)
      refine ⟨env, ?_⟩
      simp only [L_k, C_fn, conj, restrictFn]
      rw [eval_h_update_lt hdisj env (by omega : 2 < M) false,
          eval_h_update_lt hdisj env (by omega : 2 < M) true,
          eval_h_patchEnv hdisj, henv_h]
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
            simp [env, patchEnv_lt env_h M _ (show m + 2 < M by omega)] at b
          · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                update_other _ (hm_ne 2 (by omega) 1)] at c
            simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega)] at c
      have ht : protectedFn (cycleGraph m) (update (update (update env 2 true) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv
        by_cases hv0 : v = 0
        · subst hv0; right; left
          rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
              update_other _ (hm_ne 2 (by omega) 0)]
          simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
        · by_cases hv1 : v = 1
          · subst hv1; right; right
            have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
            rw [hp1, update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)]
            simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
          · by_cases hv2 : v = 2
            · subst hv2; left; simp [update]
            · left; simp [update, env, hv0, hv1, hv2, patchEnv_lt env_h M _ (show v < M by omega),
                          show v ≠ m + 1 by omega, show v ≠ m + 2 by omega]
      rw [hf, ht]; simp
    -- Helper: lift any `φ_raw` on `< 2*m` to `φ y := if y < 2 * m then φ_raw y else y`!
    -- Branch 1 (`x_2 = true`): `PIN_1(e_2 = false)` → `conj h (pathGraph (m - 1) pinned at m - 3)` (`≥ beta_h + 5k - 6`)!
    have hbr1 : FcLB (restrictFn L_k 2 true) (beta_h + 5 * k - 5) := by
      have hdep_e2 : DependsOn (restrictFn L_k 2 true) (m + 2) := by
        let env := patchEnv env_h M (fun y => y != 3 && y != m + 3)
        refine ⟨env, ?_⟩
        simp only [L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) true,
            eval_h_update_lt hdisj _ (by omega : 2 < M) true,
            eval_h_update_lt hdisj env (by omega : m + 2 < M) false,
            eval_h_update_lt hdisj env (by omega : m + 2 < M) true,
            eval_h_patchEnv hdisj, henv_h]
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
              simp [env, patchEnv_lt env_h M _ (show (3 : Nat) < M by omega)] at a
            · rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                  update_other _ (hm_ne 2 (by omega) 3), update_other _ (by omega : m + 3 ≠ m + 2)] at b
              simp [env, patchEnv_lt env_h M _ (show m + 3 < M by omega)] at b
            · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                  update_other _ (hm_ne 2 (by omega) 2), update_same] at c; cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update env (m + 2) true) 2 true) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [env, patchEnv_lt env_h M _ (show m < M by omega), show m ≠ 3 by omega]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (by omega : m + 1 ≠ m + 2)]
              simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega), show m ≠ 2 by omega]
            · by_cases hv2 : v = 2
              · subst hv2; left; simp [update]
              · by_cases hv3 : v = 3
                · subst hv3; right; right
                  have hp3 : (3 + m - 1) % m = 2 := by
                    have : 3 + m - 1 = m + 2 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp3, update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                      update_other _ (hm_ne 2 (by omega) 2), update_same]
                · left; simp [update, env, hv0, hv1, hv2, hv3, patchEnv_lt env_h M _ (show v < M by omega),
                              show v ≠ m + 2 by omega, show v ≠ m + 3 by omega]
        rw [hf, ht]; simp
      let L1 := m - 3 + 2
      let φ1 : Nat → Nat := fun y => if y < 2 * m then cycleSubpathPinPhi m 3 y else y
      have heq1 : ∀ env : Nat → Bool,
          restrictFn (restrictFn L_k 2 true) (m + 2) false (fun y => env (φ1 y)) =
          conj h (restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false) env := by
        intro env
        simp only [L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) true,
            eval_h_update_lt hdisj _ (by omega : m + 2 < M) false,
            eval_h_comp_id_ge hdisj (fun y hy => by simp [φ1, show ¬ (y < 2 * m) by omega])]
        congr 1
        apply Bool.eq_iff_iff.mpr
        change _ ↔ restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false env = true
        rw [← cycle_subpath_pin_equiv (m := m) (s := 3) (by omega) (by omega) (by omega) env]
        rw [protectedFn_cycleGraph_iff (by omega)]
        let base := update (update (update (update (fun y => env (φ1 y)) (m + 2) false) 2 true) 1 false) 0 false
        have hb_sw : ∀ v, 3 ≤ v → v < m → base v = env (cycleSubpathPinPhi m 3 v) := fun v hv1 hv2 => by
          dsimp only [base]
          rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
          simp [φ1, show v < 2 * m by omega]
        have hb_ed : ∀ j < m, j ≠ 2 → base (m + j) = env (cycleSubpathPinPhi m 3 (m + j)) := fun j hjm hj => by
          dsimp only [base]
          rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
              update_other _ (hm_ne 2 (by omega) j), update_other _ (by omega)]
          simp [φ1, show m + j < 2 * m by omega]
        have hb_e2 : base (m + 2) = false := by
          dsimp only [base]
          rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
              update_other _ (hm_ne 2 (by omega) 2), update_same]
        change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
        constructor
        · intro hc v hv hvs
          rcases hc v hv with hsw | he1 | he2
          · left
            rcases hvs with h3 | rfl | rfl
            · rw [hb_sw v h3 hv] at hsw; simp [show ¬ (v = 0 ∨ v = 1) by omega]; exact hsw
            · simp [base, update] at hsw
            · simp [base, update] at hsw
          · right; left; rw [hb_ed v hv (by omega)] at he1; exact he1
          · right; right
            have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
            by_cases hp2 : (v + m - 1) % m = 2
            · rw [hp2, hb_e2] at he2; cases he2
            · rw [hb_ed _ hpm hp2] at he2; simp [show (v + m - 1) % m ≠ 3 - 1 by omega]; exact he2
        · intro hc v hv
          by_cases hv2 : v = 2
          · subst hv2; left; simp [base, update]
          · have hvs : 3 ≤ v ∨ v = 0 ∨ v = 1 := by omega
            rcases hc v hv hvs with hsw | he1 | he2
            · left
              rcases hvs with h3 | rfl | rfl
              · simp [show ¬ (v = 0 ∨ v = 1) by omega] at hsw; rw [hb_sw v h3 hv]; exact hsw
              · simp at hsw
              · simp at hsw
            · right; left; rw [hb_ed v hv hv2]; exact he1
            · right; right
              have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
              by_cases hp2 : (v + m - 1) % m = 2
              · simp [hp2] at he2
              · simp [show (v + m - 1) % m ≠ 3 - 1 by omega] at he2; rw [hb_ed _ hpm hp2]; exact he2
      have hlb_p := conj_pathGraph_pin_penultimate_lb (L := L1) (by omega) (by dsimp only [L1, m]; omega) hdisj h_spec
      have hphi_p : (pathGraph L1).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
      have hnc_p : NonConst (conj h (restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false)) := by
        refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
        simp only [conj, restrictFn, eval_h_patchEnv hdisj, henv_h]
        have hf : protectedFn (pathGraph L1) (update (patchEnv env_h M (fun _ => false)) (L1 - 2) false) = false := by
          cases hc : protectedFn (pathGraph L1) (update (patchEnv env_h M (fun _ => false)) (L1 - 2) false)
          · rfl
          · exfalso
            rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b⟩ | ⟨c, _⟩
            · simp [update, show (0 : Nat) ≠ L1 - 2 by omega, patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
            · simp [update, patchEnv_lt env_h M _ (show L1 < M by omega)] at b
            · omega
        have ht : protectedFn (pathGraph L1) (update (patchEnv env_h M (fun _ => true)) (L1 - 2) false) = true := by
          apply (protectedFn_pathGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv' : v = L1 - 2
          · subst hv'; right; left
            exact ⟨by omega, by simp [update,
                                      patchEnv_lt env_h M _ (show L1 + (L1 - 2) < M by omega)]⟩
          · left; simp [update, hv', patchEnv_lt env_h M _ (show v < M by omega)]
        rw [hf, ht]; simp
      rw [hphi_p] at hlb_p
      have hres := pin1_add hdep_e2 (nonConst_of_var_equiv φ1 hnc_p heq1)
        (fcLB_of_var_equiv φ1 hlb_p heq1)
      exact fcLB_mono hres (by omega)
    -- Branch 2 (`x_2 = false`): `PIN_1(x_3 = true)` + `PIN_1(e_3 = false)` + `SPLIT_2(e_2)` (`≥ beta_h + 5k - 5`)!
    have hbr0 : FcLB (restrictFn L_k 2 false) (beta_h + 5 * k - 5) := by
      let L2 := restrictFn L_k 2 false
      have hdep_x3 : DependsOn L2 3 := by
        let env := patchEnv env_h M (fun y => y != m + 2 && y != m + 3)
        refine ⟨env, ?_⟩
        simp only [L2, L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj env (by omega : 3 < M) false,
            eval_h_update_lt hdisj env (by omega : 3 < M) true,
            eval_h_patchEnv hdisj, henv_h]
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
              simp [env, patchEnv_lt env_h M _ (show m + 3 < M by omega)] at b
            · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                  update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2)] at c
              simp [env, patchEnv_lt env_h M _ (show m + 2 < M by omega)] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update env 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0)]
            simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1)]
              simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega)]
            · by_cases hv2 : v = 2
              · subst hv2; right; right
                have hp2 : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1)]
                simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega)]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, env, hv0, hv1, hv2, hv3, patchEnv_lt env_h M _ (show v < M by omega),
                              show v ≠ m + 2 by omega, show v ≠ m + 3 by omega]
        rw [hf, ht]; simp
      have hdep_e3 : DependsOn (restrictFn L2 3 true) (m + 3) := by
        let env := patchEnv env_h M (fun y => y != 4 && y != m + 4)
        refine ⟨env, ?_⟩
        simp only [L2, L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj env (by omega : m + 3 < M) false,
            eval_h_update_lt hdisj env (by omega : m + 3 < M) true,
            eval_h_patchEnv hdisj, henv_h]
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
              simp [env, patchEnv_lt env_h M _ (show (4 : Nat) < M by omega)] at a
            · rw [update_other _ (hm_ne 0 (by omega) 4), update_other _ (hm_ne 1 (by omega) 4),
                  update_other _ (hm_ne 2 (by omega) 4), update_other _ (hm_ne 3 (by omega) 4),
                  update_other _ (by omega : m + 4 ≠ m + 3)] at b
              simp [env, patchEnv_lt env_h M _ (show m + 4 < M by omega)] at b
            · rw [update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                  update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same] at c; cases c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update env (m + 3) true) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3)]
            simp [env, patchEnv_lt env_h M _ (show m < M by omega), show m ≠ 4 by omega]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3)]
              simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega), show m ≠ 3 by omega]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3)]
                simp [env, patchEnv_lt env_h M _ (show m + 2 < M by omega), show m ≠ 2 by omega]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · by_cases hv4 : v = 4
                  · subst hv4; right; right
                    have hp4 : (4 + m - 1) % m = 3 := by
                      have : 4 + m - 1 = m + 3 := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [hp4, update_other _ (hm_ne 0 (by omega) 3), update_other _ (hm_ne 1 (by omega) 3),
                        update_other _ (hm_ne 2 (by omega) 3), update_other _ (hm_ne 3 (by omega) 3), update_same]
                  · left; simp [update, env, hv0, hv1, hv2, hv3, hv4, patchEnv_lt env_h M _ (show v < M by omega),
                                show v ≠ m + 3 by omega, show v ≠ m + 4 by omega]
        rw [hf, ht]; simp
      let Mk := restrictFn (restrictFn L2 3 true) (m + 3) false
      have hdep_e2 : DependsOn Mk (m + 2) := by
        let env := patchEnv env_h M (fun y => y != m + 1)
        refine ⟨env, ?_⟩
        simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
            eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
            eval_h_update_lt hdisj env (by omega : m + 2 < M) false,
            eval_h_update_lt hdisj env (by omega : m + 2 < M) true,
            eval_h_patchEnv hdisj, henv_h]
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
                  update_other _ (by omega : m + 2 ≠ m + 3), update_same] at b; cases b
            · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)] at c
              simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega)] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update env (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
          · by_cases hv1 : v = 1
            · subst hv1; right; right
              have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
              rw [hp1, update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
              simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same]
              · by_cases hv3 : v = 3
                · subst hv3; left; simp [update]
                · left; simp [update, env, hv0, hv1, hv2, hv3, patchEnv_lt env_h M _ (show v < M by omega),
                              show v ≠ m + 3 by omega, show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
        rw [hf, ht]; simp
      -- Sub-branch `e_2 = false`: `PIN_1(e_1 = true)` → `conj h (pathGraph (m - 3))` (`≥ beta_h + 5k - 10`) → `≥ beta_h + 5k - 9`!
      have hMk0 : FcLB (restrictFn Mk (m + 2) false) (beta_h + 5 * k - 9) := by
        have hdep_e1 : DependsOn (restrictFn Mk (m + 2) false) (m + 1) := by
          let env := patchEnv env_h M (fun _ => true)
          refine ⟨env, ?_⟩
          simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
          rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : 3 < M) true,
              eval_h_update_lt hdisj _ (by omega : 3 < M) true,
              eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 2 < M) false,
              eval_h_update_lt hdisj env (by omega : m + 1 < M) false,
              eval_h_update_lt hdisj env (by omega : m + 1 < M) true,
              eval_h_patchEnv hdisj, henv_h]
          have hf : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (update env (m + 1) false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
            cases hc : protectedFn (cycleGraph m)
                (update (update (update (update (update (update (update env (m + 1) false) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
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
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same] at b; cases b
              · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2),
                    update_same] at c; cases c
          have ht : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (update env (m + 1) true) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
            apply (protectedFn_cycleGraph_iff (by omega) _).mpr
            intro v hv
            by_cases hv0 : v = 0
            · subst hv0; right; left
              rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2),
                  update_other _ (by omega : m + 0 ≠ m + 1)]
              simp [env, patchEnv_lt env_h M _ (show m < M by omega)]
            · by_cases hv1 : v = 1
              · subst hv1; right; left
                rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2), update_same]
              · by_cases hv2 : v = 2
                · subst hv2; right; right
                  have hp2 : (2 + m - 1) % m = 1 := by
                    have : 2 + m - 1 = m + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                      update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                      update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2), update_same]
                · by_cases hv3 : v = 3
                  · subst hv3; left; simp [update]
                  · left; simp [update, env, hv0, hv1, hv2, hv3, patchEnv_lt env_h M _ (show v < M by omega),
                                show v ≠ m + 3 by omega, show v ≠ m + 2 by omega, show v ≠ m + 1 by omega]
          rw [hf, ht]; simp
        let L0 := m - 4 + 1
        let φ0 : Nat → Nat := fun y => if y < 2 * m then cycleSubpathFullPhi m 4 y else y
        have heq0 : ∀ env : Nat → Bool,
            restrictFn (restrictFn Mk (m + 2) false) (m + 1) true (fun y => env (φ0 y)) =
            conj h (protectedFn (pathGraph L0)) env := by
          intro env; simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
          rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : 3 < M) true,
              eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 1 < M) true,
              eval_h_comp_id_ge hdisj (fun y hy => by simp [φ0, show ¬ (y < 2 * m) by omega])]
          congr 1; apply Bool.eq_iff_iff.mpr
          rw [← cycle_subpath_full_equiv (m := m) (s := 4) (by omega) (by omega) (by omega) env]
          rw [protectedFn_cycleGraph_iff (by omega)]
          let base := update (update (update (update (update (update (update (fun y => env (φ0 y))
            (m + 1) true) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false
          have hb_sw : ∀ v, 4 ≤ v → v < m → base v = env (cycleSubpathFullPhi m 4 v) := fun v hv1 hv2 => by
            dsimp only [base]
            rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega)]
            simp [φ0, show v < 2 * m by omega]
          have hb_ed : ∀ j < m, j ≠ 1 → j ≠ 2 → j ≠ 3 → base (m + j) = env (cycleSubpathFullPhi m 4 (m + j)) := fun j hjm h1 h2 h3 => by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
                update_other _ (hm_ne 2 (by omega) j), update_other _ (hm_ne 3 (by omega) j),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
            simp [φ0, show m + j < 2 * m by omega]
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
          · intro hc v hv hvs
            rcases hc v hv with hsw | he1 | he2
            · left; rcases hvs with h4 | rfl
              · rw [hb_sw v h4 hv] at hsw; simp [show v ≠ 0 by omega]; exact hsw
              · simp [base, update] at hsw
            · right; left; rw [hb_ed v hv (by omega) (by omega) (by omega)] at he1; exact he1
            · right; right
              have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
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
                rw [hb_ed _ hpm hp_ne12.1 hp_ne12.2 hp3] at he2; simp [show (v + m - 1) % m ≠ 4 - 1 by omega]; exact he2
          · intro hc v hv
            by_cases hv3 : v = 3; · subst hv3; left; simp [base, update]
            · by_cases hv1 : v = 1; · subst hv1; right; left; exact hb_e1
              · by_cases hv2 : v = 2
                · subst hv2; right; right
                  have hp2 : (2 + m - 1) % m = 1 := by
                    have : 2 + m - 1 = m + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp2]; exact hb_e1
                · have hvs : 4 ≤ v ∨ v = 0 := by omega
                  rcases hc v hv hvs with hsw | he1 | he2
                  · left; rcases hvs with h4 | rfl
                    · simp [show v ≠ 0 by omega] at hsw; rw [hb_sw v h4 hv]; exact hsw
                    · simp at hsw
                  · right; left; rw [hb_ed v hv hv1 hv2 hv3]; exact he1
                  · right; right
                    have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
                    by_cases hp3 : (v + m - 1) % m = 3; · simp [hp3] at he2
                    · have hp_ne12 : (v + m - 1) % m ≠ 1 ∧ (v + m - 1) % m ≠ 2 := by
                        rcases hvs with h4 | rfl
                        · have hprev : (v + m - 1) % m = v - 1 := by
                            have : v + m - 1 = m + (v - 1) := by omega
                            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                          rw [hprev]; omega
                        · have hprev : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                          rw [hprev]; omega
                      simp [show (v + m - 1) % m ≠ 4 - 1 by omega] at he2
                      rw [hb_ed _ hpm hp_ne12.1 hp_ne12.2 hp3]; exact he2
        have hlb0 := conj_pathGraph_lb (L := L0) (by omega) (by dsimp only [L0, m]; omega) hdisj h_spec
        have hphi0 : (pathGraph L0).phi = 5 * k - 10 := by rw [pathGraph_phi (by omega)]; dsimp only [L0, m]; omega
        have hnc0 : NonConst (conj h (protectedFn (pathGraph L0))) := by
          refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
          simp only [conj, eval_h_patchEnv hdisj, henv_h]
          have hf : protectedFn (pathGraph L0) (patchEnv env_h M (fun _ => false)) = false := by
            cases hc : protectedFn (pathGraph L0) (patchEnv env_h M (fun _ => false))
            · rfl
            · exfalso
              rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b⟩ | ⟨c, _⟩
              · simp [patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
              · simp [patchEnv_lt env_h M _ (show L0 < M by omega)] at b
              · omega
          have ht : protectedFn (pathGraph L0) (patchEnv env_h M (fun _ => true)) = true :=
            (protectedFn_pathGraph_iff (by omega) _).mpr (fun v hv => Or.inl (by simp [patchEnv_lt env_h M _ (show v < M by omega)]))
          rw [hf, ht]; simp
        rw [hphi0] at hlb0
        have hres := pin1_add hdep_e1 (nonConst_of_var_equiv φ0 hnc0 heq0)
          (fcLB_of_var_equiv φ0 hlb0 heq0)
        exact fcLB_mono hres (by omega)
      -- Sub-branch `e_2 = true`: `conj h (pathGraph (m - 2) pinned at m - 4)` (`≥ beta_h + 5k - 9`)!
      have hMk1 : FcLB (restrictFn Mk (m + 2) true) (beta_h + 5 * k - 9) := by
        let L1 := m - 4 + 2
        let φ1 : Nat → Nat := fun y => if y < 2 * m then cycleSubpathPinPhi m 4 y else y
        have heq1 : ∀ env : Nat → Bool,
            restrictFn Mk (m + 2) true (fun y => env (φ1 y)) =
            conj h (restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false) env := by
          intro env; simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
          rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false,
              eval_h_update_lt hdisj _ (by omega : 3 < M) true,
              eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
              eval_h_update_lt hdisj _ (by omega : m + 2 < M) true,
              eval_h_comp_id_ge hdisj (fun y hy => by simp [φ1, show ¬ (y < 2 * m) by omega])]
          congr 1; apply Bool.eq_iff_iff.mpr
          change _ ↔ restrictFn (protectedFn (pathGraph L1)) (L1 - 2) false env = true
          rw [← cycle_subpath_pin_equiv (m := m) (s := 4) (by omega) (by omega) (by omega) env]
          rw [protectedFn_cycleGraph_iff (by omega)]
          let base := update (update (update (update (update (update (fun y => env (φ1 y))
            (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false
          have hb_sw : ∀ v, 4 ≤ v → v < m → base v = env (cycleSubpathPinPhi m 4 v) := fun v hv1 hv2 => by
            dsimp only [base]
            rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega),
                update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
            simp [φ1, show v < 2 * m by omega]
          have hb_ed : ∀ j < m, j ≠ 2 → j ≠ 3 → base (m + j) = env (cycleSubpathPinPhi m 4 (m + j)) := fun j hjm h2 h3 => by
            dsimp only [base]
            rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j),
                update_other _ (hm_ne 2 (by omega) j), update_other _ (hm_ne 3 (by omega) j),
                update_other _ (by omega), update_other _ (by omega)]
            simp [φ1, show m + j < 2 * m by omega]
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
          · intro hc v hv hvs
            rcases hc v hv with hsw | he1 | he2
            · left; rcases hvs with h4 | rfl | rfl
              · rw [hb_sw v h4 hv] at hsw; simp [show ¬ (v = 0 ∨ v = 1) by omega]; exact hsw
              · simp [base, update] at hsw
              · simp [base, update] at hsw
            · right; left; rw [hb_ed v hv (by omega) (by omega)] at he1; exact he1
            · right; right
              have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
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
                rw [hb_ed _ hpm hp_ne2 hp3] at he2; simp [show (v + m - 1) % m ≠ 4 - 1 by omega]; exact he2
          · intro hc v hv
            by_cases hv3 : v = 3; · subst hv3; left; simp [base, update]
            · by_cases hv2 : v = 2; · subst hv2; right; left; exact hb_e2
              · have hvs : 4 ≤ v ∨ v = 0 ∨ v = 1 := by omega
                rcases hc v hv hvs with hsw | he1 | he2
                · left; rcases hvs with h4 | rfl | rfl
                  · simp [show ¬ (v = 0 ∨ v = 1) by omega] at hsw; rw [hb_sw v h4 hv]; exact hsw
                  · simp at hsw
                  · simp at hsw
                · right; left; rw [hb_ed v hv hv2 hv3]; exact he1
                · right; right
                  have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
                  by_cases hp3 : (v + m - 1) % m = 3; · simp [hp3] at he2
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
                    rw [hb_ed _ hpm hp_ne2 hp3]; exact he2
        have hlb1 := conj_pathGraph_pin_penultimate_lb (L := L1) (by omega) (by dsimp only [L1, m]; omega) hdisj h_spec
        have hphi1 : (pathGraph L1).phi = 5 * k - 8 := by rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
        exact fcLB_of_var_equiv φ1 (fcLB_mono hlb1 (by rw [hphi1]; omega)) heq1
      have hnc_Mk0 : NonConst (restrictFn Mk (m + 2) false) := by
        refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
        simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false, eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true, eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj _ (by omega : m + 3 < M) false, eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
            eval_h_update_lt hdisj _ (by omega : m + 2 < M) false, eval_h_update_lt hdisj _ (by omega : m + 2 < M) false,
            eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (patchEnv env_h M (fun _ => false)) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (patchEnv env_h M (fun _ => false)) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)] at b
              simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
            · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                  update_other _ (hm_ne 2 (by omega) _), update_other _ (hm_ne 3 (by omega) _),
                  update_other _ (by omega : m + (m - 1) ≠ m + 3), update_other _ (by omega : m + (m - 1) ≠ m + 2)] at c
              simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (patchEnv env_h M (fun _ => true)) (m + 2) false) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [patchEnv_lt env_h M _ (show m < M by omega)]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
              simp [patchEnv_lt env_h M _ (show m + 1 < M by omega)]
            · by_cases hv2 : v = 2
              · subst hv2; right; right
                have hp2 : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                    update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                    update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
                simp [patchEnv_lt env_h M _ (show m + 1 < M by omega)]
              · by_cases hv3 : v = 3; · subst hv3; left; simp [update]
                · left; simp [update, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega,
                              patchEnv_lt env_h M _ (show v < M by omega)]
        rw [hf, ht]; simp
      have hnc_Mk1 : NonConst (restrictFn Mk (m + 2) true) := by
        refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
        simp only [Mk, L2, L_k, C_fn, conj, restrictFn]
        rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false, eval_h_update_lt hdisj _ (by omega : 2 < M) false,
            eval_h_update_lt hdisj _ (by omega : 3 < M) true, eval_h_update_lt hdisj _ (by omega : 3 < M) true,
            eval_h_update_lt hdisj _ (by omega : m + 3 < M) false, eval_h_update_lt hdisj _ (by omega : m + 3 < M) false,
            eval_h_update_lt hdisj _ (by omega : m + 2 < M) true, eval_h_update_lt hdisj _ (by omega : m + 2 < M) true,
            eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
        have hf : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (patchEnv env_h M (fun _ => false)) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = false := by
          cases hc : protectedFn (cycleGraph m)
              (update (update (update (update (update (update (patchEnv env_h M (fun _ => false)) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false)
          · rfl
          · exfalso
            rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
            · simp [update] at a
            · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                  update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                  update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)] at b
              simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
            · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                  update_other _ (hm_ne 2 (by omega) _), update_other _ (hm_ne 3 (by omega) _),
                  update_other _ (by omega : m + (m - 1) ≠ m + 3), update_other _ (by omega : m + (m - 1) ≠ m + 2)] at c
              simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
        have ht : protectedFn (cycleGraph m)
            (update (update (update (update (update (update (patchEnv env_h M (fun _ => true)) (m + 2) true) (m + 3) false) 3 true) 2 false) 1 false) 0 false) = true := by
          apply (protectedFn_cycleGraph_iff (by omega) _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; left
            rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0), update_other _ (hm_ne 3 (by omega) 0),
                update_other _ (by omega : m + 0 ≠ m + 3), update_other _ (by omega : m + 0 ≠ m + 2)]
            simp [patchEnv_lt env_h M _ (show m < M by omega)]
          · by_cases hv1 : v = 1
            · subst hv1; right; left
              rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1),
                  update_other _ (hm_ne 2 (by omega) 1), update_other _ (hm_ne 3 (by omega) 1),
                  update_other _ (by omega : m + 1 ≠ m + 3), update_other _ (by omega : m + 1 ≠ m + 2)]
              simp [patchEnv_lt env_h M _ (show m + 1 < M by omega)]
            · by_cases hv2 : v = 2
              · subst hv2; right; left
                rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                    update_other _ (hm_ne 2 (by omega) 2), update_other _ (hm_ne 3 (by omega) 2),
                    update_other _ (by omega : m + 2 ≠ m + 3), update_same]
              · by_cases hv3 : v = 3; · subst hv3; left; simp [update]
                · left; simp [update, hv0, hv1, hv2, hv3, show v ≠ m + 3 by omega, show v ≠ m + 2 by omega,
                              patchEnv_lt env_h M _ (show v < M by omega)]
        rw [hf, ht]; simp
      have hlb_Mk : FcLB Mk (beta_h + 5 * k - 7) :=
        fcLB_mono (split2_add hdep_e2 hnc_Mk0 hnc_Mk1 hMk0 hMk1) (by omega)
      have hres := pin1_add hdep_x3 (dependsOn_nonConst hdep_e3)
        (pin1_add hdep_e3 (dependsOn_nonConst hdep_e2) hlb_Mk)
      exact fcLB_mono hres (by omega)
    have hnc0 : NonConst (restrictFn L_k 2 false) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [L_k, C_fn, conj, restrictFn]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) false, eval_h_update_lt hdisj _ (by omega : 2 < M) false,
          eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => false)) 2 false) 1 false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => false)) 2 false) 1 false) 0 false)
        · rfl
        · exfalso
          rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
          · simp [update] at a
          · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)] at b
            simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
          · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                update_other _ (hm_ne 2 (by omega) _)] at c
            simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
      have ht : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => true)) 2 false) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv; right; left
        rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v),
            update_other _ (hm_ne 2 (by omega) v)]
        simp [patchEnv_lt env_h M _ (show m + v < M by omega)]
      rw [hf, ht]; simp
    have hnc1 : NonConst (restrictFn L_k 2 true) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [L_k, C_fn, conj, restrictFn]
      rw [eval_h_update_lt hdisj _ (by omega : 2 < M) true, eval_h_update_lt hdisj _ (by omega : 2 < M) true,
          eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => false)) 2 true) 1 false) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => false)) 2 true) 1 false) 0 false)
        · rfl
        · exfalso
          rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
          · simp [update] at a
          · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
                update_other _ (hm_ne 2 (by omega) 0)] at b
            simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
          · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _),
                update_other _ (hm_ne 2 (by omega) _)] at c
            simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
      have ht : protectedFn (cycleGraph m) (update (update (update (patchEnv env_h M (fun _ => true)) 2 true) 1 false) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv; right; left
        rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v),
            update_other _ (hm_ne 2 (by omega) v)]
        simp [patchEnv_lt env_h M _ (show m + v < M by omega)]
      rw [hf, ht]; simp
    exact fcLB_mono (split2_add hdep_x2 hnc0 hnc1 hbr0 hbr1) (by omega)

/-- **Disjoint Lemma 4A (`t6_disjoint_lemma_4A`):**
    For all `k ≥ 2` and disjoint `h`, `FcLB (conj h (restrictFn (protectedFn (cycleGraph (2*k))) 0 false)) (beta_h + 5*k - 2)`. -/
theorem t6_disjoint_lemma_4A {k M beta_h : Nat} (hk : 2 ≤ k) {h : BoolFn Nat}
    (hM : 4 * k ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (restrictFn (protectedFn (cycleGraph (2 * k))) 0 false)) (beta_h + 5 * k - 2) := by
  have hh_sat : ∃ env_h, h env_h = true := by
    rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
    · exact ⟨fun _ => true, rfl⟩
    · exact exists_true_of_nonConst hnc
  rcases hh_sat with ⟨env_h, henv_h⟩
  let m := 2 * k
  have hm4 : 4 ≤ m := by omega
  have hm_ne : ∀ a < 3, ∀ b, m + b ≠ a := fun a ha b => by omega
  let F0 := conj h (restrictFn (protectedFn (cycleGraph m)) 0 false)
  have hdep_x1 : DependsOn F0 1 := by
    let env := patchEnv env_h M (fun y => y != m && y != m + 1)
    refine ⟨env, ?_⟩
    simp only [F0, conj, restrictFn]
    rw [eval_h_update_lt hdisj env (by omega : 1 < M) false,
        eval_h_update_lt hdisj env (by omega : 1 < M) true,
        eval_h_patchEnv hdisj, henv_h]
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
          simp [env, patchEnv_lt env_h M _ (show m + 1 < M by omega)] at b
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at c
          simp [env, patchEnv_lt env_h M _ (show m < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (update (update env 1 true) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; right; right
        have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)]
        simp [env, patchEnv_lt env_h M _ (show m + (m - 1) < M by omega), show m - 1 ≠ 0 by omega, show m ≠ 2 by omega]
      · by_cases hv1 : v = 1; · subst hv1; left; simp [update]
        · left; simp [update, env, hv0, hv1, patchEnv_lt env_h M _ (show v < M by omega),
                      show v ≠ m by omega, show v ≠ m + 1 by omega]
    rw [hf, ht]; simp
  have hbr0 : FcLB (restrictFn F0 1 false) (beta_h + 5 * k - 4) := by
    apply fcLB_of_eq (t6_disjoint_lemma_4A_claim1 hk hM hdisj h_spec)
    intro env; simp only [F0, conj, restrictFn]
    rw [eval_h_update_lt hdisj env (by omega : 1 < M) false]
  have hbr1 : FcLB (restrictFn F0 1 true) (beta_h + 5 * k - 4) := by
    have hdep_e1 : DependsOn (restrictFn F0 1 true) (m + 1) := by
      let env := patchEnv env_h M (fun y => y != 2 && y != m + 2)
      refine ⟨env, ?_⟩
      simp only [F0, conj, restrictFn]
      rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true,
          eval_h_update_lt hdisj _ (by omega : 1 < M) true,
          eval_h_update_lt hdisj env (by omega : m + 1 < M) false,
          eval_h_update_lt hdisj env (by omega : m + 1 < M) true,
          eval_h_patchEnv hdisj, henv_h]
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
            simp [env, patchEnv_lt env_h M _ (show (2 : Nat) < M by omega)] at a
          · rw [update_other _ (hm_ne 0 (by omega) 2), update_other _ (hm_ne 1 (by omega) 2),
                update_other _ (by omega : m + 2 ≠ m + 1)] at b
            simp [env, patchEnv_lt env_h M _ (show m + 2 < M by omega)] at b
          · rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same] at c; cases c
      have ht : protectedFn (cycleGraph m) (update (update (update env (m + 1) true) 1 true) 0 false) = true := by
        apply (protectedFn_cycleGraph_iff (by omega) _).mpr
        intro v hv
        by_cases hv0 : v = 0
        · subst hv0; right; left
          rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0),
              update_other _ (by omega : m + 0 ≠ m + 1)]
          simp [env, patchEnv_lt env_h M _ (show m < M by omega), show m ≠ 2 by omega]
        · by_cases hv1 : v = 1; · subst hv1; left; simp [update]
          · by_cases hv2 : v = 2
            · subst hv2; right; right
              have hp2 : (2 + m - 1) % m = 1 := by
                have : 2 + m - 1 = m + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hp2, update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same]
            · left; simp [update, env, hv0, hv1, hv2, patchEnv_lt env_h M _ (show v < M by omega),
                          show v ≠ m + 1 by omega, show v ≠ m + 2 by omega]
      rw [hf, ht]; simp
    let L1 := m - 2 + 1
    let φ1 : Nat → Nat := fun y => if y < 2 * m then cycleSubpathFullPhi m 2 y else y
    have heq1 : ∀ env : Nat → Bool,
        restrictFn (restrictFn F0 1 true) (m + 1) false (fun y => env (φ1 y)) =
        conj h (protectedFn (pathGraph L1)) env := by
      intro env; simp only [F0, conj, restrictFn]
      rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true,
          eval_h_update_lt hdisj _ (by omega : m + 1 < M) false,
          eval_h_comp_id_ge hdisj (fun y hy => by simp [φ1, show ¬ (y < 2 * m) by omega])]
      congr 1; apply Bool.eq_iff_iff.mpr
      rw [← cycle_subpath_full_equiv (m := m) (s := 2) (by omega) (by omega) (by omega) env]
      rw [protectedFn_cycleGraph_iff (by omega)]
      let base := update (update (update (fun y => env (φ1 y)) (m + 1) false) 1 true) 0 false
      have hb_sw : ∀ v, 2 ≤ v → v < m → base v = env (cycleSubpathFullPhi m 2 v) := fun v hv1 hv2 => by
        dsimp only [base]
        rw [update_other _ (by omega), update_other _ (by omega), update_other _ (by omega)]
        simp [φ1, show v < 2 * m by omega]
      have hb_ed : ∀ j < m, j ≠ 1 → base (m + j) = env (cycleSubpathFullPhi m 2 (m + j)) := fun j hjm h1 => by
        dsimp only [base]
        rw [update_other _ (hm_ne 0 (by omega) j), update_other _ (hm_ne 1 (by omega) j), update_other _ (by omega)]
        simp [φ1, show m + j < 2 * m by omega]
      have hb_e1 : base (m + 1) = false := by
        dsimp only [base]
        rw [update_other _ (hm_ne 0 (by omega) 1), update_other _ (hm_ne 1 (by omega) 1), update_same]
      change (∀ v < m, base v = true ∨ base (m + v) = true ∨ base (m + (v + m - 1) % m) = true) ↔ _
      constructor
      · intro hc v hv hvs
        rcases hc v hv with hsw | he1 | he2
        · left; rcases hvs with h2 | rfl
          · rw [hb_sw v h2 hv] at hsw; simp [show v ≠ 0 by omega]; exact hsw
          · simp [base, update] at hsw
        · right; left; rw [hb_ed v hv (by omega)] at he1; exact he1
        · right; right
          have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          by_cases hp1 : (v + m - 1) % m = 1
          · rw [hp1, hb_e1] at he2; cases he2
          · rw [hb_ed _ hpm hp1] at he2; simp [show (v + m - 1) % m ≠ 2 - 1 by omega]; exact he2
      · intro hc v hv
        by_cases hv1 : v = 1; · subst hv1; left; simp [base, update]
        · have hvs : 2 ≤ v ∨ v = 0 := by omega
          rcases hc v hv hvs with hsw | he1 | he2
          · left; rcases hvs with h2 | rfl
            · simp [show v ≠ 0 by omega] at hsw; rw [hb_sw v h2 hv]; exact hsw
            · simp at hsw
          · right; left; rw [hb_ed v hv hv1]; exact he1
          · right; right
            have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
            by_cases hp1 : (v + m - 1) % m = 1; · simp [hp1] at he2
            · simp [show (v + m - 1) % m ≠ 2 - 1 by omega] at he2; rw [hb_ed _ hpm hp1]; exact he2
    have hlb1 := conj_pathGraph_lb (L := L1) (by omega) (by dsimp only [L1, m]; omega) hdisj h_spec
    have hphi1 : (pathGraph L1).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [L1, m]; omega
    have hnc1 : NonConst (conj h (protectedFn (pathGraph L1))) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [conj, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (pathGraph L1) (patchEnv env_h M (fun _ => false)) = false := by
        cases hc : protectedFn (pathGraph L1) (patchEnv env_h M (fun _ => false))
        · rfl
        · exfalso
          rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b⟩ | ⟨c, _⟩
          · simp [patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
          · simp [patchEnv_lt env_h M _ (show L1 < M by omega)] at b
          · omega
      have ht : protectedFn (pathGraph L1) (patchEnv env_h M (fun _ => true)) = true :=
        (protectedFn_pathGraph_iff (by omega) _).mpr (fun v hv => Or.inl (by simp [patchEnv_lt env_h M _ (show v < M by omega)]))
      rw [hf, ht]; simp
    rw [hphi1] at hlb1
    have hres := pin1_add hdep_e1 (nonConst_of_var_equiv φ1 hnc1 heq1)
      (fcLB_of_var_equiv φ1 hlb1 heq1)
    exact fcLB_mono hres (by omega)
  have hnc0 : NonConst (restrictFn F0 1 false) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [F0, conj, restrictFn]
    rw [eval_h_update_lt hdisj _ (by omega : 1 < M) false, eval_h_update_lt hdisj _ (by omega : 1 < M) false,
        eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
    have hf : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => false)) 1 false) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => false)) 1 false) 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at b
          simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
        · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)] at c
          simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => true)) 1 false) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v hv; right; left
      rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v)]
      simp [patchEnv_lt env_h M _ (show m + v < M by omega)]
    rw [hf, ht]; simp
  have hnc1 : NonConst (restrictFn F0 1 true) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [F0, conj, restrictFn]
    rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true, eval_h_update_lt hdisj _ (by omega : 1 < M) true,
        eval_h_patchEnv hdisj, eval_h_patchEnv hdisj, henv_h]
    have hf : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => false)) 1 true) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => false)) 1 true) 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (hm_ne 0 (by omega) 0), update_other _ (hm_ne 1 (by omega) 0)] at b
          simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
        · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (hm_ne 0 (by omega) _), update_other _ (hm_ne 1 (by omega) _)] at c
          simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (update (update (patchEnv env_h M (fun _ => true)) 1 true) 0 false) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v hv; right; left
      rw [update_other _ (hm_ne 0 (by omega) v), update_other _ (hm_ne 1 (by omega) v)]
      simp [patchEnv_lt env_h M _ (show m + v < M by omega)]
    rw [hf, ht]; simp
  exact fcLB_mono (split2_add hdep_x1 hnc0 hnc1 hbr0 hbr1) (by omega)

/-- Corollary: `FcLB (conj h (protectedFn (cycleGraph (2*k)))) (beta_h + 5*k - 1)`. -/
theorem t6_disjoint_even_cycle_lb {k M beta_h : Nat} (hk : 2 ≤ k) {h : BoolFn Nat}
    (hM : 4 * k ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (protectedFn (cycleGraph (2 * k)))) (beta_h + 5 * k - 1) := by
  have hh_sat : ∃ env_h, h env_h = true := by
    rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
    · exact ⟨fun _ => true, rfl⟩
    · exact exists_true_of_nonConst hnc
  rcases hh_sat with ⟨env_h, henv_h⟩
  let m := 2 * k
  have hdep0 : DependsOn (conj h (protectedFn (cycleGraph m))) 0 := by
    let env := patchEnv env_h M (fun y => y != m && y != m + (m - 1))
    refine ⟨env, ?_⟩
    simp only [conj]
    rw [eval_h_update_lt hdisj env (by omega : 0 < M) false,
        eval_h_update_lt hdisj env (by omega : 0 < M) true,
        eval_h_patchEnv hdisj, henv_h]
    have hf : protectedFn (cycleGraph m) (update env 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update env 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (by omega : m + 0 ≠ 0)] at b
          simp [env, patchEnv_lt env_h M _ (show m < M by omega)] at b
        · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (by omega : m + (m - 1) ≠ 0)] at c
          simp [env, patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (update env 0 true) = true := by
      apply (protectedFn_cycleGraph_iff (by omega) _).mpr
      intro v hv
      by_cases hv0 : v = 0; · subst hv0; left; simp [update]
      · left; simp [update, env, hv0, patchEnv_lt env_h M _ (show v < M by omega),
                    show v ≠ m by omega, show v ≠ m + (m - 1) by omega]
    rw [hf, ht]; simp
  have heq : restrictFn (conj h (protectedFn (cycleGraph m))) 0 false =
      conj h (restrictFn (protectedFn (cycleGraph m)) 0 false) := by
    funext env; simp only [restrictFn, conj]
    rw [eval_h_update_lt hdisj env (by omega : 0 < M) false]
  have hnc0 : NonConst (conj h (restrictFn (protectedFn (cycleGraph m)) 0 false)) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [conj, restrictFn, eval_h_patchEnv hdisj, henv_h]
    have hf : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => false)) 0 false) = false := by
      cases hc : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => false)) 0 false)
      · rfl
      · exfalso
        rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b | c
        · simp [update] at a
        · rw [update_other _ (by omega : m + 0 ≠ 0)] at b
          simp [patchEnv_lt env_h M _ (show m < M by omega)] at b
        · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (by omega : m + (m - 1) ≠ 0)] at c
          simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => true)) 0 false) = true :=
      (protectedFn_cycleGraph_iff (by omega) _).mpr (fun v hv => Or.inr (Or.inl (by
        rw [update_other _ (by omega : m + v ≠ 0)]; simp [patchEnv_lt env_h M _ (show m + v < M by omega)])))
    rw [hf, ht]; simp
  have hlb4A := t6_disjoint_lemma_4A hk hM hdisj h_spec
  exact fcLB_mono (pin1_add hdep0 (by rw [heq]; exact hnc0) (by rw [heq]; exact hlb4A)) (by omega)

/-! ## Section 5: Theorem 6(3) — Disjoint Lemma 4B (`C_{2k} + w_0` at `x_0 = 0`, `beta_h + 5k + 1`) -/

/-- **Disjoint Lemma 4B (`t6_disjoint_lemma_4B`):**
    For all `k ≥ 2` and disjoint `h`,
    `FcLB (conj h (restrictFn (protectedFn (pendantCycleGraph (2*k))) 0 false)) (beta_h + 5*k + 1)`.
    Used directly in Theorem 8 Step 3.2 when `c(G) ≥ 2`! -/
theorem t6_disjoint_lemma_4B {k M beta_h : Nat} (hk : 2 ≤ k) {h : BoolFn Nat}
    (hM : 4 * k + 2 ≤ M) (hdisj : ∀ x < M, ¬ DependsOn h x)
    (h_spec : (h = (fun _ => true) ∧ beta_h = 0) ∨ (∃ B_h, NonConst h ∧ FcLB h B_h ∧ beta_h = B_h + 1)) :
    FcLB (conj h (restrictFn (protectedFn (pendantCycleGraph (2 * k))) 0 false)) (beta_h + 5 * k + 1) := by
  have hh_sat : ∃ env_h, h env_h = true := by
    rcases h_spec with ⟨rfl, _⟩ | ⟨_, hnc, _, _⟩
    · exact ⟨fun _ => true, rfl⟩
    · exact exists_true_of_nonConst hnc
  rcases hh_sat with ⟨env_h, henv_h⟩
  let m := 2 * k
  have hm4 : 4 ≤ m := by omega
  have hGeq : pendantCycleGraph m = attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1 :=
    pendantCycleGraph_eq_attachLeaves (by omega)
  let G := attachLeaves (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1
  rw [show pendantCycleGraph (2 * k) = G from hGeq]
  let p := m
  let e0 := m + 1
  let e1 := m + 2
  let eLast := m + 1 + (m - 1)
  let b := m + 1 + m
  let H := conj h (restrictFn (protectedFn G) 0 false)
  let R := restrictFn H b true
  have hCe : (cycleGraph m).edges.length = m := cycleGraph_edges_length (by omega)
  have hH_iff : ∀ env : Nat → Bool, H env = true ↔
      h env = true ∧
      (∀ v < m, v ≠ 0 → env v = true ∨ env (m + 1 + v) = true ∨ env (m + 1 + (v + m - 1) % m) = true) ∧
      (env b = true ∨ env e0 = true ∨ env eLast = true) ∧
      (env p = true ∨ env b = true) := by
    intro env
    simp only [H, conj, Bool.and_eq_true, restrictFn, G]
    rw [protectedFn_attachLeaves_iff (cycleGraph m) 0 (by rw [cycleGraph_n]; omega) 1]
    have hCn : (cycleGraph m).n = m := rfl
    simp only [hCn, hCe]
    constructor
    · rintro ⟨hh', hother, hu_cl, hleaf⟩
      refine ⟨hh', ?_, ?_, ?_⟩
      · intro v hv hv0
        rcases hother v hv hv0 with hsw | ⟨j, hj, hinc, henv⟩
        · left; simp [update, hv0] at hsw; exact hsw
        · rw [cycleGraph_edge (by omega) hj, cycleGraph_edge_incident_iff (by omega) hj hv] at hinc
          rw [update_other _ (by omega : m + 1 + j ≠ 0)] at henv
          rcases hinc with rfl | rfl; exact Or.inr (Or.inl henv); exact Or.inr (Or.inr henv)
      · rcases hu_cl with hsw | ⟨j, hj, hinc, henv⟩ | ⟨i, hi, henv⟩
        · simp [update] at hsw
        · rw [cycleGraph_edge (by omega) hj, cycleGraph_edge_incident_iff (by omega) hj (by omega)] at hinc
          rw [update_other _ (by omega : m + 1 + j ≠ 0)] at henv
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0] at hinc
          rcases hinc with rfl | rfl; exact Or.inr (Or.inl henv); exact Or.inr (Or.inr henv)
        · have hi0 : i = 0 := by omega
          subst hi0; rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)] at henv; exact Or.inl henv
      · rcases hleaf 0 (by omega) with hsw | henv
        · left; rw [update_other _ (by omega : m + 0 ≠ 0)] at hsw; exact hsw
        · right; rw [update_other _ (by omega : m + 1 + m + 0 ≠ 0)] at henv; exact henv
    · rintro ⟨hh', hother, hu_cl, hleaf⟩
      refine ⟨hh', ?_, ?_, ?_⟩
      · intro v hv hv0
        rcases hother v hv hv0 with hsw | he1' | he2'
        · left; rw [update_other _ hv0]; exact hsw
        · right; refine ⟨v, hv, ?_, by rw [update_other _ (by omega : m + 1 + v ≠ 0)]; exact he1'⟩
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
      h env = true ∧
      ∀ v < m, v ≠ 0 → env v = true ∨ env (m + 1 + v) = true ∨ env (m + 1 + (v + m - 1) % m) = true := by
    intro env; simp only [R, restrictFn]; rw [hH_iff]
    rw [eval_h_update_lt hdisj env (by omega : b < M) true]
    constructor
    · rintro ⟨hh', hother, _, _⟩
      refine ⟨hh', fun v hv hv0 => ?_⟩
      rcases hother v hv hv0 with h1 | h2 | h3
      · left; rw [update_other _ (by omega : v ≠ b)] at h1; exact h1
      · right; left; rw [update_other _ (by omega : m + 1 + v ≠ b)] at h2; exact h2
      · right; right
        have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b)] at h3; exact h3
    · rintro ⟨hh', hother⟩
      refine ⟨hh', fun v hv hv0 => ?_, Or.inl (by simp [update]), Or.inr (by simp [update])⟩
      rcases hother v hv hv0 with h1 | h2 | h3
      · left; rw [update_other _ (by omega : v ≠ b)]; exact h1
      · right; left; rw [update_other _ (by omega : m + 1 + v ≠ b)]; exact h2
      · right; right
        have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b)]; exact h3
  have hR_indep_pb : ∀ env vp vb, R (update (update env b vb) p vp) = R env := by
    intro env vp vb; apply Bool.eq_iff_iff.mpr; rw [hR_iff, hR_iff]
    rw [eval_h_update_lt hdisj _ (by omega : p < M) vp, eval_h_update_lt hdisj env (by omega : b < M) vb]
    constructor <;> rintro ⟨hh', hother⟩ <;> refine ⟨hh', fun v hv hv0 => ?_⟩ <;>
    · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      rcases hother v hv hv0 with h1 | h2 | h3
      · left; simpa [update, show v ≠ p by omega, show v ≠ b by omega] using h1
      · right; left; simpa [update, show m + 1 + v ≠ p by omega, show m + 1 + v ≠ b by omega] using h2
      · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ p by omega,
                             show m + 1 + (v + m - 1) % m ≠ b by omega] using h3
  -- Base lower bounds on `H` and `R`:
  -- 1) `H|_{p = 1}` ≥ `beta_h + 5k - 1` (via `b ↦ 0`, cycle switches `v < m ↦ v`, cycle edges `m + 1 + j ↦ m + j`)!
  let φ_p1 : Nat → Nat := fun y =>
    if y = b then 0 else if y < m then y else if y < 2 * m + 1 then m + (y - (m + 1)) else y
  have hφ_p1 : ∀ env, restrictFn H p true (fun y => env (φ_p1 y)) = conj h (protectedFn (cycleGraph m)) env := by
    intro env; simp only [H, conj, restrictFn]
    rw [eval_h_update_lt hdisj _ (by omega : p < M) true,
        eval_h_comp_id_ge hdisj (fun y hy => by
          simp [φ_p1, show y ≠ b by omega, show ¬ (y < m) by omega, show ¬ (y < 2 * m + 1) by omega])]
    apply Bool.eq_iff_iff.mpr
    have hH' := hH_iff (update (fun y => env (φ_p1 y)) p true)
    simp only [H, conj, restrictFn, Bool.and_eq_true] at hH' ⊢
    rw [eval_h_update_lt hdisj _ (by omega : p < M) true,
        eval_h_comp_id_ge hdisj (fun y hy => by
          simp [φ_p1, show y ≠ b by omega, show ¬ (y < m) by omega, show ¬ (y < 2 * m + 1) by omega])] at hH'
    rw [hH', protectedFn_cycleGraph_iff (by omega)]
    have hφ_v : ∀ v < m, φ_p1 v = v := fun v hv => by simp [φ_p1, show v ≠ b by omega, hv]
    have hφ_e : ∀ j < m, φ_p1 (m + 1 + j) = m + j := fun j hj => by
      simp [φ_p1, show m + 1 + j ≠ b by omega, show ¬ (m + 1 + j < m) by omega, show m + 1 + j < 2 * m + 1 by omega]
    have hφ_b : φ_p1 b = 0 := by simp [φ_p1]
    constructor
    · rintro ⟨hh', hother, hu_cl, _⟩
      refine ⟨hh', fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        rcases hu_cl with hb | he0' | hel'
        · left; rw [update_other _ (by omega : b ≠ p), hφ_b] at hb; exact hb
        · right; left; rw [update_other _ (by omega : e0 ≠ p), show e0 = m + 1 + 0 from rfl, hφ_e 0 (by omega)] at he0'; exact he0'
        · right; right
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0]; rw [update_other _ (by omega : eLast ≠ p), show eLast = m + 1 + (m - 1) from rfl, hφ_e (m - 1) (by omega)] at hel'; exact hel'
      · rcases hother v hv hv0 with h1 | h2 | h3
        · left; rw [update_other _ (by omega : v ≠ p), hφ_v v hv] at h1; exact h1
        · right; left; rw [update_other _ (by omega : m + 1 + v ≠ p), hφ_e v hv] at h2; exact h2
        · right; right
          have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ p), hφ_e _ hpm] at h3; exact h3
    · rintro ⟨hh', hc⟩
      refine ⟨hh', fun v hv hv0 => ?_, ?_, Or.inl (by simp [update])⟩
      · rcases hc v hv with h1 | h2 | h3
        · left; rw [update_other _ (by omega : v ≠ p), hφ_v v hv]; exact h1
        · right; left; rw [update_other _ (by omega : m + 1 + v ≠ p), hφ_e v hv]; exact h2
        · right; right
          have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ p), hφ_e _ hpm]; exact h3
      · rcases hc 0 (by omega) with h1 | h2 | h3
        · left; rw [update_other _ (by omega : b ≠ p), hφ_b]; exact h1
        · right; left; rw [update_other _ (by omega : e0 ≠ p), show e0 = m + 1 + 0 from rfl, hφ_e 0 (by omega)]; exact h2
        · right; right
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0] at h3; rw [update_other _ (by omega : eLast ≠ p), show eLast = m + 1 + (m - 1) from rfl, hφ_e (m - 1) (by omega)]; exact h3
  have hlb_p1 : FcLB (restrictFn H p true) (beta_h + 5 * k - 1) :=
    fcLB_of_var_equiv φ_p1 (t6_disjoint_even_cycle_lb hk (by omega) hdisj h_spec) hφ_p1
  have hnc_p1 : NonConst (restrictFn H p true) := by
    apply nonConst_of_var_equiv φ_p1 _ hφ_p1
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [conj, eval_h_patchEnv hdisj, henv_h]
    have hf : protectedFn (cycleGraph m) (patchEnv env_h M (fun _ => false)) = false := by
      cases hc : protectedFn (cycleGraph m) (patchEnv env_h M (fun _ => false))
      · rfl
      · exfalso; rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b' | c
        · simp [patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
        · simp [patchEnv_lt env_h M _ (show m < M by omega)] at b'
        · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0] at c; simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
    have ht : protectedFn (cycleGraph m) (patchEnv env_h M (fun _ => true)) = true :=
      (protectedFn_cycleGraph_iff (by omega) _).mpr (fun v hv => Or.inl (by simp [patchEnv_lt env_h M _ (show v < M by omega)]))
    rw [hf, ht]; simp
  -- 2) `H|_{b = 0}` ≥ `beta_h + 5k - 1` (pin `p = 1` → `t6_disjoint_lemma_4A`!)
  have hdep_p_b0 : DependsOn (restrictFn H b false) p := by
    let env := patchEnv env_h M (fun _ => true)
    refine ⟨env, ?_⟩
    simp only [restrictFn]
    have hf : H (update (update env p false) b false) = false := by
      cases hc : H (update (update env p false) b false)
      · rfl
      · exfalso
        rcases ((hH_iff _).mp hc).2.2.2 with h1 | h2
        · rw [update_other _ (by omega : p ≠ b), update_same] at h1; cases h1
        · rw [update_same] at h2; cases h2
    have ht : H (update (update env p true) b false) = true := by
      apply (hH_iff _).mpr
      refine ⟨by rw [eval_h_update_lt hdisj _ (by omega : b < M) false, eval_h_update_lt hdisj env (by omega : p < M) true,
                     eval_h_patchEnv hdisj, henv_h],
              fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ b), update_other _ (by omega : v ≠ p)]
                                       simp [env, patchEnv_lt env_h M _ (show v < M by omega)]),
              Or.inr (Or.inl (by rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p)]
                                 simp [env, patchEnv_lt env_h M _ (show e0 < M by omega)])),
              Or.inl (by rw [update_other _ (by omega : p ≠ b), update_same])⟩
    rw [hf, ht]; simp
  let φ_b0 : Nat → Nat := fun y => if y < m then y else if y < 2 * m + 1 then m + (y - (m + 1)) else y
  have hφ_b0 : ∀ env, restrictFn (restrictFn H b false) p true (fun y => env (φ_b0 y)) =
      conj h (restrictFn (protectedFn (cycleGraph m)) 0 false) env := by
    intro env
    apply Bool.eq_iff_iff.mpr
    simp only [restrictFn]
    rw [hH_iff, conj, Bool.and_eq_true]
    simp only [restrictFn]
    rw [protectedFn_cycleGraph_iff (by omega),
        eval_h_update_lt hdisj _ (by omega : b < M) false,
        eval_h_update_lt hdisj _ (by omega : p < M) true,
        eval_h_comp_id_ge hdisj (fun y hy => by simp [φ_b0, show ¬ (y < m) by omega, show ¬ (y < 2 * m + 1) by omega])]
    have hφ_v : ∀ v < m, φ_b0 v = v := fun v hv => by simp [φ_b0, hv]
    have hφ_e : ∀ j < m, φ_b0 (m + 1 + j) = m + j := fun j hj => by
      simp [φ_b0, show ¬ (m + 1 + j < m) by omega, show m + 1 + j < 2 * m + 1 by omega]
    constructor
    · rintro ⟨hh', hother, hu_cl, _⟩
      refine ⟨hh', fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        rcases hu_cl with hb | he0' | hel'
        · simp [update] at hb
        · right; left; rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p),
                           show e0 = m + 1 + 0 from rfl, hφ_e 0 (by omega)] at he0'
          rw [update_other _ (by omega : m + 0 ≠ 0)]; exact he0'
        · right; right
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (by omega : m + (m - 1) ≠ 0)]
          rw [update_other _ (by omega : eLast ≠ b), update_other _ (by omega : eLast ≠ p),
              show eLast = m + 1 + (m - 1) from rfl, hφ_e (m - 1) (by omega)] at hel'; exact hel'
      · rcases hother v hv hv0 with h1 | h2 | h3
        · left; rw [update_other _ (by omega : v ≠ b), update_other _ (by omega : v ≠ p), hφ_v v hv] at h1
          rw [update_other _ hv0]; exact h1
        · right; left; rw [update_other _ (by omega : m + 1 + v ≠ b), update_other _ (by omega : m + 1 + v ≠ p), hφ_e v hv] at h2
          rw [update_other _ (by omega : m + v ≠ 0)]; exact h2
        · right; right
          have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b),
              update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ p), hφ_e _ hpm] at h3
          rw [update_other _ (by omega : m + (v + m - 1) % m ≠ 0)]; exact h3
    · rintro ⟨hh', hc⟩
      refine ⟨hh', fun v hv hv0 => ?_, ?_, Or.inl (by rw [update_other _ (by omega : p ≠ b), update_same])⟩
      · rcases hc v hv with h1 | h2 | h3
        · left; rw [update_other _ hv0] at h1
          rw [update_other _ (by omega : v ≠ b), update_other _ (by omega : v ≠ p), hφ_v v hv]; exact h1
        · right; left; rw [update_other _ (by omega : m + v ≠ 0)] at h2
          rw [update_other _ (by omega : m + 1 + v ≠ b), update_other _ (by omega : m + 1 + v ≠ p), hφ_e v hv]; exact h2
        · right; right
          have hpm : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
          rw [update_other _ (by omega : m + (v + m - 1) % m ≠ 0)] at h3
          rw [update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ b),
              update_other _ (by omega : m + 1 + (v + m - 1) % m ≠ p), hφ_e _ hpm]; exact h3
      · rcases hc 0 (by omega) with h1 | h2 | h3
        · simp [update] at h1
        · right; left; rw [update_other _ (by omega : m + 0 ≠ 0)] at h2
          rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p),
              show e0 = m + 1 + 0 from rfl, hφ_e 0 (by omega)]; exact h2
        · right; right
          have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp0, update_other _ (by omega : m + (m - 1) ≠ 0)] at h3
          rw [update_other _ (by omega : eLast ≠ b), update_other _ (by omega : eLast ≠ p),
              show eLast = m + 1 + (m - 1) from rfl, hφ_e (m - 1) (by omega)]; exact h3
  have hlb_b0 : FcLB (restrictFn H b false) (beta_h + 5 * k - 1) := by
    have hlb4A := t6_disjoint_lemma_4A hk (by omega) hdisj h_spec
    have hnc4A : NonConst (conj h (restrictFn (protectedFn (cycleGraph m)) 0 false)) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [conj, restrictFn, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => false)) 0 false) = false := by
        cases hc : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => false)) 0 false)
        · rfl
        · exfalso; rcases (protectedFn_cycleGraph_iff (by omega) _).mp hc 0 (by omega) with a | b' | c
          · simp [update] at a
          · rw [update_other _ (by omega : m + 0 ≠ 0)] at b'; simp [patchEnv_lt env_h M _ (show m < M by omega)] at b'
          · have hp0 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hp0, update_other _ (by omega : m + (m - 1) ≠ 0)] at c
            simp [patchEnv_lt env_h M _ (show m + (m - 1) < M by omega)] at c
      have ht : protectedFn (cycleGraph m) (update (patchEnv env_h M (fun _ => true)) 0 false) = true :=
        (protectedFn_cycleGraph_iff (by omega) _).mpr (fun v hv => Or.inr (Or.inl (by
          rw [update_other _ (by omega : m + v ≠ 0)]; simp [patchEnv_lt env_h M _ (show m + v < M by omega)])))
      rw [hf, ht]; simp
    exact fcLB_mono (pin1_add hdep_p_b0 (nonConst_of_var_equiv φ_b0 hnc4A hφ_b0) (fcLB_of_var_equiv φ_b0 hlb4A hφ_b0)) (by omega)
  -- 3) `R` ≥ `beta_h + 5k - 3`, `R|_{e0 = 0}` ≥ `beta_h + 5k - 4`, `R|_{e0 = 1}` ≥ `beta_h + 5k - 6`!
  have hlb_R_and_e0f : FcLB (restrictFn R e0 false) (beta_h + 5 * k - 4) := by
    have hdep_eLast : DependsOn (restrictFn R e0 false) eLast := by
      let env := patchEnv env_h M (fun y => y != (m - 1) && y != (m + 1 + (m - 2)))
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update env eLast false) e0 false) = false := by
        cases hc : R (update (update env eLast false) e0 false)
        · rfl
        · exfalso
          have hm1 := ((hR_iff _).mp hc).2 (m - 1) (by omega) (by omega)
          have hpm1 : (m - 1 + m - 1) % m = m - 2 := by
            have : m - 1 + m - 1 = m + (m - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hpm1] at hm1
          rcases hm1 with a | b' | c
          · rw [update_other _ (by omega : m - 1 ≠ e0), update_other _ (by omega : m - 1 ≠ eLast)] at a
            simp [env, patchEnv_lt env_h M _ (show m - 1 < M by omega)] at a
          · rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_same] at b'; cases b'
          · rw [update_other _ (by omega : m + 1 + (m - 2) ≠ e0), update_other _ (by omega : m + 1 + (m - 2) ≠ eLast)] at c
            simp [env, patchEnv_lt env_h M _ (show m + 1 + (m - 2) < M by omega)] at c
      have ht : R (update (update env eLast true) e0 false) = true := by
        apply (hR_iff _).mpr
        refine ⟨by rw [eval_h_update_lt hdisj _ (by omega : e0 < M) false, eval_h_update_lt hdisj env (by omega : eLast < M) true,
                       eval_h_patchEnv hdisj, henv_h], fun v hv hv0 => ?_⟩
        by_cases hvm1 : v = m - 1
        · subst hvm1; right; left; rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_same]
        · left; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast)]
          simp [env, hvm1, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ m + 1 + (m - 2) by omega]
      rw [hf, ht]; simp
    let φP1 : Nat → Nat := fun y => if y < m then y - 1 else if y < 2 * m + 1 then (m - 1) + (y - (m + 2)) else y
    have heqP1 : ∀ env : Nat → Bool,
        restrictFn (restrictFn R e0 false) eLast false (fun y => env (φP1 y)) =
        conj h (protectedFn (pathGraph (m - 1))) env := by
      intro env; apply Bool.eq_iff_iff.mpr
      simp only [restrictFn, conj, Bool.and_eq_true]; rw [hR_iff, protectedFn_pathGraph_iff (by omega)]
      rw [eval_h_update_lt hdisj _ (by omega : e0 < M) false,
          eval_h_update_lt hdisj _ (by omega : eLast < M) false,
          eval_h_comp_id_ge hdisj (fun y hy => by simp [φP1, show ¬ (y < m) by omega, show ¬ (y < 2 * m + 1) by omega])]
      have hφ_v : ∀ v, 1 ≤ v → v < m → φP1 v = v - 1 := fun v _ hv2 => by simp [φP1, hv2]
      have hφ_e : ∀ j, 1 ≤ j → j < m - 1 → φP1 (m + 1 + j) = (m - 1) + (j - 1) := fun j hj1 hj2 => by
        simp only [φP1, show ¬ (m + 1 + j < m) by omega, show m + 1 + j < 2 * m + 1 by omega, ite_false, ite_true]
        congr 1; omega
      constructor
      · rintro ⟨hh', hc⟩; refine ⟨hh', fun v hv => ?_⟩
        rcases hc (v + 1) (by omega) (by omega) with a | b' | c
        · left; rw [update_other _ (by omega : v + 1 ≠ e0), update_other _ (by omega : v + 1 ≠ eLast),
                    hφ_v (v + 1) (by omega) (by omega), Nat.add_sub_cancel] at a; exact a
        · by_cases hvl : v = m - 2
          · subst hvl; rw [show m + 1 + (m - 2 + 1) = eLast by dsimp only [eLast]; omega,
                           update_other _ (by omega : eLast ≠ e0), update_same] at b'; cases b'
          · right; left; refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 1) ≠ e0), update_other _ (by omega : m + 1 + (v + 1) ≠ eLast),
                hφ_e (v + 1) (by omega) (by omega), Nat.add_sub_cancel] at b'; exact b'
        · have hp : (v + 1 + m - 1) % m = v := by
            have : v + 1 + m - 1 = m + v := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp] at c
          by_cases hv0 : v = 0
          · subst hv0; rw [show m + 1 + 0 = e0 from rfl, update_same] at c; cases c
          · right; right; refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + v ≠ e0), update_other _ (by omega : m + 1 + v ≠ eLast),
                hφ_e v (by omega) (by omega)] at c; exact c
      · rintro ⟨hh', hc⟩; refine ⟨hh', fun v hv hv0 => ?_⟩
        rcases hc (v - 1) (by omega) with a | ⟨hlt, b'⟩ | ⟨hpos, c⟩
        · left; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
                    hφ_v v (by omega) hv]; exact a
        · right; left; rw [update_other _ (by omega : m + 1 + v ≠ e0), update_other _ (by omega : m + 1 + v ≠ eLast),
                           hφ_e v (by omega) (by omega)]; exact b'
        · right; right
          have hp : (v + m - 1) % m = v - 1 := by
            have : v + m - 1 = m + (v - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp, update_other _ (by omega : m + 1 + (v - 1) ≠ e0), update_other _ (by omega : m + 1 + (v - 1) ≠ eLast),
              hφ_e (v - 1) (by omega) (by omega)]; exact c
    have hlbP := conj_pathGraph_lb (L := m - 1) (by omega) (by omega) hdisj h_spec
    have hphiP : (pathGraph (m - 1)).phi = 5 * k - 5 := by rw [pathGraph_phi (by omega)]; dsimp only [m]; omega
    have hncP : NonConst (conj h (protectedFn (pathGraph (m - 1)))) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [conj, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (pathGraph (m - 1)) (patchEnv env_h M (fun _ => false)) = false := by
        cases hc : protectedFn (pathGraph (m - 1)) (patchEnv env_h M (fun _ => false))
        · rfl
        · exfalso; rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b'⟩ | ⟨c, _⟩
          · simp [patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
          · simp [patchEnv_lt env_h M _ (show m - 1 < M by omega)] at b'
          · omega
      have ht : protectedFn (pathGraph (m - 1)) (patchEnv env_h M (fun _ => true)) = true :=
        (protectedFn_pathGraph_iff (by omega) _).mpr (fun v hv => Or.inl (by simp [patchEnv_lt env_h M _ (show v < M by omega)]))
      rw [hf, ht]; simp
    rw [hphiP] at hlbP
    have hres := pin1_add hdep_eLast (nonConst_of_var_equiv φP1 hncP heqP1)
      (fcLB_of_var_equiv φP1 hlbP heqP1)
    exact fcLB_mono hres (by omega)
  have hlb_Re0f : FcLB (restrictFn R e0 false) (beta_h + 5 * k - 4) := hlb_R_and_e0f
  have hdep_R_e0 : DependsOn R e0 := by
    let env := patchEnv env_h M (fun y => y != 1 && y != e1)
    refine ⟨env, ?_⟩
    have hf : R (update env e0 false) = false := by
      cases hc : R (update env e0 false)
      · rfl
      · exfalso
        have h1 := ((hR_iff _).mp hc).2 1 (by omega) (by omega)
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1] at h1
        rcases h1 with a | b' | c
        · rw [update_other _ (by omega : 1 ≠ e0)] at a; simp [env, patchEnv_lt env_h M _ (show (1 : Nat) < M by omega)] at a
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at b'; simp [env, e1, patchEnv_lt env_h M _ (show m + 2 < M by omega)] at b'
        · rw [show m + 1 + 0 = e0 from rfl, update_same] at c; cases c
    have ht : R (update env e0 true) = true := by
      apply (hR_iff _).mpr
      refine ⟨by rw [eval_h_update_lt hdisj env (by omega : e0 < M) true, eval_h_patchEnv hdisj, henv_h], fun v hv hv0 => ?_⟩
      by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · left; rw [update_other _ (by omega : v ≠ e0)]
        simp [env, hv1, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ e1 by omega]
    rw [hf, ht]; simp
  have hnc_Re0f : NonConst (restrictFn R e0 false) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [restrictFn]
    have hf : R (update (patchEnv env_h M (fun _ => false)) e0 false) = false := by
      cases hc : R (update (patchEnv env_h M (fun _ => false)) e0 false)
      · rfl
      · exfalso
        rcases ((hR_iff _).mp hc).2 1 (by omega) (by omega) with a | b' | c
        · rw [update_other _ (by omega : 1 ≠ e0)] at a; simp [patchEnv_lt env_h M _ (show (1 : Nat) < M by omega)] at a
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at b'; simp [patchEnv_lt env_h M _ (show m + 2 < M by omega)] at b'
        · rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self],
              show m + 1 + 0 = e0 from rfl, update_same] at c; cases c
    have ht : R (update (patchEnv env_h M (fun _ => true)) e0 false) = true :=
      (hR_iff _).mpr ⟨by rw [eval_h_update_lt hdisj _ (by omega : e0 < M) false, eval_h_patchEnv hdisj, henv_h],
        fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ e0)]; simp [patchEnv_lt env_h M _ (show v < M by omega)])⟩
    rw [hf, ht]; simp
  have hlb_R : FcLB R (beta_h + 5 * k - 3) :=
    fcLB_mono (pin1_add hdep_R_e0 hnc_Re0f hlb_Re0f) (by omega)
  have hnc_R : NonConst R := dependsOn_nonConst hdep_R_e0
  have hdep_b_p0 : DependsOn (restrictFn H p false) b := by
    let env := patchEnv env_h M (fun _ => true)
    refine ⟨env, ?_⟩
    simp only [restrictFn]
    have hf : H (update (update env b false) p false) = false := by
      cases hc : H (update (update env b false) p false)
      · rfl
      · exfalso
        rcases ((hH_iff _).mp hc).2.2.2 with h1 | h2
        · rw [update_same] at h1; cases h1
        · rw [update_other _ (by omega : b ≠ p), update_same] at h2; cases h2
    have ht : H (update (update env b true) p false) = true := by
      apply (hH_iff _).mpr
      refine ⟨by rw [eval_h_update_lt hdisj _ (by omega : p < M) false, eval_h_update_lt hdisj env (by omega : b < M) true,
                     eval_h_patchEnv hdisj, henv_h],
              fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ p), update_other _ (by omega : v ≠ b)]
                                       simp [env, patchEnv_lt env_h M _ (show v < M by omega)]),
              Or.inl (by rw [update_other _ (by omega : b ≠ p), update_same]),
              Or.inr (by rw [update_other _ (by omega : b ≠ p), update_same])⟩
    rw [hf, ht]; simp
  have hlb_p0 : FcLB (restrictFn H p false) (beta_h + 5 * k - 2) := by
    have hcomm : restrictFn (restrictFn H p false) b true = R := by
      funext env
      rw [restrictFn_comm H (by omega : p ≠ b) false true]
      simp only [R, restrictFn]
      have := hR_indep_pb env false true
      simp only [R, restrictFn] at this
      rw [← this, update_comm _ (by omega : b ≠ p), update_idem]
    exact fcLB_mono (pin1_add hdep_b_p0 (by rw [hcomm]; exact hnc_R) (by rw [hcomm]; exact hlb_R)) (by omega)
  have hdep_p : DependsOn H p := by
    rcases hdep_p_b0 with ⟨env, hne⟩
    exact ⟨update env b false, by simpa [restrictFn, update_comm env (by omega : b ≠ p)] using hne⟩
  have hdep_b : DependsOn H b := by
    rcases hdep_b_p0 with ⟨env, hne⟩
    exact ⟨update env p false, by simpa [restrictFn, update_comm env (by omega : p ≠ b)] using hne⟩
  have hlb_Re0t : FcLB (restrictFn R e0 true) (beta_h + 5 * k - 6) := by
    have hdep_e1 : DependsOn (restrictFn R e0 true) e1 := by
      let env := patchEnv env_h M (fun y => y != 2 && y != (m + 1 + 2))
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update env e1 false) e0 true) = false := by
        cases hc : R (update (update env e1 false) e0 true)
        · rfl
        · exfalso
          have h2 := ((hR_iff _).mp hc).2 2 (by omega) (by omega)
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2] at h2
          rcases h2 with a | b' | c
          · rw [update_other _ (by omega : 2 ≠ e0), update_other _ (by omega : 2 ≠ e1)] at a
            simp [env, patchEnv_lt env_h M _ (show (2 : Nat) < M by omega)] at a
          · rw [update_other _ (by omega : m + 1 + 2 ≠ e0), update_other _ (by omega : m + 1 + 2 ≠ e1)] at b'
            simp [env, patchEnv_lt env_h M _ (show m + 1 + 2 < M by omega)] at b'
          · rw [update_other _ (by omega : m + 1 + 1 ≠ e0), update_same] at c; cases c
      have ht : R (update (update env e1 true) e0 true) = true := by
        apply (hR_iff _).mpr
        refine ⟨by rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj env (by omega : e1 < M) true,
                       eval_h_patchEnv hdisj, henv_h], fun v hv hv0 => ?_⟩
        by_cases hv2 : v = 2
        · subst hv2; right; right
          have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2, update_other _ (by omega : m + 1 + 1 ≠ e0), update_same]
        · left; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1)]
          simp [env, hv2, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ m + 1 + 2 by omega]
      rw [hf, ht]; simp
    have hdep_eLast : DependsOn (restrictFn (restrictFn R e0 true) e1 false) eLast := by
      let env := patchEnv env_h M (fun y => y != (m - 1) && y != (m + 1 + (m - 2)))
      refine ⟨env, ?_⟩
      simp only [restrictFn]
      have hf : R (update (update (update env eLast false) e1 false) e0 true) = false := by
        cases hc : R (update (update (update env eLast false) e1 false) e0 true)
        · rfl
        · exfalso
          have hm1 := ((hR_iff _).mp hc).2 (m - 1) (by omega) (by omega)
          have hpm1 : (m - 1 + m - 1) % m = m - 2 := by
            have : m - 1 + m - 1 = m + (m - 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hpm1] at hm1
          rcases hm1 with a | b' | c
          · rw [update_other _ (by omega : m - 1 ≠ e0), update_other _ (by omega : m - 1 ≠ e1),
                update_other _ (by omega : m - 1 ≠ eLast)] at a
            simp [env, patchEnv_lt env_h M _ (show m - 1 < M by omega)] at a
          · rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_other _ (by omega : m + 1 + (m - 1) ≠ e1),
                update_same] at b'; cases b'
          · rw [update_other _ (by omega : m + 1 + (m - 2) ≠ e0), update_other _ (by omega : m + 1 + (m - 2) ≠ e1),
                update_other _ (by omega : m + 1 + (m - 2) ≠ eLast)] at c
            simp [env, patchEnv_lt env_h M _ (show m + 1 + (m - 2) < M by omega)] at c
      have ht : R (update (update (update env eLast true) e1 false) e0 true) = true := by
        apply (hR_iff _).mpr
        refine ⟨by rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : e1 < M) false,
                       eval_h_update_lt hdisj env (by omega : eLast < M) true, eval_h_patchEnv hdisj, henv_h],
                fun v hv hv0 => ?_⟩
        by_cases hv1 : v = 1
        · subst hv1; right; right
          have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
          rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
        · by_cases hvm1 : v = m - 1
          · subst hvm1; right; left
            rw [update_other _ (by omega : m + 1 + (m - 1) ≠ e0), update_other _ (by omega : m + 1 + (m - 1) ≠ e1), update_same]
          · left; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ (by omega : v ≠ eLast)]
            simp [env, hvm1, patchEnv_lt env_h M _ (show v < M by omega), show v ≠ m + 1 + (m - 2) by omega]
      rw [hf, ht]; simp
    let φP2 : Nat → Nat := fun y => if y < m then y - 2 else if y < 2 * m + 1 then (m - 2) + (y - (m + 3)) else y
    have heqP2 : ∀ env : Nat → Bool,
        restrictFn (restrictFn (restrictFn R e0 true) e1 false) eLast false (fun y => env (φP2 y)) =
        conj h (protectedFn (pathGraph (m - 2))) env := by
      intro env; apply Bool.eq_iff_iff.mpr
      simp only [restrictFn, conj, Bool.and_eq_true]; rw [hR_iff, protectedFn_pathGraph_iff (by omega)]
      rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true,
          eval_h_update_lt hdisj _ (by omega : e1 < M) false,
          eval_h_update_lt hdisj _ (by omega : eLast < M) false,
          eval_h_comp_id_ge hdisj (fun y hy => by simp [φP2, show ¬ (y < m) by omega, show ¬ (y < 2 * m + 1) by omega])]
      have hφ_v : ∀ v, 2 ≤ v → v < m → φP2 v = v - 2 := fun v _ hv2 => by simp [φP2, hv2]
      have hφ_e : ∀ j, 2 ≤ j → j < m - 1 → φP2 (m + 1 + j) = (m - 2) + (j - 2) := fun j hj1 hj2 => by
        simp only [φP2, show ¬ (m + 1 + j < m) by omega, show m + 1 + j < 2 * m + 1 by omega, ite_false, ite_true]
        congr 1; omega
      constructor
      · rintro ⟨hh', hc⟩; refine ⟨hh', fun v hv => ?_⟩
        rcases hc (v + 2) (by omega) (by omega) with a | b' | c
        · left; rw [update_other _ (by omega : v + 2 ≠ e0), update_other _ (by omega : v + 2 ≠ e1),
                    update_other _ (by omega : v + 2 ≠ eLast), hφ_v (v + 2) (by omega) (by omega), Nat.add_sub_cancel] at a; exact a
        · by_cases hvl : v = m - 3
          · subst hvl; rw [show m + 1 + (m - 3 + 2) = eLast by dsimp only [eLast]; omega,
                           update_other _ (by omega : eLast ≠ e0), update_other _ (by omega : eLast ≠ e1), update_same] at b'; cases b'
          · right; left; refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 2) ≠ e0), update_other _ (by omega : m + 1 + (v + 2) ≠ e1),
                update_other _ (by omega : m + 1 + (v + 2) ≠ eLast), hφ_e (v + 2) (by omega) (by omega), Nat.add_sub_cancel] at b'; exact b'
        · have hp : (v + 2 + m - 1) % m = v + 1 := by
            have : v + 2 + m - 1 = m + (v + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp] at c
          by_cases hv0 : v = 0
          · subst hv0; rw [show m + 1 + (0 + 1) = e1 from rfl, update_other _ (by omega : e1 ≠ e0), update_same] at c; cases c
          · right; right; refine ⟨by omega, ?_⟩
            rw [update_other _ (by omega : m + 1 + (v + 1) ≠ e0), update_other _ (by omega : m + 1 + (v + 1) ≠ e1),
                update_other _ (by omega : m + 1 + (v + 1) ≠ eLast), hφ_e (v + 1) (by omega) (by omega)] at c
            rw [show v + 1 - 2 = v - 1 by omega] at c; exact c
      · rintro ⟨hh', hc⟩; refine ⟨hh', fun v hv hv0 => ?_⟩
        by_cases hv1 : v = 1
        · subst hv1; right; right
          have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
          rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
        · rcases hc (v - 2) (by omega) with a | ⟨hlt, b'⟩ | ⟨hpos, c⟩
          · left; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1),
                      update_other _ (by omega : v ≠ eLast), hφ_v v (by omega) hv]; exact a
          · right; left; rw [update_other _ (by omega : m + 1 + v ≠ e0), update_other _ (by omega : m + 1 + v ≠ e1),
                             update_other _ (by omega : m + 1 + v ≠ eLast), hφ_e v (by omega) (by omega)]; exact b'
          · right; right
            have hp : (v + m - 1) % m = v - 1 := by
              have : v + m - 1 = m + (v - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp, update_other _ (by omega : m + 1 + (v - 1) ≠ e0), update_other _ (by omega : m + 1 + (v - 1) ≠ e1),
                update_other _ (by omega : m + 1 + (v - 1) ≠ eLast), hφ_e (v - 1) (by omega) (by omega)]
            rw [show v - 1 - 2 = v - 2 - 1 by omega]; exact c
    have hlbP := conj_pathGraph_lb (L := m - 2) (by omega) (by omega) hdisj h_spec
    have hphiP : (pathGraph (m - 2)).phi = 5 * k - 8 := by rw [pathGraph_phi (by omega)]; dsimp only [m]; omega
    have hncP : NonConst (conj h (protectedFn (pathGraph (m - 2)))) := by
      refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
      simp only [conj, eval_h_patchEnv hdisj, henv_h]
      have hf : protectedFn (pathGraph (m - 2)) (patchEnv env_h M (fun _ => false)) = false := by
        cases hc : protectedFn (pathGraph (m - 2)) (patchEnv env_h M (fun _ => false))
        · rfl
        · exfalso; rcases (protectedFn_pathGraph_iff (by omega) _).mp hc 0 (by omega) with a | ⟨_, b'⟩ | ⟨c, _⟩
          · simp [patchEnv_lt env_h M _ (show (0 : Nat) < M by omega)] at a
          · simp [patchEnv_lt env_h M _ (show m - 2 < M by omega)] at b'
          · omega
      have ht : protectedFn (pathGraph (m - 2)) (patchEnv env_h M (fun _ => true)) = true :=
        (protectedFn_pathGraph_iff (by omega) _).mpr (fun v hv => Or.inl (by simp [patchEnv_lt env_h M _ (show v < M by omega)]))
      rw [hf, ht]; simp
    rw [hphiP] at hlbP
    have hres := pin1_add hdep_e1 (dependsOn_nonConst hdep_eLast)
      (pin1_add hdep_eLast (nonConst_of_var_equiv φP2 hncP heqP2)
        (fcLB_of_var_equiv φP2 hlbP heqP2))
    exact fcLB_mono hres (by omega)
  have hnc_Re0t : NonConst (restrictFn R e0 true) := by
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [restrictFn]
    have hf : R (update (patchEnv env_h M (fun _ => false)) e0 true) = false := by
      cases hc : R (update (patchEnv env_h M (fun _ => false)) e0 true)
      · rfl
      · exfalso
        have h2 := ((hR_iff _).mp hc).2 2 (by omega) (by omega)
        have hp2 : (2 + m - 1) % m = 1 := by
          have : 2 + m - 1 = m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hp2] at h2
        rcases h2 with a | b' | c
        · rw [update_other _ (by omega : 2 ≠ e0)] at a; simp [patchEnv_lt env_h M _ (show (2 : Nat) < M by omega)] at a
        · rw [update_other _ (by omega : m + 1 + 2 ≠ e0)] at b'; simp [patchEnv_lt env_h M _ (show m + 1 + 2 < M by omega)] at b'
        · rw [update_other _ (by omega : m + 1 + 1 ≠ e0)] at c; simp [patchEnv_lt env_h M _ (show m + 1 + 1 < M by omega)] at c
    have ht : R (update (patchEnv env_h M (fun _ => true)) e0 true) = true :=
      (hR_iff _).mpr ⟨by rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_patchEnv hdisj, henv_h],
        fun v hv _ => Or.inl (by rw [update_other _ (by omega : v ≠ e0)]; simp [patchEnv_lt env_h M _ (show v < M by omega)])⟩
    rw [hf, ht]; simp
  have hRe0t_indep_1 : ∀ b1 : Bool, restrictPartial R (assign2 e0 true 1 b1) = restrictFn R e0 true := by
    intro b1; funext env
    rw [restrictPartial_assign2 R (by omega : e0 ≠ 1)]
    apply Bool.eq_iff_iff.mpr; simp only [restrictFn]; rw [hR_iff, hR_iff]
    rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true,
        eval_h_update_lt hdisj env (by omega : 1 < M) b1,
        eval_h_update_lt hdisj env (by omega : e0 < M) true]
    constructor <;> rintro ⟨hh', hc⟩ <;> refine ⟨hh', fun v hv hv0 => ?_⟩
    · by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rcases hc v hv hv0 with a | b' | c
        · left; rw [update_other _ (by omega : v ≠ e0), update_other _ hv1] at a; rw [update_other _ (by omega : v ≠ e0)]; exact a
        · right; left; simpa [update, show m + 1 + v ≠ 1 by omega] using b'
        · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ 1 by omega] using c
    · by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · have hp_lt : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
        rcases hc v hv hv0 with a | b' | c
        · left; rw [update_other _ (by omega : v ≠ e0)] at a; rw [update_other _ (by omega : v ≠ e0), update_other _ hv1]; exact a
        · right; left; simpa [update, show m + 1 + v ≠ 1 by omega] using b'
        · right; right; simpa [update, show m + 1 + (v + m - 1) % m ≠ 1 by omega] using c
  -- Now run the EXACT Lemma 4B circuit proof with `N = beta_h + 5 * k + 1` and `patchEnv env_h M (fun _ => true)`!
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C1, hmin1, hsz1⟩
  rcases fanout1_of_restrict_lb (need := beta_h + 5 * k + 1) (a := false) hmin1 hsz1 hdep_p hnc_p1
    (by exact fcLB_mono hlb_p1 (by omega)) with ⟨gp, hgp_lt, hfo_p, hno_out_p, huse_gp, hctrl_gp⟩
  rcases fanout1_of_restrict_lb (need := beta_h + 5 * k + 1) (a := true) hmin1 hsz1 hdep_b
    (dependsOn_nonConst hdep_p_b0) (by exact fcLB_mono hlb_b0 (by omega))
    with ⟨gb, hgb_lt, hfo_b, hno_out_b, huse_gb, hctrl_gb⟩
  have honly_p : ∀ j < C1.size, (C1.gate j).usesWire (.var p) → j = gp :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgp_lt hu huse_gp
  have honly_b : ∀ j < C1.size, (C1.gate j).usesWire (.var b) → j = gb :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hgb_lt hu huse_gb
  have hgp_ne_gb : gp ≠ gb :=
    f1_pair_gates_ne hmin1 hsz1 (by omega : p ≠ b) hgp_lt hgb_lt
      hfo_p hno_out_p huse_gp hctrl_gp hfo_b hno_out_b huse_gb hctrl_gb (Or.inl (Or.inl hdep_b_p0))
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
    simp at hmem; rcases hmem with h1 | h2
    · have hlt := gate_lt_of_uses_gate hmin1.1 hj huse; omega
    · exact h2
  let σ01 := assign2 p false b true
  have hH_σ01 : restrictPartial H σ01 = R := by
    funext env
    rw [restrictPartial_assign2 H (by omega : p ≠ b), restrictFn_comm H (by omega : p ≠ b)]
    simp only [R, restrictFn]
    have := hR_indep_pb env false true; simp only [R, restrictFn] at this
    rw [← this, update_comm _ (by omega : b ≠ p), update_idem]
  have hnc_σ01 : NonConst (restrictPartial H σ01) := by rw [hH_σ01]; exact hnc_R
  have hdead_σ01_cap : countTrue (deadUnder C1 σ01) C1.size ≤ 3 := by
    have hd := deadUnder_lb hmin1.1 hmin1.2.1 σ01 (by rw [hH_σ01]; exact hlb_R); omega
  have hcgp_01 : constUnder C1 σ01 gp = true :=
    constUnder_of_ctrl_var hmin1.1 σ01 hgp_lt huse_gp (by simp [σ01, assign2, hctrl_gp])
  have hcgb_01 : constUnder C1 σ01 gb = true :=
    constUnder_of_ctrl_var hmin1.1 σ01 hgb_lt huse_gb (by simp [σ01, assign2, show b ≠ p by omega, hctrl_gb])
  have hgb_ne_out : C1.out.wire ≠ .gate gb := constUnder_not_out hmin1.2.1 σ01 hnc_σ01 hcgb_01
  have hsp_eq_gb : sp = gb := by
    apply Classical.byContradiction; intro hne_sp_gb
    have hsp_ne_gp : sp ≠ gp := Nat.ne_of_gt hgp_lt_sp
    have hnd3 : [gp, gb, sp].Nodup := by simp [hgp_ne_gb, Ne.symm hsp_ne_gp, Ne.symm hne_sp_gb]
    have hlt3 : ∀ x ∈ [gp, gb, sp], x < C1.size := fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3 : ∀ x ∈ [gp, gb, sp], deadUnder C1 σ01 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder hcgp_01
      · exact deadUnder_of_constUnder hcgb_01
      · exact deadUnder_of_uses_constUnder hgp_lt hcgp_01 huse_sp
    have hex_sb : ∃ sb, gb < sb ∧ sb < C1.size ∧ (C1.gate sb).usesWire (.gate gb) ∧ sb ≠ gp := by
      apply Classical.byContradiction; intro hno
      have honly_gb : ∀ j < C1.size, (C1.gate j).usesWire (.gate gb) → j = gp := by
        intro j hj huse; apply Classical.byContradiction; intro hjne
        exact hno ⟨j, gate_lt_of_uses_gate hmin1.1 hj huse, hj, huse, hjne⟩
      have hnd := not_dependsOn_of_chain_const hmin1.1 (assign1 p false) honly_b hno_out_b honly_gb hgb_ne_out hcgp_p0
      rw [hmin1.2.1, restrictPartial_assign1] at hnd; exact hnd hdep_b_p0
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
  let c_gp := (C1.gate gp).op.ctrlVal
  let c_gb := (C1.gate gb).op.ctrlVal
  let litA := ((C1.gate gp).otherLit (.var p)).flip c_gp
  have hlitA_lt : litA.wire.lt gp := Gate.otherLit_lt (hmin1.1.1 gp hgp_lt) (.var p)
  have hlitA_ne_p : litA.wire ≠ .var p := Gate.otherLit_wire_ne (min_distinct_inputs hmin1 hgp_lt) huse_gp
  have hlitA_ne_b : litA.wire ≠ .var b := fun h' => by
    have huse : (C1.gate gp).usesWire (.var b) := by
      dsimp only [litA, Lit.flip] at h'; unfold Gate.otherLit at h'; split at h'; exact Or.inr h'; exact Or.inl h'
    exact hgp_ne_gb (honly_b gp hgp_lt huse)
  have hgp_eval : ∀ env, C1.evalGate env gp = xor (env p && C1.evalLit env litA) c_gp :=
    evalGate_of_ctrl_false hmin1.1 hgp_lt huse_gp hctrl_gp
  have hgb_other_wire : ((C1.gate gb).otherLit (.var b)).wire = .gate gp :=
    Gate.otherLit_wire_eq huse_gb huse_sp (by simp)
  let neg_gp := (((C1.gate gb).otherLit (.var b)).flip (!c_gb)).neg
  have hgb_eval_raw : ∀ env, C1.evalGate env gb =
      xor (env b || xor (env p && C1.evalLit env litA) (xor c_gp neg_gp)) (!c_gb) := by
    intro env; rw [evalGate_of_ctrl_true hmin1.1 hgb_lt huse_gb hctrl_gb env]
    congr 1; congr 1; rw [Circuit.evalLit]
    simp only [neg_gp, Lit.flip, hgb_other_wire, Circuit.evalWire, hgp_eval env]
    exact Bool.xor_assoc _ _ _
  have hpol_false : xor c_gp neg_gp = false := by
    cases hp : xor c_gp neg_gp; · rfl
    · exfalso
      have hcgb_p0 : constUnder C1 (assign1 p false) gb = true := by
        rw [constUnder_iff]; refine ⟨xor true (!c_gb), fun env => ?_⟩
        rw [hgb_eval_raw, hp]; simp [applyPartial, assign1]
      have hnd := not_dependsOn_of_unique_gate_const hmin1.1 (assign1 p false) hgb_lt honly_b hno_out_b hcgb_p0
      rw [hmin1.2.1, restrictPartial_assign1] at hnd; exact hnd hdep_b_p0
  have hgb_eval : ∀ env, C1.evalGate env gb = xor (env b || (env p && C1.evalLit env litA)) (!c_gb) := by
    intro env; rw [hgb_eval_raw env, hpol_false, Bool.xor_false]
  let D0 := C1.substPartial (assign1 b true)
  have hD0wf : D0.WellFormed := C1.substPartial_wf hmin1.1 (assign1 b true)
  have hD0ev : D0.eval = R := by rw [C1.substPartial_eval hmin1.1, hmin1.2.1, restrictPartial_assign1]
  have hD0gb : ∀ env, D0.evalGate env gb = D0.evalLit env (Lit.const c_gb) := fun env => by
    rw [C1.substPartial_evalGate hmin1.1 (assign1 b true) env gb hgb_lt, Circuit.evalLit_const, hgb_eval]
    simp [applyPartial, assign1]
  let D1 := inlineGate D0 gb (Lit.const c_gb)
  have hD1wf : D1.WellFormed := inlineGate_wf hD0wf hgb_lt (r := Lit.const c_gb) trivial
  have hD1ev : D1.eval = R := by rw [inlineGate_eval hD0wf hgb_lt (r := Lit.const c_gb) trivial hD0gb, hD0ev]
  have hD1_gp_lt : gp < D1.size := by simp only [D1, inlineGate, D0, Circuit.substPartial]; omega
  have hD1_no_gp_g : ∀ j < D1.size, ¬ (D1.gate j).usesWire (.gate gp) := by
    intro j hj huse
    have hsu_lt : shiftUp gb j < C1.size := by simp only [D1, inlineGate, D0, Circuit.substPartial] at hj; unfold shiftUp; split <;> omega
    have hsu_ne : shiftUp gb j ≠ gb := by unfold shiftUp; split <;> omega
    have huse_C1 : (C1.gate (shiftUp gb j)).usesWire (.gate gp) := by
      have hlit_gp : ∀ l : Lit Nat, (inlineLit gb (Lit.const c_gb) (l.substPartial (assign1 b true))).wire = .gate gp →
          l.wire = .gate gp := by
        intro l hl; cases hw : l.wire with
        | const _ => simp [Lit.substPartial, Wire.substPartial, inlineLit, hw] at hl
        | var y => simp only [Lit.substPartial, Wire.substPartial, hw] at hl; cases ha : assign1 b true y <;> simp [ha, inlineLit] at hl
        | gate u =>
          simp only [Lit.substPartial, Wire.substPartial, hw, inlineLit] at hl
          by_cases hub : u = gb
          · simp [hub, Lit.flip, Lit.const] at hl
          · simp only [hub, ite_false] at hl
            have hsd : shiftDown gb u = gp := Wire.gate.inj hl
            have := congrArg (shiftUp gb) hsd
            rw [shiftUp_shiftDown hub, show shiftUp gb gp = gp by simp [shiftUp, hgp_lt_sp]] at this; rw [this]
      rcases huse with hl | hr; exact Or.inl (hlit_gp _ hl); exact Or.inr (hlit_gp _ hr)
    exact hsu_ne (honly_gp (shiftUp gb j) hsu_lt huse_C1)
  have hD1_no_gp_o : D1.out.wire ≠ .gate gp := by
    intro ho; cases hw : C1.out.wire with
    | const _ => simp [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, inlineLit, hw] at ho
    | var y => simp only [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw] at ho; cases ha : assign1 b true y <;> simp [ha, inlineLit] at ho
    | gate u =>
      simp only [D1, inlineGate, D0, Circuit.substPartial, Lit.substPartial, Wire.substPartial, hw, inlineLit] at ho
      by_cases hub : u = gb
      · simp [hub, Lit.flip, Lit.const] at ho
      · simp only [hub, ite_false] at ho
        have hsd : shiftDown gb u = gp := Wire.gate.inj ho
        have := congrArg (shiftUp gb) hsd
        rw [shiftUp_shiftDown hub, show shiftUp gb gp = gp by simp [shiftUp, hgp_lt_sp]] at this
        exact hgp_ne_out (by rw [hw, this])
  let D2 := inlineGate D1 gp (Lit.const false)
  have hD2wf : D2.WellFormed := inlineGate_wf hD1wf hD1_gp_lt (r := Lit.const false) trivial
  have hD2ev : D2.eval = R := by rw [inlineGate_eval_unused hD1wf hD1_gp_lt hD1_no_gp_g hD1_no_gp_o, hD1ev]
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
      rw [hsu_gp, hsu_gb]; rcases huse with hl | hr; exact Or.inl (hlit_gb _ hl); exact Or.inr (hlit_gb _ hr)
    exact ⟨hs2_lt, reducible_of_const_in hD2wf hs2_lt hconst_in⟩
  rcases exists_consumer_of_constUnder hmin1 σ01 hnc_σ01 hgb_lt hcgb_01 with ⟨sb, hgb_lt_sb, hsb_lt, huse_sb⟩
  rcases hD2_red_of_use_gb sb hsb_lt huse_sb with ⟨hsb2_lt, r_sb, hr_sb_lt, hr_sb_eq⟩
  let CR := inlineGate D2 (sb - 2) r_sb
  have hCRwf : CR.WellFormed := inlineGate_wf hD2wf hsb2_lt hr_sb_lt
  have hCRev : CR.eval = R := by rw [inlineGate_eval hD2wf hsb2_lt hr_sb_lt hr_sb_eq, hD2ev]
  have hCRsz_le : CR.size ≤ beta_h + 5 * k - 3 := by simp only [CR, D2, D1, inlineGate, D0, Circuit.substPartial]; omega
  have hCRsz_ge : beta_h + 5 * k - 3 ≤ CR.size := hlb_R CR hCRwf hCRev
  have hCRsz : CR.size = beta_h + 5 * k - 3 := by omega
  have hCRmin : IsMinCircuit CR R := ⟨hCRwf, hCRev, fun C' hwf' hev' => by rw [hCRsz]; exact hlb_R C' hwf' hev'⟩
  have hgp_le_CR : gp ≤ CR.size := by simp only [CR, D2, D1, inlineGate, D0, Circuit.substPartial]; omega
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
      (fun j hj hlt hu => by have := honly_p j hlt hu; omega) (fun y hy => update_other env hy vp) hlitA_lt hlitA_ne_p
  have hC1_litA_indep_b : ∀ env vb, C1.evalLit (update env b vb) litA = C1.evalLit env litA := fun env vb =>
    evalLit_eq_below_of_no_var hmin1.1 (Nat.le_of_lt hgp_lt)
      (fun j hj hlt hu => by have := honly_b j hlt hu; omega) (fun y hy => update_other env hy vb) hlitA_lt hlitA_ne_b
  have hCR_evalLit_A : ∀ env, CR.evalLit env litA = C1.evalLit env litA := by
    intro env; cases hw : litA.wire with
    | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | var y => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | gate j =>
      have hj : j < gp := by rw [hw] at hlitA_lt; exact hlitA_lt
      have heq1 : CR.evalLit env litA = C1.evalLit (update env b true) litA := by
        simp only [Circuit.evalLit, Circuit.evalWire, hw, hCR_evalGate_below_gp env j hj]
      rw [heq1, hC1_litA_indep_b env true]
  have hlitA_spec : ∀ env, R env = true → CR.evalLit env litA = (env e0 || env eLast) := by
    intro env hRenv; rw [hCR_evalLit_A]
    cases hdisj_e : (env e0 || env eLast)
    · have he0f : env e0 = false := by cases h1 : env e0; rfl; simp [h1] at hdisj_e
      have helf : env eLast = false := by cases h2 : env eLast; rfl; simp [h2] at hdisj_e
      let e10 := update (update env p true) b false
      let e11 := update (update env p true) b true
      have hH10 : H e10 = false := by
        cases hc : H e10; · rfl
        · exfalso; rcases ((hH_iff _).mp hc).2.2.1 with h1 | h2 | h3
          · simp [e10, update] at h1
          · dsimp only [e10] at h2; rw [update_other _ (by omega : e0 ≠ b), update_other _ (by omega : e0 ≠ p)] at h2; rw [he0f] at h2; cases h2
          · dsimp only [e10] at h3; rw [update_other _ (by omega : eLast ≠ b), update_other _ (by omega : eLast ≠ p)] at h3; rw [helf] at h3; cases h3
      have hH11 : H e11 = true := by
        apply (hH_iff _).mpr
        have hR' : R e11 = true := by
          rw [show e11 = update (update env b true) p true from update_comm env (by omega : p ≠ b) true true,
              hR_indep_pb env true true]; exact hRenv
        rcases (hR_iff _).mp hR' with ⟨hh', hc'⟩
        exact ⟨hh', hc', Or.inl (by simp [e11, update]), Or.inr (by simp [e11, update])⟩
      cases hA : C1.evalLit env litA; · rfl
      · exfalso
        have hA10 : C1.evalLit e10 litA = true := by dsimp only [e10]; rw [hC1_litA_indep_b, hC1_litA_indep_p, hA]
        have hA11 : C1.evalLit e11 litA = true := by dsimp only [e11]; rw [hC1_litA_indep_b, hC1_litA_indep_p, hA]
        have hgb_eq : C1.evalGate e10 gb = C1.evalGate e11 gb := by
          rw [hgb_eval e10, hgb_eval e11, hA10, hA11]; simp [e10, e11, update, show p ≠ b by omega]
        have hev_eq : C1.eval e10 = C1.eval e11 :=
          evalLit_eq_of_unique_var_agree hmin1.1 honly_b (fun y hy => by simp [e10, e11, update, hy]) hgb_eq hmin1.1.2 hno_out_b
        rw [hmin1.2.1] at hev_eq; change H e10 = H e11 at hev_eq; rw [hH10, hH11] at hev_eq; cases hev_eq
    · let e00 := update (update env b false) p false
      let e10 := update (update env b false) p true
      have hH00 : H e00 = false := by
        cases hc : H e00; · rfl
        · exfalso; rcases ((hH_iff _).mp hc).2.2.2 with h1 | h2
          · simp [e00, update] at h1
          · dsimp only [e00] at h2; rw [update_other _ (by omega : b ≠ p), update_same] at h2; cases h2
      have hH10 : H e10 = true := by
        apply (hH_iff _).mpr
        have hR' : R e10 = true := by rw [hR_indep_pb env true false]; exact hRenv
        rcases (hR_iff _).mp hR' with ⟨hh', hc'⟩
        refine ⟨hh', hc', ?_, Or.inl (by simp [e10, update])⟩
        rw [Bool.or_eq_true] at hdisj_e
        rcases hdisj_e with he0t | helt
        · right; left; dsimp only [e10]; rw [update_other _ (by omega : e0 ≠ p), update_other _ (by omega : e0 ≠ b)]; exact he0t
        · right; right; dsimp only [e10]; rw [update_other _ (by omega : eLast ≠ p), update_other _ (by omega : eLast ≠ b)]; exact helt
      cases hA : C1.evalLit env litA
      · exfalso
        have hA00 : C1.evalLit e00 litA = false := by dsimp only [e00]; rw [hC1_litA_indep_p, hC1_litA_indep_b, hA]
        have hA10 : C1.evalLit e10 litA = false := by dsimp only [e10]; rw [hC1_litA_indep_p, hC1_litA_indep_b, hA]
        have hgp_eq : C1.evalGate e00 gp = C1.evalGate e10 gp := by rw [hgp_eval e00, hgp_eval e10, hA00, hA10]; simp
        have hev_eq : C1.eval e00 = C1.eval e10 :=
          evalLit_eq_of_unique_var_agree hmin1.1 honly_p (fun y hy => by simp [e00, e10, update, hy]) hgp_eq hmin1.1.2 hno_out_p
        rw [hmin1.2.1] at hev_eq; change H e00 = H e10 at hev_eq; rw [hH00, hH10] at hev_eq; cases hev_eq
      · rfl
  -- Step 4: Fanout-1 of `e0` in `CR` (`|CR| = beta_h + 5k - 3`) and the 6 `patchEnv env_h M`-lifted witnesses!
  rcases fanout1_of_restrict_lb (need := beta_h + 5 * k - 2) (a := true) hCRmin (by omega) hdep_R_e0 hnc_Re0f
    (by exact fcLB_mono hlb_Re0f (by omega)) with ⟨q1, hq1_lt, hfo_e0, hno_out_e0, huse_q1, hctrl_q1⟩
  have honly_e0 : ∀ j < CR.size, (CR.gate j).usesWire (.var e0) → j = q1 :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hq1_lt hu huse_q1
  let c_q1 := (CR.gate q1).op.ctrlVal
  let litW1 := ((CR.gate q1).otherLit (.var e0)).flip (!c_q1)
  have hlitW1_lt : litW1.wire.lt q1 := Gate.otherLit_lt (hCRwf.1 q1 hq1_lt) (.var e0)
  have hq1_eval : ∀ env, CR.evalGate env q1 = xor (env e0 || CR.evalLit env litW1) (!c_q1) :=
    evalGate_of_ctrl_true hCRwf hq1_lt huse_q1 hctrl_q1
  let base1 := patchEnv env_h M (fun _ => true)
  let wα : Nat → Bool := update (update base1 e0 false) eLast false
  let wβ : Nat → Bool := update (update (update (update base1 1 false) e1 false) e0 false) eLast false
  let wβ' : Nat → Bool := update wβ 1 true
  let wz2 : Nat → Bool := update wβ eLast true
  let wz3 : Nat → Bool := update wz2 1 true
  let wγ : Nat → Bool := update (update (update base1 1 false) e0 false) eLast false
  have hh_base1 : h base1 = true := by rw [eval_h_patchEnv hdisj, henv_h]
  have hR_wα : R wα = true := (hR_iff _).mpr ⟨by
    dsimp only [wα]; rw [eval_h_update_lt hdisj _ (by omega : eLast < M) false,
                         eval_h_update_lt hdisj _ (by omega : e0 < M) false, hh_base1],
    fun v hv _ => Or.inl (by dsimp only [wα]; rw [update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0)]
                             simp [base1, patchEnv_lt env_h M _ (show v < M by omega)])⟩
  have hR_wα1 : R (update wα e0 true) = true := (hR_iff _).mpr ⟨by
    dsimp only [wα]; rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) false,
                         eval_h_update_lt hdisj _ (by omega : e0 < M) false, hh_base1],
    fun v hv _ => Or.inl (by dsimp only [wα]; rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
                                                  update_other _ (by omega : v ≠ e0)]
                             simp [base1, patchEnv_lt env_h M _ (show v < M by omega)])⟩
  have hR_wβ : R wβ = false := by
    cases hc : R wβ; · rfl
    · exfalso; have h1 := ((hR_iff _).mp hc).2 1 (by omega) (by omega)
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1] at h1; rcases h1 with a | b' | c
      · dsimp only [wβ] at a; rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0),
                                   update_other _ (by omega : 1 ≠ e1), update_same] at a; cases a
      · dsimp only [wβ] at b'; rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
                                    update_other _ (by omega : e1 ≠ e0), update_same] at b'; cases b'
      · dsimp only [wβ] at c; rw [show m + 1 + 0 = e0 from rfl, update_other _ (by omega : e0 ≠ eLast), update_same] at c; cases c
  have hR_wβ1 : R (update wβ e0 true) = true := (hR_iff _).mpr ⟨by
    dsimp only [wβ]; rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) false,
                         eval_h_update_lt hdisj _ (by omega : e0 < M) false, eval_h_update_lt hdisj _ (by omega : e1 < M) false,
                         eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · left; dsimp only [wβ]
        rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
            update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wβ' : R wβ' = true := (hR_iff _).mpr ⟨by
    dsimp only [wβ', wβ]; rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) false,
                              eval_h_update_lt hdisj _ (by omega : e0 < M) false, eval_h_update_lt hdisj _ (by omega : e1 < M) false,
                              eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1; · subst hv1; left; simp [wβ', update]
      · left; dsimp only [wβ', wβ]
        rw [update_other _ hv1, update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0),
            update_other _ (by omega : v ≠ e1), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wβ'1 : R (update wβ' e0 true) = true := (hR_iff _).mpr ⟨by
    dsimp only [wβ', wβ]; rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : 1 < M) true,
                              eval_h_update_lt hdisj _ (by omega : eLast < M) false, eval_h_update_lt hdisj _ (by omega : e0 < M) false,
                              eval_h_update_lt hdisj _ (by omega : e1 < M) false, eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1; · subst hv1; left; rw [update_other _ (by omega : 1 ≠ e0)]; simp [wβ', update]
      · left; dsimp only [wβ', wβ]
        rw [update_other _ (by omega : v ≠ e0), update_other _ hv1, update_other _ (by omega : v ≠ eLast),
            update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wz2 : R wz2 = false := by
    cases hc : R wz2; · rfl
    · exfalso; have h1 := ((hR_iff _).mp hc).2 1 (by omega) (by omega)
      have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
      rw [hp1] at h1; rcases h1 with a | b' | c
      · dsimp only [wz2, wβ] at a; rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ eLast),
                                        update_other _ (by omega : 1 ≠ e0), update_other _ (by omega : 1 ≠ e1), update_same] at a; cases a
      · dsimp only [wz2, wβ] at b'; rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
                                         update_other _ (by omega : e1 ≠ eLast), update_other _ (by omega : e1 ≠ e0), update_same] at b'; cases b'
      · dsimp only [wz2, wβ] at c; rw [show m + 1 + 0 = e0 from rfl, update_other _ (by omega : e0 ≠ eLast),
                                        update_other _ (by omega : e0 ≠ eLast), update_same] at c; cases c
  have hR_wz21 : R (update wz2 e0 true) = true := (hR_iff _).mpr ⟨by
    dsimp only [wz2, wβ]; rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) true,
                              eval_h_update_lt hdisj _ (by omega : eLast < M) false, eval_h_update_lt hdisj _ (by omega : e0 < M) false,
                              eval_h_update_lt hdisj _ (by omega : e1 < M) false, eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · left; dsimp only [wz2, wβ]
        rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
            update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0),
            update_other _ (by omega : v ≠ e1), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wz3 : R wz3 = true := (hR_iff _).mpr ⟨by
    dsimp only [wz3, wz2, wβ]; rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) true,
                                   eval_h_update_lt hdisj _ (by omega : eLast < M) false, eval_h_update_lt hdisj _ (by omega : e0 < M) false,
                                   eval_h_update_lt hdisj _ (by omega : e1 < M) false, eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1; · subst hv1; left; simp [wz3, update]
      · left; dsimp only [wz3, wz2, wβ]
        rw [update_other _ hv1, update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ eLast),
            update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ e1), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wγ : R wγ = true := (hR_iff _).mpr ⟨by
    dsimp only [wγ]; rw [eval_h_update_lt hdisj _ (by omega : eLast < M) false, eval_h_update_lt hdisj _ (by omega : e0 < M) false,
                         eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1
      · subst hv1; right; left; dsimp only [wγ]
        rw [show m + 1 + 1 = e1 from rfl, update_other _ (by omega : e1 ≠ eLast),
            update_other _ (by omega : e1 ≠ e0), update_other _ (by omega : e1 ≠ 1)]
        simp [base1, patchEnv_lt env_h M _ (show e1 < M by omega)]
      · left; dsimp only [wγ]
        rw [update_other _ (by omega : v ≠ eLast), update_other _ (by omega : v ≠ e0), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hR_wγ1 : R (update wγ e0 true) = true := (hR_iff _).mpr ⟨by
    dsimp only [wγ]; rw [eval_h_update_lt hdisj _ (by omega : e0 < M) true, eval_h_update_lt hdisj _ (by omega : eLast < M) false,
                         eval_h_update_lt hdisj _ (by omega : e0 < M) false, eval_h_update_lt hdisj _ (by omega : 1 < M) false, hh_base1],
    fun v hv _ => by
      by_cases hv1 : v = 1
      · subst hv1; right; right
        have hp1 : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
        rw [hp1, show m + 1 + 0 = e0 from rfl, update_same]
      · left; dsimp only [wγ]
        rw [update_other _ (by omega : v ≠ e0), update_other _ (by omega : v ≠ eLast),
            update_other _ (by omega : v ≠ e0), update_other _ hv1]
        simp [base1, patchEnv_lt env_h M _ (show v < M by omega)]⟩
  have hA_wα : CR.evalLit wα litA = false := by
    rw [hlitA_spec wα hR_wα]; dsimp only [wα]; rw [update_other _ (by omega : e0 ≠ eLast), update_same, update_same]; rfl
  have hA_wα1 : CR.evalLit (update wα e0 true) litA = true := by rw [hlitA_spec _ hR_wα1, update_same]; rfl
  have hA_wβ' : CR.evalLit wβ' litA = false := by
    rw [hlitA_spec wβ' hR_wβ']; dsimp only [wβ', wβ]
    rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast), update_same,
        update_other _ (by omega : eLast ≠ 1), update_same]; rfl
  have hA_wβ'1 : CR.evalLit (update wβ' e0 true) litA = true := by rw [hlitA_spec _ hR_wβ'1, update_same]; rfl
  have hA_wz3 : CR.evalLit wz3 litA = true := by
    rw [hlitA_spec wz3 hR_wz3]; dsimp only [wz3, wz2]; rw [update_other _ (by omega : eLast ≠ 1), update_same]; simp
  have hA_wγ : CR.evalLit wγ litA = false := by
    rw [hlitA_spec wγ hR_wγ]; dsimp only [wγ]; rw [update_other _ (by omega : e0 ≠ eLast), update_same, update_same]; rfl
  have hA_wγ1 : CR.evalLit (update wγ e0 true) litA = true := by rw [hlitA_spec _ hR_wγ1, update_same]; rfl
  have hlitA_ne_e0 : litA.wire ≠ .var e0 := by
    intro h'
    have h1 : CR.evalLit wα litA = CR.evalLit wz3 litA := by
      simp only [Circuit.evalLit, h', Circuit.evalWire]
      have hα0 : wα e0 = false := by dsimp only [wα]; rw [update_other _ (by omega : e0 ≠ eLast), update_same]
      have hz0 : wz3 e0 = false := by
        dsimp only [wz3, wz2, wβ]
        rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast),
            update_other _ (by omega : e0 ≠ eLast), update_same]
      rw [hα0, hz0]
    rw [hA_wα, hA_wz3] at h1; cases h1
  have hW1_false_of_flip : ∀ w : Nat → Bool,
      (CR.evalLit w litA ≠ CR.evalLit (update w e0 true) litA ∨ R w ≠ R (update w e0 true)) →
      CR.evalLit w litW1 = false := by
    intro w hflip; cases hW : CR.evalLit w litW1; · rfl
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
  have hlitW1_ne_1 : litW1.wire ≠ .var 1 := by
    intro h'
    have h1 : CR.evalLit wα litW1 = xor true litW1.neg := by
      simp only [Circuit.evalLit, h', Circuit.evalWire]
      dsimp only [wα]; rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0)]
      simp [base1, patchEnv_lt env_h M _ (show (1 : Nat) < M by omega)]
    have h2 : CR.evalLit wβ litW1 = xor false litW1.neg := by
      simp only [Circuit.evalLit, h', Circuit.evalWire]
      dsimp only [wβ]; rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0),
                           update_other _ (by omega : 1 ≠ e1), update_same]
    rw [hW1_wα] at h1; rw [hW1_wβ] at h2
    cases hn : litW1.neg <;> rw [hn] at h1 h2 <;> simp at h1 h2
  have hq1_no_1 : ¬ (CR.gate q1).usesWire (.var 1) := by
    intro hu; exact hlitW1_ne_1 (Gate.otherLit_wire_eq huse_q1 hu (fun e => by have := Wire.var.inj e; omega))
  have hdead_cap_b1 : ∀ b1 : Bool, countTrue (deadUnder CR (assign2 e0 true 1 b1)) CR.size ≤ 3 := fun b1 => by
    have hd := deadUnder_lb hCRwf hCRev (assign2 e0 true 1 b1) (by rw [hRe0t_indep_1 b1]; exact hlb_Re0t); omega
  have hnc_b1 : ∀ b1 : Bool, NonConst (restrictPartial R (assign2 e0 true 1 b1)) := fun b1 => by
    rw [hRe0t_indep_1 b1]; exact hnc_Re0t
  have hcq1_b1 : ∀ b1 : Bool, constUnder CR (assign2 e0 true 1 b1) q1 = true := fun b1 =>
    constUnder_of_ctrl_var hCRwf (assign2 e0 true 1 b1) hq1_lt huse_q1 (by simp [assign2, hctrl_q1])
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
    refine ⟨patchEnv env_h M (fun _ => false), patchEnv env_h M (fun _ => true), ?_⟩
    simp only [restrictFn]
    have hf : R (update (patchEnv env_h M (fun _ => false)) 1 true) = false := by
      cases hc : R (update (patchEnv env_h M (fun _ => false)) 1 true); · rfl
      · exfalso; rcases ((hR_iff _).mp hc).2 2 (by omega) (by omega) with a | b' | c
        · rw [update_other _ (by omega : (2 : Nat) ≠ 1)] at a; simp [patchEnv_lt env_h M _ (show (2 : Nat) < M by omega)] at a
        · rw [update_other _ (by omega : m + 1 + 2 ≠ 1)] at b'; simp [patchEnv_lt env_h M _ (show m + 1 + 2 < M by omega)] at b'
        · have hp2 : (2 + m - 1) % m = 1 := by
            have : 2 + m - 1 = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp2, update_other _ (by omega : m + 1 + 1 ≠ 1)] at c; simp [patchEnv_lt env_h M _ (show m + 1 + 1 < M by omega)] at c
    have ht : R (update (patchEnv env_h M (fun _ => true)) 1 true) = true :=
      (hR_iff _).mpr ⟨by rw [eval_h_update_lt hdisj _ (by omega : 1 < M) true, eval_h_patchEnv hdisj, henv_h],
        fun v hv _ => Or.inl (by by_cases hv1 : v = 1 <;> simp [update, hv1, patchEnv_lt env_h M _ (show v < M by omega)])⟩
    rw [hf, ht]; simp
  rcases essential_var_in_gate hCRwf hCRev hdep_R_1 ⟨true, hnc_R1t⟩ with ⟨qx0, hqx0_lt, huse_qx0⟩
  rcases exists_consumer_of_constUnder hCRmin (assign2 e0 true 1 false) (hnc_b1 false) hq1_lt (hcq1_b1 false)
    with ⟨s1_0, hq1_lt_s1, hs1_lt, huse_s1⟩
  by_cases hcase1 : ∃ s < CR.size, (CR.gate s).usesWire (.gate q1) ∧ (CR.gate s).usesWire (.var 1)
  · rcases hcase1 with ⟨sStar, hsStar_lt, huse_sStar_q1, huse_sStar_1⟩
    let σ0 := assign2 e0 true 1 false
    have hq1_lt_sStar : q1 < sStar := gate_lt_of_uses_gate hCRwf hsStar_lt huse_sStar_q1
    have hcsStar : constUnder CR σ0 sStar = true :=
      constUnder_of_uses_two_wireConst hCRwf σ0 hsStar_lt (by simp) huse_sStar_q1 huse_sStar_1
        (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 false)
        (by simp [wireConstUnder, σ0, assign2, show (1 : Nat) ≠ e0 by omega])
    rcases exists_consumer_of_constUnder hCRmin σ0 (hnc_b1 false) hsStar_lt hcsStar with ⟨s', hsStar_lt_s', hs'_lt, huse_s'⟩
    have hnd3 : [q1, sStar, s'].Nodup := by simp [show q1 ≠ sStar by omega, show q1 ≠ s' by omega, show sStar ≠ s' by omega]
    have hlt3 : ∀ x ∈ [q1, sStar, s'], x < CR.size := fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3 : ∀ x ∈ [q1, sStar, s'], deadUnder CR σ0 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder (hcq1_b1 false)
      · exact deadUnder_of_constUnder hcsStar
      · exact deadUnder_of_uses_constUnder hsStar_lt hcsStar huse_s'
    have hno_1_below : ∀ j < sStar, j < CR.size → ¬ (CR.gate j).usesWire (.var 1) := by
      intro j hj hj_lt huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hj_lt
        (deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse)
      simp at hmem; rcases hmem with rfl | rfl | rfl; exact hq1_no_1 huse; omega; omega
    have honly_q1 : ∀ j < CR.size, (CR.gate j).usesWire (.gate q1) → j = sStar := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hj
        (deadUnder_of_uses_constUnder hq1_lt (hcq1_b1 false) huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · have hlt := gate_lt_of_uses_gate hCRwf hj huse; omega
      · exact h2
      · subst h3
        have hcs' : constUnder CR σ0 j = true :=
          constUnder_of_uses_two_wireConst hCRwf σ0 hj (fun e => by have := Wire.gate.inj e; omega) huse huse_s'
            (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 false) (by simp [wireConstUnder, hsStar_lt, hcsStar])
        rcases exists_consumer_of_constUnder hCRmin σ0 (hnc_b1 false) hj hcs' with ⟨s'', hs'_lt_s'', hs''_lt, huse_s''⟩
        have hmem'' := mem_of_countTrue_eq_list hnd3 hlt3 hP3 (hdead_cap_b1 false) hs''_lt
          (deadUnder_of_uses_constUnder hj hcs' huse_s'')
        simp at hmem''; rcases hmem'' with h1' | h2' | h3' <;> omega
    by_cases hAq1 : litA.wire = .gate q1
    · have hnegA : litA.neg = !c_q1 := by
        have h1 : CR.evalLit (update wα e0 true) litA = xor c_q1 litA.neg := by
          simp only [Circuit.evalLit, hAq1, Circuit.evalWire, hq1_eval, update_same]; cases c_q1 <;> rfl
        rw [hA_wα1] at h1; cases hc : c_q1 <;> cases hn : litA.neg <;> simp [hc, hn] at h1 ⊢
      have hW1_wz3 : CR.evalLit wz3 litW1 = false := by
        rw [← hW1_wz2]
        exact (evalLit_eq_below_of_no_var hCRwf (Nat.le_of_lt hsStar_lt) hno_1_below
          (fun y hy => (update_other wz2 hy true).symm) (Wire.lt_mono hlitW1_lt (Nat.le_of_lt hq1_lt_sStar)) hlitW1_ne_1).symm
      have hA_wz3_f : CR.evalLit wz3 litA = false := by
        rw [Circuit.evalLit, hAq1, Circuit.evalWire, hq1_eval, hW1_wz3, hnegA]
        have he0_z3 : wz3 e0 = false := by
          dsimp only [wz3, wz2, wβ]; rw [update_other _ (by omega : e0 ≠ 1), update_other _ (by omega : e0 ≠ eLast),
                                          update_other _ (by omega : e0 ≠ eLast), update_same]
        rw [he0_z3]; cases c_q1 <;> rfl
      rw [hA_wz3] at hA_wz3_f; cases hA_wz3_f
    · let cx := (CR.gate sStar).ctrlOfWire (.var 1)
      let w := if cx then wα else wγ
      have hw_1 : w 1 = cx := by
        cases hcx : cx
        · simp only [w, hcx, Bool.false_eq_true, ite_false]; dsimp only [wγ]
          rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0), update_same]
        · simp only [w, hcx, ite_true]; dsimp only [wα]
          rw [update_other _ (by omega : 1 ≠ eLast), update_other _ (by omega : 1 ≠ e0)]
          simp [base1, patchEnv_lt env_h M _ (show (1 : Nat) < M by omega)]
      have hw_A_flip : CR.evalLit w litA ≠ CR.evalLit (update w e0 true) litA := by
        cases hcx : cx
        · simp only [w, hcx, Bool.false_eq_true, ite_false]; rw [hA_wγ, hA_wγ1]; simp
        · simp only [w, hcx, ite_true]; rw [hA_wα, hA_wα1]; simp
      have hsStar_eq : CR.evalGate w sStar = CR.evalGate (update w e0 true) sStar := by
        have hconst_sStar : constUnder CR (assign1 1 cx) sStar = true :=
          constUnder_of_ctrl_var hCRwf (assign1 1 cx) hsStar_lt huse_sStar_1 (by simp [assign1, cx])
        rw [constUnder_iff] at hconst_sStar; rcases hconst_sStar with ⟨bv, hbv⟩
        have h1 : applyPartial (assign1 1 cx) w = w := by
          funext y
          by_cases hy : y = 1
          · subst hy; simp [applyPartial, assign1, hw_1]
          · simp [applyPartial, assign1, hy]
        have h2 : applyPartial (assign1 1 cx) (update w e0 true) = update w e0 true := by
          funext y; by_cases hy : y = 1
          · subst hy; simp [applyPartial, assign1, update_other w (by omega : 1 ≠ e0), hw_1]
          · simp [applyPartial, assign1, hy]
        calc CR.evalGate w sStar = CR.evalGate (applyPartial (assign1 1 cx) w) sStar := by rw [h1]
          _ = bv := hbv w
          _ = CR.evalGate (applyPartial (assign1 1 cx) (update w e0 true)) sStar := (hbv (update w e0 true)).symm
          _ = CR.evalGate (update w e0 true) sStar := by rw [h2]
      exact hw_A_flip (evalLit_eq_of_chain_agree hCRwf honly_e0 honly_q1
        (fun y hy => (update_other w hy true).symm) hsStar_eq hlitA_lt_CR hlitA_ne_e0 hAq1)
  · let σ0 := assign2 e0 true 1 false
    have hqx0_ne_q1 : qx0 ≠ q1 := fun e => hq1_no_1 (e ▸ huse_qx0)
    have hqx0_ne_s1 : qx0 ≠ s1_0 := fun e => hcase1 ⟨s1_0, hs1_lt, huse_s1, e ▸ huse_qx0⟩
    have hnd3 : [q1, s1_0, qx0].Nodup := by simp [show q1 ≠ s1_0 by omega, Ne.symm hqx0_ne_q1, Ne.symm hqx0_ne_s1]
    have hlt3 : ∀ x ∈ [q1, s1_0, qx0], x < CR.size := fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hP3_0 : ∀ x ∈ [q1, s1_0, qx0], deadUnder CR σ0 x = true := fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact deadUnder_of_constUnder (hcq1_b1 false)
      · exact deadUnder_of_uses_constUnder hq1_lt (hcq1_b1 false) huse_s1
      · exact deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse_qx0
    have honly_1 : ∀ j < CR.size, (CR.gate j).usesWire (.var 1) → j = qx0 := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3_0 (hdead_cap_b1 false) hj
        (deadUnder_of_uses_var_some (by simp [σ0, assign2, show (1 : Nat) ≠ e0 by omega]) huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact (hq1_no_1 (h1 ▸ huse)).elim
      · exact (hcase1 ⟨s1_0, hs1_lt, huse_s1, h2 ▸ huse⟩).elim
      · exact h3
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
    have honly_qx0 : ∀ j < CR.size, (CR.gate j).usesWire (.gate qx0) → j = q1 := by
      intro j hj huse
      have hmem := mem_of_countTrue_eq_list hnd3 hlt3 hP3_c (hdead_cap_b1 cx) hj
        (deadUnder_of_uses_constUnder hqx0_lt hcqx_c huse)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · exact h1
      · subst h2
        have hcs1 : constUnder CR σc j = true :=
          constUnder_of_uses_two_wireConst hCRwf σc hj (fun e => hqx0_ne_q1 (Wire.gate.inj e).symm) huse_s1 huse
            (by simp [wireConstUnder, hq1_lt]; exact hcq1_b1 cx) (by simp [wireConstUnder, hqx0_lt, hcqx_c])
        rcases exists_consumer_of_constUnder hCRmin σc (hnc_b1 cx) hj hcs1 with ⟨s1', hs1_lt_s1', hs1'_lt, huse_s1'⟩
        have hmem' := mem_of_countTrue_eq_list hnd3 hlt3 hP3_c (hdead_cap_b1 cx) hs1'_lt
          (deadUnder_of_uses_constUnder hj hcs1 huse_s1')
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
        have hqx0_lt_s1 : qx0 < j := gate_lt_of_uses_gate hCRwf hj huse
        rcases hmem' with h1' | h2' | h3' <;> omega
      · have hlt := gate_lt_of_uses_gate hCRwf hj huse; omega
    have hq1_eq : CR.evalGate wβ q1 = CR.evalGate wβ' q1 := by
      rw [hq1_eval wβ, hq1_eval wβ', hW1_wβ, hW1_wβ', (update_other wβ (by omega : e0 ≠ 1) true).symm]
    have hev_eq : CR.eval wβ = CR.eval wβ' :=
      evalLit_eq_of_chain_agree hCRwf honly_1 honly_qx0 (fun y hy => (update_other wβ hy true).symm) hq1_eq hCRwf.2 hno_out_1 hqx0_ne_out
    rw [hCRev, hR_wβ, hR_wβ'] at hev_eq; cases hev_eq

/-! ## Section 6: Theorem 6(2) — `Q_m`, Odd-Cycle `COVER(C_{2k+1}) ≥ 3k + 1`, & `C_{2k+1}^+|_{x_0 = 0} ≥ 5k + 1` -/

/-- Path-cover function `Q_m := ⋀_{i=0}^{m-2} (e_i ∨ e_{i+1})` on variables `0 .. m - 1` (`m ≥ 2`). -/
def t6_Qm (m : Nat) : BoolFn Nat :=
  fun env => (List.range (m - 1)).all (fun i => env i || env (i + 1))

theorem t6_Qm_iff {m : Nat} (env : Nat → Bool) :
    t6_Qm m env = true ↔ ∀ i < m - 1, env i = true ∨ env (i + 1) = true := by
  simp [t6_Qm]

theorem t6_Qm_nonConst {m : Nat} (hm : 2 ≤ m) : NonConst (t6_Qm m) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hf : t6_Qm m (fun _ => false) = false := by
    cases hc : t6_Qm m (fun _ => false); · rfl
    · exfalso; rcases (t6_Qm_iff _).mp hc 0 (by omega) with h | h <;> cases h
  have ht : t6_Qm m (fun _ => true) = true := (t6_Qm_iff _).mpr (fun _ _ => Or.inl rfl)
  rw [hf, ht]; simp

theorem t6_Qm_lb_both (k : Nat) (hk : 1 ≤ k) :
    FcLB (t6_Qm (2 * k)) (3 * k - 2) ∧ FcLB (t6_Qm (2 * k + 1)) (3 * k - 1) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0
      constructor
      · -- `Q_2 = env 0 || env 1`: `FcLB ≥ 1`
        intro C hwf hev
        have hnd : [0, 1].Nodup := by simp
        have hess : ∀ x ∈ [0, 1], DependsOn (t6_Qm 2) x := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact ⟨fun _ => false, by simp [t6_Qm, update]⟩
          · exact ⟨fun _ => false, by simp [t6_Qm, update]⟩
        have := ess_rule hnd hess C hwf hev; simp at this; exact this
      · -- `Q_3 = (env 0 || env 1) && (env 1 || env 2)`: `FcLB ≥ 2`
        intro C hwf hev
        have hnd : [0, 1, 2].Nodup := by simp
        have hess : ∀ x ∈ [0, 1, 2], DependsOn (t6_Qm 3) x := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨fun y => y == 2, by simp [t6_Qm, update, List.range_succ]⟩
          · exact ⟨fun _ => false, by simp [t6_Qm, update, List.range_succ]⟩
          · exact ⟨fun y => y == 0, by simp [t6_Qm, update, List.range_succ]⟩
        have := ess_rule hnd hess C hwf hev; simp at this; exact this
    · have ⟨hEv, hOd⟩ := ih (by omega)
      -- First prove `FcLB (t6_Qm (2 * (k' + 1))) (3 * (k' + 1) - 2)` via `SPLIT_2(0)`:
      have hEv' : FcLB (t6_Qm (2 * (k' + 1))) (3 * (k' + 1) - 2) := by
        have hdep0 : DependsOn (t6_Qm (2 * (k' + 1))) 0 := by
          refine ⟨fun y => y != 1, ?_⟩
          have hf : t6_Qm (2 * (k' + 1)) (update (fun y => y != 1) 0 false) = false := by
            cases hc : t6_Qm (2 * (k' + 1)) (update (fun y => y != 1) 0 false); · rfl
            · exfalso; rcases (t6_Qm_iff _).mp hc 0 (by omega) with h | h <;> simp [update] at h
          have ht : t6_Qm (2 * (k' + 1)) (update (fun y => y != 1) 0 true) = true := by
            apply (t6_Qm_iff _).mpr; intro i hi
            by_cases hi0 : i = 0; · subst hi0; left; simp [update]
            · by_cases hi1 : i = 1; · subst hi1; right; simp [update]
              · left; simp [update, hi0, hi1]
          rw [hf, ht]; simp
        have h0 : FcLB (restrictFn (t6_Qm (2 * (k' + 1))) 0 false) (3 * k' - 1) := by
          have hdep1 : DependsOn (restrictFn (t6_Qm (2 * (k' + 1))) 0 false) 1 := by
            refine ⟨fun _ => true, ?_⟩
            simp only [restrictFn]
            have hf : t6_Qm (2 * (k' + 1)) (update (update (fun _ => true) 1 false) 0 false) = false := by
              cases hc : t6_Qm (2 * (k' + 1)) (update (update (fun _ => true) 1 false) 0 false); · rfl
              · exfalso; rcases (t6_Qm_iff _).mp hc 0 (by omega) with h | h <;> simp [update] at h
            have ht : t6_Qm (2 * (k' + 1)) (update (update (fun _ => true) 1 true) 0 false) = true := by
              apply (t6_Qm_iff _).mpr; intro i hi
              by_cases hi0 : i = 0; · subst hi0; right; simp [update]
              · left; simp [update, hi0]
            rw [hf, ht]; simp
          let φ : Nat → Nat := fun y => y - 2
          have heq : ∀ env, restrictFn (restrictFn (t6_Qm (2 * (k' + 1))) 0 false) 1 true (fun y => env (φ y)) =
              t6_Qm (2 * k') env := by
            intro env; apply Bool.eq_iff_iff.mpr; simp only [restrictFn]; rw [t6_Qm_iff, t6_Qm_iff]
            constructor
            · intro hc i hi
              rcases hc (i + 2) (by omega) with a | b
              · left; simp [update, φ] at a; exact a
              · right; simp [update, φ, show i + 2 + 1 - 2 = i + 1 by omega] at b; exact b
            · intro hc i hi
              by_cases hi0 : i = 0; · subst hi0; right; simp [update]
              · by_cases hi1 : i = 1; · subst hi1; left; simp [update]
                · rcases hc (i - 2) (by omega) with a | b
                  · left; simp [update, hi0, hi1, φ]; exact a
                  · right
                    rw [update_other _ (by omega : i + 1 ≠ 0), update_other _ (by omega : i + 1 ≠ 1)]
                    dsimp only [φ]
                    rw [show i + 1 - 2 = i - 2 + 1 by omega]; exact b
          exact fcLB_mono (pin1_add hdep1 (nonConst_of_var_equiv φ (t6_Qm_nonConst (by omega)) heq)
            (fcLB_of_var_equiv φ hEv heq)) (by omega)
        have h1 : FcLB (restrictFn (t6_Qm (2 * (k' + 1))) 0 true) (3 * k' - 1) := by
          let φ : Nat → Nat := fun y => y - 1
          have heq : ∀ env, restrictFn (t6_Qm (2 * (k' + 1))) 0 true (fun y => env (φ y)) = t6_Qm (2 * k' + 1) env := by
            intro env; apply Bool.eq_iff_iff.mpr; simp only [restrictFn]; rw [t6_Qm_iff, t6_Qm_iff]
            constructor
            · intro hc i hi
              rcases hc (i + 1) (by omega) with a | b
              · left; simp [update, φ] at a; exact a
              · right; simp [update, φ, show i + 1 + 1 - 1 = i + 1 by omega] at b; exact b
            · intro hc i hi
              by_cases hi0 : i = 0; · subst hi0; left; simp [update]
              · rcases hc (i - 1) (by omega) with a | b
                · left; simp [update, hi0, φ]; exact a
                · right
                  rw [update_other _ (by omega : i + 1 ≠ 0)]
                  dsimp only [φ]
                  rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact b
          exact fcLB_of_var_equiv φ hOd heq
        have hnc0 : NonConst (restrictFn (t6_Qm (2 * (k' + 1))) 0 false) := by
          refine ⟨fun _ => false, fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : t6_Qm (2 * (k' + 1)) (update (fun _ => false) 0 false) = false := by
            cases hc : t6_Qm (2 * (k' + 1)) (update (fun _ => false) 0 false); · rfl
            · exfalso; rcases (t6_Qm_iff _).mp hc 0 (by omega) with h | h <;> simp [update] at h
          have ht : t6_Qm (2 * (k' + 1)) (update (fun _ => true) 0 false) = true :=
            (t6_Qm_iff _).mpr (fun i hi => Or.inr (by simp [update]))
          rw [hf, ht]; simp
        have hnc1 : NonConst (restrictFn (t6_Qm (2 * (k' + 1))) 0 true) := by
          refine ⟨fun _ => false, fun _ => true, ?_⟩
          simp only [restrictFn]
          have hf : t6_Qm (2 * (k' + 1)) (update (fun _ => false) 0 true) = false := by
            cases hc : t6_Qm (2 * (k' + 1)) (update (fun _ => false) 0 true); · rfl
            · exfalso; rcases (t6_Qm_iff _).mp hc 1 (by omega) with h | h <;> simp [update] at h
          have ht : t6_Qm (2 * (k' + 1)) (update (fun _ => true) 0 true) = true :=
            (t6_Qm_iff _).mpr (fun i hi => Or.inr (by simp [update]))
          rw [hf, ht]; simp
        exact fcLB_mono (split2_add hdep0 hnc0 hnc1 h0 h1) (by omega)
      -- Now `FcLB (t6_Qm (2 * (k' + 1) + 1)) (3 * (k' + 1) - 1)` via `PIN_1(0 = true)`:
      have hOd' : FcLB (t6_Qm (2 * (k' + 1) + 1)) (3 * (k' + 1) - 1) := by
        have hdep0 : DependsOn (t6_Qm (2 * (k' + 1) + 1)) 0 := by
          refine ⟨fun y => y != 1, ?_⟩
          have hf : t6_Qm (2 * (k' + 1) + 1) (update (fun y => y != 1) 0 false) = false := by
            cases hc : t6_Qm (2 * (k' + 1) + 1) (update (fun y => y != 1) 0 false); · rfl
            · exfalso; rcases (t6_Qm_iff _).mp hc 0 (by omega) with h | h <;> simp [update] at h
          have ht : t6_Qm (2 * (k' + 1) + 1) (update (fun y => y != 1) 0 true) = true := by
            apply (t6_Qm_iff _).mpr; intro i hi
            by_cases hi0 : i = 0; · subst hi0; left; simp [update]
            · by_cases hi1 : i = 1; · subst hi1; right; simp [update]
              · left; simp [update, hi0, hi1]
          rw [hf, ht]; simp
        let φ : Nat → Nat := fun y => y - 1
        have heq : ∀ env, restrictFn (t6_Qm (2 * (k' + 1) + 1)) 0 true (fun y => env (φ y)) =
            t6_Qm (2 * (k' + 1)) env := by
          intro env; apply Bool.eq_iff_iff.mpr; simp only [restrictFn]; rw [t6_Qm_iff, t6_Qm_iff]
          constructor
          · intro hc i hi
            rcases hc (i + 1) (by omega) with a | b
            · left; simp [update, φ] at a; exact a
            · right; simp [update, φ, show i + 1 + 1 - 1 = i + 1 by omega] at b; exact b
          · intro hc i hi
            by_cases hi0 : i = 0; · subst hi0; left; simp [update]
            · rcases hc (i - 1) (by omega) with a | b
              · left; simp [update, hi0, φ]; exact a
              · right
                rw [update_other _ (by omega : i + 1 ≠ 0)]
                dsimp only [φ]
                rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact b
        exact fcLB_mono (pin1_add hdep0 (nonConst_of_var_equiv φ (t6_Qm_nonConst (by omega)) heq)
          (fcLB_of_var_equiv φ hEv' heq)) (by omega)
      exact ⟨hEv', hOd'⟩

/-- Semantic characterization of `coverFn (cycleGraph m)` (`m ≥ 3`). -/
theorem coverFn_cycleGraph_iff {m : Nat} (hm : 3 ≤ m) (env : Nat → Bool) :
    coverFn (cycleGraph m) env = true ↔
      ∀ v < m, env v = true ∨ env ((v + m - 1) % m) = true := by
  rw [coverFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with ⟨j, hj, hinc, henv⟩
    have hjm : j < m := by rw [cycleGraph_edges_length hm] at hj; exact hj
    rw [cycleGraph_edge hm hjm hj, cycleGraph_edge_incident_iff hm hjm hv] at hinc
    rcases hinc with rfl | rfl; exact Or.inl henv; exact Or.inr henv
  · intro h v hv
    rcases h v hv with h1 | h2
    · refine ⟨v, by rw [cycleGraph_edges_length hm]; exact hv, ?_, h1⟩
      rw [cycleGraph_edge hm hv, cycleGraph_edge_incident_iff hm hv hv]; exact Or.inl rfl
    · have hp : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      refine ⟨(v + m - 1) % m, by rw [cycleGraph_edges_length hm]; exact hp, ?_, h2⟩
      rw [cycleGraph_edge hm hp, cycleGraph_edge_incident_iff hm hp hv]; exact Or.inr rfl

/-- **Theorem 6(2) (`t6_cover_odd_cycle_lb`):**
    For all `k ≥ 1`, `FcLB (coverFn (cycleGraph (2 * k + 1))) (3 * k + 1)`. -/
theorem t6_cover_odd_cycle_lb (k : Nat) (hk : 1 ≤ k) :
    FcLB (coverFn (cycleGraph (2 * k + 1))) (3 * k + 1) := by
  let m := 2 * k + 1
  have hm3 : 3 ≤ m := by omega
  let F := coverFn (cycleGraph m)
  have hnot_dep_ge : ∀ x, m ≤ x → ¬ DependsOn F x := by
    intro x hx ⟨env, hne⟩; apply hne
    apply Bool.eq_iff_iff.mpr; simp only [F]; rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
    constructor <;> intro hc v hv
    · have hp : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      rcases hc v hv with h1 | h2
      · left; simpa [update, show v ≠ x by omega] using h1
      · right; simpa [update, show (v + m - 1) % m ≠ x by omega] using h2
    · have hp : (v + m - 1) % m < m := Nat.mod_lt _ (by omega)
      rcases hc v hv with h1 | h2
      · left; simpa [update, show v ≠ x by omega] using h1
      · right; simpa [update, show (v + m - 1) % m ≠ x by omega] using h2
  -- Helper: cyclic shift symmetry `coverFn (cycleGraph m)` is rotation-invariant!
  have hpred_val : ∀ v < m, (v + m - 1) % m = if v = 0 then m - 1 else v - 1 := fun v hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · simp only [hv0, ite_false]
      rw [show v + m - 1 = m + (v - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsucc_val : ∀ v < m, (v + 1) % m = if v + 1 = m then 0 else v + 1 := fun v hv => by
    by_cases h : v + 1 = m
    · simp [h, Nat.mod_self]
    · simp only [h, ite_false, Nat.mod_eq_of_lt (by omega : v + 1 < m)]
  have hpred_succ : ∀ v < m, ((v + m - 1) % m + 1) % m = v := fun v hv => by
    rw [hpred_val v hv]; split
    · subst_vars; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]
  have hsucc_pred : ∀ v < m, ((v + 1) % m + m - 1) % m = v := fun v hv => by
    rw [hsucc_val v hv]; split
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show v + 1 + m - 1 = m + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
  have hpred_ne : ∀ v < m, (v + m - 1) % m ≠ v := fun v hv => by
    rw [hpred_val v hv]; split <;> omega
  have hsucc_ne : ∀ v < m, (v + 1) % m ≠ v := fun v hv => by
    rw [hsucc_val v hv]; split <;> omega
  have hrot : ∀ (r : Nat), ∀ env,
      F (fun y => env ((y + m - r % m) % m)) = F env := by
    intro r env; apply Bool.eq_iff_iff.mpr; simp only [F]; rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
    have hshift : ∀ a < m, ((a + r % m) % m + m - r % m) % m = a := fun a ha => by
      have hr := Nat.mod_lt r (by omega : 0 < m)
      by_cases hlt : a + r % m < m
      · have h1 : (a + r % m) % m = a + r % m := Nat.mod_eq_of_lt hlt
        rw [h1, show a + r % m + m - r % m = m + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
      · have h1 : (a + r % m) % m = a + r % m - m := by
          have hsub : a + r % m = m + (a + r % m - m) := by omega
          conv => lhs; rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show a + r % m - m + m - r % m = a by omega, Nat.mod_eq_of_lt ha]
    have hprev_rot : ∀ v < m, (((v + m - 1) % m + m - r % m) % m) = (((v + m - r % m) % m + m - 1) % m) := fun v hv => by
      have hr := Nat.mod_lt r (by omega : 0 < m)
      have hL : ((v + m - 1) % m + m - r % m) % m = (v + 2 * m - 1 - r % m) % m := by
        rw [hpred_val v hv]; split
        · subst_vars; congr 1; omega
        · rw [show v + 2 * m - 1 - r % m = m + (v - 1 + m - r % m) by omega, Nat.add_mod_left]
      have hR : ((v + m - r % m) % m + m - 1) % m = (v + 2 * m - 1 - r % m) % m := by
        by_cases hvr : v < r % m
        · have h1 : (v + m - r % m) % m = v + m - r % m := Nat.mod_eq_of_lt (by omega)
          rw [h1]; congr 1; omega
        · have h1 : (v + m - r % m) % m = v - r % m := by
            rw [show v + m - r % m = m + (v - r % m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show v + 2 * m - 1 - r % m = m + (v - r % m + m - 1) by omega, Nat.add_mod_left]
      rw [hL, hR]
    constructor
    · intro hc v hv
      have hv' : (v + r % m) % m < m := Nat.mod_lt _ (by omega)
      have h := hc ((v + r % m) % m) hv'
      rw [hprev_rot _ hv', hshift v hv] at h; exact h
    · intro hc v hv
      rw [hprev_rot v hv]
      exact hc ((v + m - r % m) % m) (Nat.mod_lt _ (by omega))
  -- Every variable `x < m` is essential in `F`, AND for every `p ≠ q < m`:
  have hdep_x : ∀ x < m, DependsOn F x := by
    intro x hx
    let nb := (x + 1) % m
    have hnb_ne : nb ≠ x := hsucc_ne x hx
    refine ⟨fun y => y != nb, ?_⟩
    have hf : F (update (fun y => y != nb) x false) = false := by
      cases hc : F (update (fun y => y != nb) x false); · rfl
      · exfalso; have hnb_lt : nb < m := Nat.mod_lt _ (by omega)
        have hp : (nb + m - 1) % m = x := hsucc_pred x hx
        rcases (coverFn_cycleGraph_iff hm3 _).mp hc nb hnb_lt with a | b
        · simp [update, hnb_ne] at a
        · rw [hp] at b; simp [update] at b
    have ht : F (update (fun y => y != nb) x true) = true := by
      apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
      by_cases hvn : v = nb
      · subst hvn; right; rw [hsucc_pred x hx, update_same]
      · left
        by_cases hvx : v = x
        · subst hvx; simp [update]
        · simp [update, hvx, hvn]
    rw [hf, ht]; simp
  -- For `x < m`, prove `NonConst (F|_{x=true})`, `FcLB (F|_{x=true}) (3k - 2)`, `NonConst (F|_{x=false})`, `FcLB (F|_{x=false}) (3k - 3)`:
  -- First prove for `x = 0`, then rotate to ANY `x < m`!
  have hF0_true : NonConst (restrictFn F 0 true) ∧ FcLB (restrictFn F 0 true) (3 * k - 2) := by
    let φ : Nat → Nat := fun y => y - 1
    have heq : ∀ env, restrictFn F 0 true (fun y => env (φ y)) = t6_Qm (2 * k) env := by
      intro env; apply Bool.eq_iff_iff.mpr; simp only [restrictFn, F]
      rw [coverFn_cycleGraph_iff hm3, t6_Qm_iff]
      constructor
      · intro hc i hi
        rcases hc (i + 2) (by omega) with a | b
        · right; rw [update_other _ (by omega : i + 2 ≠ 0)] at a; simp [φ] at a; exact a
        · left
          have hp : (i + 2 + m - 1) % m = i + 1 := by
            have : i + 2 + m - 1 = m + (i + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hp, update_other _ (by omega : i + 1 ≠ 0)] at b; simp [φ] at b; exact b
      · intro hc v hv
        by_cases hv0 : v = 0; · subst hv0; left; simp [update]
        · by_cases hv1 : v = 1
          · subst hv1; right; rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self], update_same]
          · have hp : (v + m - 1) % m = v - 1 := by
              have : v + m - 1 = m + (v - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp]
            rcases hc (v - 2) (by omega) with a | b
            · right; rw [update_other _ (by omega : v - 1 ≠ 0)]; simp [φ, show v - 1 - 1 = v - 2 by omega]; exact a
            · left; rw [update_other _ hv0]; simp [φ, show v - 1 = v - 2 + 1 by omega]; exact b
    exact ⟨nonConst_of_var_equiv φ (t6_Qm_nonConst (by omega)) heq,
           fcLB_of_var_equiv φ (t6_Qm_lb_both k hk).1 heq⟩
  have hF0_false : NonConst (restrictFn F 0 false) ∧ FcLB (restrictFn F 0 false) (3 * k - 3) := by
    have hnc : NonConst (restrictFn F 0 false) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      simp only [restrictFn]
      have hf : F (update (fun _ => false) 0 false) = false := by
        cases hc : F (update (fun _ => false) 0 false); · rfl
        · exfalso; rcases (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega) with h | h <;> simp [update] at h
      have ht : F (update (fun _ => true) 0 false) = true := by
        apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
        by_cases hv0 : v = 0
        · subst hv0; right; rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)],
                                update_other _ (by omega : m - 1 ≠ 0)]
        · left; rw [update_other _ hv0]
      rw [hf, ht]; simp
    refine ⟨hnc, ?_⟩
    by_cases hk1 : k = 1
    · subst hk1; intro C _ _; exact Nat.zero_le _
    · -- `k ≥ 2`: `PIN_1(1 = true)` + `PIN_1(m - 1 = true)` leaves `t6_Qm (2 * (k - 1))` (`≥ 3*k - 5`) → `≥ 3*k - 3`!
      have hk2 : 2 ≤ k := by omega
      have hdep1 : DependsOn (restrictFn F 0 false) 1 := by
        refine ⟨fun _ => true, ?_⟩; simp only [restrictFn]
        have hf : F (update (update (fun _ => true) 1 false) 0 false) = false := by
          cases hc : F (update (update (fun _ => true) 1 false) 0 false); · rfl
          · exfalso; have h1 := (coverFn_cycleGraph_iff hm3 _).mp hc 1 (by omega)
            rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self]] at h1
            rcases h1 with h | h <;> simp [update] at h
        have ht : F (update (update (fun _ => true) 1 true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)],
                                  update_other _ (by omega : m - 1 ≠ 0), update_other _ (by omega : m - 1 ≠ 1)]
          · left
            by_cases hv1 : v = 1
            · subst hv1; simp [update]
            · simp [update, hv0, hv1]
        rw [hf, ht]; simp
      have hdepm1 : DependsOn (restrictFn (restrictFn F 0 false) 1 true) (m - 1) := by
        refine ⟨fun _ => true, ?_⟩; simp only [restrictFn]
        have hf : F (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false) = false := by
          cases hc : F (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false); · rfl
          · exfalso; have h0 := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega)
            rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]] at h0
            rcases h0 with a | b
            · simp [update] at a
            · rw [update_other _ (by omega : m - 1 ≠ 0), update_other _ (by omega : m - 1 ≠ 1), update_same] at b; cases b
        have ht : F (update (update (update (fun _ => true) (m - 1) true) 1 true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right; rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)],
                                  update_other _ (by omega : m - 1 ≠ 0), update_other _ (by omega : m - 1 ≠ 1), update_same]
          · left
            by_cases hv1 : v = 1
            · subst hv1; simp [update]
            · by_cases hvm : v = m - 1
              · subst hvm; simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
              · simp [update, hv0, hv1, hvm]
        rw [hf, ht]; simp
      let φ : Nat → Nat := fun y => y - 2
      have heq : ∀ env, restrictFn (restrictFn (restrictFn F 0 false) 1 true) (m - 1) true (fun y => env (φ y)) =
          t6_Qm (2 * (k - 1)) env := by
        intro env; apply Bool.eq_iff_iff.mpr; simp only [restrictFn, F]
        rw [coverFn_cycleGraph_iff hm3, t6_Qm_iff]
        constructor
        · intro hc i hi
          rcases hc (i + 3) (by omega) with a | b
          · right; rw [update_other _ (by omega : i + 3 ≠ 0), update_other _ (by omega : i + 3 ≠ 1),
                       update_other _ (by omega : i + 3 ≠ m - 1)] at a
            simp [φ, show i + 3 - 2 = i + 1 by omega] at a; exact a
          · left
            have hp : (i + 3 + m - 1) % m = i + 2 := by
              have : i + 3 + m - 1 = m + (i + 2) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hp, update_other _ (by omega : i + 2 ≠ 0), update_other _ (by omega : i + 2 ≠ 1),
                update_other _ (by omega : i + 2 ≠ m - 1)] at b
            simp [φ] at b; exact b
        · intro hc v hv
          by_cases hv0 : v = 0
          · subst hv0; right; rw [show (0 + m - 1) % m = m - 1 by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)],
                                  update_other _ (by omega : m - 1 ≠ 0), update_other _ (by omega : m - 1 ≠ 1), update_same]
          · by_cases hv1 : v = 1
            · subst hv1; left; simp [update]
            · by_cases hv2 : v = 2
              · subst hv2; right
                have hp : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hp, update_other _ (by omega : (1 : Nat) ≠ 0), update_same]
              · by_cases hvm : v = m - 1
                · subst hvm; left; rw [update_other _ (by omega : m - 1 ≠ 0), update_other _ (by omega : m - 1 ≠ 1), update_same]
                · have hp : (v + m - 1) % m = v - 1 := by
                    have : v + m - 1 = m + (v - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hp]
                  rcases hc (v - 3) (by omega) with a | b
                  · right; rw [update_other _ (by omega : v - 1 ≠ 0), update_other _ (by omega : v - 1 ≠ 1),
                               update_other _ (by omega : v - 1 ≠ m - 1)]
                    simp [φ, show v - 1 - 2 = v - 3 by omega]; exact a
                  · left; rw [update_other _ hv0, update_other _ hv1, update_other _ hvm]
                    simp [φ, show v - 2 = v - 3 + 1 by omega]; exact b
      have hlbQ := (t6_Qm_lb_both (k - 1) (by omega)).1
      have hres := pin1_add hdep1 (dependsOn_nonConst hdepm1)
        (pin1_add hdepm1 (nonConst_of_var_equiv φ (t6_Qm_nonConst (by omega)) heq)
          (fcLB_of_var_equiv φ hlbQ heq))
      exact fcLB_mono hres (by omega)
  -- Transport `x = 0` bounds to ANY `x < m` via cyclic rotation!
  have hFx_bounds : ∀ x < m,
      NonConst (restrictFn F x false) ∧ NonConst (restrictFn F x true) ∧
      FcLB (restrictFn F x true) (3 * k - 2) ∧ FcLB (restrictFn F x false) (3 * k - 3) := by
    intro x hx
    let φx : Nat → Nat := fun y => (y + m - x) % m
    have hrot_res : ∀ b : Bool, ∀ env, restrictFn F x b (fun y => env (φx y)) = restrictFn F 0 b env := by
      intro b env; simp only [restrictFn]
      have hxmod : x % m = x := Nat.mod_eq_of_lt hx
      have hagree : ∀ y < m, update (fun y => env (φx y)) x b y = (update env 0 b) ((y + m - x % m) % m) := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [update, hxmod]
        · have hne0 : (y + m - x) % m ≠ 0 := by
            by_cases hlt : y < x
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show y + m - x = m + (y - x) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          simp [update, hyx, hxmod, φx, hne0]
      have hFeq : F (update (fun y => env (φx y)) x b) = F (fun y => (update env 0 b) ((y + m - x % m) % m)) := by
        apply Bool.eq_iff_iff.mpr; simp only [F]; rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
        constructor <;> intro hc v hv
        · rcases hc v hv with h1 | h2
          · left; rwa [← hagree v hv]
          · right; rwa [← hagree _ (Nat.mod_lt _ (by omega))]
        · rcases hc v hv with h1 | h2
          · left; rwa [hagree v hv]
          · right; rwa [hagree _ (Nat.mod_lt _ (by omega))]
      rw [hFeq]; exact hrot x (update env 0 b)
    exact ⟨nonConst_of_var_equiv φx hF0_false.1 (hrot_res false),
           nonConst_of_var_equiv φx hF0_true.1 (hrot_res true),
           fcLB_of_var_equiv φx hF0_true.2 (hrot_res true),
           fcLB_of_var_equiv φx hF0_false.2 (hrot_res false)⟩
  -- Apply `first_gate_kill_of_bounds`!
  apply first_gate_kill_of_bounds (N := 3 * k + 1)
  · exact ⟨0, 1, by omega, hdep_x 0 (by omega), hdep_x 1 (by omega)⟩
  · intro p q hpq hp_dep hq_dep
    have hp_lt : p < m := Classical.byContradiction fun hge => hnot_dep_ge p (by omega) hp_dep
    have hq_lt : q < m := Classical.byContradiction fun hge => hnot_dep_ge q (by omega) hq_dep
    apply no_three_cof_of_either_dep hpq
    -- Prove `DependsOn (F|_{p=a}) q` for EVERY `a : Bool` and `p ≠ q < m`!
    intro a _
    left
    cases a
    · -- `DependsOn (F|_{p = false}) q`!
      by_cases hadj : q = (p + 1) % m ∨ p = (q + 1) % m
      · -- Adjacent on `C_m`: setting all other edges `= true` makes `q` forced by clause between `p, q`!
        refine ⟨fun _ => true, ?_⟩; simp only [restrictFn]
        have hf : F (update (update (fun _ => true) q false) p false) = false := by
          cases hc : F (update (update (fun _ => true) q false) p false); · rfl
          · exfalso
            rcases hadj with hq1 | hp1
            · have hq := (coverFn_cycleGraph_iff hm3 _).mp hc q hq_lt
              have hp_prev : (q + m - 1) % m = p := by rw [hq1]; exact hsucc_pred p hp_lt
              rw [hp_prev] at hq
              rcases hq with h1 | h2
              · rw [update_other _ (Ne.symm hpq), update_same] at h1; cases h1
              · rw [update_same] at h2; cases h2
            · have hp' := (coverFn_cycleGraph_iff hm3 _).mp hc p hp_lt
              have hq_prev : (p + m - 1) % m = q := by rw [hp1]; exact hsucc_pred q hq_lt
              rw [hq_prev] at hp'
              rcases hp' with h1 | h2
              · rw [update_same] at h1; cases h1
              · rw [update_other _ (Ne.symm hpq), update_same] at h2; cases h2
        have ht : F (update (update (fun _ => true) q true) p false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
          by_cases hvp : v = p
          · subst hvp; right
            rw [update_other _ (hpred_ne v hv)]
            by_cases hq' : (v + m - 1) % m = q <;> simp [update, hq']
          · left; rw [update_other _ hvp]
            by_cases hvq : v = q <;> simp [update, hvq]
        change F _ ≠ F _; rw [hf, ht]; simp
      · -- Not adjacent (`m ≥ 5`): pick a neighbor `nb` of `q` NOT adjacent to `p`!
        let qp := (q + 1) % m
        let qm := (q + m - 1) % m
        have hqp_lt : qp < m := Nat.mod_lt _ (by omega)
        have hqm_lt : qm < m := Nat.mod_lt _ (by omega)
        have hm5 : 5 ≤ m := by
          by_cases hm3' : m = 3
          · exfalso; apply hadj
            have : (p = 0 ∨ p = 1 ∨ p = 2) ∧ (q = 0 ∨ q = 1 ∨ q = 2) := by omega
            rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp [hm3'] at hpq ⊢
          · omega
        have hqp_ne_qm : qp ≠ qm := by
          dsimp only [qp, qm]; rw [hsucc_val q hq_lt, hpred_val q hq_lt]
          split <;> split <;> omega
        have hchoose : ∃ nb < m, nb ≠ p ∧ nb ≠ q ∧ (nb = qp ∨ nb = qm) ∧ nb ≠ (p + 1) % m ∧ (nb + 1) % m ≠ p := by
          have hqp_ne_p : qp ≠ p := fun e => hadj (Or.inr e.symm)
          have hqm_ne_p : qm ≠ p := fun e => hadj (Or.inl (by rw [← hpred_succ q hq_lt, show (q + m - 1) % m = qm from rfl, e]))
          have hqp_ne_q : qp ≠ q := hsucc_ne q hq_lt
          have hqm_ne_q : qm ≠ q := hpred_ne q hq_lt
          by_cases h1 : qp ≠ (p + 1) % m ∧ (qp + 1) % m ≠ p
          · exact ⟨qp, hqp_lt, hqp_ne_p, hqp_ne_q, Or.inl rfl, h1.1, h1.2⟩
          · refine ⟨qm, hqm_lt, hqm_ne_p, hqm_ne_q, Or.inr rfl, ?_, ?_⟩
            · intro e
              apply h1; constructor
              · intro e2; exact hqp_ne_qm (e2.trans e.symm)
              · intro e2
                have hq1 : (qm + 1) % m = q := hpred_succ q hq_lt
                have hstep1 : (qm + 2) % m = qp := by
                  dsimp only [qp]; rw [show qm + 2 = (qm + 1) + 1 by omega, Nat.add_mod, hq1, Nat.mod_eq_of_lt (by omega : 1 < m)]
                have hmod : (qm + 3) % m = p := by
                  rw [show qm + 3 = (qm + 2) + 1 by omega, Nat.add_mod, hstep1, Nat.mod_eq_of_lt (by omega : 1 < m), e2]
                have h4 : (p + 4) % m = p := by
                  rw [show p + 4 = (p + 1) + 3 by omega, Nat.add_mod, ← e, Nat.mod_eq_of_lt (by omega : 3 < m)]
                  exact hmod
                by_cases h4lt : p + 4 < m
                · rw [Nat.mod_eq_of_lt h4lt] at h4; omega
                · rw [show p + 4 = m + (p + 4 - m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h4; omega
            · intro e; exact hpq (e.symm.trans (hpred_succ q hq_lt))
        rcases hchoose with ⟨nb, hnb_lt, hnb_ne_p, hnb_ne_q, hnb_adj_q, hnb_ne_p1, hnb1_ne_p⟩
        refine ⟨fun y => y != nb, ?_⟩; simp only [restrictFn]
        have hf : F (update (update (fun y => y != nb) q false) p false) = false := by
          cases hc : F (update (update (fun y => y != nb) q false) p false); · rfl
          · exfalso
            rcases hnb_adj_q with rfl | rfl
            · have h := (coverFn_cycleGraph_iff hm3 _).mp hc qp hqp_lt
              rw [show (qp + m - 1) % m = q from hsucc_pred q hq_lt] at h
              rcases h with a | b
              · simp [update, hnb_ne_p, hnb_ne_q] at a
              · rw [update_other _ (Ne.symm hpq), update_same] at b; cases b
            · have h := (coverFn_cycleGraph_iff hm3 _).mp hc q hq_lt
              rcases h with a | b
              · rw [update_other _ (Ne.symm hpq), update_same] at a; cases a
              · change update (update (fun y => y != qm) q false) p false qm = true at b
                simp [update, hnb_ne_p, hnb_ne_q] at b
        have ht : F (update (update (fun y => y != nb) q true) p false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
          by_cases hvp : v = p
          · subst hvp; right
            have hpp_ne_nb : (v + m - 1) % m ≠ nb := fun e => hnb1_ne_p (by rw [← e]; exact hpred_succ v hv)
            rw [update_other _ (hpred_ne v hv)]
            by_cases hq' : (v + m - 1) % m = q <;> simp [update, hq', hpp_ne_nb]
          · by_cases hvnb : v = nb
            · subst hvnb; right
              have hnb_prev_ne_p : (v + m - 1) % m ≠ p := fun e => hnb_ne_p1 (by rw [← e]; exact (hpred_succ v hv).symm)
              rw [update_other _ hnb_prev_ne_p]
              by_cases hq' : (v + m - 1) % m = q <;> simp [update, hq', hpred_ne v hv]
            · left; rw [update_other _ hvp]
              by_cases hvq : v = q <;> simp [update, hvq, hvnb]
        change F _ ≠ F _; rw [hf, ht]; simp
    · -- `DependsOn (F|_{p = true}) q`: pick neighbor `nb` of `q` with `nb ≠ p`!
      let qp := (q + 1) % m
      let qm := (q + m - 1) % m
      have hchoose : ∃ nb < m, nb ≠ p ∧ nb ≠ q ∧ (nb = qp ∨ nb = qm) := by
        have hqp_lt : qp < m := Nat.mod_lt _ (by omega)
        have hqm_lt : qm < m := Nat.mod_lt _ (by omega)
        have hqp_ne_qm : qp ≠ qm := by
          dsimp only [qp, qm]; rw [hsucc_val q hq_lt, hpred_val q hq_lt]
          split <;> split <;> omega
        by_cases h1 : qp = p
        · exact ⟨qm, hqm_lt, fun e => hqp_ne_qm (h1.trans e.symm), hpred_ne q hq_lt, Or.inr rfl⟩
        · exact ⟨qp, hqp_lt, h1, hsucc_ne q hq_lt, Or.inl rfl⟩
      rcases hchoose with ⟨nb, hnb_lt, hnb_ne_p, hnb_ne_q, hnb_adj⟩
      refine ⟨fun y => y != nb, ?_⟩; simp only [restrictFn]
      have hf : F (update (update (fun y => y != nb) q false) p true) = false := by
        cases hc : F (update (update (fun y => y != nb) q false) p true); · rfl
        · exfalso
          rcases hnb_adj with rfl | rfl
          · have h := (coverFn_cycleGraph_iff hm3 _).mp hc qp hnb_lt
            rw [show (qp + m - 1) % m = q from hsucc_pred q hq_lt] at h
            rcases h with a | b
            · simp [update, hnb_ne_p, hnb_ne_q] at a
            · rw [update_other _ (Ne.symm hpq), update_same] at b; cases b
          · have h := (coverFn_cycleGraph_iff hm3 _).mp hc q hq_lt
            rcases h with a | b
            · rw [update_other _ (Ne.symm hpq), update_same] at a; cases a
            · change update (update (fun y => y != qm) q false) p true qm = true at b
              simp [update, hnb_ne_p, hnb_ne_q] at b
      have ht : F (update (update (fun y => y != nb) q true) p true) = true := by
        apply (coverFn_cycleGraph_iff hm3 _).mpr; intro v hv
        by_cases hvnb : v = nb
        · subst hvnb; right
          by_cases h1 : (v + m - 1) % m = p
          · rw [h1, update_same]
          · rw [update_other _ h1]
            by_cases h2 : (v + m - 1) % m = q <;> simp [update, h2, hpred_ne v hv]
        · left
          by_cases h1 : v = p
          · rw [h1, update_same]
          · rw [update_other _ h1]
            by_cases h2 : v = q <;> simp [update, h2, hvnb]
      change F _ ≠ F _; rw [hf, ht]; simp
  · intro x hx_dep
    have hx_lt : x < m := Classical.byContradiction fun hge => hnot_dep_ge x (by omega) hx_dep
    rcases hFx_bounds x hx_lt with ⟨hnc0, hnc1, hlb1, hlb0⟩
    right
    exact ⟨hnc0, hnc1, Or.inr ⟨fcLB_mono hlb1 (by omega), fcLB_mono hlb0 (by omega)⟩⟩

/-- **Odd-Cycle Corner-Pin Bound (`t6_cycleGraph_odd_pin0_lb`):**
    For all `k ≥ 1`, `FcLB (restrictFn (protectedFn (cycleGraph (2 * k + 1))) 0 false) (5 * k + 1)`.
    Immediate 1-line corollary of `t6_cover_odd_cycle_lb` + `fcLB_restrict_switch_false_of_cover`! -/
theorem t6_cycleGraph_odd_pin0_lb (k : Nat) (hk : 1 ≤ k) :
    FcLB (restrictFn (protectedFn (cycleGraph (2 * k + 1))) 0 false) (5 * k + 1) := by
  have hcov := t6_cover_odd_cycle_lb k hk
  have hres := fcLB_restrict_switch_false_of_cover
    (G := cycleGraph (2 * k + 1)) (u := 0)
    (fun v hv => by rw [cycleGraph_n] at hv; rw [cycleGraph_deg (by omega) hv]; omega)
    (by rw [cycleGraph_n]; omega) hcov
  rw [cycleGraph_n] at hres
  exact fcLB_mono hres (by omega)

end FcKernel
