/-
  FcKernel/R34_CyclesPaths.lean
  Complete Exact Classification of All Bare Cycles `C_n` (`n ≥ 3`) and All Bare Paths `P_n` (`n ≥ 3`)
  for Edge-Cover `COVER` across all three De Morgan bases (`B = C = B_mon`).

  Highlights (Round-3 Result 2):
  - `bare_cycle_C4_eq_3`: Unique exception `ExactComplexity (coverFn (cycleGraph 4)) 3`
    (beating `UB_match(C_4) = 5` by 2 gates via `(e_0 ∧ e_2) ∨ (e_1 ∧ e_3)`).
  - `bare_cycle_exact`: For `n = 3` and ALL `n ≥ 5`,
    `ExactComplexity (coverFn (cycleGraph n)) ((3 * n + 1) / 2 - 1)` (`= ⌈3n/2⌉ - 1 = UB_match(C_n)`).
  - `bare_path_3_eq_1`, `bare_path_4_eq_1`, and `bare_path_exact`:
    For `n = 3, 4`, exact complexity is `1`;
    For ALL `n ≥ 5`, exact complexity is `(3 * (n - 3)) / 2 = 2 * n - 5 - n / 2 = UB_match(P_n) - 2`
    (note: this fixes an off-by-1 typo in the Round-3 prose formula `⌊3n/2⌋ - 4` on even `n ≥ 6`;
    e.g. `P_6` is read-once `e_0 ∧ e_4 ∧ (e_2 ∨ (e_1 ∧ e_3))` of exact complexity `4`, not `5`).

  Zero sorry, zero admit, zero axiom, zero native_decide.
-/

import FcKernel.DisjointNonRO
import FcKernel.StarAttach

namespace FcKernel

open Classical

/-! ### Section 1: Monotone Circuit Variable Relabeling Helper -/

theorem Circuit.mapVars_mon {α β : Type} (φ : α → β) {C : Circuit α} (hmon : C.IsMonotone) :
    (C.mapVars φ).IsMonotone :=
  ⟨fun i hi => hmon.1 i hi, hmon.2⟩

theorem monUB_of_var_map {α β : Type} {f : BoolFn α} {g : BoolFn β} {n : Nat}
    (φ : α → β) (hub : MonUB f n) (heq : ∀ env, g env = f (fun x => env (φ x))) :
    MonUB g n := by
  rcases hub with ⟨C, hwf, hmon, hev, hsz⟩
  refine ⟨C.mapVars φ, C.mapVars_wf φ hwf, C.mapVars_mon φ hmon, ?_, hsz⟩
  funext env
  rw [C.mapVars_eval φ hwf env, hev, heq env]

/-! ### Section 2: Unique Bare Cycle Exception `C_4 = 3` -/

/-- **Round-3 Result 2 (Unique Exception `C_4`):**
    `ExactComplexity (coverFn (cycleGraph 4)) 3` (`B = C = B_mon = 3`, strictly beating `UB_match(C_4) = 5`). -/
theorem bare_cycle_C4_eq_3 : ExactComplexity (coverFn (cycleGraph 4)) 3 := by
  have hm3 : 3 ≤ 4 := by omega
  have hchar : ∀ env, coverFn (cycleGraph 4) env = ((env 0 && env 2) || (env 1 && env 3)) := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [coverFn_cycleGraph_iff hm3]
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      have h3 := h 3 (by omega)
      simp only [show (0 + 4 - 1) % 4 = 3 by decide, show (1 + 4 - 1) % 4 = 0 by decide,
                 show (2 + 4 - 1) % 4 = 1 by decide, show (3 + 4 - 1) % 4 = 2 by decide] at h0 h1 h2 h3
      cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> cases e3 : env 3 <;> simp_all
    · intro h v hv
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        (cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> cases e3 : env 3 <;> simp_all)
  have hub : MonUB (coverFn (cycleGraph 4)) 3 :=
    monUB_eq (monUB_or (monUB_and (monUB_var 0) (monUB_var 2))
                       (monUB_and (monUB_var 1) (monUB_var 3)))
      (fun env => (hchar env).symm)
  have hdep : ∀ x ∈ ([0, 1, 2, 3] : List Nat), DependsOn (coverFn (cycleGraph 4)) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨fun i => i == 2, ?_⟩; simp [hchar, update]
    · refine ⟨fun i => i == 3, ?_⟩; simp [hchar, update]
    · refine ⟨fun i => i == 0, ?_⟩; simp [hchar, update]
    · refine ⟨fun i => i == 1, ?_⟩; simp [hchar, update]
  have hlb : FcLB (coverFn (cycleGraph 4)) 3 :=
    ess_rule (vars := [0, 1, 2, 3]) (by decide) hdep
  exact exactComplexity_of_bounds hlb hub

/-! ### Section 3: Complete Exact Classification of All Even Bare Cycles `C_{2k}` (`k ≥ 3`) & All `C_n` (`n = 3, n ≥ 5`) -/

/-- **Round-3 Result 2 (Even Bare Cycles `C_{2k}`, `k ≥ 3`):**
    `ExactComplexity (coverFn (cycleGraph (2 * k))) (3 * k - 1)` (`= UB_match(C_{2k})`). -/
theorem bare_cycle_even_exact (k : Nat) (hk : 3 ≤ k) :
    ExactComplexity (coverFn (cycleGraph (2 * k))) (3 * k - 1) := by
  let m := 2 * k
  have hm5 : 5 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  -- Upper bound via `coverFn_monUB_of_matching`
  have hub : MonUB (coverFn (cycleGraph m)) (3 * k - 1) := by
    rcases exists_max_matching (cycleGraph m) with ⟨M, hM, hlen⟩
    have hnu := cycleGraph_nu hm3
    have h := coverFn_monUB_of_matching (G := cycleGraph m) (by rw [cycleGraph_n]; omega)
      (fun v hv => by rw [cycleGraph_deg hm3 hv]; exact Nat.le_refl 2) hM
    rw [cycleGraph_edges_length hm3, hlen, hnu] at h
    exact monUB_mono h (by omega)
  -- Lower bound via rotational symmetry + `pathCoverFn_lb_pair` + `lemma_P2_general` + `lemma_P4_both`!
  have hlb : FcLB (coverFn (cycleGraph m)) (3 * k - 1) := by
    -- Rotational invariance
    have hrot : ∀ r < m, ∀ env : Nat → Bool,
        coverFn (cycleGraph m) (fun j => env ((j + m - r) % m)) = coverFn (cycleGraph m) env := by
      intro r hr env
      apply Bool.eq_iff_iff.mpr
      rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
      constructor
      · intro h v hv
        have hv' : (v + r) % m < m := Nat.mod_lt _ (by omega)
        have h1 := h ((v + r) % m) hv'
        have heq1 : ((v + r) % m + m - r) % m = v := by
          by_cases hlt : v + r < m
          · rw [Nat.mod_eq_of_lt hlt, show v + r + m - r = m + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
          · have hsub : (v + r) % m = v + r - m := by
              calc (v + r) % m = (m + (v + r - m)) % m := by congr 1; omega
              _ = (v + r - m) % m := Nat.add_mod_left _ _
              _ = v + r - m := Nat.mod_eq_of_lt (by omega)
            rw [hsub, show v + r - m + m - r = v by omega, Nat.mod_eq_of_lt hv]
        have heq2 : (((v + r) % m + m - 1) % m + m - r) % m = (v + m - 1) % m := by
          have hstep1 : ((v + r) % m + m - 1) % m = (v + r + m - 1) % m := by
            by_cases hlt : v + r < m
            · rw [Nat.mod_eq_of_lt hlt]
            · have hsub : (v + r) % m = v + r - m := by
                calc (v + r) % m = (m + (v + r - m)) % m := by congr 1; omega
                _ = (v + r - m) % m := Nat.add_mod_left _ _
                _ = v + r - m := Nat.mod_eq_of_lt (by omega)
              rw [hsub, show v + r + m - 1 = m + (v + r - m + m - 1) by omega, Nat.add_mod_left]
          rw [hstep1]
          by_cases hv0 : v = 0
          · subst hv0
            rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            by_cases hr0 : r = 0
            · subst hr0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            · have h1' : (r + m - 1) % m = r - 1 := by
                calc (r + m - 1) % m = (m + (r - 1)) % m := by congr 1; omega
                _ = (r - 1) % m := Nat.add_mod_left _ _
                _ = r - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1', show r - 1 + m - r = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · have hvm : (v + m - 1) % m = v - 1 := by
              calc (v + m - 1) % m = (m + (v - 1)) % m := by congr 1; omega
              _ = (v - 1) % m := Nat.add_mod_left _ _
              _ = v - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hvm]
            by_cases hlt : v + r - 1 < m
            · have h1' : (v + r + m - 1) % m = v + r - 1 := by
                calc (v + r + m - 1) % m = (m + (v + r - 1)) % m := by congr 1; omega
                _ = (v + r - 1) % m := Nat.add_mod_left _ _
                _ = v + r - 1 := Nat.mod_eq_of_lt hlt
              rw [h1', show v + r - 1 + m - r = m + (v - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · have h1' : (v + r + m - 1) % m = v + r - 1 - m := by
                calc (v + r + m - 1) % m = (m + (m + (v + r - 1 - m))) % m := by congr 1; omega
                _ = (m + (v + r - 1 - m)) % m := Nat.add_mod_left _ _
                _ = (v + r - 1 - m) % m := Nat.add_mod_left _ _
                _ = v + r - 1 - m := Nat.mod_eq_of_lt (by omega)
              rw [h1', show v + r - 1 - m + m - r = v - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [heq1, heq2] at h1; exact h1
      · intro h v hv
        have hv' : (v + m - r) % m < m := Nat.mod_lt _ (by omega)
        have h1 := h ((v + m - r) % m) hv'
        have heq2 : ((v + m - r) % m + m - 1) % m = ((v + m - 1) % m + m - r) % m := by
          have hL : ((v + m - r) % m + m - 1) % m = (v + 2 * m - r - 1) % m := by
            by_cases hvr : r ≤ v
            · have : (v + m - r) % m = v - r := by
                have : v + m - r = m + (v - r) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show v + 2 * m - r - 1 = m + (v - r + m - 1) by omega, Nat.add_mod_left]
            · rw [Nat.mod_eq_of_lt (by omega : v + m - r < m), show v + 2 * m - r - 1 = v + m - r + m - 1 by omega]
          have hR : ((v + m - 1) % m + m - r) % m = (v + 2 * m - r - 1) % m := by
            by_cases hv0 : v = 0
            · subst hv0
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              have : m - 1 + m - r = 0 + 2 * m - r - 1 := by omega
              rw [this]
            · have : (v + m - 1) % m = v - 1 := by
                have : v + m - 1 = m + (v - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show v + 2 * m - r - 1 = m + (v - 1 + m - r) by omega, Nat.add_mod_left]
          rw [hL, hR]
        rw [← heq2]; exact h1
    -- For edge `0`, `f|_{0 = true} ≅ pathCoverFn (2 * (k - 1) + 1)` (`FcLB ≥ 3 * (k - 1) - 1 = 3 * k - 4 = (3*k - 1) - 3`)!
    have h0_true : NonConst (restrictFn (coverFn (cycleGraph m)) 0 true) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) 0 true) (3 * k - 1 - 3) := by
      have heq : ∀ env, restrictFn (coverFn (cycleGraph m)) 0 true (fun j => env (j - 1)) =
          pathCoverFn (2 * (k - 1) + 1) env := by
        intro env
        apply Bool.eq_iff_iff.mpr
        simp only [restrictFn]
        rw [coverFn_cycleGraph_iff hm3, pathCoverFn_iff]
        constructor
        · intro h i hi
          have h1' := h (i + 2) (by omega)
          have hprev2 : (i + 2 + m - 1) % m = i + 1 := by
            have : i + 2 + m - 1 = m + (i + 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hprev2] at h1'
          simp only [update, show i + 2 ≠ 0 by omega, show i + 1 ≠ 0 by omega, ite_false,
                     Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega] at h1'
          rcases h1' with a | b; exact Or.inr a; exact Or.inl b
        · intro h v hv
          by_cases hv0 : v = 0
          · subst hv0; left; simp [update]
          · by_cases hv1 : v = 1
            · subst hv1; right
              have hprev : (1 + m - 1) % m = 0 := by rw [show 1 + m - 1 = m by omega, Nat.mod_self]
              rw [hprev]; simp [update]
            · have hprev : (v + m - 1) % m = v - 1 := by
                have : v + m - 1 = m + (v - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hprev]
              have h' := h (v - 2) (by omega)
              simp only [update, hv0, ite_false, show v - 1 = v - 2 + 1 by omega]
              rcases h' with a | b; exact Or.inr a; exact Or.inl (by simpa [show v - 2 + 1 = v - 1 by omega] using b)
      exact ⟨nonConst_of_var_equiv (fun j => j - 1) (pathCoverFn_nonConst (by omega)) heq,
             fcLB_mono (fcLB_of_var_equiv (fun j => j - 1) (pathCoverFn_lb_pair (k - 1) (by omega)).2 heq) (by omega)⟩
    -- For edge `0`, `f|_{0 = false}` pins `1 = true` and `m - 1 = true` to `pathCoverFn (2 * (k - 2) + 1)`,
    -- yielding `FcLB ≥ (3 * (k - 2) - 1) + 2 = 3 * k - 5 = (3 * k - 1) - 4`!
    have h0_false : NonConst (restrictFn (coverFn (cycleGraph m)) 0 false) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) 0 false) (3 * k - 1 - 4) := by
      have hnc0 : NonConst (restrictFn (coverFn (cycleGraph m)) 0 false) := by
        refine ⟨fun _ => false, fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : coverFn (cycleGraph m) (update (fun _ => false) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun _ => false) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega); simp [update] at this
        have ht : coverFn (cycleGraph m) (update (fun _ => true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 0 by omega]
          · left; simp [update, hv0]
        rw [hf, ht]; decide
      have hdep1 : DependsOn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 := by
        refine ⟨fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : coverFn (cycleGraph m) (update (update (fun _ => true) 1 false) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (update (fun _ => true) 1 false) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 1 (by omega)
            rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self]] at this
            simp [update] at this
        have ht : coverFn (cycleGraph m) (update (update (fun _ => true) 1 true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 0 by omega]
          · left; simp [update, hv0]
        rw [hf, ht]; decide
      have hdep_last : DependsOn (restrictFn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 true) (m - 1) := by
        refine ⟨fun _ => true, ?_⟩
        simp only [restrictFn]
        have hf : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) false) 1 true) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega)
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this
            simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega] at this
        have ht : coverFn (cycleGraph m) (update (update (update (fun _ => true) (m - 1) true) 1 true) 0 false) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
          · left; simp [update, hv0]
        rw [hf, ht]; decide
      have heq_sub : ∀ env,
          restrictFn (restrictFn (restrictFn (coverFn (cycleGraph m)) 0 false) 1 true) (m - 1) true
            (fun j => env (j - 2)) =
          pathCoverFn (2 * (k - 2) + 1) env := by
        intro env
        apply Bool.eq_iff_iff.mpr
        simp only [restrictFn]
        rw [coverFn_cycleGraph_iff hm3, pathCoverFn_iff]
        constructor
        · intro h i hi
          have h' := h (i + 3) (by omega)
          have hprev : (i + 3 + m - 1) % m = i + 2 := by
            have : i + 3 + m - 1 = m + (i + 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h'
          simp only [update, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
                     show i + 3 ≠ m - 1 by omega, show i + 2 ≠ 0 by omega,
                     show i + 2 ≠ 1 by omega, show i + 2 ≠ m - 1 by omega, ite_false,
                     show i + 3 - 2 = i + 1 by omega, show i + 2 - 2 = i by omega] at h'
          rcases h' with a | b; exact Or.inr a; exact Or.inl b
        · intro h v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
          · by_cases hv1 : v = 1
            · subst hv1; left; simp [update]
            · by_cases hv2 : v = 2
              · subst hv2; right
                have hprev : (2 + m - 1) % m = 1 := by
                  have : 2 + m - 1 = m + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hprev]; simp [update]
              · by_cases hvl : v = m - 1
                · subst hvl; left; simp [update, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
                · have hprev : (v + m - 1) % m = v - 1 := by
                    have : v + m - 1 = m + (v - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hprev]
                  have h' := h (v - 3) (by omega)
                  simp only [update, hv0, hv1, hvl, show v - 1 ≠ 0 by omega,
                             show v - 1 ≠ 1 by omega, show v - 1 ≠ m - 1 by omega, ite_false,
                             show v - 2 = v - 3 + 1 by omega, show v - 1 - 2 = v - 3 by omega]
                  rcases h' with a | b; exact Or.inr a; exact Or.inl b
      have hbase := (pathCoverFn_lb_pair (k - 2) (by omega)).2
      have hp := pin1_add hdep1 (dependsOn_nonConst hdep_last)
        (pin1_add hdep_last
          (nonConst_of_var_equiv (fun j => j - 2) (pathCoverFn_nonConst (by omega)) heq_sub)
          (fcLB_of_var_equiv (fun j => j - 2) hbase heq_sub))
      exact ⟨hnc0, fcLB_mono hp (by omega)⟩
    -- Lift to ANY edge `r < m` via rotation!
    have hr_bounds : ∀ r < m,
        NonConst (restrictFn (coverFn (cycleGraph m)) r true) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) r true) (3 * k - 1 - 3) ∧
        NonConst (restrictFn (coverFn (cycleGraph m)) r false) ∧
        FcLB (restrictFn (coverFn (cycleGraph m)) r false) (3 * k - 1 - 4) := by
      intro r hr
      let φ : Nat → Nat := fun j => if j < m then (j + m - r) % m else j
      have hres_rot : ∀ b env, restrictFn (coverFn (cycleGraph m)) r b (fun j => env (φ j)) =
          restrictFn (coverFn (cycleGraph m)) 0 b env := by
        intro b env
        simp only [restrictFn]
        have hrot' := hrot r hr (update env 0 b)
        rw [← hrot']
        apply Bool.eq_iff_iff.mpr
        rw [coverFn_cycleGraph_iff hm3, coverFn_cycleGraph_iff hm3]
        have hpt : ∀ j < m, update (fun y => env (φ y)) r b j = update env 0 b ((j + m - r) % m) := by
          intro j hj
          by_cases hjr : j = r
          · subst hjr
            have h0 : (j + m - j) % m = 0 := by rw [show j + m - j = m by omega, Nat.mod_self]
            simp [update]
          · have hne0 : (j + m - r) % m ≠ 0 := by
              by_cases h1 : r ≤ j
              · have : j + m - r = m + (j - r) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [update, hjr, hne0, φ, hj]
        constructor <;> intro h v hv
        · rcases h v hv with h1 | h2
          · exact Or.inl (hpt v hv ▸ h1)
          · exact Or.inr (hpt _ (Nat.mod_lt _ (by omega)) ▸ h2)
        · rcases h v hv with h1 | h2
          · exact Or.inl ((hpt v hv).symm ▸ h1)
          · exact Or.inr ((hpt _ (Nat.mod_lt _ (by omega))).symm ▸ h2)
      refine ⟨nonConst_of_var_equiv φ h0_true.1 (hres_rot true),
              fcLB_of_var_equiv φ h0_true.2 (hres_rot true),
              nonConst_of_var_equiv φ h0_false.1 (hres_rot false),
              fcLB_of_var_equiv φ h0_false.2 (hres_rot false)⟩
    -- No 3 equal 2-variable cofactors on `coverFn (cycleGraph m)` for any `p ≠ q < m` (uses ONLY `m ≥ 5`!)
    have hno3 : ∀ {p q : Nat}, p < m → q < m → p ≠ q →
        let f := coverFn (cycleGraph m)
        ∀ a b : Bool,
          ¬ (restrictFn (restrictFn f p a) q false = restrictFn (restrictFn f p a) q true ∧
             restrictFn (restrictFn f p a) q b = restrictFn (restrictFn f p (!a)) q b) := by
      intro p q hp hq hpq f
      have h00_ne_01 : ∀ {u v : Nat}, u < m → v < m → u ≠ v →
          restrictFn (restrictFn f u false) v false ≠ restrictFn (restrictFn f u false) v true := by
        intro u v hu hv huv heq
        let vNext := (v + 1) % m
        let vPrev := (v + m - 1) % m
        have hvNext_lt : vNext < m := Nat.mod_lt _ (by omega)
        have hcyc_next : (vNext + m - 1) % m = v := by
          dsimp only [vNext]
          by_cases h1 : v + 1 < m
          · rw [Nat.mod_eq_of_lt h1, show v + 1 + m - 1 = m + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
          · have : v + 1 = m := by omega
            rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hcyc_prev : (vPrev + 1) % m = v := by
          dsimp only [vPrev]
          by_cases hv0 : v = 0
          · subst hv0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
          · have : v + m - 1 = m + (v - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 1 < m),
                show v - 1 + 1 = v by omega, Nat.mod_eq_of_lt hv]
        by_cases hadj1 : u = vPrev
        · have h1 := congrFun heq (fun _ => true)
          simp only [restrictFn] at h1
          have hL : f (update (update (fun _ => true) v false) u false) = false := by
            cases hc : f (update (update (fun _ => true) v false) u false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc v hv
              rw [show (v + m - 1) % m = u from hadj1.symm] at hcv
              simp [update, huv.symm] at hcv
          have hR : f (update (update (fun _ => true) v true) u false) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwu : w = u
            · subst hwu; right
              have hne : (w + m - 1) % m ≠ w := by
                by_cases hw0 : w = 0
                · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                · have : w + m - 1 = m + (w - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              simp only [update, hne, ite_false]; split <;> rfl
            · left; simp only [update, hwu, ite_false]; split <;> rfl
          rw [hL, hR] at h1; cases h1
        · by_cases hadj2 : u = vNext
          · have h1 := congrFun heq (fun _ => true)
            simp only [restrictFn] at h1
            have hL : f (update (update (fun _ => true) v false) u false) = false := by
              cases hc : f (update (update (fun _ => true) v false) u false)
              · rfl
              · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc vNext hvNext_lt
                rw [hcyc_next] at hcv; simp [update, hadj2] at hcv
            have hR : f (update (update (fun _ => true) v true) u false) = true := by
              apply (coverFn_cycleGraph_iff hm3 _).mpr
              intro w hw
              by_cases hwu : w = u
              · subst hwu; right
                have hne : (w + m - 1) % m ≠ w := by
                  by_cases hw0 : w = 0
                  · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : w + m - 1 = m + (w - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                simp only [update, hne, ite_false]; split <;> rfl
              · left; simp only [update, hwu, ite_false]; split <;> rfl
            rw [hL, hR] at h1; cases h1
          · let vPrev2 := (vPrev + m - 1) % m
            let vNext2 := (vNext + 1) % m
            have hnot_both : u ≠ vPrev2 ∨ u ≠ vNext2 := by
              by_cases h1 : u = vPrev2
              · right; intro h2
                have hmod : (v + 2) % m = (v + m - 2) % m := by
                  have hA : vNext2 = (v + 2) % m := by
                    dsimp only [vNext2, vNext]
                    by_cases hlt : v + 1 < m
                    · rw [Nat.mod_eq_of_lt hlt]
                    · have hvm : v + 1 = m := by omega
                      rw [hvm, Nat.mod_self, Nat.zero_add, show v + 2 = m + 1 by omega, Nat.add_mod_left]
                  have hB : vPrev2 = (v + m - 2) % m := by
                    dsimp only [vPrev2, vPrev]
                    by_cases hv0 : v = 0
                    · subst hv0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                                     show m - 1 + m - 1 = m + (m - 2) by omega, Nat.add_mod_left]
                    · have hvm : v + m - 1 = m + (v - 1) := by omega
                      rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 1 < m),
                          show v - 1 + m - 1 = v + m - 2 by omega]
                  rw [← hA, ← hB, ← h2, h1]
                by_cases hvlt2 : v + 2 < m
                · rw [Nat.mod_eq_of_lt hvlt2] at hmod
                  by_cases hvge2 : 2 ≤ v
                  · have hvm : v + m - 2 = m + (v - 2) := by omega
                    rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 2 < m)] at hmod; omega
                  · rw [Nat.mod_eq_of_lt (by omega : v + m - 2 < m)] at hmod; omega
                · have h1' : (v + 2) % m = v + 2 - m := by
                    have hvm : v + 2 = m + (v + 2 - m) := by omega
                    have hmod1 : (m + (v + 2 - m)) % m = v + 2 - m := by
                      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v + 2 - m < m)]
                    exact Eq.trans (congrArg (· % m) hvm) hmod1
                  have h2' : (v + m - 2) % m = v - 2 := by
                    have hvm : v + m - 2 = m + (v - 2) := by omega
                    rw [hvm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v - 2 < m)]
                  rw [h1', h2'] at hmod; omega
              · exact Or.inl h1
            rcases hnot_both with hnp | hnn
            · let env : Nat → Bool := fun z => z != vPrev
              have h1 := congrFun heq env
              simp only [restrictFn] at h1
              have hL : f (update (update env v false) u false) = false := by
                cases hc : f (update (update env v false) u false)
                · rfl
                · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc v hv
                  change update (update env v false) u false v = true ∨
                         update (update env v false) u false vPrev = true at hcv
                  have hvne : vPrev ≠ v := by
                    dsimp only [vPrev]
                    by_cases hv0 : v = 0
                    · subst hv0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                    · have : v + m - 1 = m + (v - 1) := by omega
                      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                  simp [update, env, huv.symm, Ne.symm hadj1, hvne] at hcv
              have hR : f (update (update env v true) u false) = true := by
                apply (coverFn_cycleGraph_iff hm3 _).mpr
                intro w hw
                by_cases hwv : w = v
                · subst hwv; left; simp [update, huv.symm]
                · by_cases hwu : w = u
                  · subst hwu; right
                    have hne_u : (w + m - 1) % m ≠ w := by
                      by_cases hw0 : w = 0
                      · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · have : w + m - 1 = m + (w - 1) := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                    have hne_vp : (w + m - 1) % m ≠ vPrev := by
                      intro he
                      have hstep : ((w + m - 1) % m + 1) % m = w := by
                        by_cases hw0 : w = 0
                        · subst hw0
                          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
                        · have hwm : w + m - 1 = m + (w - 1) := by omega
                          rw [hwm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : w - 1 < m),
                              show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hw]
                      rw [he, hcyc_prev] at hstep; exact huv hstep.symm
                    simp only [update, hne_u, ite_false]
                    split
                    · rfl
                    · simp [env, hne_vp]
                  · by_cases hwvp : w = vPrev
                    · subst hwvp; right
                      have hne_vp : vPrev2 ≠ vPrev := by
                        dsimp only [vPrev2]
                        by_cases h0 : vPrev = 0
                        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                        · have : vPrev + m - 1 = m + (vPrev - 1) := by omega
                          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                      change update (update env v true) u false vPrev2 = true
                      simp only [update, Ne.symm hnp, ite_false]
                      split
                      · rfl
                      · simp [env, hne_vp]
                    · left; simp [update, env, hwu, hwv, hwvp]
              rw [hL, hR] at h1; cases h1
            · let env : Nat → Bool := fun z => z != vNext
              have h1 := congrFun heq env
              simp only [restrictFn] at h1
              have hvne : vNext ≠ v := by
                dsimp only [vNext]
                by_cases h1 : v + 1 < m
                · rw [Nat.mod_eq_of_lt h1]; omega
                · have hvm : v + 1 = m := by omega
                  rw [hvm, Nat.mod_self]; omega
              have hL : f (update (update env v false) u false) = false := by
                cases hc : f (update (update env v false) u false)
                · rfl
                · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc vNext hvNext_lt
                  rw [hcyc_next] at hcv
                  simp [update, env, Ne.symm hadj2, hvne, huv.symm] at hcv
              have hR : f (update (update env v true) u false) = true := by
                apply (coverFn_cycleGraph_iff hm3 _).mpr
                intro w hw
                by_cases hwvn : w = vNext
                · subst hwvn; right; rw [hcyc_next]; simp [update, huv.symm]
                · by_cases hwu : w = u
                  · subst hwu; right
                    have hne_u : (w + m - 1) % m ≠ w := by
                      by_cases hw0 : w = 0
                      · subst hw0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · have : w + m - 1 = m + (w - 1) := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                    have hne_vn : (w + m - 1) % m ≠ vNext := by
                      intro he
                      have hstep : ((w + m - 1) % m + 1) % m = w := by
                        by_cases hw0 : w = 0
                        · subst hw0
                          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
                        · have hwm : w + m - 1 = m + (w - 1) := by omega
                          rw [hwm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : w - 1 < m),
                              show w - 1 + 1 = w by omega, Nat.mod_eq_of_lt hw]
                      rw [he] at hstep; exact hnn hstep.symm
                    simp only [update, hne_u, ite_false]
                    split
                    · rfl
                    · simp [env, hne_vn]
                  · left
                    simp only [update, hwu, ite_false]
                    split
                    · rfl
                    · simp [env, hwvn]
              rw [hL, hR] at h1; cases h1
      have h01_ne_11 : restrictFn (restrictFn f p false) q true ≠ restrictFn (restrictFn f p true) q true := by
        intro heq
        let pPrev := (p + m - 1) % m
        let pNext := (p + 1) % m
        have hpNext_lt : pNext < m := Nat.mod_lt _ (by omega)
        have hpPrev_ne : pPrev ≠ p := by
          dsimp only [pPrev]
          by_cases h0 : p = 0
          · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have : p + m - 1 = m + (p - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        have hpNext_ne : pNext ≠ p := by
          dsimp only [pNext]
          by_cases h1 : p + 1 < m
          · rw [Nat.mod_eq_of_lt h1]; omega
          · have hpm : p + 1 = m := by omega
            rw [hpm, Nat.mod_self]; omega
        have hpPrev_ne_next : pPrev ≠ pNext := by
          intro hpn
          dsimp only [pPrev, pNext] at hpn
          by_cases h0 : p = 0
          · subst h0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hpn; omega
          · have hA : (p + m - 1) % m = p - 1 := by
              have : p + m - 1 = m + (p - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hA] at hpn
            by_cases h1 : p + 1 < m
            · rw [Nat.mod_eq_of_lt h1] at hpn; omega
            · have hpm : p + 1 = m := by omega
              rw [hpm, Nat.mod_self] at hpn; omega
        have hcyc_pNext : (pNext + m - 1) % m = p := by
          dsimp only [pNext]
          by_cases h1 : p + 1 < m
          · rw [Nat.mod_eq_of_lt h1, show p + 1 + m - 1 = m + p by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hp]
          · have hpm : p + 1 = m := by omega
            rw [hpm, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hqp : q ≠ pPrev
        · let env : Nat → Bool := fun z => z != pPrev
          have h1 := congrFun heq env
          simp only [restrictFn] at h1
          have hL : f (update (update env q true) p false) = false := by
            cases hc : f (update (update env q true) p false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc p hp
              change update (update env q true) p false p = true ∨
                     update (update env q true) p false pPrev = true at hcv
              simp [update, env, hpPrev_ne, Ne.symm hqp] at hcv
          have hR : f (update (update env q true) p true) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwp : w = p
            · subst hwp; left; simp [update]
            · by_cases hwpp : w = pPrev
              · subst hwpp; right
                have hne_pp : (pPrev + m - 1) % m ≠ pPrev := by
                  by_cases h0 : pPrev = 0
                  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : pPrev + m - 1 = m + (pPrev - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                simp only [update]
                split
                · rfl
                · split
                  · rfl
                  · simp [env, hne_pp]
              · left
                simp only [update, hwp, ite_false]
                split
                · rfl
                · simp [env, hwpp]
          rw [hL, hR] at h1; cases h1
        · have hqn : q ≠ pNext := fun e => hpPrev_ne_next ((Classical.not_not.mp hqp).symm.trans e)
          let env : Nat → Bool := fun z => z != pNext
          have h1 := congrFun heq env
          simp only [restrictFn] at h1
          have hL : f (update (update env q true) p false) = false := by
            cases hc : f (update (update env q true) p false)
            · rfl
            · have hcv := (coverFn_cycleGraph_iff hm3 _).mp hc pNext hpNext_lt
              rw [hcyc_pNext] at hcv
              simp [update, env, hpNext_ne, Ne.symm hqn] at hcv
          have hR : f (update (update env q true) p true) = true := by
            apply (coverFn_cycleGraph_iff hm3 _).mpr
            intro w hw
            by_cases hwpn : w = pNext
            · subst hwpn; right; rw [hcyc_pNext]; simp [update]
            · left
              simp only [update]
              split
              · rfl
              · split
                · rfl
                · simp [env, hwpn]
          rw [hL, hR] at h1; cases h1
      have h00_01 := h00_ne_01 hp hq hpq
      have h00_10 : restrictFn (restrictFn f p false) q false ≠ restrictFn (restrictFn f p true) q false := by
        intro heq
        apply h00_ne_01 hq hp hpq.symm
        rw [restrictFn_comm f hpq.symm false false, restrictFn_comm f hpq.symm false true]
        exact heq
      intro a b ⟨h1, h2⟩
      cases a <;> cases b <;> simp at h1 h2
      · exact h00_01 h1
      · exact h00_01 h1
      · exact h00_10 h2.symm
      · exact h01_ne_11 h2.symm
    -- Assemble via `lemma_P2_general` + `lemma_P4_both`!
    apply Classical.byContradiction
    intro hnot
    rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
    have hpos : 0 < C.size := by
      have hdep0 : DependsOn (coverFn (cycleGraph m)) 0 := by
        refine ⟨fun z => z != m - 1, ?_⟩
        have hf : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 0 (by omega)
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at this
            simp [update, show m - 1 ≠ 0 by omega] at this
        have ht : coverFn (cycleGraph m) (update (fun z => z != m - 1) 0 true) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; left; simp [update]
          · by_cases hvl : v = m - 1
            · subst hvl; right
              have : (m - 1 + m - 1) % m = m - 2 := by
                have : m - 1 + m - 1 = m + (m - 2) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this]; simp [update, show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega]
            · left; simp [update, hv0, hvl]
        rw [hf, ht]; decide
      have hdep1 : DependsOn (coverFn (cycleGraph m)) 1 := by
        refine ⟨fun z => z != 0, ?_⟩
        have hf : coverFn (cycleGraph m) (update (fun z => z != 0) 1 false) = false := by
          cases hc : coverFn (cycleGraph m) (update (fun z => z != 0) 1 false)
          · rfl
          · have := (coverFn_cycleGraph_iff hm3 _).mp hc 1 (by omega)
            rw [show (1 + m - 1) % m = 0 by rw [show 1 + m - 1 = m by omega, Nat.mod_self]] at this
            simp [update] at this
        have ht : coverFn (cycleGraph m) (update (fun z => z != 0) 1 true) = true := by
          apply (coverFn_cycleGraph_iff hm3 _).mpr
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; right
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            simp [update, show m - 1 ≠ 1 by omega, show m - 1 ≠ 0 by omega]
          · left; by_cases hv1 : v = 1 <;> simp [update, hv0, hv1]
        rw [hf, ht]; decide
      have hess := ess_rule (f := coverFn (cycleGraph m)) (vars := [0, 1]) (by decide)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hdep0; exact hdep1)
      have hle := hess C hmin.1 hmin.2.1
      simp at hle; omega
    rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
    have hp_lt : p < m := Classical.byContradiction fun hge =>
      coverFn_cycleGraph_not_dependsOn_ge hm3 (by omega) (min_var_in_gate_essential hmin hpos (Or.inl hlp))
    have hq_lt : q < m := Classical.byContradiction fun hge =>
      coverFn_cycleGraph_not_dependsOn_ge hm3 (by omega) (min_var_in_gate_essential hmin hpos (Or.inr hrq))
    have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) (hno3 hp_lt hq_lt hpq)
    rcases hfo with hfop | hfoq
    · have ⟨hnc1, hlb1, hnc0, hlb0⟩ := hr_bounds p hp_lt
      exact lemma_P4_both hmin hsz hpos hpq (Or.inl hlp) (Or.inr hrq) hfop hnc0 hnc1 (Or.inr ⟨hlb1, hlb0⟩)
    · have ⟨hnc1, hlb1, hnc0, hlb0⟩ := hr_bounds q hq_lt
      exact lemma_P4_both hmin hsz hpos hpq.symm (Or.inr hrq) (Or.inl hlp) hfoq hnc0 hnc1 (Or.inr ⟨hlb1, hlb0⟩)
  exact exactComplexity_of_bounds hlb hub

/-- **Round-3 Result 2 (Complete Classification of ALL Bare Cycles `C_n`, `n = 3` and `n ≥ 5`):**
    `ExactComplexity (coverFn (cycleGraph n)) ((3 * n + 1) / 2 - 1)` (`= ⌈3n/2⌉ - 1 = UB_match(C_n)`).
    Together with `bare_cycle_C4_eq_3`, this completely classifies every bare cycle `C_n` for all `n ≥ 3`! -/
theorem bare_cycle_exact (n : Nat) (hn : n = 3 ∨ 5 ≤ n) :
    ExactComplexity (coverFn (cycleGraph n)) ((3 * n + 1) / 2 - 1) := by
  let k := n / 2
  by_cases hodd : n % 2 = 1
  · have hn_eq : n = 2 * k + 1 := by omega
    have hv_eq : (3 * n + 1) / 2 - 1 = 3 * k + 1 := by omega
    rw [hv_eq, hn_eq]
    exact theorem_6_cover_odd_cycle_exact k (by omega)
  · have hn_eq : n = 2 * k := by omega
    have hv_eq : (3 * n + 1) / 2 - 1 = 3 * k - 1 := by omega
    rw [hv_eq, hn_eq]
    exact bare_cycle_even_exact k (by omega)

/-! ### Section 4: Complete Exact Classification of All Bare Paths `P_n` (`n ≥ 3`) -/

/-- Exact monotone upper bound for `pathCoverFn m` (`m ≥ 2`): `MonUB (pathCoverFn m) ((3 * m) / 2 - 2)`. -/
theorem pathCoverFn_monUB : ∀ (m : Nat), 2 ≤ m → MonUB (pathCoverFn m) ((3 * m) / 2 - 2) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases h2 : m = 2
    · subst h2
      refine monUB_eq (monUB_or (monUB_var 0) (monUB_var 1)) (fun env => ?_)
      apply Bool.eq_iff_iff.mpr
      rw [pathCoverFn_iff]
      simp only [Bool.or_eq_true]
      constructor
      · intro h i hi; rw [show i = 0 by omega]; exact h
      · intro h; exact h 0 (by omega)
    · by_cases h3 : m = 3
      · subst h3
        refine monUB_eq (monUB_or (monUB_var 1) (monUB_and (monUB_var 0) (monUB_var 2))) (fun env => ?_)
        apply Bool.eq_iff_iff.mpr
        rw [pathCoverFn_iff]
        constructor
        · intro h i hi
          have hcases : i = 0 ∨ i = 1 := by omega
          rcases hcases with rfl | rfl <;>
            (cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> simp_all)
        · intro h
          have h0 := h 0 (by omega)
          have h1 := h 1 (by omega)
          cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> simp_all
      · have hm4 : 4 ≤ m := by omega
        have hsub : MonUB (pathCoverFn (m - 2)) ((3 * (m - 2)) / 2 - 2) := ih (m - 2) (by omega) (by omega)
        have hshift : MonUB (fun env => pathCoverFn (m - 2) (fun j => env (j + 2))) ((3 * (m - 2)) / 2 - 2) :=
          monUB_of_var_map (fun j => j + 2) hsub (fun _ => rfl)
        have hhead : MonUB (fun env : Nat → Bool => env 1 || (env 0 && env 2)) 2 :=
          monUB_or (monUB_var 1) (monUB_and (monUB_var 0) (monUB_var 2))
        have hcomb := monUB_and hhead hshift
        have hgate_eq : 2 + ((3 * (m - 2)) / 2 - 2) + 1 = (3 * m) / 2 - 2 := by omega
        rw [hgate_eq] at hcomb
        refine monUB_eq hcomb (fun env => ?_)
        apply Bool.eq_iff_iff.mpr
        rw [pathCoverFn_iff, Bool.and_eq_true, pathCoverFn_iff]
        constructor
        · rintro ⟨hh, ht⟩ i hi
          by_cases hi0 : i = 0
          · subst hi0; cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> simp_all
          · by_cases hi1 : i = 1
            · subst hi1; cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> simp_all
            · have h' := ht (i - 2) (by omega)
              simp only [show i - 2 + 2 = i by omega, show i - 2 + 1 + 2 = i + 1 by omega] at h'
              exact h'
        · intro h
          refine ⟨?_, ?_⟩
          · have h0 := h 0 (by omega)
            have h1 := h 1 (by omega)
            cases e0 : env 0 <;> cases e1 : env 1 <;> cases e2 : env 2 <;> simp_all
          · intro i hi
            have h' := h (i + 2) (by omega)
            simpa [show i + 1 + 2 = i + 2 + 1 by omega] using h'

/-- Exact complexity of `pathCoverFn m` for ALL `m ≥ 2`: `(3 * m) / 2 - 2`. -/
theorem pathCoverFn_exact {m : Nat} (hm : 2 ≤ m) :
    ExactComplexity (pathCoverFn m) ((3 * m) / 2 - 2) := by
  have hlb : FcLB (pathCoverFn m) ((3 * m) / 2 - 2) := by
    let k := m / 2
    by_cases hev : m % 2 = 0
    · have hm_eq : m = 2 * k := by omega
      have hv_eq : (3 * m) / 2 - 2 = 3 * k - 2 := by omega
      rw [hv_eq, hm_eq]; exact (pathCoverFn_lb_pair k (by omega)).1
    · have hm_eq : m = 2 * k + 1 := by omega
      have hv_eq : (3 * m) / 2 - 2 = 3 * k - 1 := by omega
      rw [hv_eq, hm_eq]; exact (pathCoverFn_lb_pair k (by omega)).2
  exact exactComplexity_of_bounds hlb (pathCoverFn_monUB m hm)

/-- Semantic characterization of `coverFn (pathGraph n)` for `n ≥ 3`. -/
theorem coverFn_pathGraph_iff {n : Nat} (hn : 3 ≤ n) (env : Nat → Bool) :
    coverFn (pathGraph n) env = true ↔
      env 0 = true ∧ env (n - 2) = true ∧
      ∀ v, 1 ≤ v → v ≤ n - 2 → env (v - 1) = true ∨ env v = true := by
  rw [coverFn_iff]
  have hlen : (pathGraph n).edges.length = n - 1 := pathGraph_edges_length (by omega)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rcases h 0 (by simp [pathGraph_n]; omega) with ⟨j, hj, hinc, henv⟩
      have hje : (pathGraph n).edges[j]'hj = (j, j + 1) := pathGraph_edge (by omega) hj
      rw [hje, edgeIncident_iff] at hinc
      have hj0 : j = 0 := by omega
      subst hj0; exact henv
    · rcases h (n - 1) (by simp [pathGraph_n]; omega) with ⟨j, hj, hinc, henv⟩
      have hje : (pathGraph n).edges[j]'hj = (j, j + 1) := pathGraph_edge (by omega) hj
      rw [hje, edgeIncident_iff] at hinc
      have hjl : j = n - 2 := by omega
      subst hjl; exact henv
    · intro v hv1 hv2
      rcases h v (by simp [pathGraph_n]; omega) with ⟨j, hj, hinc, henv⟩
      have hje : (pathGraph n).edges[j]'hj = (j, j + 1) := pathGraph_edge (by omega) hj
      rw [hje, edgeIncident_iff] at hinc
      rcases hinc with rfl | h1
      · exact Or.inr henv
      · have hjv : j = v - 1 := by omega
        subst hjv; exact Or.inl henv
  · rintro ⟨h0, hlast, hmid⟩ v hv
    rw [pathGraph_n] at hv
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨0, by omega, ?_, h0⟩
      rw [pathGraph_edge (by omega), edgeIncident_iff]; exact Or.inl rfl
    · by_cases hvl : v = n - 1
      · subst hvl
        refine ⟨n - 2, by omega, ?_, hlast⟩
        rw [pathGraph_edge (by omega), edgeIncident_iff]; exact Or.inr (by omega)
      · rcases hmid v (by omega) (by omega) with hL | hR
        · refine ⟨v - 1, by omega, ?_, hL⟩
          rw [pathGraph_edge (by omega), edgeIncident_iff]; exact Or.inr (by omega)
        · refine ⟨v, by omega, ?_, hR⟩
          rw [pathGraph_edge (by omega), edgeIncident_iff]; exact Or.inl rfl

/-- Bare path `P_3` (`e_0 ∧ e_1`) has exact complexity `1`. -/
theorem bare_path_3_eq_1 : ExactComplexity (coverFn (pathGraph 3)) 1 := by
  have hchar : ∀ env, coverFn (pathGraph 3) env = (env 0 && env 1) := by
    intro env; apply Bool.eq_iff_iff.mpr; rw [coverFn_pathGraph_iff (by omega)]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h1, _⟩; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨h0, h1, fun v hv1 hv2 => by
        rw [show v = 1 by omega]; exact Or.inl h0⟩
  have hub : MonUB (coverFn (pathGraph 3)) 1 :=
    monUB_eq (monUB_and (monUB_var 0) (monUB_var 1)) (fun env => (hchar env).symm)
  have hlb : FcLB (coverFn (pathGraph 3)) 1 :=
    ess_rule (vars := [0, 1]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨fun _ => true, ?_⟩; simp [hchar, update]
      · refine ⟨fun _ => true, ?_⟩; simp [hchar, update])
  exact exactComplexity_of_bounds hlb hub

/-- Bare path `P_4` (`e_0 ∧ e_2`) has exact complexity `1`. -/
theorem bare_path_4_eq_1 : ExactComplexity (coverFn (pathGraph 4)) 1 := by
  have hchar : ∀ env, coverFn (pathGraph 4) env = (env 0 && env 2) := by
    intro env; apply Bool.eq_iff_iff.mpr; rw [coverFn_pathGraph_iff (by omega)]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h2, _⟩; exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩
      refine ⟨h0, h2, fun v hv1 hv2 => ?_⟩
      have hcases : v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl
      · exact Or.inl h0
      · exact Or.inr h2
  have hub : MonUB (coverFn (pathGraph 4)) 1 :=
    monUB_eq (monUB_and (monUB_var 0) (monUB_var 2)) (fun env => (hchar env).symm)
  have hlb : FcLB (coverFn (pathGraph 4)) 1 :=
    ess_rule (vars := [0, 2]) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨fun _ => true, ?_⟩; simp [hchar, update]
      · refine ⟨fun _ => true, ?_⟩; simp [hchar, update])
  exact exactComplexity_of_bounds hlb hub

/-- **Round-3 Result 2 (Complete Exact Classification of ALL Bare Paths `P_n`, `n ≥ 5`):**
    `ExactComplexity (coverFn (pathGraph n)) ((3 * (n - 3)) / 2)`
    (`= 2 * n - 5 - n / 2 = UB_match(P_n) - 2`). -/
theorem bare_path_exact (n : Nat) (hn : 5 ≤ n) :
    ExactComplexity (coverFn (pathGraph n)) ((3 * (n - 3)) / 2) := by
  -- Exact decomposition: `coverFn (pathGraph n) env = env 0 && (env (n - 2) && pathCoverFn (n - 3) (fun j => env (j + 1)))`
  have hdecomp : ∀ env, coverFn (pathGraph n) env =
      (env 0 && (env (n - 2) && pathCoverFn (n - 3) (fun j => env (j + 1)))) := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [coverFn_pathGraph_iff (by omega), Bool.and_eq_true, Bool.and_eq_true, pathCoverFn_iff]
    constructor
    · rintro ⟨h0, hlast, hmid⟩
      refine ⟨h0, hlast, fun i hi => ?_⟩
      have h := hmid (i + 2) (by omega) (by omega)
      simpa [show i + 2 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by omega] using h
    · rintro ⟨h0, hlast, hp⟩
      refine ⟨h0, hlast, fun v hv1 hv2 => ?_⟩
      by_cases hv_eq1 : v = 1
      · subst hv_eq1; exact Or.inl h0
      · by_cases hv_eql : v = n - 2
        · subst hv_eql; exact Or.inr hlast
        · have h := hp (v - 2) (by omega)
          rw [show v - 2 + 1 + 1 = v by omega, show v - 2 + 1 = v - 1 by omega] at h
          exact h
  -- Upper bound: `+2` AND gates atop `pathCoverFn_monUB (n - 3)`
  have hub : MonUB (coverFn (pathGraph n)) ((3 * (n - 3)) / 2) := by
    have hsub := monUB_of_var_map (fun j => j + 1) (pathCoverFn_monUB (n - 3) (by omega)) (fun _ => rfl)
    have h1 := monUB_and (monUB_var (n - 2)) hsub
    have h2 := monUB_and (monUB_var 0) h1
    have hsz : 0 + (0 + ((3 * (n - 3)) / 2 - 2) + 1) + 1 = (3 * (n - 3)) / 2 := by omega
    rw [hsz] at h2
    exact monUB_eq h2 (fun env => (hdecomp env).symm)
  -- Lower bound: `PIN_1(0 = true)` + `PIN_1(n - 2 = true)` reduces to `pathCoverFn (n - 3)`!
  have hpt : pathCoverFn (n - 3) (fun _ => true) = true :=
    (pathCoverFn_iff _ _).mpr (fun _ _ => Or.inl rfl)
  have hdep0 : DependsOn (coverFn (pathGraph n)) 0 := by
    refine ⟨fun _ => true, ?_⟩
    rw [hdecomp, hdecomp]
    simp [update, show n - 2 ≠ 0 by omega, hpt]
  have hdep_last : DependsOn (restrictFn (coverFn (pathGraph n)) 0 true) (n - 2) := by
    refine ⟨fun _ => true, ?_⟩
    simp only [restrictFn]
    rw [hdecomp, hdecomp]
    simp [update, show n - 2 ≠ 0 by omega, hpt]
  have hsub_eq : ∀ env,
      restrictFn (restrictFn (coverFn (pathGraph n)) 0 true) (n - 2) true (fun j => env (j - 1)) =
      pathCoverFn (n - 3) env := by
    intro env
    simp only [restrictFn]
    rw [hdecomp]
    simp only [update_same, update_other _ (show n - 2 ≠ 0 by omega), Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [pathCoverFn_iff, pathCoverFn_iff]
    constructor <;> intro h i hi
    · have h' := h i hi
      simp only [update, show i + 1 ≠ 0 by omega, show i + 1 ≠ n - 2 by omega,
                 show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ n - 2 by omega, ite_false,
                 Nat.add_sub_cancel] at h'
      exact h'
    · have h' := h i hi
      simp only [update, show i + 1 ≠ 0 by omega, show i + 1 ≠ n - 2 by omega,
                 show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ n - 2 by omega, ite_false,
                 Nat.add_sub_cancel]
      exact h'
  have hlb_sub := (pathCoverFn_exact (m := n - 3) (by omega)).1
  have hnc_sub := nonConst_of_var_equiv (fun j => j - 1) (pathCoverFn_nonConst (by omega)) hsub_eq
  have hlb_pin := pin1_add hdep0 (dependsOn_nonConst hdep_last)
    (pin1_add hdep_last hnc_sub (fcLB_of_var_equiv (fun j => j - 1) hlb_sub hsub_eq))
  have hlb : FcLB (coverFn (pathGraph n)) ((3 * (n - 3)) / 2) := fcLB_mono hlb_pin (by omega)
  exact exactComplexity_of_bounds hlb hub

/-- Arithmetic identity verifying that `(3 * (n - 3)) / 2 = 2 * n - 5 - n / 2 = UB_match(P_n) - 2`
    for all `n ≥ 5`, and witnessing `P_6 = 4` (catching the Round-3 prose typo `⌊3n/2⌋ - 4 = 5`). -/
theorem bare_path_formula_eq_ubMatch_minus_2 {n : Nat} (hn : 5 ≤ n) :
    (3 * (n - 3)) / 2 = 2 * (n - 1) - 1 - (pathGraph n).nu - 2 := by
  rw [pathGraph_nu]; omega

theorem bare_path_6_eq_4 : ExactComplexity (coverFn (pathGraph 6)) 4 :=
  bare_path_exact 6 (by omega)

end FcKernel
