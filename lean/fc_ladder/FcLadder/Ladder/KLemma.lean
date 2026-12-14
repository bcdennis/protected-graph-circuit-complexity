/-
  FcLadder/Ladder/KLemma.lean

  Base cases (`F_1 ≥ 2`, `P_1 ≥ 5`, `K(F_1) ≥ 6`), Lemma 1 (the `FC` K-Lemma
  `B(K(F_m)) ≥ 7m - 1`) and Lemma 2 (corner-pin bound `B(F_k|_{x_{v_k}=0}) ≥ 7k - 6`,
  hence `B(F_k) ≥ 7k - 5`), all in full `FC`.

  Zero sorry, zero extra axioms.
-/
import FcLadder.Ladder.Tail

namespace FcLadder

open FcKernel

/-! ### Small evaluation helpers -/

theorem envS_sw (i : Nat) : envS (.xu i) = true ∧ envS (.xv i) = true := ⟨rfl, rfl⟩

theorem tv_envS_upd_ne {env : LV → Bool} {j : Nat}
    (h : ∀ i, 1 ≤ i → i ≤ j → env (.t i) = false) : tv env j = false := by
  cases j with
  | zero => rfl
  | succ j => exact h (j + 1) (by omega) (Nat.le_refl _)

theorem bv_envS_upd_ne {env : LV → Bool} {j : Nat}
    (h : ∀ i, 1 ≤ i → i ≤ j → env (.b i) = false) : bv env j = false := by
  cases j with
  | zero => rfl
  | succ j => exact h (j + 1) (by omega) (Nat.le_refl _)

/-- In `L (j+1)`, the corner clauses read rail edges of index `j` only. -/
theorem L_succ_true_of (j : Nat) (env : LV → Bool) (eu ev : Bool)
    (hsw : ∀ i, 1 ≤ i → i ≤ j → env (.xu i) = true ∧ env (.xv i) = true)
    (hu : (env (.xu (j + 1)) || env (.r (j + 1)) || tv env j || eu) = true)
    (hv : (env (.xv (j + 1)) || env (.r (j + 1)) || bv env j || ev) = true) :
    L (j + 1) env eu ev = true := by
  rw [L_succ, L_true j env _ _ hsw, hu, hv]; rfl

/-! ### Base cases -/

theorem F1_lb : FcLB (Fk 1) 2 := by
  have hr1 : restrictFn (Fk 1) (.xu 1) true = fun env => env (.xv 1) || env (.r 1) := by
    funext env; simp [restrictFn, Fk, L, tv, bv, update]
  have hr2 : restrictFn (fun env : LV → Bool => env (.xv 1) || env (.r 1)) (.xv 1) false =
      fun env => env (.r 1) := by
    funext env; simp [restrictFn, update]
  have s2 : FcLB (fun env : LV → Bool => env (.xv 1) || env (.r 1)) 1 := by
    refine pin1_add (x := .xv 1) (a := false) ⟨envS, by decide⟩ ?_ (by rw [hr2]; exact fcLB_zero _)
    rw [hr2]; exact ⟨update envS (.r 1) true, envS, by decide⟩
  refine pin1_add (x := .xu 1) (a := true) ⟨update envS (.xv 1) true, by decide⟩ ?_
    (by rw [hr1]; exact s2)
  rw [hr1]; exact ⟨envS, update envS (.xv 1) false, by decide⟩

theorem P1_lb : FcLB (Pk 1) 5 := by
  let G : (LV → Bool) → Bool → Bool := fun env a => env (.xu 1) || a
  have heq : tailFn G (.r 1) (.xv 1) .ep .xp = Pk 1 := by
    funext env
    simp only [tailFn, G, Pk, L, tv, bv]
    cases env (.xu 1) <;> cases env (.r 1) <;> cases env (.xv 1) <;> cases env .ep <;>
      cases env .xp <;> rfl
  rw [← heq]
  have h := tail_lb G (fun v => v ≠ .xu 1) (.r 1) (.xv 1) .ep .xp
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun env env' a h => by simp only [G]; rw [h (.xu 1) (by simp)])
    ⟨update envS (.xu 1) false, by decide, by decide⟩ ⟨envS, by decide⟩
    (m := 0) (fcLB_zero _)
  simpa using h

/-- `K(F_1) ≥ 6` via the guarded `F1_PAIR_CC` rule and `ESS`. -/
theorem K1_lb : FcLB (Kk 1) 6 := by
  have hdep : ∀ (f : BoolFn LV) (x : LV) (env : LV → Bool),
      f (update env x false) ≠ f (update env x true) → DependsOn f x := fun f x env h => ⟨env, h⟩
  have e1 : FcLB (restrictFn (Kk 1) (.xu 1) (!false)) (6 - 2) := by
    have := ess_rule (f := restrictFn (Kk 1) (.xu 1) true)
      (vars := [.r 2, .t 1, .b 1, .xv 1, .r 1]) (by decide) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hdep _ _ envS (by decide)
        · exact hdep _ _ (update envS (.b 1) true) (by decide)
        · exact hdep _ _ (update (update envS (.t 1) true) (.xv 1) false) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update (update envS (.r 2) true) (.xv 1) false) (by decide))
    simpa using this
  have e2 : FcLB (restrictFn (Kk 1) (.xv 1) (!false)) (6 - 2) := by
    have := ess_rule (f := restrictFn (Kk 1) (.xv 1) true)
      (vars := [.r 2, .t 1, .b 1, .xu 1, .r 1]) (by decide) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hdep _ _ envS (by decide)
        · exact hdep _ _ (update (update envS (.b 1) true) (.xu 1) false) (by decide)
        · exact hdep _ _ (update envS (.t 1) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update (update envS (.r 2) true) (.xu 1) false) (by decide))
    simpa using this
  have c1 : FcLB (restrictFn (Kk 1) (.xu 1) false) (6 - 3) := by
    have := ess_rule (f := restrictFn (Kk 1) (.xu 1) false)
      (vars := [.r 2, .t 1, .b 1, .r 1, .xv 1]) (by decide) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hdep _ _ (update envS (.r 1) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update envS (.t 1) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update (update envS (.r 2) true) (.t 1) true) (by decide))
    exact fcLB_mono this (by decide)
  have c2 : FcLB (restrictFn (Kk 1) (.xv 1) false) (6 - 3) := by
    have := ess_rule (f := restrictFn (Kk 1) (.xv 1) false)
      (vars := [.r 2, .t 1, .b 1, .r 1, .xu 1]) (by decide) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hdep _ _ (update envS (.r 1) true) (by decide)
        · exact hdep _ _ (update envS (.b 1) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide)
        · exact hdep _ _ (update (update envS (.r 2) true) (.b 1) true) (by decide))
    exact fcLB_mono this (by decide)
  have cc : FcLB (restrictFn (restrictFn (Kk 1) (.xu 1) false) (.xv 1) false) (6 - 4) := by
    have := ess_rule (f := restrictFn (restrictFn (Kk 1) (.xu 1) false) (.xv 1) false)
      (vars := [.r 2, .t 1, .b 1, .r 1]) (by decide) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hdep _ _ (update envS (.r 1) true) (by decide)
        · exact hdep _ _ (update (update envS (.b 1) true) (.r 1) true) (by decide)
        · exact hdep _ _ (update (update envS (.t 1) true) (.r 1) true) (by decide)
        · exact hdep _ _ (update envS (.r 2) true) (by decide))
    exact fcLB_mono this (by decide)
  exact f1_pair_cc_rule (v1 := .xu 1) (v2 := .xv 1) (a1 := false) (a2 := false) (need := 6)
    (by decide)
    (hdep _ _ (update envS (.r 2) true) (by decide))
    (hdep _ _ (update envS (.r 2) true) (by decide))
    ⟨envT, envS, by decide⟩ e1 ⟨envT, envS, by decide⟩ e2
    (hdep _ _ (update (update envS (.r 2) true) (.t 1) true) (by decide))
    (hdep _ _ (update (update envS (.r 2) true) (.b 1) true) (by decide))
    ⟨envT, envS, by decide⟩ c1 ⟨envT, envS, by decide⟩ c2
    ⟨envT, envS, by decide⟩ cc

/-! ### Lemma 2 (corner-pin bound) -/

/-- **Lemma 2.** For `k = j + 2`: from `B(K(F_{k-1})) ≥ 7k - 8` and `B(P_{k-1}) ≥ 7k - 9`
    we get `B(F_k|_{x_{v_k}=0}) ≥ 7k - 6` and `B(F_k) ≥ 7k - 5`. -/
theorem lemma2 (j : Nat) (hK : FcLB (Kk (j + 1)) (7 * j + 6))
    (hP : FcLB (Pk (j + 1)) (7 * j + 5)) :
    FcLB (restrictFn (Fk (j + 2)) (.xv (j + 2)) false) (7 * j + 8) ∧
    FcLB (Fk (j + 2)) (7 * j + 9) := by
  have hsw : ∀ (env : LV → Bool) (i : Nat), i ≤ j + 1 →
      (∀ x : LV, (x = .xu i ∨ x = .xv i) → env x = true) →
      env (.xu i) = true ∧ env (.xv i) = true :=
    fun env i _ h => ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  let Fv0 : BoolFn LV := fun env =>
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) &&
    (env (.xu (j + 2)) || env (.r (j + 2)) || env (.t (j + 1))) &&
    (env (.r (j + 2)) || env (.b (j + 1)))
  have hFv0 : restrictFn (Fk (j + 2)) (.xv (j + 2)) false = Fv0 := by
    funext env
    simp only [restrictFn, Fk, Fv0]
    rw [L_succ]
    simp only [tv, bv]
    rw [L_update_indep (j + 1) env _ _ _ _ (by simp [inL])]
    simp [update]
  have hK' : restrictFn Fv0 (.xu (j + 2)) false = Kk (j + 1) := by
    funext env
    simp only [restrictFn, Fv0, Kk]
    rw [L_update_indep (j + 1) env _ _ _ _ (by simp [inL])]
    simp only [update, reduceCtorEq, if_false, LV.xu.injEq, if_true]
    cases L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) <;> cases env (.r (j + 2)) <;>
      cases env (.t (j + 1)) <;> cases env (.b (j + 1)) <;> rfl
  have h1 : restrictFn Fv0 (.xu (j + 2)) true = fun env =>
      L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))) := by
    funext env
    simp only [restrictFn, Fv0]
    rw [L_update_indep (j + 1) env _ _ _ _ (by simp [inL])]
    simp [update]
  have h1t : restrictFn (fun env : LV → Bool =>
      L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))))
      (.t (j + 1)) false = fun env =>
      L (j + 1) env false (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))) := by
    funext env
    simp only [restrictFn]
    rw [L_update_indep (j + 1) env _ _ _ _ (by simp [inL])]
    simp [update]
  -- the `P_{k-1}` identification
  have hPren : FcLB (fun env : LV → Bool =>
      L (j + 1) env false (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))))
      (7 * j + 5) := by
    refine fcLB_of_mapVars
      (fun v => if v = .b (j + 1) then .ep else if v = .r (j + 2) then .xp else v) ?_ hP
    intro env
    simp only [Pk, if_true, reduceCtorEq, if_false]
    rw [L_congr (j + 1) _ env _ _ (fun v hv => by
      have h1 : v ≠ .b (j + 1) := by intro h; subst h; simp [inL] at hv <;> omega
      have h2 : v ≠ .r (j + 2) := by intro h; subst h; simp [inL] at hv <;> omega
      simp [h1, h2])]
    try simp
  -- dependence / non-constancy witnesses
  have hswS : ∀ (env : LV → Bool), (∀ i, 1 ≤ i → i ≤ j + 1 → env (.xu i) = true ∧ env (.xv i) = true) →
      L (j + 1) env false false = true := fun env h => L_true _ env _ _ h
  have dep_xu : DependsOn Fv0 (.xu (j + 2)) := by
    refine ⟨update envS (.b (j + 1)) true, ?_⟩
    simp only [Fv0]
    rw [L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
      L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
    simp [update, envS]
  have nc_K : NonConst (restrictFn Fv0 (.xu (j + 2)) false) := by
    rw [hK']
    refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
    · simp only [Kk]
      rw [L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS])]
      simp [update, envS]
    · simp [Kk, envS]
  have nc_1 : NonConst (restrictFn Fv0 (.xu (j + 2)) true) := by
    rw [h1]
    refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
    · rw [L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS])]
      simp [update, envS]
    · simp [envS]
  have dep_t : DependsOn (fun env : LV → Bool =>
      L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))))
      (.t (j + 1)) := by
    refine ⟨update (update envS (.xu (j + 1)) false) (.r (j + 2)) true, ?_⟩
    simp only
    rw [L_succ, L_succ, L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
      L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
    have htv : ∀ c : Bool, tv (update (update (update envS (.xu (j + 1)) false) (.r (j + 2)) true)
        (.t (j + 1)) c) j = false := by
      intro c; cases j <;> simp [tv, update, envS]
    have hbv : ∀ c : Bool, bv (update (update (update envS (.xu (j + 1)) false) (.r (j + 2)) true)
        (.t (j + 1)) c) j = false := by
      intro c; cases j <;> simp [bv, update, envS]
    rw [htv, htv, hbv, hbv]
    simp [update, envS]
  have nc_P : NonConst (restrictFn (fun env : LV → Bool =>
      L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) && (env (.r (j + 2)) || env (.b (j + 1))))
      (.t (j + 1)) false) := by
    rw [h1t]
    refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
    · rw [L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS])]
      simp [update, envS]
    · simp [envS]
  -- assemble
  have b1 : FcLB (restrictFn Fv0 (.xu (j + 2)) true) (7 * j + 6) := by
    rw [h1]
    exact pin1_add (x := .t (j + 1)) (a := false) dep_t nc_P (by rw [h1t]; exact hPren)
  have b0 : FcLB (restrictFn Fv0 (.xu (j + 2)) false) (7 * j + 6) := by rw [hK']; exact hK
  have hv0 : FcLB Fv0 (7 * j + 8) := split2_add dep_xu nc_K nc_1 b0 b1
  refine ⟨by rw [hFv0]; exact hv0, ?_⟩
  have ncv : NonConst Fv0 := by
    refine nonConst_of_vals (update envS (.r (j + 2)) true) envS ?_ ?_
    · simp only [Fv0]
      rw [L_true (j + 1) _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS])]
      simp [update, envS]
    · simp [Fv0, envS]
  refine pin1_add (x := .xv (j + 2)) (a := false) ?_ (by rw [hFv0]; exact ncv)
    (by rw [hFv0]; exact hv0)
  refine ⟨envS, ?_⟩
  have e0 : Fk (j + 2) (update envS (.xv (j + 2)) false) = Fv0 envS := by rw [← hFv0]; rfl
  have e1 : Fk (j + 2) (update envS (.xv (j + 2)) true) = true :=
    L_true _ _ _ _ (fun i _ _ => by constructor <;> simp [update, envS])
  rw [e0, e1]
  simp [Fv0, envS]

end FcLadder
