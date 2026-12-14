/-
  FcLadder/Ladder/Lemma1.lean

  Lemma 1 (inductive step of the `FC` K-Lemma): for `m = j + 2`,
  `B(F_{m-1}) ≥ 7m - 12` and `B(P_{m-1}) ≥ 7m - 9` imply `B(K(F_m)) ≥ 7m - 1`.

  Zero sorry, zero extra axioms.
-/
import FcLadder.Ladder.KLemma

namespace FcLadder

open FcKernel

theorem lemma1_step (j : Nat) (hF : FcLB (Fk (j + 1)) (7 * j + 2))
    (hP : FcLB (Pk (j + 1)) (7 * j + 5)) : FcLB (Kk (j + 2)) (7 * j + 13) := by
  -- explicit forms (m = j + 2; R = r_{m+1}, T = t_m, Bb = b_m)
  let K1e : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) &&
    (env (.xv (j + 2)) || env (.r (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let K2e : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env false (env (.b (j + 1))) &&
    (env (.xv (j + 2)) || env (.r (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let HAe : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env false (env (.b (j + 1))) &&
    (env (.xv (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let G : (LV → Bool) → Bool → Bool := fun env a => L (j + 1) env false a
  let HA0e : BoolFn LV := fun env =>
    env (.r (j + 3)) && L (j + 1) env false (env (.b (j + 1))) &&
    (env (.xv (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let HA0re : BoolFn LV := fun env =>
    L (j + 1) env false (env (.b (j + 1))) &&
    (env (.xv (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let HA0rbe : BoolFn LV := fun env =>
    L (j + 1) env false (env (.b (j + 1))) && (env (.xv (j + 2)) || env (.b (j + 1)))
  let K0e : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) &&
    (env (.r (j + 2)) || env (.t (j + 1)) || env (.t (j + 2))) &&
    (env (.xv (j + 2)) || env (.r (j + 2)) || env (.b (j + 1)) || env (.b (j + 2)))
  let K0'e : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) &&
    (env (.r (j + 2)) || env (.t (j + 1)) || env (.t (j + 2)))
  let HBe : BoolFn LV := fun env =>
    (env (.r (j + 3)) || env (.t (j + 2))) && (env (.r (j + 3)) || env (.b (j + 2))) &&
    L (j + 1) env (env (.t (j + 1))) false &&
    (env (.r (j + 2)) || env (.t (j + 1)) || env (.t (j + 2)))
  -- generic facts
  have Lind : ∀ (x : LV) (c : Bool) (env : LV → Bool) (eu ev : Bool), ¬ inL (j + 1) x →
      L (j + 1) (update env x c) eu ev = L (j + 1) env eu ev :=
    fun x c env eu ev h => L_update_indep (j + 1) env x c eu ev h
  have Ltrue : ∀ (env : LV → Bool) (eu ev : Bool),
      (∀ i, 1 ≤ i → i ≤ j + 1 → env (.xu i) = true ∧ env (.xv i) = true) →
      L (j + 1) env eu ev = true := fun env eu ev h => L_true _ env eu ev h
  have L_envS : ∀ (eu ev : Bool), L (j + 1) envS eu ev = true :=
    fun eu ev => Ltrue envS eu ev (fun i _ _ => envS_sw i)
  -- restriction identities
  have E1 : restrictFn (Kk (j + 2)) (.xu (j + 2)) true = K1e := by
    funext env
    simp only [restrictFn, Kk, K1e]
    rw [L_succ]
    simp only [tv, bv]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update, Bool.and_assoc]
  have E0 : restrictFn (Kk (j + 2)) (.xu (j + 2)) false = K0e := by
    funext env
    simp only [restrictFn, Kk, K0e]
    rw [L_succ]
    simp only [tv, bv]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
    cases env (.r (j + 3)) <;> cases env (.t (j + 2)) <;> cases env (.b (j + 2)) <;>
      cases L (j + 1) env (env (.t (j + 1))) (env (.b (j + 1))) <;> simp
  have E2 : restrictFn K1e (.t (j + 1)) false = K2e := by
    funext env
    simp only [restrictFn, K1e, K2e]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  have E3 : restrictFn K2e (.r (j + 2)) false = HAe := by
    funext env
    simp only [restrictFn, K2e, HAe]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  have E4 : restrictFn HAe (.t (j + 2)) true = tailFn G (.b (j + 1)) (.xv (j + 2)) (.b (j + 2)) (.r (j + 3)) := by
    funext env
    simp only [restrictFn, HAe, tailFn, G]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
    cases env (.r (j + 3)) <;> cases env (.b (j + 2)) <;>
      cases L (j + 1) env false (env (.b (j + 1))) <;> simp
  have E5 : restrictFn HAe (.t (j + 2)) false = HA0e := by
    funext env
    simp only [restrictFn, HAe, HA0e]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
    cases env (.r (j + 3)) <;> simp
  have E6 : restrictFn HA0e (.r (j + 3)) true = HA0re := by
    funext env
    simp only [restrictFn, HA0e, HA0re]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  have E7 : restrictFn HA0re (.b (j + 2)) false = HA0rbe := by
    funext env
    simp only [restrictFn, HA0re, HA0rbe]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  have E8 : restrictFn K0e (.xv (j + 2)) true = K0'e := by
    funext env
    simp only [restrictFn, K0e, K0'e]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  have E9 : restrictFn K0'e (.b (j + 1)) false = HBe := by
    funext env
    simp only [restrictFn, K0'e, HBe]
    rw [Lind _ _ _ _ _ (by simp [inL])]
    simp [update]
  -- lower bound for `HAe` (Branch 1 core)
  have hHA1 : FcLB (restrictFn HAe (.t (j + 2)) true) (7 * j + 7) := by
    rw [E4]
    have := tail_lb G (fun v => ¬ inL (j + 1) v) (.b (j + 1)) (.xv (j + 2)) (.b (j + 2)) (.r (j + 3))
      (by simp [inL]) (by simp [inL]) (by simp [inL]) (by simp [inL])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun env env' a h => L_congr (j + 1) env env' false a (fun v hv => h v (fun hn => hn hv)))
      ⟨update envS (.xv (j + 1)) false, ?_, ?_⟩ ⟨envS, Ltrue _ _ _ (fun i _ _ => envS_sw i)⟩
      (m := 7 * j + 2) hF
    · simpa using this
    · simp only [G]
      rw [L_succ, L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
    · simp only [G]
      rw [L_succ, L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
  have hP' : FcLB HA0rbe (7 * j + 5) := by
    refine fcLB_of_mapVars
      (fun v => if v = .b (j + 1) then .ep else if v = .xv (j + 2) then .xp else v) ?_ hP
    intro env
    simp only [HA0rbe, Pk, ite_true, reduceCtorEq, ite_false]
    rw [L_congr (j + 1) _ env _ _ (fun v hv => by
      have h1 : v ≠ .b (j + 1) := by intro h; subst h; simp [inL] at hv <;> omega
      have h2 : v ≠ .xv (j + 2) := by intro h; subst h; simp [inL] at hv <;> omega
      simp [h1, h2])]
    try simp
  have hHA0 : FcLB (restrictFn HAe (.t (j + 2)) false) (7 * j + 7) := by
    rw [E5]
    have s1 : FcLB HA0re (7 * j + 6) := by
      refine pin1_add (x := .b (j + 2)) (a := false) ?_ ?_ (by rw [E7]; exact hP')
      · refine ⟨update envS (.xv (j + 2)) false, ?_⟩
        simp only [HA0re]
        rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
          Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · rw [E7]
        refine nonConst_of_vals envS (update envS (.xv (j + 2)) false) ?_ ?_
        · simp [HA0rbe, envS, L_envS]
        · simp only [HA0rbe]
          rw [Lind _ _ _ _ _ (by simp [inL])]
          simp [update, envS, L_envS]
    refine pin1_add (x := .r (j + 3)) (a := true) ?_ ?_ (by rw [E6]; exact s1)
    · refine ⟨envS, ?_⟩
      simp only [HA0e]
      rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · rw [E6]
      refine nonConst_of_vals envS (update envS (.xv (j + 2)) false) ?_ ?_
      · simp [HA0re, envS, L_envS]
      · simp only [HA0re]
        rw [Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
  have hHA : FcLB HAe (7 * j + 9) := by
    refine split2_add (x := .t (j + 2)) ?_ ?_ ?_ hHA0 hHA1
    · refine ⟨update envS (.b (j + 2)) true, ?_⟩
      simp only [HAe]
      rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
        Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · rw [E5]
      refine nonConst_of_vals (update envS (.r (j + 3)) true) envS ?_ ?_
      · simp only [HA0e]
        rw [Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · simp [HA0e, envS]
    · rw [E4]
      refine nonConst_of_vals (update envS (.r (j + 3)) true) envS ?_ ?_
      · simp only [tailFn, G]
        rw [Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · simp [tailFn, G, envS]
  -- Branch 1: `x_{u_m} = 1`
  have hK1 : FcLB K1e (7 * j + 11) := by
    have s2 : FcLB K2e (7 * j + 10) := by
      refine pin1_add (x := .r (j + 2)) (a := false) ?_ ?_ (by rw [E3]; exact hHA)
      · refine ⟨update (update envS (.r (j + 3)) true) (.xv (j + 2)) false, ?_⟩
        simp only [K2e]
        rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
          Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
          Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · rw [E3]
        refine nonConst_of_vals (update envS (.r (j + 3)) true) envS ?_ ?_
        · simp only [HAe]
          rw [Lind _ _ _ _ _ (by simp [inL])]
          simp [update, envS, L_envS]
        · simp [HAe, envS]
    refine pin1_add (x := .t (j + 1)) (a := false) ?_ ?_ (by rw [E2]; exact s2)
    · refine ⟨update (update envS (.r (j + 3)) true) (.xu (j + 1)) false, ?_⟩
      simp only [K1e]
      rw [L_succ, L_succ,
        L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
        L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
      cases j <;> simp [tv, bv, update, envS]
    · rw [E2]
      refine nonConst_of_vals (update envS (.r (j + 3)) true) envS ?_ ?_
      · simp only [K2e]
        rw [Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · simp [K2e, envS]
  -- Branch 2: `x_{u_m} = 0`, via vertical reflection of `HAe`
  have hHB : FcLB HBe (7 * j + 9) := by
    refine fcLB_of_mapVars
      (fun v => if v = .r (j + 2) then .xv (j + 2) else if v = .t (j + 2) then .b (j + 2)
        else if v = .b (j + 2) then .t (j + 2) else if v = .r (j + 3) then .r (j + 3) else refl v)
      ?_ hHA
    intro env
    simp only [HBe, HAe, ite_true, reduceCtorEq, ite_false, LV.r.injEq, LV.t.injEq]
    have hφ : ∀ v, inL (j + 1) v →
        (if v = .r (j + 2) then LV.xv (j + 2) else if v = .t (j + 2) then .b (j + 2)
          else if v = .b (j + 2) then .t (j + 2) else if v = .r (j + 3) then .r (j + 3)
          else refl v) = refl v := by
      intro v hv
      have h1 : v ≠ .r (j + 2) := by intro h; subst h; simp [inL] at hv
      have h2 : v ≠ .t (j + 2) := by intro h; subst h; simp [inL] at hv <;> omega
      have h3 : v ≠ .b (j + 2) := by intro h; subst h; simp [inL] at hv <;> omega
      have h4 : v ≠ .r (j + 3) := by intro h; subst h; simp [inL] at hv <;> omega
      simp [h1, h2, h3, h4]
    rw [L_congr (j + 1) _ (fun v => env (refl v)) _ _ (fun v hv => by simp only [hφ v hv]),
      L_refl]
    simp [refl]
    cases env (.r (j + 3)) <;> cases env (.t (j + 2)) <;> cases env (.b (j + 2)) <;> simp
  have hK0 : FcLB K0e (7 * j + 11) := by
    have s1 : FcLB K0'e (7 * j + 10) := by
      refine pin1_add (x := .b (j + 1)) (a := false) ?_ ?_ (by rw [E9]; exact hHB)
      · refine ⟨update (update (update envS (.r (j + 3)) true) (.t (j + 2)) true) (.xv (j + 1)) false, ?_⟩
        simp only [K0'e]
        rw [L_succ, L_succ,
          L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega),
          L_true j _ _ _ (fun i h1 h2 => by constructor <;> simp [update, envS] <;> omega)]
        cases j <;> simp [tv, bv, update, envS]
      · rw [E9]
        refine nonConst_of_vals (update (update envS (.r (j + 3)) true) (.t (j + 2)) true) envS ?_ ?_
        · simp only [HBe]
          rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
          simp [update, envS, L_envS]
        · simp [HBe, envS]
    refine pin1_add (x := .xv (j + 2)) (a := true) ?_ ?_ (by rw [E8]; exact s1)
    · refine ⟨update (update envS (.r (j + 3)) true) (.t (j + 2)) true, ?_⟩
      simp only [K0e]
      rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
        Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
        Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · rw [E8]
      refine nonConst_of_vals (update (update envS (.r (j + 3)) true) (.t (j + 2)) true) envS ?_ ?_
      · simp only [K0'e]
        rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
        simp [update, envS, L_envS]
      · simp [K0'e, envS]
  -- SPLIT_2 on `x_{u_m}`
  have := split2_add (f := Kk (j + 2)) (x := .xu (j + 2)) ?_ ?_ ?_
    (by rw [E0]; exact hK0) (by rw [E1]; exact hK1)
  · simpa using this
  · refine ⟨update (update envS (.r (j + 3)) true) (.b (j + 2)) true, ?_⟩
    simp only [Kk]
    rw [L_succ (j + 1), L_succ (j + 1)]
    simp only [tv, bv]
    rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
      Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL]),
      Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
    simp [update, envS, L_envS]
  · rw [E0]
    refine nonConst_of_vals (update (update envS (.r (j + 3)) true) (.t (j + 2)) true) envS ?_ ?_
    · simp only [K0e]
      rw [Lind _ _ _ _ _ (by simp [inL]), Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · simp [K0e, envS]
  · rw [E1]
    refine nonConst_of_vals (update envS (.r (j + 3)) true) envS ?_ ?_
    · simp only [K1e]
      rw [Lind _ _ _ _ _ (by simp [inL])]
      simp [update, envS, L_envS]
    · simp [K1e, envS]

end FcLadder
