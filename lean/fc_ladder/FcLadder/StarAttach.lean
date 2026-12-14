/-
  FcLadder/StarAttach.lean

  **Theorem 1 (Universal Protected Star-Attachment Theorem via Wire-Counting):**
  For EVERY finite simple graph `T0` (`1 ≤ T0.n`), EVERY vertex `p < T0.n`,
  and EVERY `r ≥ 1`, let `G_r := T0.starAttach p hp r` attach a new hub `u = T0.n`
  to `p` via edge `e_p = (p, u)` and attach `r` new leaf vertices `w_0, ..., w_{r-1}`
  to `u` via edges `e_i = (u, w_i)`. Then:
    1. `FcLB (protectedFn T0) BT → FcLB (protectedFn G_r) (BT + 3 * r + 2) ∧
                                   FcLB (restrictFn (protectedFn G_r) T0.n false) (BT + 3 * r + 1)`
    2. Matching general `FcUB` (and `MonUB`), hence:
       `B(f_{G_r^+}) = B(f_{T0^+}) + 3 * r + 2`  and
       `B(f_{G_r^+}|_{x_u = 0}) = B(f_{T0^+}) + 3 * r + 1`.
    3. `G_r.nu = T0.nu + 1`  and  `G_r.phi = T0.phi + 3 * r + 2`.

  Proved from first principles via `FcKernel.u_avoiding_wire_count` and
  `FcKernel.reachesOutAvoiding_of_dependsOn`. Zero sorry, zero extra axioms.
-/
import FcKernel.Graph
import FcLadder.AllKLadders

namespace FcLadder

open FcKernel
open Classical

/-! ### Counting Helper for `countTrue` on Nodup Lists -/

private theorem countTrue_false (n : Nat) : countTrue (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [countTrue, ih]

private theorem countTrue_beq (n a : Nat) (ha : a < n) :
    countTrue (fun k => k == a) n = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countTrue]
    by_cases ham : m = a
    · subst ham
      have h0 : ∀ t ≤ m, countTrue (fun k => k == m) t = 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          simp only [countTrue, iht (by omega)]
          have : (t == m) = false := beq_false_of_ne (by omega)
          simp [this]
      rw [h0 m (Nat.le_refl m)]; simp
    · have : (m == a) = false := beq_false_of_ne ham
      rw [ih (by omega)]; simp [this]

private theorem countTrue_or_disjoint {P Q : Nat → Bool} {n : Nat}
    (hdisj : ∀ k < n, ¬ (P k = true ∧ Q k = true)) :
    countTrue (fun k => P k || Q k) n = countTrue P n + countTrue Q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countTrue]
    rw [ih (fun k hk => hdisj k (Nat.lt_succ_of_lt hk))]
    have hm := hdisj m (Nat.lt_succ_self m)
    by_cases hP : P m = true <;> by_cases hQ : Q m = true <;> simp_all <;> omega

private theorem countTrue_contains_nodup {n : Nat} :
    ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) →
      countTrue (fun k => L.contains k) n = L.length := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact countTrue_false n
  | cons a rest ih =>
    intro hnd hlt
    rw [List.nodup_cons] at hnd
    have ha : a < n := hlt a (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x < n := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have heq : (fun k => (a :: rest).contains k) = (fun k => (k == a) || rest.contains k) := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    rw [heq, countTrue_or_disjoint]
    · rw [countTrue_beq n a ha, ih hnd.2 hrest_lt, List.length_cons]; omega
    · intro k _ ⟨hk1, hk2⟩
      simp only [beq_iff_eq] at hk1; subst hk1
      exact hnd.1 (List.contains_iff_mem.mp hk2)

/-! ### Abstract Variable Type `StarVar` and `starFn` -/

inductive StarVar where
  | base (v : Nat)
  | xu
  | ep
  | xw (i : Nat)
  | ew (i : Nat)
  deriving DecidableEq, Repr

/-- `T0^+(x_p ← x_p ∨ e_p)` on `StarVar`. -/
def baseOrEp (T0 : FinGraph) (p : Nat) (env : StarVar → Bool) : Bool :=
  protectedFn T0 (fun y => if y = p then env (.base p) || env .ep else env (.base y))

/-- Conjunction of the `r` leaf clauses `⋀_{i < r} (x_{w_i} ∨ e_i)`. -/
def leavesClause (r : Nat) (env : StarVar → Bool) : Bool :=
  (List.range r).all (fun i => env (.xw i) || env (.ew i))

/-- Hub clause `x_u ∨ e_p ∨ ⋁_{i < r} e_i`. -/
def hubClause (r : Nat) (env : StarVar → Bool) : Bool :=
  env .xu || env .ep || (List.range r).any (fun i => env (.ew i))

/-- Protected star-attachment function `f_{(T0 + u + {w_0..w_{r-1}})^+}` on `StarVar`. -/
def starFn (T0 : FinGraph) (p : Nat) (r : Nat) : BoolFn StarVar :=
  fun env => baseOrEp T0 p env && hubClause r env && leavesClause r env

/-- Standard environment: all `T0` switches `true`, all `T0` edges `false`, all `xw` `true`, rest `false`. -/
def envStar (T0 : FinGraph) : StarVar → Bool
  | .base y => decide (y < T0.n)
  | .xw _   => true
  | _       => false

private theorem baseOrEp_congr (T0 : FinGraph) (p : Nat) {e1 e2 : StarVar → Bool}
    (hbase : ∀ y, e1 (.base y) = e2 (.base y)) (hep : e1 .ep = e2 .ep) :
    baseOrEp T0 p e1 = baseOrEp T0 p e2 := by
  unfold baseOrEp; congr 1; funext y; split <;> simp [hbase, hep]

private theorem baseOrEp_update_other (T0 : FinGraph) (p : Nat) (env : StarVar → Bool)
    {v : StarVar} (hv_base : ∀ y, v ≠ .base y) (hv_ep : v ≠ .ep) (c : Bool) :
    baseOrEp T0 p (update env v c) = baseOrEp T0 p env :=
  baseOrEp_congr T0 p (fun y => update_other env (Ne.symm (hv_base y)) c)
    (update_other env (Ne.symm hv_ep) c)

private theorem baseOrEp_true_of_switches (T0 : FinGraph) (p : Nat) (env : StarVar → Bool)
    (hsw : ∀ v < T0.n, env (.base v) = true) :
    baseOrEp T0 p env = true := by
  unfold baseOrEp
  apply (protectedFn_iff T0 _).mpr
  intro v hv
  left
  by_cases hvp : v = p
  · subst hvp; simp [hsw v hv]
  · simp [hvp, hsw v hv]

private theorem baseOrEp_envStar (T0 : FinGraph) (p : Nat) :
    baseOrEp T0 p (envStar T0) = true :=
  baseOrEp_true_of_switches T0 p (envStar T0) (fun v hv => by simp [envStar, hv])

private theorem baseOrEp_flip_ep (T0 : FinGraph) {p : Nat} (hp : p < T0.n) (c : Bool) :
    baseOrEp T0 p (update (update (envStar T0) (.base p) false) .ep c) = c := by
  cases c
  · cases h : baseOrEp T0 p (update (update (envStar T0) (.base p) false) .ep false)
    · rfl
    · exfalso
      rcases (protectedFn_iff T0 _).mp h p hp with h1 | ⟨j, hj, _, h2⟩
      · simp [update] at h1
      · have hne : T0.n + j ≠ p := by omega
        simp [update, hne, envStar, show ¬ (T0.n + j < T0.n) by omega] at h2
  · unfold baseOrEp
    apply (protectedFn_iff T0 _).mpr
    intro v hv
    left
    by_cases hvp : v = p
    · subst hvp; simp [update]
    · simp [hvp, update, envStar, hv]

private theorem baseOrEp_dependsOn_ep (T0 : FinGraph) {p : Nat} (hp : p < T0.n) :
    DependsOn (baseOrEp T0 p) .ep :=
  ⟨update (envStar T0) (.base p) false, by
    rw [baseOrEp_flip_ep T0 hp false, baseOrEp_flip_ep T0 hp true]; decide⟩

private theorem baseOrEp_restrict_ep_false (T0 : FinGraph) (p : Nat) :
    restrictFn (baseOrEp T0 p) .ep false = fun env => protectedFn T0 (fun y => env (.base y)) := by
  funext env
  simp only [restrictFn, baseOrEp]
  congr 1; funext y
  by_cases hyp : y = p <;> simp [hyp, update]

private theorem baseOrEp_lb (T0 : FinGraph) {p BT : Nat} (hp : p < T0.n)
    (hT : FcLB (protectedFn T0) BT) :
    FcLB (baseOrEp T0 p) (BT + 1) := by
  have hnc : NonConst (restrictFn (baseOrEp T0 p) .ep false) := by
    rw [baseOrEp_restrict_ep_false]
    refine ⟨envStar T0, update (envStar T0) (.base p) false, ?_⟩
    have ht : protectedFn T0 (fun y => envStar T0 (.base y)) = true :=
      (protectedFn_iff T0 _).mpr (fun v hv => Or.inl (by simp [envStar, hv]))
    have hf : protectedFn T0 (fun y => update (envStar T0) (.base p) false (.base y)) = false := by
      cases h : protectedFn T0 (fun y => update (envStar T0) (.base p) false (.base y))
      · rfl
      · exfalso
        rcases (protectedFn_iff T0 _).mp h p hp with h1 | ⟨j, _, _, h2⟩
        · simp [update] at h1
        · simp [update, show T0.n + j ≠ p by omega, envStar, show ¬ (T0.n + j < T0.n) by omega] at h2
    dsimp only; rw [ht, hf]; decide
  have hlb0 : FcLB (restrictFn (baseOrEp T0 p) .ep false) BT := by
    rw [baseOrEp_restrict_ep_false]
    exact fcLB_of_mapVars (fun v => match v with | .base y => y | _ => 0) (fun _ => rfl) hT
  exact pin1_add (baseOrEp_dependsOn_ep T0 hp) hnc hlb0

private theorem leavesClause_envStar (T0 : FinGraph) (r : Nat) :
    leavesClause r (envStar T0) = true := by
  simp [leavesClause, envStar]

private theorem leavesClause_succ (r : Nat) (env : StarVar → Bool) :
    leavesClause (r + 1) env = (leavesClause r env && (env (.xw r) || env (.ew r))) := by
  simp [leavesClause, List.range_succ, List.all_append]

private theorem hubClause_succ (r : Nat) (env : StarVar → Bool) :
    hubClause (r + 1) env = (hubClause r env || env (.ew r)) := by
  simp [hubClause, List.range_succ, List.any_append, Bool.or_assoc]

/-! ### Index-Swap Symmetry on `starFn` -/

private def swapNat (a b k : Nat) : Nat :=
  if k = a then b else if k = b then a else k

private theorem swapNat_invol (a b k : Nat) : swapNat a b (swapNat a b k) = k := by
  unfold swapNat
  by_cases h1 : k = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : k = b
    · rw [h2]; simp
    · simp [h1, h2]

private theorem swapNat_lt {a b r k : Nat} (ha : a < r) (hb : b < r) (hk : k < r) :
    swapNat a b k < r := by
  unfold swapNat; split; exact hb; split; exact ha; exact hk

private def swapStarVar (a b : Nat) : StarVar → StarVar
  | .xw k => .xw (swapNat a b k)
  | .ew k => .ew (swapNat a b k)
  | v     => v

private theorem starFn_swap (T0 : FinGraph) (p r : Nat) {a b : Nat}
    (ha : a < r) (hb : b < r) (env : StarVar → Bool) :
    starFn T0 p r (fun v => env (swapStarVar a b v)) = starFn T0 p r env := by
  have hbase : baseOrEp T0 p (fun v => env (swapStarVar a b v)) = baseOrEp T0 p env :=
    baseOrEp_congr T0 p (fun _ => rfl) rfl
  have hhub : hubClause r (fun v => env (swapStarVar a b v)) = hubClause r env := by
    apply Bool.eq_iff_iff.mpr
    simp only [hubClause, swapStarVar, Bool.or_eq_true, List.any_eq_true, List.mem_range]
    constructor
    · rintro ((h | h) | ⟨k, hk, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨swapNat a b k, swapNat_lt ha hb hk, h⟩
    · rintro ((h | h) | ⟨k, hk, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨swapNat a b k, swapNat_lt ha hb hk, by rw [swapNat_invol]; exact h⟩
  have hleaves : leavesClause r (fun v => env (swapStarVar a b v)) = leavesClause r env := by
    apply Bool.eq_iff_iff.mpr
    simp only [leavesClause, swapStarVar, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    constructor
    · intro h k hk
      have := h (swapNat a b k) (swapNat_lt ha hb hk)
      rwa [swapNat_invol] at this
    · intro h k hk
      exact h (swapNat a b k) (swapNat_lt ha hb hk)
  simp only [starFn, hbase, hhub, hleaves]

/-! ### Theorem 1 Lower Bound on `starFn` via `u_avoiding_wire_count` -/

theorem starFn_lb_both (T0 : FinGraph) {p BT : Nat} (hp : p < T0.n)
    (hT : FcLB (protectedFn T0) BT) :
    ∀ r, 1 ≤ r →
      FcLB (restrictFn (starFn T0 p r) .xu false) (BT + 3 * r + 1) ∧
      FcLB (starFn T0 p r) (BT + 3 * r + 2) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    -- Once we prove `FcLB (restrictFn (starFn T0 p (r+1)) .xu false) (BT + 3*(r+1) + 1)`,
    -- `PIN_1(.xu = false)` immediately gives `FcLB (starFn T0 p (r+1)) (BT + 3*(r+1) + 2)`!
    suffices h0 : FcLB (restrictFn (starFn T0 p (r + 1)) .xu false) (BT + 3 * (r + 1) + 1) by
      refine ⟨h0, ?_⟩
      refine pin1_add (x := .xu) (a := false) ?_ ?_ h0
      · refine ⟨envStar T0, ?_⟩
        have hb : baseOrEp T0 p (update (envStar T0) .xu false) = true := by
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
        have hb2 : baseOrEp T0 p (update (envStar T0) .xu true) = true := by
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
        have hf : starFn T0 p (r + 1) (update (envStar T0) .xu false) = false := by
          simp [starFn, hb, hubClause, update, envStar]
        have ht : starFn T0 p (r + 1) (update (envStar T0) .xu true) = true := by
          simp [starFn, hb2, hubClause, leavesClause, update, envStar]
        rw [hf, ht]; decide
      · refine ⟨envStar T0, update (envStar T0) .ep true, ?_⟩
        have hb1 : baseOrEp T0 p (update (envStar T0) .xu false) = true := by
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
        have hb2 : baseOrEp T0 p (update (update (envStar T0) .ep true) .xu false) = true := by
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
          exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
        have hf : restrictFn (starFn T0 p (r + 1)) .xu false (envStar T0) = false := by
          simp [restrictFn, starFn, hb1, hubClause, update, envStar]
        have ht : restrictFn (starFn T0 p (r + 1)) .xu false (update (envStar T0) .ep true) = true := by
          simp [restrictFn, starFn, hb2, hubClause, leavesClause, update, envStar]
        rw [hf, ht]; decide
    cases r with
    | zero =>
      -- **Base case `r = 1`:** `SPLIT_2(.xw 0)` on `F1 = (x0 ∨ e0) ∧ (ep ∨ e0) ∧ baseOrEp`
      let F1 : BoolFn StarVar := fun env =>
        baseOrEp T0 p env && (env .ep || env (.ew 0)) && (env (.xw 0) || env (.ew 0))
      have hF1_eq : restrictFn (starFn T0 p 1) .xu false = F1 := by
        funext env
        simp only [restrictFn, starFn, F1]
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
        simp [hubClause, leavesClause, update]
      rw [hF1_eq]
      have hBaseLB : FcLB (baseOrEp T0 p) (BT + 1) := baseOrEp_lb T0 hp hT
      have hF1_x0 : restrictFn F1 (.xw 0) false = fun env => baseOrEp T0 p env && env (.ew 0) := by
        funext env; simp only [restrictFn, F1]
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
        simp only [update, ite_true, reduceCtorEq, ite_false]
        cases baseOrEp T0 p env <;> cases env .ep <;> cases env (.ew 0) <;> rfl
      have hF1_x1 : restrictFn F1 (.xw 0) true = fun env => baseOrEp T0 p env && (env .ep || env (.ew 0)) := by
        funext env; simp only [restrictFn, F1]
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
        simp [update]
      have hlb_x0 : FcLB (restrictFn F1 (.xw 0) false) (BT + 2) := by
        rw [hF1_x0]
        have hres : restrictFn (fun env => baseOrEp T0 p env && env (.ew 0)) (.ew 0) true = baseOrEp T0 p := by
          funext env; simp only [restrictFn]
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]; simp [update]
        refine pin1_add (x := .ew 0) (a := true) ?_ ?_ (by rw [hres]; exact hBaseLB)
        · refine ⟨envStar T0, ?_⟩
          dsimp only
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide),
              baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
          simp [update]
        · rw [hres]
          refine ⟨update (update (envStar T0) (.base p) false) .ep false,
                  update (update (envStar T0) (.base p) false) .ep true, ?_⟩
          rw [baseOrEp_flip_ep T0 hp false, baseOrEp_flip_ep T0 hp true]; decide
      have hlb_x1 : FcLB (restrictFn F1 (.xw 0) true) (BT + 2) := by
        rw [hF1_x1]
        let G1 : BoolFn StarVar := fun env => protectedFn T0 (fun y => env (.base y)) && env (.ew 0)
        have hres1 : restrictFn (fun env => baseOrEp T0 p env && (env .ep || env (.ew 0))) .ep false = G1 := by
          funext env; simp only [restrictFn, G1]
          have := congrFun (baseOrEp_restrict_ep_false T0 p) env
          simp only [restrictFn] at this; rw [this]; simp [update]
        have hres2 : restrictFn G1 (.ew 0) true = fun env => protectedFn T0 (fun y => env (.base y)) := by
          funext env; simp only [restrictFn, G1, update, reduceCtorEq, ite_false, ite_true, Bool.and_true]
        have hnc_base : NonConst (fun env : StarVar → Bool => protectedFn T0 (fun y => env (.base y))) := by
          refine ⟨envStar T0, update (envStar T0) (.base p) false, ?_⟩
          have ht : protectedFn T0 (fun y => envStar T0 (.base y)) = true :=
            (protectedFn_iff T0 _).mpr (fun v hv => Or.inl (by simp [envStar, hv]))
          have hf : protectedFn T0 (fun y => update (envStar T0) (.base p) false (.base y)) = false := by
            cases h : protectedFn T0 (fun y => update (envStar T0) (.base p) false (.base y))
            · rfl
            · exfalso
              rcases (protectedFn_iff T0 _).mp h p hp with h1 | ⟨j, _, _, h2⟩
              · simp [update] at h1
              · simp [update, show T0.n + j ≠ p by omega, envStar, show ¬ (T0.n + j < T0.n) by omega] at h2
          dsimp only; rw [ht, hf]; decide
        have hlb_G1 : FcLB G1 (BT + 1) := by
          refine pin1_add (x := .ew 0) (a := true) ?_ (by rw [hres2]; exact hnc_base)
            (by rw [hres2]; exact fcLB_of_mapVars (fun v => match v with | .base y => y | _ => 0) (fun _ => rfl) hT)
          refine ⟨envStar T0, ?_⟩
          have ht : protectedFn T0 (fun y => envStar T0 (.base y)) = true :=
            (protectedFn_iff T0 _).mpr (fun v hv => Or.inl (by simp [envStar, hv]))
          simp [G1, update, ht]
        refine pin1_add (x := .ep) (a := false) ?_ ?_ (by rw [hres1]; exact hlb_G1)
        · refine ⟨envStar T0, ?_⟩
          dsimp only
          have h1 : baseOrEp T0 p (update (envStar T0) .ep false) = true :=
            baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have h2 : baseOrEp T0 p (update (envStar T0) .ep true) = true :=
            baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          rw [h1, h2]; simp [update, envStar]
        · rw [hres1]
          refine ⟨envStar T0, update (envStar T0) (.ew 0) true, ?_⟩
          have ht : protectedFn T0 (fun y => envStar T0 (.base y)) = true :=
            (protectedFn_iff T0 _).mpr (fun v hv => Or.inl (by simp [envStar, hv]))
          simp only [G1, update, reduceCtorEq, ite_false, ite_true]
          rw [ht]; simp [envStar]
      have hsplit := split2_add (f := F1) (x := .xw 0) ?_ ?_ ?_ hlb_x0 hlb_x1
      · simpa using hsplit
      · refine ⟨update (envStar T0) .ep true, ?_⟩
        simp only [F1]
        have ht : ∀ c, baseOrEp T0 p (update (update (envStar T0) .ep true) (.xw 0) c) = true := fun c =>
          baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
        rw [ht false, ht true]; simp [update, envStar]
      · rw [hF1_x0]
        refine ⟨envStar T0, update (envStar T0) (.ew 0) true, ?_⟩
        dsimp only
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
        simp [update, envStar]
      · rw [hF1_x1]
        refine ⟨envStar T0, update (envStar T0) (.ew 0) true, ?_⟩
        dsimp only
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide), baseOrEp_envStar]
        simp [update, envStar]
    | succ m =>
      -- **Inductive step (`r = m + 1 ≥ 1`, `R := m + 2 ≥ 2`):**
      let r1 := m + 1
      let R := m + 2
      rcases ih (by omega : 1 ≤ r1) with ⟨hIH0, hIH⟩
      let B0 := BT + 3 * r1 + 2
      let FR : BoolFn StarVar := restrictFn (starFn T0 p R) .xu false
      change FcLB FR (BT + 3 * R + 1)
      have htarget : BT + 3 * R + 1 = B0 + 2 := by omega
      rw [htarget]
      apply Classical.byContradiction
      intro hnot
      rcases exists_min_circuit hnot with ⟨C1, hmin, hsz_lt⟩
      -- Helper: evaluating `FR` at an environment where `baseOrEp` is `true`
      have hFR_def : ∀ env, FR env =
          (baseOrEp T0 p env && (env .ep || (List.range R).any (fun i => env (.ew i))) &&
           leavesClause R env) := by
        intro env
        simp only [FR, restrictFn, starFn]
        rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
        have hhub : hubClause R (update env .xu false) = (env .ep || (List.range R).any (fun i => env (.ew i))) := by
          simp [hubClause, update]
        have hlv : leavesClause R (update env .xu false) = leavesClause R env := by
          simp [leavesClause, update]
        rw [hhub, hlv]
      -- Helper: symmetry of `FR` under swapping leaf indices `a, b < R`
      have hFR_swap : ∀ (a b : Nat), a < R → b < R → ∀ env,
          FR (fun v => env (swapStarVar a b v)) = FR env := by
        intro a b ha hb env
        simp only [FR, restrictFn]
        have heq : update (fun v => env (swapStarVar a b v)) .xu false =
                   fun v => update env .xu false (swapStarVar a b v) := by
          funext v; cases v <;> simp [swapStarVar, update]
        rw [heq]
        exact starFn_swap T0 p R ha hb (update env .xu false)
      -- Step 1a: For every `i < R`, `FcLB (restrictFn FR (.xw i) true) B0` and `NonConst`
      have hlb_xi1 : ∀ i < R, FcLB (restrictFn FR (.xw i) true) B0 := by
        intro i hi
        -- First reduce to `i = r1` via `swapStarVar i r1`, then map `.ew r1 -> .xu`!
        let φ : StarVar → StarVar := fun v =>
          let w := swapStarVar i r1 v
          if w = .ew r1 then .xu else w
        refine fcLB_of_mapVars φ ?_ hIH
        intro env
        simp only [restrictFn]
        have hupd : update (fun x => env (φ x)) (.xw i) true =
                    fun x => update (fun y => env (if y = .ew r1 then .xu else y)) (.xw r1) true (swapStarVar i r1 x) := by
          funext x
          cases x with
          | base y => simp [φ, swapStarVar, update]
          | xu => simp [φ, swapStarVar, update]
          | ep => simp [φ, swapStarVar, update]
          | ew k => simp [φ, swapStarVar, update]
          | xw k =>
            by_cases hki : k = i
            · subst hki; simp [swapStarVar, swapNat, update]
            · have hne : swapNat i r1 k ≠ r1 := by
                unfold swapNat; by_cases h2 : k = r1 <;> simp [hki, h2] <;> omega
              simp [φ, swapStarVar, update, hki, hne]
        rw [hupd, hFR_swap i r1 hi (by omega), hFR_def]
        have hbase : baseOrEp T0 p (update (fun y => env (if y = .ew r1 then .xu else y)) (.xw r1) true) = baseOrEp T0 p env := by
          rw [baseOrEp_update_other T0 p _ (by simp) (by simp)]
          exact baseOrEp_congr T0 p (fun _ => rfl) rfl
        rw [hbase]
        have hhub : ((update (fun y => env (if y = .ew r1 then .xu else y)) (.xw r1) true) .ep ||
            (List.range R).any (fun k => update (fun y => env (if y = .ew r1 then .xu else y)) (.xw r1) true (.ew k))) =
            hubClause r1 env := by
          have : R = r1 + 1 := rfl
          rw [this, List.range_succ, List.any_append]
          simp only [List.any_cons, List.any_nil, Bool.or_false, update, reduceCtorEq, ite_false, ite_true, hubClause]
          have hany : (List.range r1).any (fun k => env (if StarVar.ew k = .ew r1 then .xu else .ew k)) =
                      (List.range r1).any (fun k => env (.ew k)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, List.mem_range]
            constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
            · simp [show k ≠ r1 by omega] at h; exact h
            · simp [show k ≠ r1 by omega]; exact h
          rw [hany]
          cases env .xu <;> cases env .ep <;> cases (List.range r1).any (fun k => env (.ew k)) <;> rfl
        have hlv : leavesClause R (update (fun y => env (if y = .ew r1 then .xu else y)) (.xw r1) true) =
            leavesClause r1 env := by
          have : R = r1 + 1 := rfl
          rw [this, leavesClause_succ]
          simp only [update, ite_true, Bool.true_or, Bool.and_true]
          apply Bool.eq_iff_iff.mpr
          simp only [leavesClause, List.all_eq_true, List.mem_range, Bool.or_eq_true]
          constructor <;> intro h k hk
          · have := h k hk; simp [update, show k ≠ r1 by omega] at this; exact this
          · simp [update, show k ≠ r1 by omega]; exact h k hk
        rw [hhub, hlv]; rfl
      -- Step 1b: For every `i < R`, `FcLB (restrictFn FR (.ew i) false) B0`
      have hlb_ei0 : ∀ i < R, FcLB (restrictFn FR (.ew i) false) B0 := by
        intro i hi
        have hsub : FcLB (restrictFn (restrictFn FR (.ew i) false) (.xw i) true) (BT + 3 * r1 + 1) := by
          refine fcLB_of_mapVars (swapStarVar i r1) ?_ hIH0
          intro env
          simp only [restrictFn]
          have hupd : update (update (fun x => env (swapStarVar i r1 x)) (.xw i) true) (.ew i) false =
                      fun x => update (update env (.xw r1) true) (.ew r1) false (swapStarVar i r1 x) := by
            funext x
            cases x with
            | base _ => simp [swapStarVar, update]
            | xu => simp [swapStarVar, update]
            | ep => simp [swapStarVar, update]
            | xw k =>
              by_cases hki : k = i
              · subst hki; simp [swapStarVar, swapNat, update]
              · have hne : swapNat i r1 k ≠ r1 := by unfold swapNat; by_cases h2 : k = r1 <;> simp [hki, h2] <;> omega
                simp [swapStarVar, update, hki, hne]
            | ew k =>
              by_cases hki : k = i
              · subst hki; simp [swapStarVar, swapNat, update]
              · have hne : swapNat i r1 k ≠ r1 := by unfold swapNat; by_cases h2 : k = r1 <;> simp [hki, h2] <;> omega
                simp [swapStarVar, update, hki, hne]
          rw [hupd, hFR_swap i r1 hi (by omega), hFR_def]
          have hbase : baseOrEp T0 p (update (update env (.xw r1) true) (.ew r1) false) = baseOrEp T0 p env := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp)]
          have hhub : ((update (update env (.xw r1) true) (.ew r1) false) .ep ||
              (List.range R).any (fun k => (update (update env (.xw r1) true) (.ew r1) false) (.ew k))) =
              hubClause r1 (update env .xu false) := by
            have : R = r1 + 1 := rfl
            rw [this, List.range_succ, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false, update, ite_true, reduceCtorEq, ite_false, hubClause, Bool.false_or]
            congr 1
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
            constructor <;> rintro ⟨k, hk, h⟩ <;> refine ⟨k, hk, ?_⟩
            · simp [show k ≠ r1 by omega] at h; exact h
            · simp [show k ≠ r1 by omega]; exact h
          have hlv : leavesClause R (update (update env (.xw r1) true) (.ew r1) false) =
              leavesClause r1 (update env .xu false) := by
            have : R = r1 + 1 := rfl
            rw [this, leavesClause_succ]
            simp only [update, ite_true, reduceCtorEq, ite_false, Bool.true_or, Bool.and_true]
            apply Bool.eq_iff_iff.mpr; simp only [leavesClause, List.all_eq_true, List.mem_range, Bool.or_eq_true]
            constructor <;> intro h k hk
            · have := h k hk; simp [update, show k ≠ r1 by omega] at this; exact this
            · simp [update, show k ≠ r1 by omega]; exact h k hk
          rw [hbase, hhub, hlv]
          simp only [starFn]
          rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
        have hdep_xi : DependsOn (restrictFn FR (.ew i) false) (.xw i) := by
          refine ⟨update (envStar T0) .ep true, ?_⟩
          simp only [restrictFn, hFR_def]
          have hb : ∀ c, baseOrEp T0 p (update (update (update (envStar T0) .ep true) (.xw i) c) (.ew i) false) = true := by
            intro c
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp)]
            exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have hf : leavesClause R (update (update (update (envStar T0) .ep true) (.xw i) false) (.ew i) false) = false := by
            cases hc : leavesClause R (update (update (update (envStar T0) .ep true) (.xw i) false) (.ew i) false)
            · rfl
            · exfalso
              simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
              have := hc i hi; simp [update] at this
          have ht : leavesClause R (update (update (update (envStar T0) .ep true) (.xw i) true) (.ew i) false) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _; by_cases hki : k = i <;> simp [update, envStar, hki]
          rw [hb false, hb true, hf, ht]; simp [update]
        have hnc_xi : NonConst (restrictFn (restrictFn FR (.ew i) false) (.xw i) true) := by
          refine ⟨envStar T0, update (envStar T0) .ep true, ?_⟩
          simp only [restrictFn, hFR_def]
          have hb1 : baseOrEp T0 p (update (update (envStar T0) (.xw i) true) (.ew i) false) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hb2 : baseOrEp T0 p (update (update (update (envStar T0) .ep true) (.xw i) true) (.ew i) false) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp)]
            exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have hf : (List.range R).any (fun k => update (update (envStar T0) (.xw i) true) (.ew i) false (.ew k)) = false := by
            cases hc : (List.range R).any (fun k => update (update (envStar T0) (.xw i) true) (.ew i) false (.ew k))
            · rfl
            · exfalso; simp only [List.any_eq_true, List.mem_range] at hc
              rcases hc with ⟨k, _, hk⟩; by_cases hki : k = i <;> simp [update, envStar, hki] at hk
          have ht : leavesClause R (update (update (update (envStar T0) .ep true) (.xw i) true) (.ew i) false) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _; by_cases hki : k = i <;> simp [update, envStar, hki]
          rw [hb1, hb2, hf, ht]; simp [update, envStar]
        have := pin1_add hdep_xi hnc_xi hsub
        simpa [B0] using this
      -- Step 1c: Extract `g i` and `h i` for every `i < R` via `fanout1_of_restrict_lb`!
      have hG_ex : ∀ i < R, ∃ g < C1.size,
          fanout C1 (.var (.xw i)) = 1 ∧ C1.out.wire ≠ .var (.xw i) ∧
          (C1.gate g).usesWire (.var (.xw i)) ∧ (C1.gate g).ctrlOfWire (.var (.xw i)) = false := by
        intro i hi
        refine fanout1_of_restrict_lb hmin hsz_lt (a := false) ?_ ?_ (by simpa using hlb_xi1 i hi)
        · refine ⟨update (envStar T0) .ep true, ?_⟩
          simp only [hFR_def]
          have hb : ∀ c, baseOrEp T0 p (update (update (envStar T0) .ep true) (.xw i) c) = true := fun c => by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp)]
            exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have hf : leavesClause R (update (update (envStar T0) .ep true) (.xw i) false) = false := by
            cases hc : leavesClause R (update (update (envStar T0) .ep true) (.xw i) false)
            · rfl
            · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
              have := hc i hi; simp [update, envStar] at this
          have ht : leavesClause R (update (update (envStar T0) .ep true) (.xw i) true) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _; by_cases hki : k = i <;> simp [update, envStar, hki]
          rw [hb false, hb true, hf, ht]; simp [update]
        · refine ⟨envStar T0, update (envStar T0) .ep true, ?_⟩
          simp only [restrictFn, Bool.not_false, hFR_def]
          have hb1 : baseOrEp T0 p (update (envStar T0) (.xw i) true) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hb2 : baseOrEp T0 p (update (update (envStar T0) .ep true) (.xw i) true) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp)]
            exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have hf : (List.range R).any (fun k => update (envStar T0) (.xw i) true (.ew k)) = false := by
            simp [update, envStar]
          have ht : leavesClause R (update (update (envStar T0) .ep true) (.xw i) true) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _; by_cases hki : k = i <;> simp [update, envStar, hki]
          rw [hb1, hb2, hf, ht]; simp [update, envStar]
      have hH_ex : ∀ i < R, ∃ h < C1.size,
          fanout C1 (.var (.ew i)) = 1 ∧ C1.out.wire ≠ .var (.ew i) ∧
          (C1.gate h).usesWire (.var (.ew i)) ∧ (C1.gate h).ctrlOfWire (.var (.ew i)) = true := by
        intro i hi
        refine fanout1_of_restrict_lb hmin hsz_lt (a := true) ?_ ?_ (by simpa using hlb_ei0 i hi)
        · refine ⟨envStar T0, ?_⟩
          simp only [hFR_def]
          have hb : ∀ c, baseOrEp T0 p (update (envStar T0) (.ew i) c) = true := fun c => by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hf : (List.range R).any (fun k => update (envStar T0) (.ew i) false (.ew k)) = false := by
            cases hc : (List.range R).any (fun k => update (envStar T0) (.ew i) false (.ew k))
            · rfl
            · exfalso; simp only [List.any_eq_true, List.mem_range] at hc
              rcases hc with ⟨k, _, hk⟩; by_cases hki : k = i <;> simp [update, envStar, hki] at hk
          have ht1 : (List.range R).any (fun k => update (envStar T0) (.ew i) true (.ew k)) = true := by
            simp only [List.any_eq_true, List.mem_range]
            exact ⟨i, hi, by simp [update]⟩
          have ht2 : leavesClause R (update (envStar T0) (.ew i) true) = true := by
            simp [leavesClause, update, envStar]
          rw [hb false, hb true, hf, ht1, ht2]; simp [update, envStar]
        · refine ⟨envStar T0, update (envStar T0) .ep true, ?_⟩
          simp only [restrictFn, Bool.not_true, hFR_def]
          have hb1 : baseOrEp T0 p (update (envStar T0) (.ew i) false) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hb2 : baseOrEp T0 p (update (update (envStar T0) .ep true) (.ew i) false) = true := by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp)]
            exact baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [update, envStar, hv])
          have hf : (List.range R).any (fun k => update (envStar T0) (.ew i) false (.ew k)) = false := by
            cases hc : (List.range R).any (fun k => update (envStar T0) (.ew i) false (.ew k))
            · rfl
            · exfalso; simp only [List.any_eq_true, List.mem_range] at hc
              rcases hc with ⟨k, _, hk⟩; by_cases hki : k = i <;> simp [update, envStar, hki] at hk
          have ht : leavesClause R (update (update (envStar T0) .ep true) (.ew i) false) = true := by
            simp [leavesClause, update, envStar]
          rw [hb1, hb2, hf, ht]; simp [update, envStar]
      let g : Nat → Nat := fun i => if hi : i < R then Classical.choose (hG_ex i hi) else 0
      let h : Nat → Nat := fun i => if hi : i < R then Classical.choose (hH_ex i hi) else 0
      have hg_spec : ∀ i (hi : i < R),
          g i < C1.size ∧ fanout C1 (.var (.xw i)) = 1 ∧ C1.out.wire ≠ .var (.xw i) ∧
          (C1.gate (g i)).usesWire (.var (.xw i)) ∧ (C1.gate (g i)).ctrlOfWire (.var (.xw i)) = false := by
        intro i hi; simp only [g, hi, dite_true]; exact Classical.choose_spec (hG_ex i hi)
      have hh_spec : ∀ i (hi : i < R),
          h i < C1.size ∧ fanout C1 (.var (.ew i)) = 1 ∧ C1.out.wire ≠ .var (.ew i) ∧
          (C1.gate (h i)).usesWire (.var (.ew i)) ∧ (C1.gate (h i)).ctrlOfWire (.var (.ew i)) = true := by
        intro i hi; simp only [h, hi, dite_true]; exact Classical.choose_spec (hH_ex i hi)
      -- Step 1d: All `2R` gates `{g i, h i}` are pairwise distinct via `f1_pair_gates_ne`!
      have hg_inj : ∀ i j, i < R → j < R → i ≠ j → g i ≠ g j := by
        intro i j hi hj hij
        have si := hg_spec i hi; have sj := hg_spec j hj
        refine f1_pair_gates_ne hmin hsz_lt (by simp [hij]) si.1 sj.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2
          sj.2.1 sj.2.2.1 sj.2.2.2.1 sj.2.2.2.2 (Or.inl (Or.inl ?_))
        -- `DependsOn (restrictFn FR (.xw i) false) (.xw j)` at `update (envStar T0) (.ew i) true`
        refine ⟨update (envStar T0) (.ew i) true, ?_⟩
        simp only [restrictFn, hFR_def]
        have hb : ∀ c, baseOrEp T0 p (update (update (update (envStar T0) (.ew i) true) (.xw j) c) (.xw i) false) = true := fun c => by
          rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
              baseOrEp_update_other T0 p _ (by simp) (by simp),
              baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
        have hhub : ∀ c, (List.range R).any (fun k => update (update (update (envStar T0) (.ew i) true) (.xw j) c) (.xw i) false (.ew k)) = true := fun c => by
          simp only [List.any_eq_true, List.mem_range]; exact ⟨i, hi, by simp [update]⟩
        have hf : leavesClause R (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.xw i) false) = false := by
          cases hc : leavesClause R (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.xw i) false)
          · rfl
          · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
            have := hc j hj; simp [update, envStar, Ne.symm hij] at this
        have ht : leavesClause R (update (update (update (envStar T0) (.ew i) true) (.xw j) true) (.xw i) false) = true := by
          simp only [leavesClause, List.all_eq_true, List.mem_range]
          intro k _
          by_cases hki : k = i
          · subst hki; simp [update]
          · by_cases hkj : k = j <;> simp [update, envStar, hki, hkj]
        rw [hb false, hb true, hhub false, hhub true, hf, ht]; simp
      have hh_inj : ∀ i j, i < R → j < R → i ≠ j → h i ≠ h j := by
        intro i j hi hj hij
        have si := hh_spec i hi; have sj := hh_spec j hj
        refine f1_pair_gates_ne hmin hsz_lt (by simp [hij]) si.1 sj.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2
          sj.2.1 sj.2.2.1 sj.2.2.2.1 sj.2.2.2.2 (Or.inl (Or.inl ?_))
        -- `DependsOn (restrictFn FR (.ew i) true) (.ew j)` at `update (envStar T0) (.xw j) false`
        refine ⟨update (envStar T0) (.xw j) false, ?_⟩
        simp only [restrictFn, hFR_def]
        have hb : ∀ c, baseOrEp T0 p (update (update (update (envStar T0) (.xw j) false) (.ew j) c) (.ew i) true) = true := fun c => by
          rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
              baseOrEp_update_other T0 p _ (by simp) (by simp),
              baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
        have hhub : ∀ c, (List.range R).any (fun k => update (update (update (envStar T0) (.xw j) false) (.ew j) c) (.ew i) true (.ew k)) = true := fun c => by
          simp only [List.any_eq_true, List.mem_range]; exact ⟨i, hi, by simp [update]⟩
        have hf : leavesClause R (update (update (update (envStar T0) (.xw j) false) (.ew j) false) (.ew i) true) = false := by
          cases hc : leavesClause R (update (update (update (envStar T0) (.xw j) false) (.ew j) false) (.ew i) true)
          · rfl
          · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
            have := hc j hj; simp [update, Ne.symm hij] at this
        have ht : leavesClause R (update (update (update (envStar T0) (.xw j) false) (.ew j) true) (.ew i) true) = true := by
          simp only [leavesClause, List.all_eq_true, List.mem_range]
          intro k _
          by_cases hkj : k = j
          · subst hkj; simp [update, Ne.symm hij]
          · simp [update, envStar, hkj]
        rw [hb false, hb true, hhub false, hhub true, hf, ht]; simp
      have hgh_ne : ∀ i j, i < R → j < R → g i ≠ h j := by
        intro i j hi hj
        have si := hg_spec i hi; have sj := hh_spec j hj
        refine f1_pair_gates_ne hmin hsz_lt (by simp) si.1 sj.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2
          sj.2.1 sj.2.2.1 sj.2.2.2.1 sj.2.2.2.2 (Or.inl (Or.inl ?_))
        by_cases hij : i = j
        · subst hij
          -- `DependsOn (restrictFn FR (.xw i) false) (.ew i)` at `envStar T0`
          refine ⟨envStar T0, ?_⟩
          simp only [restrictFn, hFR_def]
          have hb : ∀ c, baseOrEp T0 p (update (update (envStar T0) (.ew i) c) (.xw i) false) = true := fun c => by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hf : leavesClause R (update (update (envStar T0) (.ew i) false) (.xw i) false) = false := by
            cases hc : leavesClause R (update (update (envStar T0) (.ew i) false) (.xw i) false)
            · rfl
            · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
              have := hc i hi; simp [update] at this
          have hhub1 : (List.range R).any (fun k => update (update (envStar T0) (.ew i) true) (.xw i) false (.ew k)) = true := by
            simp only [List.any_eq_true, List.mem_range]; exact ⟨i, hi, by simp [update]⟩
          have ht : leavesClause R (update (update (envStar T0) (.ew i) true) (.xw i) false) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _; by_cases hki : k = i <;> simp [update, envStar, hki]
          rw [hb false, hb true, hf, hhub1, ht]; simp
        · -- `i ≠ j`: `DependsOn (restrictFn FR (.xw i) false) (.ew j)` at `update (update (envStar T0) (.ew i) true) (.xw j) false`
          refine ⟨update (update (envStar T0) (.ew i) true) (.xw j) false, ?_⟩
          simp only [restrictFn, hFR_def]
          have hb : ∀ c, baseOrEp T0 p (update (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.ew j) c) (.xw i) false) = true := fun c => by
            rw [baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp),
                baseOrEp_update_other T0 p _ (by simp) (by simp), baseOrEp_envStar]
          have hhub : ∀ c, (List.range R).any (fun k => update (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.ew j) c) (.xw i) false (.ew k)) = true := fun c => by
            simp only [List.any_eq_true, List.mem_range]; exact ⟨i, hi, by simp [update, hij]⟩
          have hf : leavesClause R (update (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.ew j) false) (.xw i) false) = false := by
            cases hc : leavesClause R (update (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.ew j) false) (.xw i) false)
            · rfl
            · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
              have := hc j hj; simp [update, Ne.symm hij] at this
          have ht : leavesClause R (update (update (update (update (envStar T0) (.ew i) true) (.xw j) false) (.ew j) true) (.xw i) false) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k _
            by_cases hki : k = i
            · subst hki; simp [update, hij]
            · by_cases hkj : k = j <;> simp [update, envStar, hki, hkj]
          rw [hb false, hb true, hhub false, hhub true, hf, ht]; simp
      -- Build lists `LG, LH, LU` and prove `Nodup` + `countTrue` exact counts!
      let LG : List Nat := (List.range R).map g
      let LH : List Nat := (List.range R).map h
      let LU : List Nat := LG ++ LH
      have hmap_nd : ∀ (f : Nat → Nat), (∀ i j, i < R → j < R → i ≠ j → f i ≠ f j) →
          ((List.range R).map f).Nodup := by
        intro f hinj
        have haux : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < R) → (xs.map f).Nodup := by
          intro xs; induction xs with
          | nil => intro _ _; exact List.nodup_nil
          | cons a rest ihr =>
            intro hnd hlt; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihr hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
            intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
            have hab : a ≠ b := fun e => hnd.1 (e ▸ hb)
            exact hinj b a (hlt b (List.mem_cons_of_mem _ hb)) (hlt a (List.mem_cons_self ..)) (Ne.symm hab) hfab
        exact haux (List.range R) List.nodup_range (fun _ hx => List.mem_range.mp hx)
      have hLG_nd : LG.Nodup := hmap_nd g hg_inj
      have hLH_nd : LH.Nodup := hmap_nd h hh_inj
      have hLU_nd : LU.Nodup := by
        rw [List.nodup_append]
        refine ⟨hLG_nd, hLH_nd, fun a ha b hb hab => ?_⟩
        subst hab
        rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hb with ⟨j, hj, hjeq⟩
        exact hgh_ne i j (List.mem_range.mp hi) (List.mem_range.mp hj) hjeq.symm
      let U : Nat → Bool := fun k => LU.contains k
      let H : Nat → Bool := fun k => LH.contains k
      have hcntU : countTrue U C1.size = 2 * R := by
        have h1 : countTrue U C1.size = LU.length :=
          countTrue_contains_nodup (n := C1.size) LU hLU_nd (fun x hx => by
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hg_spec i (List.mem_range.mp hi)).1
            · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1)
        simp only [LU, LG, LH, List.length_append, List.length_map, List.length_range] at h1
        omega
      have hcntH : countTrue H C1.size = R := by
        have := countTrue_contains_nodup (n := C1.size) LH hLH_nd (fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact (hh_spec i (List.mem_range.mp hi)).1)
        simp only [LH, List.length_map, List.length_range] at this
        exact this
      -- Step 2: For every `i < R`, `ReachesOutAvoiding C1 U (h i)`!
      have hH_path : ∀ u < C1.size, H u = true → ReachesOutAvoiding C1 U u := by
        intro u hu hHu
        have hu_mem : u ∈ LH := List.contains_iff_mem.mp hHu
        rcases List.mem_map.mp hu_mem with ⟨i, hi_mem, rfl⟩
        have hi : i < R := List.mem_range.mp hi_mem
        have si := hh_spec i hi
        let τ : StarVar → Option Bool := fun v =>
          match v with
          | .xw k => if k < R then some false else none
          | .ew k => if k < R ∧ k ≠ i then some true else none
          | _     => none
        refine reachesOutAvoiding_of_dependsOn hmin.1 hmin.2.1 U τ (x := .ew i)
          (by simp [τ]) si.1
          (fun j hj huj => unique_consumer_of_fanout_le_one (by omega) hj si.1 huj si.2.2.2.1)
          si.2.2.1 ?_ ?_
        · intro k _ hUk hkne
          have hk_mem : k ∈ LU := List.contains_iff_mem.mp hUk
          rw [List.mem_append] at hk_mem
          rcases hk_mem with hkG | hkH
          · rcases List.mem_map.mp hkG with ⟨l, hl_mem, rfl⟩
            have hl : l < R := List.mem_range.mp hl_mem
            have sl := hg_spec l hl
            exact constUnder_of_ctrl_var hmin.1 τ sl.1 sl.2.2.2.1 (by simp [τ, hl, sl.2.2.2.2])
          · rcases List.mem_map.mp hkH with ⟨l, hl_mem, rfl⟩
            have hl : l < R := List.mem_range.mp hl_mem
            have hli : l ≠ i := fun e => hkne (by rw [e])
            have sl := hh_spec l hl
            exact constUnder_of_ctrl_var hmin.1 τ sl.1 sl.2.2.2.1 (by simp [τ, hl, hli, sl.2.2.2.2])
        · -- `DependsOn (restrictPartial FR τ) (.ew i)` at `envStar T0`
          refine ⟨envStar T0, ?_⟩
          simp only [restrictPartial, hFR_def]
          have hb : ∀ c, baseOrEp T0 p (applyPartial τ (update (envStar T0) (.ew i) c)) = true := fun c =>
            baseOrEp_true_of_switches T0 p _ (fun v hv => by simp [applyPartial, τ, update, envStar, hv])
          let j0 : Nat := if i = 0 then 1 else 0
          have hj0_lt : j0 < R := by unfold j0; split <;> omega
          have hj0_ne : j0 ≠ i := by unfold j0; split <;> omega
          have hhub : ∀ c, (List.range R).any (fun k => applyPartial τ (update (envStar T0) (.ew i) c) (.ew k)) = true := fun c => by
            simp only [List.any_eq_true, List.mem_range]
            exact ⟨j0, hj0_lt, by simp [applyPartial, τ, hj0_lt, hj0_ne]⟩
          have hf : leavesClause R (applyPartial τ (update (envStar T0) (.ew i) false)) = false := by
            cases hc : leavesClause R (applyPartial τ (update (envStar T0) (.ew i) false))
            · rfl
            · exfalso; simp only [leavesClause, List.all_eq_true, List.mem_range] at hc
              have := hc i hi; simp [applyPartial, τ, hi, update] at this
          have ht : leavesClause R (applyPartial τ (update (envStar T0) (.ew i) true)) = true := by
            simp only [leavesClause, List.all_eq_true, List.mem_range]
            intro k hk
            by_cases hki : k = i
            · subst hki; simp [applyPartial, τ, update]
            · simp [applyPartial, τ, hk, hki]
          rw [hb false, hb true, hhub false, hhub true, hf, ht]; simp
      -- Step 3: Apply `u_avoiding_wire_count` + `deadUnder_lb` under `σ`!
      let σ : StarVar → Option Bool := fun v =>
        match v with
        | .xw k => if k < R then some false else none
        | .ew k => if k < R then some true else none
        | _     => none
      have hFR_σ : restrictPartial FR σ = baseOrEp T0 p := by
        funext env
        simp only [restrictPartial, hFR_def]
        have hb : baseOrEp T0 p (applyPartial σ env) = baseOrEp T0 p env :=
          baseOrEp_congr T0 p (fun _ => by simp [applyPartial, σ]) (by simp [applyPartial, σ])
        have hhub : (List.range R).any (fun k => applyPartial σ env (.ew k)) = true := by
          simp only [List.any_eq_true, List.mem_range]
          exact ⟨0, by omega, by simp [applyPartial, σ, show 0 < R by omega]⟩
        have hlv : leavesClause R (applyPartial σ env) = true := by
          simp only [leavesClause, List.all_eq_true, List.mem_range]
          intro k hk; simp [applyPartial, σ, hk]
        rw [hb, hhub, hlv]; simp
      have hnc_σ : NonConst (restrictPartial FR σ) := by
        rw [hFR_σ]
        refine ⟨update (update (envStar T0) (.base p) false) .ep false,
                update (update (envStar T0) (.base p) false) .ep true, ?_⟩
        rw [baseOrEp_flip_ep T0 hp false, baseOrEp_flip_ep T0 hp true]; decide
      have hU_const : ∀ u < C1.size, U u = true → constUnder C1 σ u = true := by
        intro u _ hUu
        have hu_mem : u ∈ LU := List.contains_iff_mem.mp hUu
        rw [List.mem_append] at hu_mem
        rcases hu_mem with huG | huH
        · rcases List.mem_map.mp huG with ⟨l, hl_mem, rfl⟩
          have hl : l < R := List.mem_range.mp hl_mem
          have sl := hg_spec l hl
          exact constUnder_of_ctrl_var hmin.1 σ sl.1 sl.2.2.2.1 (by simp [σ, hl, sl.2.2.2.2])
        · rcases List.mem_map.mp huH with ⟨l, hl_mem, rfl⟩
          have hl : l < R := List.mem_range.mp hl_mem
          have sl := hh_spec l hl
          exact constUnder_of_ctrl_var hmin.1 σ sl.1 sl.2.2.2.1 (by simp [σ, hl, sl.2.2.2.2])
      have hH_sub : ∀ u < C1.size, H u = true → U u = true := by
        intro u _ hHu
        exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp hHu))
      have hwire := u_avoiding_wire_count hmin σ hnc_σ U H hU_const hH_sub hH_path
      have hdead := deadUnder_lb hmin.1 hmin.2.1 σ (by rw [hFR_σ]; exact baseOrEp_lb T0 hp hT)
      rw [hcntU, hcntH] at hwire
      omega

/-! ### `FinGraph.starAttach`, Matching Number `ν`, Potential `Φ`, and Theorem 1 on `FinGraph` -/

/-- Attach hub `u = G.n` to `p < G.n` and `r` leaves `G.n + 1 .. G.n + r` to `u`. -/
def _root_.FcKernel.FinGraph.starAttach (G : FinGraph) (p : Nat) (hp : p < G.n) (r : Nat) : FinGraph where
  n := G.n + 1 + r
  edges := G.edges ++ [(p, G.n)] ++ (List.range r).map (fun i => (G.n, G.n + 1 + i))
  wf_lt := by
    intro e he
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · have ⟨h1, h2, h3⟩ := G.wf_lt e he; exact ⟨by omega, by omega, h3⟩
    · simp only [List.mem_singleton] at he; subst he; exact ⟨by omega, by omega, by omega⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    have hmap_nd : ((List.range r).map (fun i => (G.n, G.n + 1 + i))).Nodup := by
      have haux : ∀ (xs : List Nat), xs.Nodup → (xs.map (fun i => (G.n, G.n + 1 + i))).Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons a rest ihr =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihr hnd.2⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
          have : b = a := by have := congrArg Prod.snd heq; omega
          exact hnd.1 (this ▸ hb)
      exact haux (List.range r) List.nodup_range
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨G.wf_nodup, by simp, fun a ha b hb heq => ?_⟩, hmap_nd, fun a ha b hb heq => ?_⟩
    · subst heq; simp only [List.mem_singleton] at hb; subst hb
      have := (G.wf_lt (p, G.n) ha).2.1; omega
    · subst heq
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · have := (G.wf_lt _ ha).1; omega
      · simp only [List.mem_singleton] at ha
        have := congrArg Prod.fst ha; omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append, List.mem_append] at he hrev
    rcases he with (he | he) | he <;> rcases hrev with (hr | hr) | hr
    · exact G.wf_no_rev e he hr
    · simp only [List.mem_singleton] at hr
      have := (G.wf_lt e he).1; have := congrArg Prod.snd hr; omega
    · rcases List.mem_map.mp hr with ⟨i, _, hi⟩
      have := (G.wf_lt e he).2.1; have := congrArg Prod.fst hi; omega
    · simp only [List.mem_singleton] at he; subst he
      have := (G.wf_lt (G.n, p) hr).1; omega
    · simp only [List.mem_singleton] at he hr; subst he
      have := congrArg Prod.fst hr; omega
    · simp only [List.mem_singleton] at he; subst he
      rcases List.mem_map.mp hr with ⟨i, _, hi⟩
      have := congrArg Prod.snd hi; omega
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      have := (G.wf_lt _ hr).1; omega
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      simp only [List.mem_singleton] at hr
      have := congrArg Prod.fst hr; omega
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, _, hj⟩
      have := congrArg Prod.fst hj; omega

theorem starAttach_edges_len (G : FinGraph) {p : Nat} (hp : p < G.n) (r : Nat) :
    (G.starAttach p hp r).edges.length = G.edges.length + 1 + r := by
  simp only [FinGraph.starAttach, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_range]

private theorem starAttach_edge_lt (G : FinGraph) {p : Nat} (hp : p < G.n) (r : Nat)
    {j : Nat} (hj : j < G.edges.length) :
    (G.starAttach p hp r).edges[j]'(by rw [starAttach_edges_len]; omega) = G.edges[j]'hj := by
  simp only [FinGraph.starAttach]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]

private theorem starAttach_edge_ep (G : FinGraph) {p : Nat} (hp : p < G.n) (r : Nat) :
    (G.starAttach p hp r).edges[G.edges.length]'(by rw [starAttach_edges_len]; omega) = (p, G.n) := by
  simp only [FinGraph.starAttach]
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem starAttach_edge_leaf (G : FinGraph) {p : Nat} (hp : p < G.n) (r : Nat)
    {i : Nat} (hi : i < r) :
    (G.starAttach p hp r).edges[G.edges.length + 1 + i]'(by rw [starAttach_edges_len]; omega) =
    (G.n, G.n + 1 + i) := by
  simp only [FinGraph.starAttach]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Exact matching number under star attachment: `ν(G_r) = ν(G) + 1` for every `r ≥ 1`. -/
theorem starAttach_nu (G : FinGraph) {p : Nat} (hp : p < G.n) {r : Nat} (hr : 1 ≤ r) :
    (G.starAttach p hp r).nu = G.nu + 1 := by
  let G' := G.starAttach p hp r
  have hlen : G'.edges.length = G.edges.length + 1 + r := starAttach_edges_len G hp r
  -- Lower bound `G.nu + 1 ≤ G'.nu`: add leaf edge `e_0 = (G.n, G.n + 1)` to a max matching of `G`!
  have hge : G.nu + 1 ≤ G'.nu := by
    rcases exists_max_matching G with ⟨M, hM, hMlen⟩
    let e0 := G.edges.length + 1
    have hM' : G'.IsMatching (e0 :: M) := by
      refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := hM.2.1 e0 hm; omega, hM.1⟩, ?_, ?_⟩
      · intro j hj
        rw [List.mem_cons] at hj
        rcases hj with rfl | hj
        · simp only [e0]; omega
        · have := hM.2.1 j hj; omega
      · intro j1 h1 j2 h2 hne hj1 hj2
        rw [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact (hne rfl).elim
        · have hj2G := hM.2.1 j2 h2
          have hl2 := G.wf_lt G.edges[j2] (List.getElem_mem hj2G)
          have h1e : G'.edges[e0]'hj1 = (G.n, G.n + 1) := by
            simpa [G', e0] using starAttach_edge_leaf G hp r (i := 0) (by omega)
          have h2e : G'.edges[j2]'hj2 = G.edges[j2]'hj2G := starAttach_edge_lt G hp r hj2G
          rw [h1e, h2e]; exact ⟨by omega, by omega, by omega, by omega⟩
        · have hj1G := hM.2.1 j1 h1
          have hl1 := G.wf_lt G.edges[j1] (List.getElem_mem hj1G)
          have h2e : G'.edges[e0]'hj2 = (G.n, G.n + 1) := by
            simpa [G', e0] using starAttach_edge_leaf G hp r (i := 0) (by omega)
          have h1e : G'.edges[j1]'hj1 = G.edges[j1]'hj1G := starAttach_edge_lt G hp r hj1G
          rw [h2e, h1e]; exact ⟨by omega, by omega, by omega, by omega⟩
        · have hj1G := hM.2.1 j1 h1; have hj2G := hM.2.1 j2 h2
          rw [starAttach_edge_lt G hp r hj1G, starAttach_edge_lt G hp r hj2G]
          exact hM.2.2 j1 h1 j2 h2 hne hj1G hj2G
    have := matching_le_nu hM'
    simp only [List.length_cons, hMlen] at this; exact this
  -- Upper bound `G'.nu ≤ G.nu + 1`: any matching of `G'` has ≤ 1 edge with index ≥ `G.edges.length`!
  have hle : G'.nu ≤ G.nu + 1 := by
    rcases exists_max_matching G' with ⟨M', hM', hM'len⟩
    let M0 := M'.filter (fun j => decide (j < G.edges.length))
    let M1 := M'.filter (fun j => decide (G.edges.length ≤ j))
    have hM0_match : G.IsMatching M0 := by
      refine ⟨nodup_filter _ hM'.1, fun j hj => by simpa using (List.mem_filter.mp hj).2, ?_⟩
      intro j1 h1 j2 h2 hne hj1 hj2
      have h1' := (List.mem_filter.mp h1).1
      have h2' := (List.mem_filter.mp h2).1
      have h := hM'.2.2 j1 h1' j2 h2' hne (by omega) (by omega)
      rwa [starAttach_edge_lt G hp r hj1, starAttach_edge_lt G hp r hj2] at h
    have hM1_le1 : M1.length ≤ 1 := by
      have hinc_u : ∀ j ∈ M1, ∃ (hj : j < G'.edges.length),
          (G'.edges[j]'hj).1 = G.n ∨ (G'.edges[j]'hj).2 = G.n := by
        intro j hj
        have hj_mem := (List.mem_filter.mp hj).1
        have hj_ge : G.edges.length ≤ j := by simpa using (List.mem_filter.mp hj).2
        have hj_lt := hM'.2.1 j hj_mem
        refine ⟨hj_lt, ?_⟩
        by_cases heq : j = G.edges.length
        · subst heq; rw [starAttach_edge_ep G hp r]; exact Or.inr rfl
        · have hi : j - (G.edges.length + 1) < r := by omega
          have hidx : G.edges.length + 1 + (j - (G.edges.length + 1)) = j := by omega
          have he := starAttach_edge_leaf G hp r hi
          simp only [hidx] at he
          change (G'.edges[j]'hj_lt).1 = G.n ∨ (G'.edges[j]'hj_lt).2 = G.n
          rw [show G'.edges[j]'hj_lt = (G.n, G.n + 1 + (j - (G.edges.length + 1))) from he]
          exact Or.inl rfl
      cases hM1 : M1 with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tail =>
          exfalso
          have hnd : M1.Nodup := nodup_filter _ hM'.1
          rw [hM1, List.nodup_cons] at hnd
          have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
          have ha_m : a ∈ M1 := by rw [hM1]; exact List.mem_cons_self ..
          have hb_m : b ∈ M1 := by rw [hM1]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          rcases hinc_u a ha_m with ⟨ha_lt, ha_u⟩
          rcases hinc_u b hb_m with ⟨hb_lt, hb_u⟩
          have hd := hM'.2.2 a (List.mem_filter.mp ha_m).1 b (List.mem_filter.mp hb_m).1 hab ha_lt hb_lt
          rcases ha_u with h1 | h1 <;> rcases hb_u with h2 | h2
          · exact hd.1 (h1.trans h2.symm)
          · exact hd.2.1 (h1.trans h2.symm)
          · exact hd.2.2.1 (h1.trans h2.symm)
          · exact hd.2.2.2 (h1.trans h2.symm)
    have hsplit : M0.length + M1.length = M'.length := by
      have haux : ∀ (l : List Nat),
          (l.filter (fun j => decide (j < G.edges.length))).length +
          (l.filter (fun j => decide (G.edges.length ≤ j))).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          by_cases h : x < G.edges.length
          · have h2 : ¬ (G.edges.length ≤ x) := by omega
            simp [List.filter, h, h2]; omega
          · have h2 : G.edges.length ≤ x := by omega
            simp [List.filter, h, h2]; omega
      exact haux M'
    have hM0_le := matching_le_nu hM0_match
    omega
  exact Nat.le_antisymm hle hge

theorem starAttach_phi (G : FinGraph) (hn : 1 ≤ G.n) {p : Nat} (hp : p < G.n)
    {r : Nat} (hr : 1 ≤ r) :
    (G.starAttach p hp r).phi = G.phi + 3 * r + 2 := by
  unfold FinGraph.phi
  rw [starAttach_edges_len, starAttach_nu G hp hr]
  have hnu := two_mul_nu_le_n G
  simp only [FinGraph.starAttach]
  omega

/-- Variable correspondence between `protectedFn (G.starAttach p hp r)` and `starFn G p r`. -/
private def starVarToNat (G : FinGraph) (r : Nat) : StarVar → Nat
  | .base y => if y < G.n then y else (G.n + 1 + r) + (y - G.n)
  | .xu     => G.n
  | .ep     => (G.n + 1 + r) + G.edges.length
  | .xw i   => G.n + 1 + i
  | .ew i   => (G.n + 1 + r) + G.edges.length + 1 + i

private def natToStarVar (G : FinGraph) (r : Nat) (y : Nat) : StarVar :=
  if y < G.n then .base y
  else if y = G.n then .xu
  else if y < G.n + 1 + r then .xw (y - (G.n + 1))
  else
    let j := y - (G.n + 1 + r)
    if j < G.edges.length then .base (G.n + j)
    else if j = G.edges.length then .ep
    else .ew (j - (G.edges.length + 1))

private theorem natToStarVar_base (G : FinGraph) (r : Nat) {v : Nat} (hv : v < G.n) :
    natToStarVar G r v = .base v := by
  simp [natToStarVar, hv]

private theorem natToStarVar_xu (G : FinGraph) (r : Nat) :
    natToStarVar G r G.n = .xu := by
  simp [natToStarVar]

private theorem natToStarVar_xw (G : FinGraph) (r : Nat) {i : Nat} (hi : i < r) :
    natToStarVar G r (G.n + 1 + i) = .xw i := by
  have h1 : ¬ (G.n + 1 + i < G.n) := by omega
  have h2 : G.n + 1 + i ≠ G.n := by omega
  have h3 : G.n + 1 + i < G.n + 1 + r := by omega
  have h4 : G.n + 1 + i - (G.n + 1) = i := by omega
  simp [natToStarVar, h1, h2, h3, h4]

private theorem natToStarVar_base_edge (G : FinGraph) (r : Nat) {j : Nat} (hj : j < G.edges.length) :
    natToStarVar G r (G.n + 1 + r + j) = .base (G.n + j) := by
  have h1 : ¬ (G.n + 1 + r + j < G.n) := by omega
  have h2 : G.n + 1 + r + j ≠ G.n := by omega
  have h3 : ¬ (G.n + 1 + r + j < G.n + 1 + r) := by omega
  have h4 : G.n + 1 + r + j - (G.n + 1 + r) = j := by omega
  simp [natToStarVar, h1, h2, h3, h4, hj]

private theorem natToStarVar_ep (G : FinGraph) (r : Nat) :
    natToStarVar G r (G.n + 1 + r + G.edges.length) = .ep := by
  have h1 : ¬ (G.n + 1 + r + G.edges.length < G.n) := by omega
  have h2 : G.n + 1 + r + G.edges.length ≠ G.n := by omega
  have h3 : ¬ (G.n + 1 + r + G.edges.length < G.n + 1 + r) := by omega
  have h4 : G.n + 1 + r + G.edges.length - (G.n + 1 + r) = G.edges.length := by omega
  simp [natToStarVar, h1, h2, h3, h4]

private theorem natToStarVar_ew (G : FinGraph) (r : Nat) (i : Nat) :
    natToStarVar G r (G.n + 1 + r + (G.edges.length + 1 + i)) = .ew i := by
  have h1 : ¬ (G.n + 1 + r + (G.edges.length + 1 + i) < G.n) := by omega
  have h2 : G.n + 1 + r + (G.edges.length + 1 + i) ≠ G.n := by omega
  have h3 : ¬ (G.n + 1 + r + (G.edges.length + 1 + i) < G.n + 1 + r) := by omega
  have h4 : G.n + 1 + r + (G.edges.length + 1 + i) - (G.n + 1 + r) = G.edges.length + 1 + i := by omega
  have h5 : ¬ (G.edges.length + 1 + i < G.edges.length) := by omega
  have h6 : G.edges.length + 1 + i ≠ G.edges.length := by omega
  have h7 : G.edges.length + 1 + i - (G.edges.length + 1) = i := by omega
  simp [natToStarVar, h1, h2, h3, h4, h5, h6, h7]

private theorem starAttach_protectedFn_eq_starFn (G : FinGraph) {p : Nat} (hp : p < G.n)
    (r : Nat) (env : StarVar → Bool) :
    protectedFn (G.starAttach p hp r) (fun y => env (natToStarVar G r y)) = starFn G p r env := by
  have hlen : (G.starAttach p hp r).edges.length = G.edges.length + 1 + r := starAttach_edges_len G hp r
  have hn_eq : (G.starAttach p hp r).n = G.n + 1 + r := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [starFn, Bool.and_eq_true, protectedFn_iff, baseOrEp]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rcases h v (by rw [hn_eq]; omega) with hsw | ⟨j, hj, hinc, henv⟩
      · left
        rw [natToStarVar_base G r hv] at hsw
        by_cases hvp : v = p
        · subst hvp; simp [hsw]
        · simp [hvp, hsw]
      · by_cases hjG : j < G.edges.length
        · right
          rw [starAttach_edge_lt G hp r hjG] at hinc
          rw [hn_eq, natToStarVar_base_edge G r hjG] at henv
          exact ⟨j, hjG, hinc, by simp [show G.n + j ≠ p by omega, henv]⟩
        · by_cases hje : j = G.edges.length
          · subst hje
            rw [starAttach_edge_ep G hp r, edgeIncident_iff] at hinc
            rcases hinc with rfl | hvn
            · left
              rw [hn_eq, natToStarVar_ep G r] at henv
              simp [henv]
            · omega
          · exfalso
            have hi : j - (G.edges.length + 1) < r := by omega
            have hidx : G.edges.length + 1 + (j - (G.edges.length + 1)) = j := by omega
            have hle := starAttach_edge_leaf G hp r hi
            simp only [hidx] at hle
            rw [hle, edgeIncident_iff] at hinc; omega
    · rcases h G.n (by rw [hn_eq]; omega) with hsw | ⟨j, hj, hinc, henv⟩
      · rw [natToStarVar_xu G r] at hsw
        simp [hubClause, hsw]
      · by_cases hjG : j < G.edges.length
        · exfalso; rw [starAttach_edge_lt G hp r hjG, edgeIncident_iff] at hinc
          have := G.wf_lt G.edges[j] (List.getElem_mem hjG); omega
        · by_cases hje : j = G.edges.length
          · subst hje
            rw [hn_eq, natToStarVar_ep G r] at henv
            simp [hubClause, henv]
          · have hi : j - (G.edges.length + 1) < r := by omega
            have hidx : G.edges.length + 1 + (j - (G.edges.length + 1)) = j := by omega
            rw [hn_eq, ← hidx, natToStarVar_ew G r] at henv
            simp only [hubClause, Bool.or_eq_true, List.any_eq_true, List.mem_range]
            exact Or.inr ⟨j - (G.edges.length + 1), hi, henv⟩
    · simp only [leavesClause, List.all_eq_true, List.mem_range, Bool.or_eq_true]
      intro i hi
      rcases h (G.n + 1 + i) (by rw [hn_eq]; omega) with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [natToStarVar_xw G r hi] at hsw; exact hsw
      · right
        by_cases hjG : j < G.edges.length
        · exfalso; rw [starAttach_edge_lt G hp r hjG, edgeIncident_iff] at hinc
          have := G.wf_lt G.edges[j] (List.getElem_mem hjG); omega
        · by_cases hje : j = G.edges.length
          · subst hje; exfalso; rw [starAttach_edge_ep G hp r, edgeIncident_iff] at hinc; omega
          · have hk : j - (G.edges.length + 1) < r := by omega
            have hidx : G.edges.length + 1 + (j - (G.edges.length + 1)) = j := by omega
            have hle := starAttach_edge_leaf G hp r hk
            simp only [hidx] at hle; rw [hle, edgeIncident_iff] at hinc
            have hki : j - (G.edges.length + 1) = i := by omega
            rw [hn_eq, ← hidx, natToStarVar_ew G r, hki] at henv
            exact henv
  · rintro ⟨⟨hB, hH⟩, hL⟩ v hv
    by_cases hvG : v < G.n
    · rcases hB v hvG with hsw | ⟨j, hj, hinc, henv⟩
      · by_cases hvp : v = p
        · subst hvp
          simp only [ite_true, Bool.or_eq_true] at hsw
          rcases hsw with hsw | hep
          · left; rw [natToStarVar_base G r hvG]; exact hsw
          · right
            refine ⟨G.edges.length, by rw [hlen]; omega,
              by rw [starAttach_edge_ep G hp r, edgeIncident_iff]; exact Or.inl rfl, ?_⟩
            rw [hn_eq, natToStarVar_ep G r]; exact hep
        · left; simp only [hvp, ite_false] at hsw; rw [natToStarVar_base G r hvG]; exact hsw
      · right
        refine ⟨j, by rw [hlen]; omega, by rw [starAttach_edge_lt G hp r hj]; exact hinc, ?_⟩
        simp only [show G.n + j ≠ p by omega, ite_false] at henv
        rw [hn_eq, natToStarVar_base_edge G r hj]; exact henv
    · by_cases hvu : v = G.n
      · subst hvu
        simp only [hubClause, Bool.or_eq_true, List.any_eq_true, List.mem_range] at hH
        rcases hH with (hxu | hep) | ⟨i, hi, hew⟩
        · left; rw [natToStarVar_xu G r]; exact hxu
        · right
          refine ⟨G.edges.length, by rw [hlen]; omega,
            by rw [starAttach_edge_ep G hp r, edgeIncident_iff]; exact Or.inr rfl, ?_⟩
          rw [hn_eq, natToStarVar_ep G r]; exact hep
        · right
          refine ⟨G.edges.length + 1 + i, by rw [hlen]; omega,
            by rw [starAttach_edge_leaf G hp r hi, edgeIncident_iff]; exact Or.inl rfl, ?_⟩
          rw [hn_eq, natToStarVar_ew G r]; exact hew
      · have hi : v - (G.n + 1) < r := by rw [hn_eq] at hv; omega
        have hveq : G.n + 1 + (v - (G.n + 1)) = v := by omega
        simp only [leavesClause, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hL
        rcases hL (v - (G.n + 1)) hi with hxw | hew
        · left; rw [← hveq, natToStarVar_xw G r hi]; exact hxw
        · right
          refine ⟨G.edges.length + 1 + (v - (G.n + 1)), by rw [hlen]; omega,
            by rw [starAttach_edge_leaf G hp r hi, edgeIncident_iff]; exact Or.inr hveq, ?_⟩
          rw [hn_eq, natToStarVar_ew G r]; exact hew

/-- **Theorem 1 (Universal Protected Star-Attachment Lower Bounds on `FinGraph`):**
    For EVERY `T0 : FinGraph`, EVERY vertex `p < T0.n`, and EVERY `r ≥ 1`:
      `B(f_{T0^+}) ≥ BT  ⟹  B(f_{(T0.starAttach p r)^+}) ≥ BT + 3*r + 2`
                         and `B(f_{(T0.starAttach p r)^+}|_{x_u = 0}) ≥ BT + 3*r + 1`. -/
theorem theorem1_star_attach_lb (T0 : FinGraph) {p BT : Nat} (hp : p < T0.n)
    {r : Nat} (hr : 1 ≤ r) (hT : FcLB (protectedFn T0) BT) :
    FcLB (protectedFn (T0.starAttach p hp r)) (BT + 3 * r + 2) ∧
    FcLB (restrictFn (protectedFn (T0.starAttach p hp r)) T0.n false) (BT + 3 * r + 1) := by
  rcases starFn_lb_both T0 hp hT r hr with ⟨h0, h1⟩
  refine ⟨fcLB_of_mapVars (natToStarVar T0 r) (starAttach_protectedFn_eq_starFn T0 hp r) h1, ?_⟩
  refine fcLB_of_mapVars (natToStarVar T0 r) ?_ h0
  intro env
  simp only [restrictFn]
  have hupd : update (fun y => env (natToStarVar T0 r y)) T0.n false =
              fun y => update env .xu false (natToStarVar T0 r y) := by
    funext y
    by_cases hyn : y = T0.n
    · subst hyn; simp [update, natToStarVar]
    · have hne : natToStarVar T0 r y ≠ .xu := by
        unfold natToStarVar
        by_cases h1 : y < T0.n
        · simp [h1]
        · by_cases h2 : y < T0.n + 1 + r
          · simp [h1, hyn, h2]
          · simp only [h1, hyn, h2, ite_false]
            by_cases h3 : y - (T0.n + 1 + r) < T0.edges.length
            · simp [h3]
            · by_cases h4 : y - (T0.n + 1 + r) = T0.edges.length <;> simp [h3, h4]
      simp [update, hyn, hne]
  rw [hupd]
  exact starAttach_protectedFn_eq_starFn T0 hp r (update env .xu false)

/-! ### Matching General `FcUB` (and `B` equality) for Theorem 1 -/

/-- Substitute variable `p` by `p ∨ ep` at gate 0 of a circuit `C`, costing `+1` gate. -/
private def substVarOr {α : Type} [DecidableEq α] (C : Circuit α) (p ep : α) : Circuit α :=
  let mapW : Wire α → Wire α
    | .const b => .const b
    | .var y   => if y = p then .gate 0 else .var y
    | .gate j  => .gate (j + 1)
  let mapL (l : Lit α) : Lit α := ⟨mapW l.wire, l.neg⟩
  { size := C.size + 1
    gate := fun i =>
      match i with
      | 0     => ⟨.or, ⟨.var p, false⟩, ⟨.var ep, false⟩⟩
      | j + 1 => ⟨(C.gate j).op, mapL (C.gate j).lhs, mapL (C.gate j).rhs⟩
    out := mapL C.out }

private theorem substVarOr_wf {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (p ep : α) : (substVarOr C p ep).WellFormed := by
  have hW : ∀ (w : Wire α) (n : Nat), w.lt n →
      (match w with | .const b => Wire.const b | .var y => if y = p then .gate 0 else .var y | .gate j => .gate (j + 1)).lt (n + 1) := by
    intro w n hlt
    cases w with
    | const _ => trivial
    | var y => by_cases h : y = p <;> simp [h, Wire.lt]
    | gate j => exact Nat.add_lt_add_right hlt 1
  refine ⟨fun i hi => ?_, hW C.out.wire C.size hwf.2⟩
  cases i with
  | zero => exact ⟨trivial, trivial⟩
  | succ j =>
    have ⟨hl, hr⟩ := hwf.1 j (by simp only [substVarOr] at hi; omega)
    exact ⟨hW _ j hl, hW _ j hr⟩

private theorem substVarOr_evalGate {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (p ep : α) (env : α → Bool) :
    ∀ j < C.size,
      (substVarOr C p ep).evalGate env (j + 1) =
      C.evalGate (update env p (env p || env ep)) j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    have hwf' := substVarOr_wf hwf p ep
    have h0 : (substVarOr C p ep).evalGate env 0 = (env p || env ep) := by
      rw [Circuit.evalGate_eq hwf' env (by simp [substVarOr])]
      simp [substVarOr, Circuit.evalLit, Circuit.evalWire, GateOp.eval]
    rw [Circuit.evalGate_eq hwf' env (by simp [substVarOr]; omega), Circuit.evalGate_eq hwf _ hj]
    have ⟨hl, hr⟩ := hwf.1 j hj
    have hL : ∀ (l : Lit α), l.wire.lt j →
        (substVarOr C p ep).evalLit env
          ⟨match l.wire with | .const b => .const b | .var y => if y = p then .gate 0 else .var y | .gate k => .gate (k + 1), l.neg⟩ =
        C.evalLit (update env p (env p || env ep)) l := by
      intro l hlt
      cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var y =>
        by_cases hyp : y = p
        · subst hyp; simp [Circuit.evalLit, Circuit.evalWire, hw, h0, update]
        · simp [Circuit.evalLit, Circuit.evalWire, hw, hyp, update]
      | gate k =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        rw [ih k hlt (Nat.lt_trans hlt hj)]
    have hSg : (substVarOr C p ep).gate (j + 1) =
        ⟨(C.gate j).op,
         ⟨match (C.gate j).lhs.wire with | .const b => .const b | .var y => if y = p then .gate 0 else .var y | .gate k => .gate (k + 1), (C.gate j).lhs.neg⟩,
         ⟨match (C.gate j).rhs.wire with | .const b => .const b | .var y => if y = p then .gate 0 else .var y | .gate k => .gate (k + 1), (C.gate j).rhs.neg⟩⟩ := rfl
    rw [hSg, hL _ hl, hL _ hr]

private theorem substVarOr_eval {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (p ep : α) (env : α → Bool) :
    (substVarOr C p ep).eval env = C.eval (update env p (env p || env ep)) := by
  have hwf' := substVarOr_wf hwf p ep
  have h0 : (substVarOr C p ep).evalGate env 0 = (env p || env ep) := by
    rw [Circuit.evalGate_eq hwf' env (by simp [substVarOr])]
    simp [substVarOr, Circuit.evalLit, Circuit.evalWire, GateOp.eval]
  simp only [Circuit.eval, Circuit.evalLit]
  have hout : (substVarOr C p ep).out =
      ⟨match C.out.wire with | .const b => .const b | .var y => if y = p then .gate 0 else .var y | .gate k => .gate (k + 1), C.out.neg⟩ := rfl
  rw [hout]
  have hwf2 := hwf.2
  cases hw : C.out.wire with
  | const _ => rfl
  | var y =>
    by_cases hyp : y = p
    · subst hyp; simp [Circuit.evalWire, h0, update]
    · simp [Circuit.evalWire, hyp, update]
  | gate k =>
    rw [hw] at hwf2
    simp only [Circuit.evalWire]
    rw [substVarOr_evalGate hwf p ep env k hwf2]

private theorem fcUB_and {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : FcUB f m) (hg : FcUB g n) : FcUB (fun env => f env && g env) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hev2, hsz2⟩
  refine ⟨combineCircuit .and C1 C2, combineCircuit_wf hwf1 hwf2, ?_, ?_⟩
  · funext env; rw [combineCircuit_eval hwf1 hwf2 env, hev1, hev2]; rfl
  · show C1.size + C2.size + 1 ≤ m + n + 1; omega

private theorem fcUB_or {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : FcUB f m) (hg : FcUB g n) : FcUB (fun env => f env || g env) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hev2, hsz2⟩
  refine ⟨combineCircuit .or C1 C2, combineCircuit_wf hwf1 hwf2, ?_, ?_⟩
  · funext env; rw [combineCircuit_eval hwf1 hwf2 env, hev1, hev2]; rfl
  · show C1.size + C2.size + 1 ≤ m + n + 1; omega

private theorem fcUB_mono {α : Type} {f : BoolFn α} {m n : Nat}
    (h : FcUB f m) (hmn : m ≤ n) : FcUB f n := by
  rcases h with ⟨C, hwf, hev, hsz⟩; exact ⟨C, hwf, hev, Nat.le_trans hsz hmn⟩

private theorem fcUB_eq {α : Type} {f g : BoolFn α} {n : Nat}
    (h : FcUB f n) (heq : ∀ env, f env = g env) : FcUB g n := by
  rcases h with ⟨C, hwf, hev, hsz⟩; exact ⟨C, hwf, by funext env; rw [← heq env, hev], hsz⟩

private theorem fcUB_of_mapVars {α β : Type} {f : BoolFn α} {g : BoolFn β} {n : Nat}
    (φ : α → β) (hfg : ∀ env : β → Bool, f (fun a => env (φ a)) = g env)
    (h : FcUB f n) : FcUB g n := by
  rcases h with ⟨C, hwf, hev, hsz⟩
  refine ⟨C.mapVars φ, C.mapVars_wf φ hwf, ?_, hsz⟩
  funext env; rw [C.mapVars_eval φ hwf env, hev, hfg env]

theorem theorem1_star_attach_ub (T0 : FinGraph) {p BT : Nat} (hp : p < T0.n)
    {r : Nat} (hr : 1 ≤ r) (hT : FcUB (protectedFn T0) BT) :
    FcUB (protectedFn (T0.starAttach p hp r)) (BT + 3 * r + 2) ∧
    FcUB (restrictFn (protectedFn (T0.starAttach p hp r)) T0.n false) (BT + 3 * r + 1) := by
  -- Construct `FcUB` on `starFn T0 p r` and `restrictFn (starFn T0 p r) .xu false`, then map to `Nat`!
  have hBaseUB : FcUB (baseOrEp T0 p) (BT + 1) := by
    rcases hT with ⟨C0, hwf0, hev0, hsz0⟩
    let C1 := (C0.mapVars StarVar.base)
    have hwf1 : C1.WellFormed := C0.mapVars_wf StarVar.base hwf0
    refine ⟨substVarOr C1 (.base p) .ep, substVarOr_wf hwf1 (.base p) .ep, ?_, ?_⟩
    · funext env
      rw [substVarOr_eval hwf1 (.base p) .ep env]
      simp only [C1, Circuit.mapVars_eval _ hwf0, hev0, baseOrEp]
      congr 1; funext y
      by_cases hyp : y = p <;> simp [hyp, update]
    · simp only [substVarOr, C1, Circuit.mapVars]; omega
  -- Build `FcUB` for `(x_0 ∨ e_0) ∧ (base_hub ∨ e_0 ∨ ... ∨ e_{r-1}) ∧ ⋀_{1 ≤ i < r} (x_i ∨ e_i)`!
  -- First, for any `m : Nat`, `FcUB (fun env => (List.range m).all (fun i => env (.xw (i + 1)) || env (.ew (i + 1))))`
  -- and `FcUB (fun env => baseHub env || (List.range m).any (fun i => env (.ew (i + 1))))`!
  have hOrRest : ∀ (baseHub : BoolFn StarVar) (cb m : Nat), FcUB baseHub cb →
      FcUB (fun env => baseHub env || (List.range m).any (fun i => env (.ew (i + 1)))) (cb + m) := by
    intro baseHub cb m hb
    induction m with
    | zero => exact fcUB_eq hb (fun env => by simp)
    | succ k ih =>
      have := fcUB_or ih (monUB_implies_fcUB (monUB_var (StarVar.ew (k + 1))))
      exact fcUB_mono (fcUB_eq this (fun env => by
        simp [List.range_succ, List.any_append, Bool.or_assoc])) (by omega)
  have hRestAnd : ∀ (head : BoolFn StarVar) (ch m : Nat), FcUB head ch →
      FcUB (fun env => head env && (List.range m).all (fun i => env (.xw (i + 1)) || env (.ew (i + 1))))
        (ch + 2 * m) := by
    intro head ch m hh
    induction m with
    | zero => exact fcUB_eq hh (fun env => by simp)
    | succ k ih =>
      have hcl : FcUB (fun env => env (StarVar.xw (k + 1)) || env (StarVar.ew (k + 1))) 1 :=
        fcUB_or (monUB_implies_fcUB (monUB_var _)) (monUB_implies_fcUB (monUB_var _))
      have := fcUB_and ih hcl
      exact fcUB_mono (fcUB_eq this (fun env => by
        simp [List.range_succ, List.all_append, Bool.and_assoc])) (by omega)
  -- Helper to assemble `starFn` (with `xu` or with `xu = false`) for `r = m + 1`
  cases r with
  | zero => omega
  | succ m =>
    have hstar_with : ∀ (hub0 : BoolFn StarVar) (ch0 : Nat), FcUB hub0 ch0 →
        FcUB (fun env => baseOrEp T0 p env && (hub0 env || (List.range (m + 1)).any (fun i => env (.ew i))) &&
                         leavesClause (m + 1) env)
          (BT + 1 + (ch0 + m + 2) + 1 + 2 * m) := by
      intro hub0 ch0 hh0
      have hSum := hOrRest hub0 ch0 m hh0
      have hFact0 := fcUB_or (monUB_implies_fcUB (monUB_var (StarVar.ew 0)))
        (fcUB_and (monUB_implies_fcUB (monUB_var (StarVar.xw 0))) hSum)
      have hComb0 := fcUB_and hBaseUB hFact0
      have hAll := hRestAnd _ _ m hComb0
      refine fcUB_mono (fcUB_eq hAll (fun env => ?_)) (by omega)
      have hrange_any : (List.range (m + 1)).any (fun i => env (.ew i)) =
          (env (.ew 0) || (List.range m).any (fun i => env (.ew (i + 1)))) := by
        rw [List.range_succ_eq_map, List.any_cons, List.any_map]; rfl
      have hrange_all : leavesClause (m + 1) env =
          ((env (.xw 0) || env (.ew 0)) && (List.range m).all (fun i => env (.xw (i + 1)) || env (.ew (i + 1)))) := by
        simp only [leavesClause, List.range_succ_eq_map, List.all_cons, List.all_map]; rfl
      rw [hrange_any, hrange_all]
      cases baseOrEp T0 p env <;> cases hub0 env <;> cases env (.ew 0) <;> cases env (.xw 0) <;>
        cases (List.range m).any (fun i => env (.ew (i + 1))) <;>
        cases (List.range m).all (fun i => env (.xw (i + 1)) || env (.ew (i + 1))) <;> rfl
    have hUB_full_sv : FcUB (starFn T0 p (m + 1)) (BT + 3 * (m + 1) + 2) := by
      have hh0 : FcUB (fun env : StarVar → Bool => env .xu || env .ep) 1 :=
        fcUB_or (monUB_implies_fcUB (monUB_var StarVar.xu)) (monUB_implies_fcUB (monUB_var StarVar.ep))
      exact fcUB_mono (fcUB_eq (hstar_with _ 1 hh0) (fun env => rfl)) (by omega)
    have hUB_zero_sv : FcUB (restrictFn (starFn T0 p (m + 1)) .xu false) (BT + 3 * (m + 1) + 1) := by
      have hh0 : FcUB (fun env : StarVar → Bool => env .ep) 0 :=
        monUB_implies_fcUB (monUB_var StarVar.ep)
      refine fcUB_mono (fcUB_eq (hstar_with _ 0 hh0) (fun env => ?_)) (by omega)
      simp only [restrictFn, starFn]
      rw [baseOrEp_update_other T0 p _ (by simp) (by decide)]
      simp [hubClause, leavesClause, update]
    -- Map `StarVar → Nat` via `starVarToNat T0 (m + 1)`
    have hround : ∀ (env : Nat → Bool),
        starFn T0 p (m + 1) (fun v => env (starVarToNat T0 (m + 1) v)) =
        protectedFn (T0.starAttach p hp (m + 1)) env := by
      intro env
      have h1 := starAttach_protectedFn_eq_starFn T0 hp (m + 1) (fun v => env (starVarToNat T0 (m + 1) v))
      rw [← h1]
      apply Bool.eq_iff_iff.mpr
      rw [protectedFn_iff, protectedFn_iff]
      have hsw_eq : ∀ v < (T0.starAttach p hp (m + 1)).n,
          starVarToNat T0 (m + 1) (natToStarVar T0 (m + 1) v) = v := by
        intro v hv
        simp only [FinGraph.starAttach] at hv
        by_cases h1 : v < T0.n
        · simp [natToStarVar, starVarToNat, h1]
        · by_cases h2 : v = T0.n
          · subst h2; simp [natToStarVar, starVarToNat]
          · simp [natToStarVar, starVarToNat, h1, h2, hv]; omega
      have hedge_eq : ∀ j < (T0.starAttach p hp (m + 1)).edges.length,
          starVarToNat T0 (m + 1) (natToStarVar T0 (m + 1) ((T0.starAttach p hp (m + 1)).n + j)) =
          (T0.starAttach p hp (m + 1)).n + j := by
        intro j hj
        simp only [FinGraph.starAttach, List.length_append, List.length_cons,
          List.length_nil, List.length_map, List.length_range] at hj ⊢
        have hnot1 : ¬ (T0.n + 1 + (m + 1) + j < T0.n) := by omega
        have hne : T0.n + 1 + (m + 1) + j ≠ T0.n := by omega
        have hnot2 : ¬ (T0.n + 1 + (m + 1) + j < T0.n + 1 + (m + 1)) := by omega
        have hsub : T0.n + 1 + (m + 1) + j - (T0.n + 1 + (m + 1)) = j := by omega
        by_cases hjG : j < T0.edges.length
        · simp [natToStarVar, starVarToNat, hnot1, hne, hnot2, hsub, hjG,
            show ¬ (T0.n + j < T0.n) by omega]
        · by_cases hje : j = T0.edges.length
          · subst hje; simp [natToStarVar, starVarToNat, hnot1, hne, hnot2, hsub]
          · simp [natToStarVar, starVarToNat, hnot1, hne, hnot2, hsub, hjG, hje]; omega
      constructor <;> intro h v hv <;> rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_eq v hv] at hsw; exact hsw
      · right; rw [hedge_eq j hj] at henv; exact ⟨j, hj, hinc, henv⟩
      · left; rw [hsw_eq v hv]; exact hsw
      · right; exact ⟨j, hj, hinc, by rw [hedge_eq j hj]; exact henv⟩
    refine ⟨fcUB_of_mapVars (starVarToNat T0 (m + 1)) hround hUB_full_sv,
            fcUB_of_mapVars (starVarToNat T0 (m + 1)) ?_ hUB_zero_sv⟩
    intro env
    simp only [restrictFn]
    have hupd : update (fun v => env (starVarToNat T0 (m + 1) v)) .xu false =
                fun v => update env T0.n false (starVarToNat T0 (m + 1) v) := by
      funext v
      cases v with
      | xu => simp [starVarToNat, update]
      | ep => simp [starVarToNat, update, show T0.n + 1 + (m + 1) + T0.edges.length ≠ T0.n by omega]
      | xw i => simp [starVarToNat, update, show T0.n + 1 + i ≠ T0.n by omega]
      | ew i => simp [starVarToNat, update, show T0.n + 1 + (m + 1) + T0.edges.length + 1 + i ≠ T0.n by omega]
      | base y =>
        by_cases hy : y < T0.n
        · simp [starVarToNat, update, hy, show y ≠ T0.n by omega]
        · simp [starVarToNat, update, hy, show T0.n + 1 + (m + 1) + (y - T0.n) ≠ T0.n by omega]
    rw [hupd, hround]

/-- **Theorem 1 (Exact `B` Equality Form):**
    For EVERY simple graph `T0` (`1 ≤ T0.n`), EVERY `p < T0.n`, and EVERY `r ≥ 1`:
      `B(f_{(T0.starAttach p r)^+}) = B(f_{T0^+}) + 3 * r + 2`  and
      `B(f_{(T0.starAttach p r)^+}|_{x_u = 0}) = B(f_{T0^+}) + 3 * r + 1`. -/
theorem theorem1_star_attach_exact (T0 : FinGraph) (hn : 1 ≤ T0.n) {p : Nat} (hp : p < T0.n)
    {r : Nat} (hr : 1 ≤ r) :
    B (protectedFn (T0.starAttach p hp r)) = B (protectedFn T0) + 3 * r + 2 ∧
    B (restrictFn (protectedFn (T0.starAttach p hp r)) T0.n false) = B (protectedFn T0) + 3 * r + 1 := by
  have hex : ∃ n, FcUB (protectedFn T0) n := ⟨T0.phi, monUB_implies_fcUB (protectedFn_monUB hn)⟩
  have hspec := Classical.choose_spec (exists_min_nat hex)
  have hBT_eq : B (protectedFn T0) = Classical.choose (exists_min_nat hex) := by
    simp only [B, hex, dite_true]
  have hBT_ub : FcUB (protectedFn T0) (B (protectedFn T0)) := by rw [hBT_eq]; exact hspec.1
  have hBT_lb : FcLB (protectedFn T0) (B (protectedFn T0)) := by
    intro C hwf hev
    rw [hBT_eq]
    exact hspec.2 C.size ⟨C, hwf, hev, Nat.le_refl _⟩
  have ⟨hlb1, hlb0⟩ := theorem1_star_attach_lb T0 hp hr hBT_lb
  have ⟨hub1, hub0⟩ := theorem1_star_attach_ub T0 hp hr hBT_ub
  exact ⟨B_eq_of_bounds hlb1 hub1, B_eq_of_bounds hlb0 hub0⟩

end FcLadder
