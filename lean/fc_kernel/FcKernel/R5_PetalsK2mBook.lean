/-
  FcKernel/R5_PetalsK2mBook.lean
  Pure Lean 4.36.0 formalization (Init/Std only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) of Round-5 Deliverable 5:
    1. **Universal Even-Cycle Petal Attachment (`even_cycle_petal_lb`, `even_cycle_petal_exact`):**
       For every graph `G` (`1 ≤ G.n`), protected hub `v < G.n`, and `q ≥ 2`, attaching a
       protected even cycle `C_{2q}` at `v` increases `FcLB` by at least `+(5 * q - 1)` (ZERO
       `FIRST_GATE`!), and whenever `FcLB (protectedFn G) G.phi` and `v` is exposed in some
       maximum matching of `G`, preserves exact complexity:
         `ExactComplexity (protectedFn (attachEvenCycle G v hv q hq)) (G.phi + 5 * q - 1)`.
    2. **Infinite `K_{2,m}^+` & Book `B_m^+` Protected Lower Bounds:**
       - `K2m_prot_ge_4m_plus_4 : ∀ m, 5 ≤ m → FcLB (protectedFn (K2mGraph m)) (4 * m + 4)`
       - `book_Bm_prot_ge_4m_plus_6 : ∀ m, 5 ≤ m → FcLB (protectedFn (bookGraph m)) (4 * m + 6)`
       proved by induction on `m ≥ 5` from pure-kernel base theorems `K25_prot_ge_24` and
       `book_B5_prot_ge_26` via Round-4 Theorem 1 (`f1_semantic_cascade_rule`) and
       `K2m_bare_ge_3m_sub_1`.
-/

import FcKernel.R5_BaseK25B5

namespace FcKernel

open Classical

/-! ============================================================================
    SECTION 1: Abstract `K_{1,1}^{tail}` Step Lemmas (`+5` Protected, `+4` Unprotected Center)
    ============================================================================ -/

/-- Attaching one protected `K_{1,1}^{tail}` (4 fresh variables `M+0 = x_c`, `M+1 = x_l`,
    `M+2 = e_0`, `M+3 = e_1`) at an attachment switch variable `p < M` of `H`. -/
def tailStep (H : BoolFn Nat) (p M : Nat) : BoolFn Nat :=
  fun env =>
    H (update env p (env p || env (M + 2))) &&
    (env M || env (M + 2) || env (M + 3)) &&
    (env (M + 1) || env (M + 3))

/-- Unprotected-center `K_{1,1}^{tail}` (`x_c = false`): `tailStep H p M` restricted at `M = false`. -/
def tailStep0 (H : BoolFn Nat) (p M : Nat) : BoolFn Nat :=
  fun env =>
    H (update env p (env p || env (M + 2))) &&
    (env (M + 2) || env (M + 3)) &&
    (env (M + 1) || env (M + 3))

/-- `H` depends only on variables strictly below `M`. -/
def DependsOnlyBelow (H : BoolFn Nat) (M : Nat) : Prop :=
  ∀ e1 e2 : Nat → Bool, (∀ x < M, e1 x = e2 x) → H e1 = H e2

/-- Helper: `H` with `p` replaced by `p || e_0` has `FcLB ≥ B_H + 1` whenever `DependsOn H p`,
    `DependsOnlyBelow H M`, `p < M`, and `FcLB H B_H`. -/
theorem fcLB_or_fresh_var {H : BoolFn Nat} {p M B_H e0 : Nat}
    (hpM : p < M) (he0 : M ≤ e0)
    (hind : DependsOnlyBelow H M)
    (hdep : DependsOn H p)
    (hlb : FcLB H B_H) :
    FcLB (fun env => H (update env p (env p || env e0))) (B_H + 1) := by
  let F : BoolFn Nat := fun env => H (update env p (env p || env e0))
  have hres0 : restrictFn F e0 false = H := by
    funext env; simp only [restrictFn, F, update_same, Bool.or_false]
    apply hind
    intro x hx
    by_cases hxp : x = p
    · rw [hxp]; simp [update, show p ≠ e0 by omega]
    · simp [update, hxp, show x ≠ e0 by omega]
  have hdep_e0 : DependsOn F e0 := by
    rcases hdep with ⟨env, hne⟩
    refine ⟨update env p false, ?_⟩
    intro heq; apply hne
    have h1 : F (update (update env p false) e0 false) = H (update env p false) := by
      simp only [F]; apply hind
      intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update, show p ≠ e0 by omega]
      · simp [update, hxp, show x ≠ e0 by omega]
    have h2 : F (update (update env p false) e0 true) = H (update env p true) := by
      simp only [F]; apply hind
      intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update, show p ≠ e0 by omega]
      · simp [update, hxp, show x ≠ e0 by omega]
    rw [h1, h2] at heq; exact heq
  have hnc_H : NonConst H := by rcases hdep with ⟨env, hne⟩; exact ⟨_, _, hne⟩
  exact pin1_rule (a := false) (need := B_H + 1) hdep_e0 (by rw [hres0]; exact hnc_H)
    (by rw [hres0]; simpa using hlb)

/-- **`tailStep0` Lower Bound (`+4`) and Invariant Preservation:**
    If `DependsOnlyBelow H M`, `p < M`, `DependsOn H p`, `H (fun _ => true) = true`, and `FcLB H B_H`,
    then `FcLB (tailStep0 H p M) (B_H + 4)`, and `tailStep0 H p M` preserves all 3 invariants
    with new attachment variable `M + 1 < M + 4`! -/
theorem tailStep0_lb_and_inv {H : BoolFn Nat} {p M B_H : Nat}
    (hpM : p < M)
    (hind : DependsOnlyBelow H M)
    (hdep : DependsOn H p)
    (htrue : H (fun _ => true) = true)
    (hlb : FcLB H B_H) :
    FcLB (tailStep0 H p M) (B_H + 4) ∧
    DependsOnlyBelow (tailStep0 H p M) (M + 4) ∧
    DependsOn (tailStep0 H p M) (M + 1) ∧
    tailStep0 H p M (fun _ => true) = true := by
  let F : BoolFn Nat := fun env => H (update env p (env p || env (M + 2)))
  have hlb_F : FcLB F (B_H + 1) := fcLB_or_fresh_var hpM (by omega) hind hdep hlb
  have hnc_F : NonConst F := by
    rcases hdep with ⟨env, hne⟩
    refine ⟨update (update env (M + 2) false) p false, update (update env (M + 2) false) p true, ?_⟩
    have h0 : F (update (update env (M + 2) false) p false) = H (update env p false) := by
      simp only [F]; apply hind; intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update]
      · simp [update, hxp, show x ≠ M + 2 by omega]
    have h1 : F (update (update env (M + 2) false) p true) = H (update env p true) := by
      simp only [F]; apply hind; intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update]
      · simp [update, hxp, show x ≠ M + 2 by omega]
    rw [h0, h1]; exact hne
  have hF_true : ∀ env : Nat → Bool, (∀ x < M, env x = true) → F env = true := fun env hall => by
    simp only [F]
    have heq : H (update env p (env p || env (M + 2))) = H (fun _ => true) := by
      apply hind; intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update, hall p hpM]
      · simp [update, hxp, hall x hx]
    rw [heq, htrue]
  -- Essentiality of `x_l = M + 1` in `tailStep0`:
  have hdep_xl : DependsOn (tailStep0 H p M) (M + 1) := by
    refine ⟨update (fun _ => true) (M + 3) false, ?_⟩
    have h0 : tailStep0 H p M (update (update (fun _ => true) (M + 3) false) (M + 1) false) = false := by
      simp [tailStep0, update]
    have h1 : tailStep0 H p M (update (update (fun _ => true) (M + 3) false) (M + 1) true) = true := by
      have hFt := hF_true (update (update (fun _ => true) (M + 3) false) (M + 1) true)
        (fun x hx => by simp [update, show x ≠ M + 1 by omega, show x ≠ M + 3 by omega])
      change F _ && _ && _ = true
      rw [hFt]; simp [update]
    rw [h0, h1]; simp
  -- Branch `x_l = false`: `e_1 = M + 3` is essential, and `e_1 = true` reduces to `F` (`B_H + 1`) → `B_H + 2`!
  have hbr0 : NonConst (restrictFn (tailStep0 H p M) (M + 1) false) ∧
      FcLB (restrictFn (tailStep0 H p M) (M + 1) false) (B_H + 2) := by
    have hdep_e1 : DependsOn (restrictFn (tailStep0 H p M) (M + 1) false) (M + 3) := by
      refine ⟨fun _ => true, ?_⟩
      have h0 : restrictFn (tailStep0 H p M) (M + 1) false (update (fun _ => true) (M + 3) false) = false := by
        simp [restrictFn, tailStep0, update]
      have h1 : restrictFn (tailStep0 H p M) (M + 1) false (update (fun _ => true) (M + 3) true) = true := by
        have hFt := hF_true (update (update (fun _ => true) (M + 3) true) (M + 1) false)
          (fun x hx => by simp [update, show x ≠ M + 1 by omega, show x ≠ M + 3 by omega])
        simp only [restrictFn, tailStep0]
        change F _ && _ && _ = true
        rw [hFt]; simp [update]
      rw [h0, h1]; simp
    have hred : restrictFn (restrictFn (tailStep0 H p M) (M + 1) false) (M + 3) true = F := by
      funext env; simp only [restrictFn, tailStep0, F, update, show M + 3 ≠ M + 1 by omega, ite_false, ite_true, Bool.or_true, Bool.and_true]
      apply hind; intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update, show p ≠ M + 1 by omega, show p ≠ M + 3 by omega]
      · simp [update, hxp, show x ≠ M + 1 by omega, show x ≠ M + 3 by omega]
    exact ⟨by rcases hdep_e1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩,
           pin1_rule (a := true) (need := B_H + 2) hdep_e1 (by rw [hred]; exact hnc_F) (by rw [hred]; simpa using hlb_F)⟩
  -- Branch `x_l = true`: `e_1 = M + 3` is essential (at `e_0 = false`), and `e_1 = true` reduces to `F` (`B_H + 1`) → `B_H + 2`!
  have hbr1 : NonConst (restrictFn (tailStep0 H p M) (M + 1) true) ∧
      FcLB (restrictFn (tailStep0 H p M) (M + 1) true) (B_H + 2) := by
    have hdep_e1 : DependsOn (restrictFn (tailStep0 H p M) (M + 1) true) (M + 3) := by
      refine ⟨update (fun _ => true) (M + 2) false, ?_⟩
      have h0 : restrictFn (tailStep0 H p M) (M + 1) true (update (update (fun _ => true) (M + 2) false) (M + 3) false) = false := by
        simp [restrictFn, tailStep0, update]
      have h1 : restrictFn (tailStep0 H p M) (M + 1) true (update (update (fun _ => true) (M + 2) false) (M + 3) true) = true := by
        have hFt := hF_true (update (update (update (fun _ => true) (M + 2) false) (M + 3) true) (M + 1) true)
          (fun x hx => by simp [update, show x ≠ M + 1 by omega, show x ≠ M + 2 by omega, show x ≠ M + 3 by omega])
        simp only [restrictFn, tailStep0]
        change F _ && _ && _ = true
        rw [hFt]; simp [update]
      rw [h0, h1]; simp
    have hred : restrictFn (restrictFn (tailStep0 H p M) (M + 1) true) (M + 3) true = F := by
      funext env; simp only [restrictFn, tailStep0, F, update, show M + 3 ≠ M + 1 by omega, ite_false, ite_true, Bool.or_true, Bool.and_true]
      apply hind; intro x hx
      by_cases hxp : x = p
      · rw [hxp]; simp [update, show p ≠ M + 1 by omega, show p ≠ M + 3 by omega]
      · simp [update, hxp, show x ≠ M + 1 by omega, show x ≠ M + 3 by omega]
    exact ⟨by rcases hdep_e1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩,
           pin1_rule (a := true) (need := B_H + 2) hdep_e1 (by rw [hred]; exact hnc_F) (by rw [hred]; simpa using hlb_F)⟩
  have hlb4 : FcLB (tailStep0 H p M) (B_H + 4) :=
    split2_rule (need := B_H + 4) hdep_xl hbr0.1 hbr1.1
      (fcLB_mono hbr0.2 (by omega)) (fcLB_mono hbr1.2 (by omega))
  have hind' : DependsOnlyBelow (tailStep0 H p M) (M + 4) := by
    intro e1 e2 hag
    simp only [tailStep0]
    have hHeq : H (update e1 p (e1 p || e1 (M + 2))) = H (update e2 p (e2 p || e2 (M + 2))) := by
      apply hind; intro y hy
      by_cases hyp : y = p
      · rw [hyp]; simp [update, hag p (by omega), hag (M + 2) (by omega)]
      · simp [update, hyp, hag y (by omega)]
    rw [hHeq, hag (M + 1) (by omega), hag (M + 2) (by omega), hag (M + 3) (by omega)]
  have htrue' : tailStep0 H p M (fun _ => true) = true := by
    simp only [tailStep0, Bool.or_true, Bool.and_true]
    have : update (fun _ => true) p true = (fun _ => true) := by
      funext y; by_cases h : y = p <;> simp [update, h]
    rw [this, htrue]
  exact ⟨hlb4, hind', hdep_xl, htrue'⟩

/-- **`tailStep` Lower Bound (`+5`) and Invariant Preservation:**
    `PIN_1(x_c = false)` (`+1`) on top of `tailStep0_lb_and_inv` (`+4`)! -/
theorem tailStep_lb_and_inv {H : BoolFn Nat} {p M B_H : Nat}
    (hpM : p < M)
    (hind : DependsOnlyBelow H M)
    (hdep : DependsOn H p)
    (htrue : H (fun _ => true) = true)
    (hlb : FcLB H B_H) :
    FcLB (tailStep H p M) (B_H + 5) ∧
    DependsOnlyBelow (tailStep H p M) (M + 4) ∧
    DependsOn (tailStep H p M) (M + 1) ∧
    tailStep H p M (fun _ => true) = true := by
  have ⟨hlb4, _, hdep0_xl, _⟩ := tailStep0_lb_and_inv hpM hind hdep htrue hlb
  have hres0 : restrictFn (tailStep H p M) M false = tailStep0 H p M := by
    funext env; simp only [restrictFn, tailStep, tailStep0, update, ite_true, Bool.false_or,
                           show M + 1 ≠ M by omega, show M + 2 ≠ M by omega, show M + 3 ≠ M by omega, ite_false]
    congr 2
    apply hind; intro x hx
    by_cases hxp : x = p
    · rw [hxp]; simp [update, show p ≠ M by omega]
    · simp [update, hxp, show x ≠ M by omega]
  have hdep_xc : DependsOn (tailStep H p M) M := by
    refine ⟨update (update (fun _ => true) (M + 2) false) (M + 3) false, ?_⟩
    have h0 : tailStep H p M (update (update (update (fun _ => true) (M + 2) false) (M + 3) false) M false) = false := by
      simp [tailStep, update]
    have h1 : tailStep H p M (update (update (update (fun _ => true) (M + 2) false) (M + 3) false) M true) = true := by
      let env1 := update (update (update (fun _ => true) (M + 2) false) (M + 3) false) M true
      have hH : H (update env1 p (env1 p || env1 (M + 2))) = H (fun _ => true) := by
        apply hind; intro x hx
        by_cases hxp : x = p
        · rw [hxp]; simp [env1, update, show p ≠ M by omega, show p ≠ M + 2 by omega, show p ≠ M + 3 by omega]
        · simp [env1, update, hxp, show x ≠ M by omega, show x ≠ M + 2 by omega, show x ≠ M + 3 by omega]
      change H (update env1 p (env1 p || env1 (M + 2))) &&
             (env1 M || env1 (M + 2) || env1 (M + 3)) &&
             (env1 (M + 1) || env1 (M + 3)) = true
      rw [hH, htrue]
      simp [env1, update]
    rw [h0, h1]; simp
  have hnc0 : NonConst (tailStep0 H p M) := by rcases hdep0_xl with ⟨e, hne⟩; exact ⟨_, _, hne⟩
  have hlb5 : FcLB (tailStep H p M) (B_H + 5) :=
    pin1_rule (a := false) (need := B_H + 5) hdep_xc (by rw [hres0]; exact hnc0)
      (by rw [hres0]; simpa using hlb4)
  have hind' : DependsOnlyBelow (tailStep H p M) (M + 4) := by
    intro e1 e2 hag
    simp only [tailStep]
    have hHeq : H (update e1 p (e1 p || e1 (M + 2))) = H (update e2 p (e2 p || e2 (M + 2))) := by
      apply hind; intro y hy
      by_cases hyp : y = p
      · rw [hyp]; simp [update, hag p (by omega), hag (M + 2) (by omega)]
      · simp [update, hyp, hag y (by omega)]
    rw [hHeq, hag M (by omega), hag (M + 1) (by omega), hag (M + 2) (by omega), hag (M + 3) (by omega)]
  have hdep_xl : DependsOn (tailStep H p M) (M + 1) := by
    rcases hdep0_xl with ⟨e, hne⟩
    refine ⟨update e M false, ?_⟩
    rw [← hres0] at hne
    unfold restrictFn at hne
    rw [update_comm e (show M ≠ M + 1 by omega), update_comm e (show M ≠ M + 1 by omega)]
    exact hne
  have htrue' : tailStep H p M (fun _ => true) = true := by
    simp only [tailStep, Bool.or_true, Bool.and_true]
    have : update (fun _ => true) p true = (fun _ => true) := by
      funext y; by_cases h : y = p <;> simp [update, h]
    rw [this, htrue]
  exact ⟨hlb5, hind', hdep_xl, htrue'⟩

/-- Iterated `k` protected `K_{1,1}^{tail}` attachments starting at `(p, M)`:
    each step `t = 0 .. k - 1` adds 4 variables `M + 4*t .. M + 4*t + 3` (`x_c, x_l, e_0, e_1`),
    attaching to `p` (for `t = 0`) or the previous leaf switch `M + 4*(t - 1) + 1` (for `t ≥ 1`). -/
def iterTail (H : BoolFn Nat) (p M : Nat) : Nat → BoolFn Nat
  | 0 => H
  | k + 1 => tailStep (iterTail H p M k) (if k = 0 then p else M + 4 * (k - 1) + 1) (M + 4 * k)

/-- Same as `iterTail`, except step `t = 0` uses `tailStep0` (unprotected first center)! -/
def iterTailPin0 (H : BoolFn Nat) (p M : Nat) : Nat → BoolFn Nat
  | 0 => H
  | 1 => tailStep0 H p M
  | k + 2 => tailStep (iterTailPin0 H p M (k + 1)) (M + 4 * k + 1) (M + 4 * (k + 1))

theorem iterTail_lb_and_inv {H : BoolFn Nat} {p M B_H : Nat}
    (hpM : p < M) (hind : DependsOnlyBelow H M)
    (hdep : DependsOn H p) (htrue : H (fun _ => true) = true) (hlb : FcLB H B_H) :
    ∀ k : Nat,
      FcLB (iterTail H p M k) (B_H + 5 * k) ∧
      DependsOnlyBelow (iterTail H p M k) (M + 4 * k) ∧
      DependsOn (iterTail H p M k) (if k = 0 then p else M + 4 * (k - 1) + 1) ∧
      iterTail H p M k (fun _ => true) = true := by
  intro k
  induction k with
  | zero => simpa [iterTail] using ⟨hlb, hind, hdep, htrue⟩
  | succ k ih =>
    rcases ih with ⟨hlb_k, hind_k, hdep_k, htrue_k⟩
    have hpk_lt : (if k = 0 then p else M + 4 * (k - 1) + 1) < M + 4 * k := by split <;> omega
    have hstep := tailStep_lb_and_inv hpk_lt hind_k hdep_k htrue_k hlb_k
    have h4 : M + 4 * k + 4 = M + 4 * (k + 1) := by omega
    have h5 : B_H + 5 * k + 5 = B_H + 5 * (k + 1) := by omega
    refine ⟨?_, ?_, ?_, hstep.2.2.2⟩
    · simpa [iterTail, h5] using hstep.1
    · intro e1 e2 hag; exact hstep.2.1 e1 e2 (fun x hx => hag x (by omega))
    · simpa [iterTail] using hstep.2.2.1

theorem iterTailPin0_lb_and_inv {H : BoolFn Nat} {p M B_H : Nat}
    (hpM : p < M) (hind : DependsOnlyBelow H M)
    (hdep : DependsOn H p) (htrue : H (fun _ => true) = true) (hlb : FcLB H B_H) :
    ∀ k : Nat, 1 ≤ k →
      FcLB (iterTailPin0 H p M k) (B_H + 5 * k - 1) ∧
      DependsOnlyBelow (iterTailPin0 H p M k) (M + 4 * k) ∧
      DependsOn (iterTailPin0 H p M k) (M + 4 * (k - 1) + 1) ∧
      iterTailPin0 H p M k (fun _ => true) = true := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      have h0 := tailStep0_lb_and_inv hpM hind hdep htrue hlb
      refine ⟨fcLB_mono h0.1 (by omega), ?_, ?_, h0.2.2.2⟩
      · intro e1 e2 hag; exact h0.2.1 e1 e2 (fun x hx => hag x (by omega))
      · simpa [iterTailPin0] using h0.2.2.1
    | succ k' =>
      rcases ih (by omega) with ⟨hlb_k, hind_k, hdep_k, htrue_k⟩
      have hdep_k' : DependsOn (iterTailPin0 H p M (k' + 1)) (M + 4 * k' + 1) := by
        simpa using hdep_k
      have hstep := tailStep_lb_and_inv (p := M + 4 * k' + 1) (M := M + 4 * (k' + 1)) (by omega)
        hind_k hdep_k' htrue_k hlb_k
      refine ⟨fcLB_mono hstep.1 (by omega), ?_, ?_, hstep.2.2.2⟩
      · intro e1 e2 hag; exact hstep.2.1 e1 e2 (fun x hx => hag x (by omega))
      · simpa [iterTailPin0] using hstep.2.2.1

/-- Explicit semantic characterization of `iterTail H p M k` (for `DependsOnlyBelow H M`). -/
theorem iterTail_iff {H : BoolFn Nat} {p M : Nat}
    (hpM : p < M) (hind : DependsOnlyBelow H M) :
    ∀ (k : Nat) (env : Nat → Bool),
      iterTail H p M k env = true ↔
        H (update env p (if k = 0 then env p else env p || env (M + 2))) = true ∧
        (∀ t < k, (env (M + 4 * t) = true ∨ env (M + 4 * t + 2) = true ∨ env (M + 4 * t + 3) = true)) ∧
        (∀ t < k, env (M + 4 * t + 1) = true ∨ env (M + 4 * t + 3) = true ∨
                  (t + 1 < k ∧ env (M + 4 * (t + 1) + 2) = true)) := by
  intro k
  induction k with
  | zero =>
    intro env
    have hupd : update env p (env p) = env := by funext x; by_cases h : x = p <;> simp [update, h]
    simp [iterTail, hupd]
  | succ k ih =>
    intro env
    simp only [iterTail, tailStep, Bool.and_eq_true, Bool.or_eq_true, ih]
    cases k with
    | zero =>
      have hupd0 : update (update env p (env p || env (M + 2))) p
          (update env p (env p || env (M + 2)) p) = update env p (env p || env (M + 2)) := by
        funext x; by_cases h : x = p <;> simp [update, h]
      simp only [ite_true, Nat.mul_zero, Nat.add_zero, hupd0, Nat.not_lt_zero, false_and, or_false]
      constructor
      · rintro ⟨⟨⟨hH, _, _⟩, hc⟩, hl⟩
        refine ⟨by simpa using hH, fun t ht => ?_, fun t ht => ?_⟩
        · have ht0 : t = 0 := by omega
          subst ht0
          rcases hc with (a | b) | c
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr c)
        · have ht0 : t = 0 := by omega
          subst ht0; rcases hl with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro ⟨hH, hc, hl⟩
        refine ⟨⟨⟨by simpa using hH, fun _ ht => False.elim ht, fun _ ht => False.elim ht⟩,
                 ?_⟩, ?_⟩
        · rcases hc 0 (Nat.zero_lt_one) with a | b | c
          · exact Or.inl (Or.inl a)
          · exact Or.inl (Or.inr b)
          · exact Or.inr c
        · rcases hl 0 (Nat.zero_lt_one) with h | h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · omega
    | succ k' =>
      have hprev_ne_p : p ≠ M + 4 * k' + 1 := by omega
      have hprev_ne_e0 : M + 2 ≠ M + 4 * k' + 1 := by omega
      have hH_same :
          H (update (update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2))) p
              (update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2)) p ||
               update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2)) (M + 2))) =
          H (update env p (env p || env (M + 2))) := by
        apply hind; intro x hx
        by_cases hxp : x = p
        · rw [hxp]; simp [update, hprev_ne_p, hprev_ne_e0]
        · simp [update, hxp, show x ≠ M + 4 * k' + 1 by omega]
      simp only [show k' + 1 ≠ 0 by omega, show k' + 1 + 1 ≠ 0 by omega, ite_false,
                 Nat.add_sub_cancel, hH_same]
      constructor
      · rintro ⟨⟨⟨hH, hc_old, hl_old⟩, hc_new⟩, hl_new⟩
        refine ⟨hH, fun t ht => ?_, fun t ht => ?_⟩
        · by_cases htl : t < k' + 1
          · have hct := hc_old t htl
            simp only [update, show M + 4 * t ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 2 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega, ite_false] at hct
            exact hct
          · have hteq : t = k' + 1 := by omega
            subst hteq
            rcases hc_new with (a | b) | c
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr c)
        · by_cases htl : t < k' + 1
          · have hlt := hl_old t htl
            by_cases htk : t = k'
            · subst htk
              simp only [update, ite_true, show M + 4 * t + 3 ≠ M + 4 * t + 1 by omega, ite_false,
                         Bool.or_eq_true] at hlt
              rcases hlt with (h1 | h2) | h3 | ⟨hbad, _⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨by omega, h2⟩)
              · exact Or.inr (Or.inl h3)
              · omega
            · simp only [update, show M + 4 * t + 1 ≠ M + 4 * k' + 1 by omega,
                         show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega,
                         show M + 4 * (t + 1) + 2 ≠ M + 4 * k' + 1 by omega, ite_false] at hlt
              rcases hlt with h1 | h2 | ⟨_, h3b⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨by omega, h3b⟩)
          · have hteq : t = k' + 1 := by omega
            subst hteq
            rcases hl_new with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
      · rintro ⟨hH, hc, hl⟩
        refine ⟨⟨⟨hH, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩, ?_⟩
        · have hct := hc t (by omega)
          simp only [update, show M + 4 * t ≠ M + 4 * k' + 1 by omega,
                     show M + 4 * t + 2 ≠ M + 4 * k' + 1 by omega,
                     show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega, ite_false]
          exact hct
        · have hlt := hl t (by omega)
          by_cases htk : t = k'
          · subst htk
            simp only [update, ite_true, show M + 4 * t + 3 ≠ M + 4 * t + 1 by omega, ite_false, Bool.or_eq_true]
            rcases hlt with h1 | h2 | ⟨_, h3⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr h3)
          · simp only [update, show M + 4 * t + 1 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * (t + 1) + 2 ≠ M + 4 * k' + 1 by omega, ite_false]
            rcases hlt with h1 | h2 | ⟨_, h3⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨by omega, h3⟩)
        · rcases hc (k' + 1) (by omega) with a | b | c
          · exact Or.inl (Or.inl a)
          · exact Or.inl (Or.inr b)
          · exact Or.inr c
        · rcases hl (k' + 1) (by omega) with h1 | h2 | ⟨hbad, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · omega

/-- Explicit semantic characterization of `iterTailPin0 H p M k` for `k ≥ 1`. -/
theorem iterTailPin0_iff {H : BoolFn Nat} {p M : Nat}
    (hpM : p < M) (hind : DependsOnlyBelow H M) :
    ∀ (k : Nat), 1 ≤ k → ∀ (env : Nat → Bool),
      iterTailPin0 H p M k env = true ↔
        H (update env p (env p || env (M + 2))) = true ∧
        (env (M + 2) = true ∨ env (M + 3) = true) ∧
        (∀ t, 1 ≤ t → t < k → env (M + 4 * t) = true ∨ env (M + 4 * t + 2) = true ∨ env (M + 4 * t + 3) = true) ∧
        (∀ t < k, env (M + 4 * t + 1) = true ∨ env (M + 4 * t + 3) = true ∨
                  (t + 1 < k ∧ env (M + 4 * (t + 1) + 2) = true)) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ env
    cases k with
    | zero =>
      simp only [iterTailPin0, tailStep0, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨hH, hc⟩, hl⟩
        refine ⟨hH, hc, fun t ht1 ht2 => by omega, fun t ht => ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0; rcases hl with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro ⟨hH, hc, _, hl⟩
        refine ⟨⟨hH, hc⟩, ?_⟩
        rcases hl 0 (Nat.zero_lt_one) with h | h | ⟨hbad, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · omega
    | succ k' =>
      have hH_same :
          H (update (update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2))) p
              (update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2)) p ||
               update env (M + 4 * k' + 1) (env (M + 4 * k' + 1) || env (M + 4 * (k' + 1) + 2)) (M + 2))) =
          H (update env p (env p || env (M + 2))) := by
        apply hind; intro x hx
        by_cases hxp : x = p
        · rw [hxp]; simp [update, show p ≠ M + 4 * k' + 1 by omega, show M + 2 ≠ M + 4 * k' + 1 by omega]
        · simp [update, hxp, show x ≠ M + 4 * k' + 1 by omega]
      simp only [iterTailPin0, tailStep, Bool.and_eq_true, Bool.or_eq_true, ih (by omega), hH_same]
      simp only [update, show M + 2 ≠ M + 4 * k' + 1 by omega, show M + 3 ≠ M + 4 * k' + 1 by omega, ite_false]
      constructor
      · rintro ⟨⟨⟨hH, hc0, hc_old, hl_old⟩, hc_new⟩, hl_new⟩
        refine ⟨hH, hc0, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
        · by_cases htl : t < k' + 1
          · have hct := hc_old t ht1 htl
            simp only [show M + 4 * t ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 2 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega, ite_false] at hct
            exact hct
          · have hteq : t = k' + 1 := by omega
            subst hteq
            rcases hc_new with (a | b) | c
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr c)
        · by_cases htl : t < k' + 1
          · have hlt := hl_old t htl
            by_cases htk : t = k'
            · subst htk
              simp only [ite_true, show M + 4 * t + 3 ≠ M + 4 * t + 1 by omega, ite_false, Bool.or_eq_true] at hlt
              rcases hlt with (h1 | h2) | h3 | ⟨hbad, _⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨by omega, h2⟩)
              · exact Or.inr (Or.inl h3)
              · omega
            · simp only [show M + 4 * t + 1 ≠ M + 4 * k' + 1 by omega,
                         show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega,
                         show M + 4 * (t + 1) + 2 ≠ M + 4 * k' + 1 by omega, ite_false] at hlt
              rcases hlt with h1 | h2 | ⟨_, h3⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨by omega, h3⟩)
          · have hteq : t = k' + 1 := by omega
            subst hteq
            rcases hl_new with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
      · rintro ⟨hH, hc0, hc, hl⟩
        refine ⟨⟨⟨hH, hc0, fun t ht1 ht2 => ?_, fun t ht => ?_⟩, ?_⟩, ?_⟩
        · have hct := hc t ht1 (by omega)
          simp only [show M + 4 * t ≠ M + 4 * k' + 1 by omega,
                     show M + 4 * t + 2 ≠ M + 4 * k' + 1 by omega,
                     show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega, ite_false]
          exact hct
        · have hlt := hl t (by omega)
          by_cases htk : t = k'
          · subst htk
            simp only [ite_true, show M + 4 * t + 3 ≠ M + 4 * t + 1 by omega, ite_false, Bool.or_eq_true]
            rcases hlt with h1 | h2 | ⟨_, h3⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl (Or.inr h3)
          · simp only [show M + 4 * t + 1 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * t + 3 ≠ M + 4 * k' + 1 by omega,
                       show M + 4 * (t + 1) + 2 ≠ M + 4 * k' + 1 by omega, ite_false]
            rcases hlt with h1 | h2 | ⟨_, h3⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨by omega, h3⟩)
        · rcases hc (k' + 1) (by omega) (by omega) with a | b | c
          · exact Or.inl (Or.inl a)
          · exact Or.inl (Or.inr b)
          · exact Or.inr c
        · rcases hl (k' + 1) (by omega) with h1 | h2 | ⟨hbad, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · omega

/-! ============================================================================
    SECTION 2: Universal Even-Cycle Petal Attachment Theorem (Round 5 Theorem 6)
    ============================================================================ -/

/-- Attach an even cycle `C_{2q}` (`q ≥ 2`) at protected hub `v < G.n` of `G`:
    - New vertices: `G.n + 0, ..., G.n + (2 * q - 2)` (`2 * q - 1` internal cycle vertices `u_1 .. u_{2q-1}`).
    - New edges (`2 * q` total, starting at index `G.edges.length`):
      - `0`: `(v, G.n)` (`e_0`)
      - `1 + i` (`i < 2 * q - 2`): `(G.n + i, G.n + i + 1)` (`e_{i+1}`)
      - `2 * q - 1`: `(G.n + 2 * q - 2, v)` (`e_{2q-1}`). -/
def attachEvenCycle (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q) : FinGraph where
  n := G.n + (2 * q - 1)
  edges := G.edges ++
    ((v, G.n) :: ((List.range (2 * q - 2)).map (fun i => (G.n + i, G.n + i + 1))) ++ [(G.n + (2 * q - 2), v)])
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with hG | hC
    · have := G.wf_lt e hG; omega
    · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hC
      rcases hC with (rfl | ⟨i, hi, rfl⟩) | rfl <;> omega
  wf_nodup := by
    have hnd_mid : ((List.range (2 * q - 2)).map (fun i => (G.n + i, G.n + i + 1))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (G.n + i, G.n + i + 1))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have : b = a := by have := congrArg Prod.fst hab; omega
          exact h.1 (this ▸ hb)
      exact haux _ List.nodup_range
    have hnd_new : ((v, G.n) :: ((List.range (2 * q - 2)).map (fun i => (G.n + i, G.n + i + 1))) ++ [(G.n + (2 * q - 2), v)]).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, by simp, fun e1 h1 e2 h2 => ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_mid⟩
        rcases List.mem_map.mp hm with ⟨i, _, hi⟩
        have := congrArg Prod.fst hi; omega
      · simp only [List.mem_singleton] at h2; subst h2
        simp only [List.mem_cons, List.mem_map] at h1
        intro heq; rcases h1 with rfl | ⟨i, _, rfl⟩
        · have := congrArg Prod.fst heq; omega
        · have := congrArg Prod.snd heq; omega
    refine List.nodup_append.mpr ⟨G.wf_nodup, hnd_new, fun e1 h1 e2 h2 heq => ?_⟩
    subst heq
    have h1lt := G.wf_lt e1 h1
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h2
    rcases h2 with (rfl | ⟨i, _, rfl⟩) | rfl <;> omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with hG | hC <;> rcases hrev with hG' | hC'
    · exact G.wf_no_rev e hG hG'
    · have hlt := G.wf_lt e hG
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hC'
      rcases hC' with (h | ⟨i, _, h⟩) | h
      · have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega
      · have := congrArg Prod.fst h; omega
      · have := congrArg Prod.fst h; omega
    · have hlt := G.wf_lt (e.2, e.1) hG'
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hC
      rcases hC with (rfl | ⟨i, _, rfl⟩) | rfl <;> omega
    · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hC hC'
      rcases hC with (rfl | ⟨i, hi, rfl⟩) | rfl <;> rcases hC' with (h | ⟨j, hj, h⟩) | h
      · have := congrArg Prod.fst h; omega
      · have := congrArg Prod.snd h; omega
      · have := congrArg Prod.fst h; omega
      · have := congrArg Prod.fst h; omega
      · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; omega
      · have := congrArg Prod.snd h; omega
      · have := congrArg Prod.snd h; omega
      · have := congrArg Prod.fst h; omega
      · have := congrArg Prod.fst h; omega

theorem attachEvenCycle_edges_len (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q) :
    (attachEvenCycle G v hv q hq).edges.length = G.edges.length + 2 * q := by
  simp [attachEvenCycle]; omega

theorem attachEvenCycle_edge_old (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    {j : Nat} (hj : j < G.edges.length) (hj' : j < (attachEvenCycle G v hv q hq).edges.length) :
    (attachEvenCycle G v hv q hq).edges[j]'hj' = G.edges[j]'hj := by
  simp only [attachEvenCycle]
  exact List.getElem_append_left hj

theorem attachEvenCycle_edge_e0 (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    (h : G.edges.length < (attachEvenCycle G v hv q hq).edges.length) :
    (attachEvenCycle G v hv q hq).edges[G.edges.length]'h = (v, G.n) := by
  simp only [attachEvenCycle]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

theorem attachEvenCycle_edge_mid (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    {i : Nat} (hi : i < 2 * q - 2)
    (h : G.edges.length + 1 + i < (attachEvenCycle G v hv q hq).edges.length) :
    (attachEvenCycle G v hv q hq).edges[G.edges.length + 1 + i]'h = (G.n + i, G.n + i + 1) := by
  simp only [attachEvenCycle]
  rw [List.getElem_append_right (by omega)]
  have hsub : G.edges.length + 1 + i - G.edges.length = i + 1 := by omega
  simp only [hsub, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; exact hi)]
  simp

theorem attachEvenCycle_edge_last (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    (h : G.edges.length + (2 * q - 1) < (attachEvenCycle G v hv q hq).edges.length) :
    (attachEvenCycle G v hv q hq).edges[G.edges.length + (2 * q - 1)]'h = (G.n + (2 * q - 2), v) := by
  simp only [attachEvenCycle]
  rw [List.getElem_append_right (by omega)]
  have hsub : G.edges.length + (2 * q - 1) - G.edges.length = (2 * q - 2) + 1 := by omega
  simp only [hsub, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Exact semantic characterization of `protectedFn (attachEvenCycle G v hv q hq)`. -/
theorem protectedFn_attachEvenCycle_iff (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    (env : Nat → Bool) :
    let N := G.n + (2 * q - 1)
    let E := G.edges.length
    let eVar := fun idx => N + E + idx
    protectedFn (attachEvenCycle G v hv q hq) env = true ↔
      (∀ w < G.n, w ≠ v →
        env w = true ∨ ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) w = true ∧ env (N + j) = true) ∧
      (env v = true ∨ env (eVar 0) = true ∨ env (eVar (2 * q - 1)) = true ∨
        ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) v = true ∧ env (N + j) = true) ∧
      (∀ i < 2 * q - 1, env (G.n + i) = true ∨ env (eVar i) = true ∨ env (eVar (i + 1)) = true) := by
  intro N E eVar
  rw [protectedFn_iff]
  have hN : (attachEvenCycle G v hv q hq).n = N := rfl
  have hE : (attachEvenCycle G v hv q hq).edges.length = E + 2 * q := attachEvenCycle_edges_len G v hv q hq
  constructor
  · intro hall
    refine ⟨fun w hw hwv => ?_, ?_, fun i hi => ?_⟩
    · rcases hall w (by omega) with hsw | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hsw
      · by_cases hjE : j < E
        · rw [attachEvenCycle_edge_old G v hv q hq hjE hj] at hinc
          exact Or.inr ⟨j, hjE, hinc, hev⟩
        · exfalso
          by_cases hj0 : j = E
          · subst j; rw [attachEvenCycle_edge_e0] at hinc; simp [edgeIncident] at hinc; omega
          · by_cases hjl : j = E + (2 * q - 1)
            · subst j; rw [attachEvenCycle_edge_last] at hinc; simp [edgeIncident] at hinc; omega
            · have hi' : j - E - 1 < 2 * q - 2 := by omega
              have hjeq : j = E + 1 + (j - E - 1) := by omega
              have he := attachEvenCycle_edge_mid G v hv q hq hi' (by omega)
              have hinc' : edgeIncident ((attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega)) w = true := by
                have hidx : (attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega) =
                            (attachEvenCycle G v hv q hq).edges[j]'hj := by congr 1; omega
                rw [hidx]; exact hinc
              rw [he] at hinc'; simp [edgeIncident] at hinc'; omega
    · rcases hall v (by omega) with hsw | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hsw
      · by_cases hjE : j < E
        · rw [attachEvenCycle_edge_old G v hv q hq hjE hj] at hinc
          exact Or.inr (Or.inr (Or.inr ⟨j, hjE, hinc, hev⟩))
        · by_cases hj0 : j = E
          · subst j; exact Or.inr (Or.inl (by simpa [eVar, hN] using hev))
          · by_cases hjl : j = E + (2 * q - 1)
            · subst j; exact Or.inr (Or.inr (Or.inl (by simpa [eVar, hN, Nat.add_assoc] using hev)))
            · exfalso
              have hi' : j - E - 1 < 2 * q - 2 := by omega
              have he := attachEvenCycle_edge_mid G v hv q hq hi' (by omega)
              have hinc' : edgeIncident ((attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega)) v = true := by
                have hidx : (attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega) =
                            (attachEvenCycle G v hv q hq).edges[j]'hj := by congr 1; omega
                rw [hidx]; exact hinc
              rw [he] at hinc'; simp [edgeIncident] at hinc'; omega
    · rcases hall (G.n + i) (by omega) with hsw | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hsw
      · by_cases hjE : j < E
        · exfalso
          rw [attachEvenCycle_edge_old G v hv q hq hjE hj] at hinc
          have hlt := G.wf_lt _ (List.getElem_mem hjE)
          simp [edgeIncident] at hinc; omega
        · by_cases hj0 : j = E
          · subst j
            rw [attachEvenCycle_edge_e0] at hinc; simp [edgeIncident] at hinc
            have hi0 : i = 0 := by omega
            subst hi0; exact Or.inr (Or.inl (by simpa [eVar, hN] using hev))
          · by_cases hjl : j = E + (2 * q - 1)
            · subst j
              rw [attachEvenCycle_edge_last] at hinc; simp [edgeIncident] at hinc
              have hil : i = 2 * q - 2 := by omega
              subst hil; exact Or.inr (Or.inr (by simpa [eVar, hN, Nat.add_assoc, show 2 * q - 2 + 1 = 2 * q - 1 by omega] using hev))
            · have hr : j - E - 1 < 2 * q - 2 := by omega
              have he := attachEvenCycle_edge_mid G v hv q hq hr (by omega)
              have hinc' : edgeIncident ((attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega)) (G.n + i) = true := by
                have hidx : (attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega) =
                            (attachEvenCycle G v hv q hq).edges[j]'hj := by congr 1; omega
                rw [hidx]; exact hinc
              rw [he] at hinc'; simp [edgeIncident] at hinc'
              rcases hinc' with h1 | h2
              · have : j = E + (i + 1) := by omega
                exact Or.inr (Or.inr (by simpa [eVar, hN, Nat.add_assoc, this] using hev))
              · have : j = E + i := by omega
                exact Or.inr (Or.inl (by simpa [eVar, hN, Nat.add_assoc, this] using hev))
  · rintro ⟨hold, hv_cl, hcyc⟩ u hu
    by_cases huG : u < G.n
    · by_cases huv : u = v
      · subst huv
        rcases hv_cl with hsw | he0 | hel | ⟨j, hj, hinc, hev⟩
        · exact Or.inl hsw
        · exact Or.inr ⟨E, by omega, by rw [attachEvenCycle_edge_e0]; simp [edgeIncident], by simpa [eVar, hN] using he0⟩
        · exact Or.inr ⟨E + (2 * q - 1), by omega, by rw [attachEvenCycle_edge_last]; simp [edgeIncident], by simpa [eVar, hN, Nat.add_assoc] using hel⟩
        · exact Or.inr ⟨j, by omega, by rw [attachEvenCycle_edge_old G u hv q hq hj]; exact hinc, hev⟩
      · rcases hold u huG huv with hsw | ⟨j, hj, hinc, hev⟩
        · exact Or.inl hsw
        · exact Or.inr ⟨j, by omega, by rw [attachEvenCycle_edge_old G v hv q hq hj]; exact hinc, hev⟩
    · have hi : u - G.n < 2 * q - 1 := by omega
      have hueq : G.n + (u - G.n) = u := by omega
      rcases hcyc (u - G.n) hi with hsw | hei | hei1
      · exact Or.inl (by rwa [hueq] at hsw)
      · by_cases hi0 : u - G.n = 0
        · have hu0 : u = G.n := by omega
          subst hu0
          exact Or.inr ⟨E, by omega, by rw [attachEvenCycle_edge_e0]; simp [edgeIncident],
            by simpa [eVar, hN, hi0] using hei⟩
        · have hr : u - G.n - 1 < 2 * q - 2 := by omega
          refine Or.inr ⟨E + 1 + (u - G.n - 1), by omega, ?_, ?_⟩
          · rw [attachEvenCycle_edge_mid G v hv q hq hr]; simp [edgeIncident]; omega
          · simpa [eVar, hN, Nat.add_assoc, show E + 1 + (u - G.n - 1) = E + (u - G.n) by omega] using hei
      · by_cases hil : u - G.n = 2 * q - 2
        · refine Or.inr ⟨E + (2 * q - 1), by omega, ?_, ?_⟩
          · rw [attachEvenCycle_edge_last]; simp [edgeIncident]; omega
          · simpa [eVar, hN, Nat.add_assoc, show u - G.n + 1 = 2 * q - 1 by omega] using hei1
        · have hr : u - G.n < 2 * q - 2 := by omega
          refine Or.inr ⟨E + 1 + (u - G.n), by omega, ?_, ?_⟩
          · rw [attachEvenCycle_edge_mid G v hv q hq hr]; simp [edgeIncident]; omega
          · simpa [eVar, hN, Nat.add_assoc, show E + 1 + (u - G.n) = E + (u - G.n + 1) by omega] using hei1

/-- **Round 5 Theorem 6 (`even_cycle_petal_lb`):**
    Attaching a protected even cycle `C_{2q}` (`q ≥ 2`) at ANY protected vertex `v < G.n` of ANY
    graph `G` with `FcLB (protectedFn G) B_G` increases `FcLB` by at least `+(5 * q - 1)`! -/
theorem even_cycle_petal_lb (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    {B_G : Nat} (hlb : FcLB (protectedFn G) B_G) :
    FcLB (protectedFn (attachEvenCycle G v hv q hq)) (B_G + (5 * q - 1)) := by
  let G' := attachEvenCycle G v hv q hq
  let N := G.n + (2 * q - 1)
  let E := G.edges.length
  let M := G.n + E
  let eVar : Nat → Nat := fun idx => N + E + idx
  let f := protectedFn G'
  -- Helper properties of `protectedFn G`:
  have hG_ind : DependsOnlyBelow (protectedFn G) M := by
    intro e1 e2 hag
    apply Bool.eq_iff_iff.mpr; rw [protectedFn_iff, protectedFn_iff]
    constructor <;> intro h w hw
    · rcases h w hw with h1 | ⟨j, hj, hinc, h2⟩
      · exact Or.inl (by rwa [← hag w (by omega)])
      · exact Or.inr ⟨j, hj, hinc, by rwa [← hag (G.n + j) (by omega)]⟩
    · rcases h w hw with h1 | ⟨j, hj, hinc, h2⟩
      · exact Or.inl (by rwa [hag w (by omega)])
      · exact Or.inr ⟨j, hj, hinc, by rwa [hag (G.n + j) (by omega)]⟩
  have hG_dep_v : DependsOn (protectedFn G) v := protectedFn_dependsOn_switch hv
  have hG_true : protectedFn G (fun _ => true) = true := by
    rw [protectedFn_iff]; intro _ _; exact Or.inl rfl
  -- Step 0: `u_1 = G.n` is essential in `f`!
  have hdep_u1 : DependsOn f G.n := protectedFn_dependsOn_switch (G := G') (by simp [G', attachEvenCycle]; omega)
  -- Helper: `protectedFn G` rewritten in terms of `G'` variables!
  have hG_clause_iff : ∀ (eG : Nat → Bool),
      protectedFn G eG = true ↔
        (∀ w < G.n, w ≠ v →
          eG w = true ∨ ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) w = true ∧ eG (G.n + j) = true) ∧
        (eG v = true ∨ ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) v = true ∧ eG (G.n + j) = true) := by
    intro eG; rw [protectedFn_iff]
    constructor
    · intro h; exact ⟨fun w hw _ => h w hw, h v hv⟩
    · rintro ⟨h1, h2⟩ w hw; by_cases hwv : w = v; subst hwv; exact h2; exact h1 w hw hwv
  -- ========================
  -- BRANCH 1 (`x_{u_1} = true`): `PIN_1(e_0 = false)` + `PIN_1(e_1 = false)` → `iterTail (protectedFn G) v M (q - 1)`!
  -- ========================
  have hbr1 : NonConst (restrictFn f G.n true) ∧ FcLB (restrictFn f G.n true) (B_G + 5 * q - 3) := by
    -- Map `G'` vars to `iterTail (protectedFn G) v M (q - 1)` vars:
    --   - old switch `w < G.n` ↦ `w`
    --   - old edge `N + j` (`j < E`) ↦ `G.n + j`
    --   - reversed path vertices `u_{2q-1} .. u_2`: for `t = 0 .. q - 2`:
    --     - `u_{2q - 1 - 2t}` = `G.n + (2*q - 2 - 2*t)` ↦ `M + 4 * t` (`x_c` of tail `t`)
    --     - `u_{2q - 2 - 2t}` = `G.n + (2*q - 3 - 2*t)` ↦ `M + 4 * t + 1` (`x_l` of tail `t`)
    --     - `e_{2q - 1 - 2t}` = `eVar (2*q - 1 - 2*t)` ↦ `M + 4 * t + 2` (`e_0` of tail `t`)
    --     - `e_{2q - 2 - 2t}` = `eVar (2*q - 2 - 2*t)` ↦ `M + 4 * t + 3` (`e_1` of tail `t`)
    let ψ1 : Nat → Nat := fun x =>
      if x < G.n then x
      else if G.n + 1 ≤ x ∧ x < N then
        let pos := 2 * q - 2 - (x - G.n)  -- `0 .. 2*q - 3` (`0` = `u_{2q-1}`, `2q-3` = `u_2`)
        M + 4 * (pos / 2) + (pos % 2)
      else if N ≤ x ∧ x < N + E then G.n + (x - N)
      else if N + E + 2 ≤ x ∧ x < N + E + 2 * q then
        let pos := 2 * q - 1 - (x - (N + E)) -- `0 .. 2*q - 3` (`0` = `e_{2q-1}`, `2q-3` = `e_2`)
        M + 4 * (pos / 2) + 2 + (pos % 2)
      else 0
    let H1 := iterTail (protectedFn G) v M (q - 1)
    have heq1 : ∀ env, restrictFn (restrictFn (restrictFn f G.n true) (eVar 0) false) (eVar 1) false (fun x => env (ψ1 x)) = H1 env := by
      intro env; apply Bool.eq_iff_iff.mpr
      rw [restrictFn, restrictFn, restrictFn]
      simp only [f, G', protectedFn_attachEvenCycle_iff]
      rw [iterTail_iff (by omega) hG_ind, hG_clause_iff]
      have hψ_w : ∀ w < G.n, ψ1 w = w := fun w hw => by simp [ψ1, hw]
      have hψ_oldE : ∀ j < E, ψ1 (N + j) = G.n + j := fun j hj => by
        simp [ψ1, show ¬ (N + j < G.n) by omega, show ¬ (N + j < N) by omega,
              show N + j < N + E by omega]
      have hψ_u : ∀ k, 1 ≤ k → k < 2 * q - 1 →
          ψ1 (G.n + k) = M + 4 * ((2 * q - 2 - k) / 2) + (2 * q - 2 - k) % 2 := fun k hk1 hk2 => by
        simp [ψ1, show ¬ (G.n + k < G.n) by omega, hk1, show G.n + k < N by omega]
      have hψ_e : ∀ k, 2 ≤ k → k < 2 * q →
          ψ1 (eVar k) = M + 4 * ((2 * q - 1 - k) / 2) + 2 + (2 * q - 1 - k) % 2 := fun k hk1 hk2 => by
        simp [ψ1, eVar, show ¬ (N + E + k < G.n) by omega, show ¬ (N + E + k < N) by omega,
              show ¬ (N + E + k < N + E) by omega, hk1, hk2]
      let e3 := update (update (update (fun x => env (ψ1 x)) (eVar 1) false) (eVar 0) false) G.n true
      have hupd_w : ∀ w < G.n, e3 w = env w := fun w hw => by
        simp only [e3, update, eVar]
        repeat (first | omega | split)
        rw [hψ_w w hw]
      have hupd_oldE : ∀ j < E, e3 (N + j) = env (G.n + j) := fun j hj => by
        simp only [e3, update, eVar]
        repeat (first | omega | split)
        rw [hψ_oldE j hj]
      have hupd_e0 : e3 (eVar 0) = false := by
        simp only [e3, update, eVar]; repeat (first | omega | rfl | split | simp at *)
      have hupd_e1 : e3 (eVar 1) = false := by
        simp only [e3, update, eVar]; repeat (first | omega | rfl | split | simp at *)
      have hupd_u0 : e3 (G.n + 0) = true := by
        simp only [e3, update]; split <;> first | rfl | omega
      have hupd_u : ∀ k, 1 ≤ k → k < 2 * q - 1 →
          e3 (G.n + k) = env (M + 4 * ((2 * q - 2 - k) / 2) + (2 * q - 2 - k) % 2) := fun k hk1 hk2 => by
        simp only [e3, update, eVar]
        repeat (first | omega | split)
        rw [hψ_u k hk1 hk2]
      have hupd_e : ∀ k, 2 ≤ k → k < 2 * q →
          e3 (eVar k) = env (M + 4 * ((2 * q - 1 - k) / 2) + 2 + (2 * q - 1 - k) % 2) := fun k hk1 hk2 => by
        simp only [e3, update, eVar]
        repeat (first | omega | split)
        rw [show ψ1 (N + E + k) = _ from hψ_e k hk1 hk2]
      have hq1_ne : q - 1 ≠ 0 := by omega
      change ((∀ w < G.n, w ≠ v → e3 w = true ∨ ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) w = true ∧ e3 (N + j) = true) ∧
              (e3 v = true ∨ e3 (eVar 0) = true ∨ e3 (eVar (2 * q - 1)) = true ∨
                ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) v = true ∧ e3 (N + j) = true) ∧
              (∀ i < 2 * q - 1, e3 (G.n + i) = true ∨ e3 (eVar i) = true ∨ e3 (eVar (i + 1)) = true)) ↔ _
      simp only [hq1_ne, ite_false, hupd_e0, Bool.false_eq_true, false_or, hupd_w v hv,
                 hupd_e (2 * q - 1) (by omega) (by omega), Nat.sub_self, Nat.zero_div, Nat.zero_mod,
                 Nat.mul_zero, Nat.add_zero]
      constructor
      · rintro ⟨hold, hv_cl, hcyc⟩
        refine ⟨⟨fun w hw hwv => ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
        · rcases hold w hw hwv with h1 | ⟨j, hj, hinc, h2⟩
          · rw [hupd_w w hw] at h1; exact Or.inl (by simp [update, hwv, h1])
          · rw [hupd_oldE j hj] at h2; exact Or.inr ⟨j, hj, hinc, by simp [update, show G.n + j ≠ v by omega, h2]⟩
        · rcases hv_cl with h1 | h2 | ⟨j, hj, hinc, h3⟩
          · exact Or.inl (by simp [update, h1])
          · exact Or.inl (by simp [update, h2])
          · rw [hupd_oldE j hj] at h3; exact Or.inr ⟨j, hj, hinc, by simp [update, show G.n + j ≠ v by omega, h3]⟩
        · -- Center of tail `t` = vertex `u_{2q - 1 - 2*t}` (`i = 2*q - 2 - 2*t`)!
          have hc := hcyc (2 * q - 2 - 2 * t) (by omega)
          rw [hupd_u (2 * q - 2 - 2 * t) (by omega) (by omega),
              hupd_e (2 * q - 2 - 2 * t) (by omega) (by omega),
              hupd_e (2 * q - 2 - 2 * t + 1) (by omega) (by omega)] at hc
          have h1 : (2 * q - 2 - (2 * q - 2 - 2 * t)) / 2 = t := by omega
          have h2 : (2 * q - 2 - (2 * q - 2 - 2 * t)) % 2 = 0 := by omega
          have h3 : (2 * q - 1 - (2 * q - 2 - 2 * t)) / 2 = t := by omega
          have h4 : (2 * q - 1 - (2 * q - 2 - 2 * t)) % 2 = 1 := by omega
          have h5 : (2 * q - 1 - (2 * q - 2 - 2 * t + 1)) / 2 = t := by omega
          have h6 : (2 * q - 1 - (2 * q - 2 - 2 * t + 1)) % 2 = 0 := by omega
          rw [h1, h2, h3, h4, h5, h6] at hc
          rcases hc with a | b | c
          · exact Or.inl a
          · exact Or.inr (Or.inr b)
          · exact Or.inr (Or.inl c)
        · -- Leaf of tail `t` = vertex `u_{2q - 2 - 2*t}` (`i = 2*q - 3 - 2*t`)!
          have hl := hcyc (2 * q - 3 - 2 * t) (by omega)
          rw [hupd_u (2 * q - 3 - 2 * t) (by omega) (by omega),
              hupd_e (2 * q - 3 - 2 * t + 1) (by omega) (by omega)] at hl
          have h1 : (2 * q - 2 - (2 * q - 3 - 2 * t)) / 2 = t := by omega
          have h2 : (2 * q - 2 - (2 * q - 3 - 2 * t)) % 2 = 1 := by omega
          have h3 : (2 * q - 1 - (2 * q - 3 - 2 * t + 1)) / 2 = t := by omega
          have h4 : (2 * q - 1 - (2 * q - 3 - 2 * t + 1)) % 2 = 1 := by omega
          rw [h1, h2, h3, h4] at hl
          rcases hl with a | b | c
          · exact Or.inl a
          · by_cases htl : t + 1 < q - 1
            · rw [hupd_e (2 * q - 3 - 2 * t) (by omega) (by omega)] at b
              have h5 : (2 * q - 1 - (2 * q - 3 - 2 * t)) / 2 = t + 1 := by omega
              have h6 : (2 * q - 1 - (2 * q - 3 - 2 * t)) % 2 = 0 := by omega
              rw [h5, h6] at b
              exact Or.inr (Or.inr ⟨htl, b⟩)
            · have hidx : 2 * q - 3 - 2 * t = 1 := by omega
              rw [hidx, hupd_e1] at b; cases b
          · exact Or.inr (Or.inl c)
      · rintro ⟨⟨hold, hv_cl⟩, hc, hl⟩
        refine ⟨fun w hw hwv => ?_, ?_, fun i hi => ?_⟩
        · rcases hold w hw hwv with h1 | ⟨j, hj, hinc, h2⟩
          · simp only [update, hwv, ite_false] at h1; exact Or.inl (by rwa [hupd_w w hw])
          · simp only [update, show G.n + j ≠ v by omega, ite_false] at h2
            exact Or.inr ⟨j, hj, hinc, by rwa [hupd_oldE j hj]⟩
        · rcases hv_cl with h1 | ⟨j, hj, hinc, h2⟩
          · simp only [update, ite_true, Bool.or_eq_true] at h1
            rcases h1 with a | b; exact Or.inl a; exact Or.inr (Or.inl b)
          · simp only [update, show G.n + j ≠ v by omega, ite_false] at h2
            exact Or.inr (Or.inr ⟨j, hj, hinc, by rwa [hupd_oldE j hj]⟩)
        · by_cases hi0 : i = 0
          · subst hi0; exact Or.inl hupd_u0
          · let pos := 2 * q - 2 - i
            let t := pos / 2
            have ht : t < q - 1 := by omega
            by_cases hpar : pos % 2 = 0
            · have hct := hc t ht
              rw [hupd_u i (by omega) hi, hupd_e i (by omega) (by omega), hupd_e (i + 1) (by omega) (by omega)]
              have ha : (2 * q - 2 - i) / 2 = t := rfl
              have hb : (2 * q - 1 - i) / 2 = t := by omega
              have hc' : (2 * q - 1 - i) % 2 = 1 := by omega
              have hd : (2 * q - 1 - (i + 1)) / 2 = t := by omega
              have he' : (2 * q - 1 - (i + 1)) % 2 = 0 := by omega
              rw [ha, hpar, hb, hc', hd, he']
              rcases hct with x | y | z
              · exact Or.inl x
              · exact Or.inr (Or.inr y)
              · exact Or.inr (Or.inl z)
            · have hpar1 : pos % 2 = 1 := by omega
              have hlt := hl t ht
              rw [hupd_u i (by omega) hi, hupd_e (i + 1) (by omega) (by omega)]
              have ha : (2 * q - 2 - i) / 2 = t := rfl
              have hb : (2 * q - 1 - (i + 1)) / 2 = t := by omega
              have hc' : (2 * q - 1 - (i + 1)) % 2 = 1 := by omega
              rw [ha, hpar1, hb, hc']
              rcases hlt with x | y | ⟨ht1, z⟩
              · exact Or.inl x
              · exact Or.inr (Or.inr y)
              · have hi2 : 2 ≤ i := by omega
                rw [hupd_e i hi2 (by omega)]
                have hd : (2 * q - 1 - i) / 2 = t + 1 := by omega
                have he' : (2 * q - 1 - i) % 2 = 0 := by omega
                rw [hd, he']; exact Or.inr (Or.inl z)
    have ⟨hlb_H1, _, hdep_H1, _⟩ := iterTail_lb_and_inv (p := v) (M := M) (by omega) hG_ind hG_dep_v hG_true hlb (q - 1)
    have hnc_H1 : NonConst H1 := by rcases hdep_H1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb_sub : FcLB (restrictFn (restrictFn (restrictFn f G.n true) (eVar 0) false) (eVar 1) false) (B_G + 5 * (q - 1)) :=
      fcLB_of_var_map ψ1 heq1 hlb_H1
    have hnc_sub : NonConst (restrictFn (restrictFn (restrictFn f G.n true) (eVar 0) false) (eVar 1) false) :=
      nonConst_of_var_equiv ψ1 hnc_H1 heq1
    -- `eVar 1` (`e_1`) is essential in `f|_{u_1 = 1, e_0 = 0}`: set `u_2 = false`, `e_2 = false`, all others `true`!
    have hdep_e1 : DependsOn (restrictFn (restrictFn f G.n true) (eVar 0) false) (eVar 1) := by
      let env : Nat → Bool := fun x => if x = G.n + 1 ∨ x = eVar 2 then false else true
      refine ⟨env, ?_⟩
      have h0 : restrictFn (restrictFn f G.n true) (eVar 0) false (update env (eVar 1) false) = false := by
        cases h : restrictFn (restrictFn f G.n true) (eVar 0) false (update env (eVar 1) false); rfl
        rw [restrictFn, restrictFn] at h; simp only [f, G', protectedFn_attachEvenCycle_iff] at h
        rcases h.2.2 1 (by omega) with a | b | c
        · simp only [update, eVar, env] at a; repeat (first | omega | cases a | split at a | simp at *)
        · simp only [update, eVar, env] at b; repeat (first | omega | cases b | split at b | simp at *)
        · simp only [update, eVar, env] at c; repeat (first | omega | cases c | split at c | simp at *)
      have h1 : restrictFn (restrictFn f G.n true) (eVar 0) false (update env (eVar 1) true) = true := by
        rw [restrictFn, restrictFn]; simp only [f, G', protectedFn_attachEvenCycle_iff]
        refine ⟨fun w hw _ => Or.inl (by simp only [update, eVar, env]; repeat (first | omega | rfl | split | simp at *)),
                Or.inl (by simp only [update, eVar, env]; repeat (first | omega | rfl | split | simp at *)),
                fun i hi => ?_⟩
        by_cases hi1 : i = 1
        · subst hi1; exact Or.inr (Or.inl (by simp only [update, eVar]; repeat (first | omega | rfl | split | simp at *)))
        · exact Or.inl (by
            by_cases hi0 : i = 0
            · subst hi0; simp only [update]; split <;> first | rfl | omega
            · simp only [update, eVar, env]; repeat (first | omega | rfl | split | simp at *))
      rw [h0, h1]; simp
    -- `eVar 0` (`e_0`) is essential in `f|_{u_1 = 1}`: set `v = false`, all `G`-edges `false`, `e_{2q-1} = false`, all others `true`!
    have hdep_e0 : DependsOn (restrictFn f G.n true) (eVar 0) := by
      let env : Nat → Bool := fun x =>
        if x = v ∨ (N ≤ x ∧ x < N + E) ∨ x = eVar (2 * q - 1) then false else true
      refine ⟨env, ?_⟩
      have h0 : restrictFn f G.n true (update env (eVar 0) false) = false := by
        cases h : restrictFn f G.n true (update env (eVar 0) false); rfl
        rw [restrictFn] at h; simp only [f, G', protectedFn_attachEvenCycle_iff] at h
        rcases h.2.1 with a | b | c | ⟨j, hj, _, d⟩
        · simp only [update, eVar, env] at a; repeat (first | omega | cases a | split at a | simp at *)
        · simp only [update, eVar, env] at b; repeat (first | omega | cases b | split at b | simp at *)
        · simp only [update, eVar, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        · simp only [update, eVar, env] at d; repeat (first | omega | cases d | split at d | simp at *)
      have h1 : restrictFn f G.n true (update env (eVar 0) true) = true := by
        rw [restrictFn]; simp only [f, G', protectedFn_attachEvenCycle_iff]
        refine ⟨fun w hw hwv => Or.inl (by simp only [update, eVar, env]; repeat (first | omega | rfl | split | simp at *)),
                Or.inr (Or.inl (by simp only [update, eVar]; repeat (first | omega | rfl | split | simp at *))),
                fun i hi => Or.inl (by
                  by_cases hi0 : i = 0
                  · subst hi0; simp only [update]; split <;> first | rfl | omega
                  · simp only [update, eVar, env]; repeat (first | omega | rfl | split | simp at *))⟩
      rw [h0, h1]; simp
    have hlb_e0 : FcLB (restrictFn (restrictFn f G.n true) (eVar 0) false) (B_G + 5 * (q - 1) + 1) :=
      pin1_rule (a := false) (need := B_G + 5 * (q - 1) + 1) hdep_e1 hnc_sub (by simpa using hlb_sub)
    have hnc_e0 : NonConst (restrictFn (restrictFn f G.n true) (eVar 0) false) := by
      rcases hdep_e1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb_u1 : FcLB (restrictFn f G.n true) (B_G + 5 * q - 3) :=
      pin1_rule (a := false) (need := B_G + 5 * q - 3) hdep_e0 hnc_e0 (fcLB_mono hlb_e0 (by omega))
    exact ⟨by rcases hdep_e0 with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb_u1⟩
  -- ========================
  -- BRANCH 2 (`x_{u_1} = false`): `PIN_1(x_{u_{2q-1}} = true)` + `PIN_1(e_{2q-1} = false)` + `PIN_1(e_{2q-2} = false)`
  --   → `iterTailPin0 (protectedFn G) v M (q - 1)` (`B_G + 5*(q-1) - 1`, plus `+3` = `B_G + 5*q - 3`)!
  -- ========================
  have hbr0 : NonConst (restrictFn f G.n false) ∧ FcLB (restrictFn f G.n false) (B_G + 5 * q - 3) := by
    let uLast := G.n + (2 * q - 2)
    -- Map `G'` vars to `iterTailPin0 (protectedFn G) v M (q - 1)` vars:
    --   - old switch `w < G.n` ↦ `w`
    --   - old edge `N + j` (`j < E`) ↦ `G.n + j`
    --   - forward path vertices `u_1 .. u_{2q-2}` (`i = 0 .. 2*q - 3`):
    --     - `u_{2t+1}` (`G.n + 2*t`) ↦ `M + 4 * t` (`x_c` of tail `t`; for `t = 0`, `u_1 = G.n` is pinned `false`!)
    --     - `u_{2t+2}` (`G.n + 2*t + 1`) ↦ `M + 4 * t + 1` (`x_l` of tail `t`)
    --     - `e_{2t}` (`eVar (2*t)`) ↦ `M + 4 * t + 2` (`e_0` of tail `t`)
    --     - `e_{2t+1}` (`eVar (2*t + 1)`) ↦ `M + 4 * t + 3` (`e_1` of tail `t`)
    let ψ0 : Nat → Nat := fun x =>
      if x < G.n then x
      else if G.n ≤ x ∧ x < G.n + (2 * q - 2) then
        let pos := x - G.n
        M + 4 * (pos / 2) + (pos % 2)
      else if N ≤ x ∧ x < N + E then G.n + (x - N)
      else if N + E ≤ x ∧ x < N + E + (2 * q - 2) then
        let pos := x - (N + E)
        M + 4 * (pos / 2) + 2 + (pos % 2)
      else 0
    let H0 := iterTailPin0 (protectedFn G) v M (q - 1)
    let fB0 := restrictFn (restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false) (eVar (2 * q - 2)) false
    have heq0 : ∀ env, fB0 (fun x => env (ψ0 x)) = H0 env := by
      intro env; apply Bool.eq_iff_iff.mpr
      simp only [fB0, restrictFn, f, G', protectedFn_attachEvenCycle_iff]
      rw [iterTailPin0_iff (by omega) hG_ind (q - 1) (by omega), hG_clause_iff]
      have hψ_w : ∀ w < G.n, ψ0 w = w := fun w hw => by simp [ψ0, hw]
      have hψ_oldE : ∀ j < E, ψ0 (N + j) = G.n + j := fun j hj => by
        simp [ψ0, show ¬ (N + j < G.n) by omega, show ¬ (N + j < G.n + (2 * q - 2)) by omega,
              show N + j < N + E by omega]
      have hψ_u : ∀ k < 2 * q - 2, ψ0 (G.n + k) = M + 4 * (k / 2) + k % 2 := fun k hk => by
        simp [ψ0, show ¬ (G.n + k < G.n) by omega, show G.n + k < G.n + (2 * q - 2) by omega]
      have hψ_e : ∀ k < 2 * q - 2, ψ0 (eVar k) = M + 4 * (k / 2) + 2 + k % 2 := fun k hk => by
        simp [ψ0, eVar, show ¬ (N + E + k < G.n) by omega, show ¬ (N + E + k < G.n + (2 * q - 2)) by omega,
              show ¬ (N + E + k < N + E) by omega, hk]
      let e4 := update (update (update (update (fun x => env (ψ0 x)) (eVar (2 * q - 2)) false) (eVar (2 * q - 1)) false) uLast true) G.n false
      have he4_w : ∀ w < G.n, e4 w = env w := fun w hw => by
        simp only [e4, update, eVar, uLast]
        repeat (first | omega | split)
        rw [hψ_w w hw]
      have he4_oldE : ∀ j < E, e4 (N + j) = env (G.n + j) := fun j hj => by
        simp only [e4, update, eVar, uLast]
        repeat (first | omega | split)
        rw [hψ_oldE j hj]
      have he4_u0 : e4 (G.n + 0) = false := by
        simp only [e4, update]; split <;> first | rfl | omega
      have he4_uLast : e4 (G.n + (2 * q - 2)) = true := by
        simp only [e4, update, uLast]; repeat (first | omega | rfl | split | simp at *)
      have he4_eLast : e4 (eVar (2 * q - 1)) = false := by
        simp only [e4, update, eVar, uLast]; repeat (first | omega | rfl | split | simp at *)
      have he4_ePrev : e4 (eVar (2 * q - 2)) = false := by
        simp only [e4, update, eVar, uLast]; repeat (first | omega | rfl | split | simp at *)
      have he4_u : ∀ k, 1 ≤ k → k < 2 * q - 2 → e4 (G.n + k) = env (M + 4 * (k / 2) + k % 2) := fun k hk1 hk2 => by
        simp only [e4, update, eVar, uLast]
        repeat (first | omega | split)
        rw [hψ_u k hk2]
      have he4_e : ∀ k < 2 * q - 2, e4 (eVar k) = env (M + 4 * (k / 2) + 2 + k % 2) := fun k hk => by
        simp only [e4, update, eVar, uLast]
        repeat (first | omega | split)
        rw [show ψ0 (N + E + k) = _ from hψ_e k hk]
      change ((∀ w < G.n, w ≠ v → e4 w = true ∨ ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) w = true ∧ e4 (N + j) = true) ∧
              (e4 v = true ∨ e4 (eVar 0) = true ∨ e4 (eVar (2 * q - 1)) = true ∨
                ∃ (j : Nat) (hj : j < E), edgeIncident (G.edges[j]'hj) v = true ∧ e4 (N + j) = true) ∧
              (∀ i < 2 * q - 1, e4 (G.n + i) = true ∨ e4 (eVar i) = true ∨ e4 (eVar (i + 1)) = true)) ↔ _
      simp only [he4_eLast, Bool.false_eq_true, false_or, he4_w v hv, he4_e 0 (by omega),
                 Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
      constructor
      · rintro ⟨hold, hv_cl, hcyc⟩
        refine ⟨⟨fun w hw hwv => ?_, ?_⟩, ?_, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
        · rcases hold w hw hwv with h1 | ⟨j, hj, hinc, h2⟩
          · rw [he4_w w hw] at h1; exact Or.inl (by simp [update, hwv, h1])
          · rw [he4_oldE j hj] at h2; exact Or.inr ⟨j, hj, hinc, by simp [update, show G.n + j ≠ v by omega, h2]⟩
        · rcases hv_cl with h1 | h2 | ⟨j, hj, hinc, h3⟩
          · exact Or.inl (by simp [update, h1])
          · exact Or.inl (by simp [update, h2])
          · rw [he4_oldE j hj] at h3; exact Or.inr ⟨j, hj, hinc, by simp [update, show G.n + j ≠ v by omega, h3]⟩
        · have hc0 := hcyc 0 (by omega)
          rw [he4_u0, he4_e 0 (by omega), he4_e 1 (by omega)] at hc0
          simpa using hc0
        · have hct := hcyc (2 * t) (by omega)
          rw [he4_u (2 * t) (by omega) (by omega), he4_e (2 * t) (by omega), he4_e (2 * t + 1) (by omega)] at hct
          have h1 : 2 * t / 2 = t := by omega
          have h2 : 2 * t % 2 = 0 := by omega
          have h3 : (2 * t + 1) / 2 = t := by omega
          have h4 : (2 * t + 1) % 2 = 1 := by omega
          rw [h1, h2, h3, h4] at hct; exact hct
        · have hlt := hcyc (2 * t + 1) (by omega)
          rw [he4_u (2 * t + 1) (by omega) (by omega), he4_e (2 * t + 1) (by omega)] at hlt
          have h1 : (2 * t + 1) / 2 = t := by omega
          have h2 : (2 * t + 1) % 2 = 1 := by omega
          rw [h1, h2] at hlt
          rcases hlt with a | b | c
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · by_cases htl : t + 1 < q - 1
            · rw [he4_e (2 * t + 2) (by omega)] at c
              have h3 : (2 * t + 2) / 2 = t + 1 := by omega
              have h4 : (2 * t + 2) % 2 = 0 := by omega
              rw [h3, h4] at c; exact Or.inr (Or.inr ⟨htl, c⟩)
            · have hidx : 2 * t + 1 + 1 = 2 * q - 2 := by omega
              rw [hidx, he4_ePrev] at c; cases c
      · rintro ⟨⟨hold, hv_cl⟩, hc0, hc, hl⟩
        refine ⟨fun w hw hwv => ?_, ?_, fun i hi => ?_⟩
        · rcases hold w hw hwv with h1 | ⟨j, hj, hinc, h2⟩
          · simp only [update, hwv, ite_false] at h1; exact Or.inl (by rwa [he4_w w hw])
          · simp only [update, show G.n + j ≠ v by omega, ite_false] at h2
            exact Or.inr ⟨j, hj, hinc, by rwa [he4_oldE j hj]⟩
        · rcases hv_cl with h1 | ⟨j, hj, hinc, h2⟩
          · simp only [update, ite_true, Bool.or_eq_true] at h1
            rcases h1 with a | b; exact Or.inl a; exact Or.inr (Or.inl b)
          · simp only [update, show G.n + j ≠ v by omega, ite_false] at h2
            exact Or.inr (Or.inr ⟨j, hj, hinc, by rwa [he4_oldE j hj]⟩)
        · by_cases hil : i = 2 * q - 2
          · subst hil; exact Or.inl he4_uLast
          · by_cases hi0 : i = 0
            · subst hi0; rw [he4_e 0 (by omega), he4_e 1 (by omega)]
              rcases hc0 with a | b; exact Or.inr (Or.inl (by simpa using a)); exact Or.inr (Or.inr (by simpa using b))
            · let t := i / 2
              have ht : t < q - 1 := by omega
              by_cases hpar : i % 2 = 0
              · have hct := hc t (by omega) ht
                rw [he4_u i (by omega) (by omega), he4_e i (by omega), he4_e (i + 1) (by omega)]
                have h1 : (i + 1) / 2 = t := by omega
                have h2 : (i + 1) % 2 = 1 := by omega
                rw [hpar, h1, h2]; exact hct
              · have hpar1 : i % 2 = 1 := by omega
                have hlt := hl t ht
                rw [he4_u i (by omega) (by omega), he4_e i (by omega)]
                rw [hpar1]
                rcases hlt with a | b | ⟨ht1, c⟩
                · exact Or.inl a
                · exact Or.inr (Or.inl b)
                · rw [he4_e (i + 1) (by omega)]
                  have h1 : (i + 1) / 2 = t + 1 := by omega
                  have h2 : (i + 1) % 2 = 0 := by omega
                  rw [h1, h2]; exact Or.inr (Or.inr c)
    have ⟨hlb_H0, _, hdep_H0, _⟩ := iterTailPin0_lb_and_inv (p := v) (M := M) (by omega) hG_ind hG_dep_v hG_true hlb (q - 1) (by omega)
    have hnc_H0 : NonConst H0 := by rcases hdep_H0 with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb_sub : FcLB fB0 (B_G + 5 * (q - 1) - 1) := fcLB_of_var_map ψ0 heq0 hlb_H0
    have hnc_sub : NonConst fB0 := nonConst_of_var_equiv ψ0 hnc_H0 heq0
    -- Essentiality of `eVar (2 * q - 2)` (`e_{2q-2}`) in `f|_{u_1=0, u_{2q-1}=1, e_{2q-1}=0}`:
    have hdep_ePrev : DependsOn (restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false) (eVar (2 * q - 2)) := by
      let env : Nat → Bool := fun x => if x = G.n + (2 * q - 3) ∨ x = eVar (2 * q - 3) then false else true
      refine ⟨env, ?_⟩
      have h0 : restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false (update env (eVar (2 * q - 2)) false) = false := by
        cases h : restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false (update env (eVar (2 * q - 2)) false); rfl
        rw [restrictFn, restrictFn, restrictFn] at h; simp only [f, G', protectedFn_attachEvenCycle_iff] at h
        rcases h.2.2 (2 * q - 3) (by omega) with a | b | c
        · simp only [update, eVar, uLast, env] at a; repeat (first | omega | cases a | split at a | simp at *)
        · simp only [update, eVar, uLast, env] at b; repeat (first | omega | cases b | split at b | simp at *)
        · simp only [update, eVar, uLast, env] at c; repeat (first | omega | cases c | split at c | simp at *)
      have h1 : restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false (update env (eVar (2 * q - 2)) true) = true := by
        rw [restrictFn, restrictFn, restrictFn]; simp only [f, G', protectedFn_attachEvenCycle_iff]
        refine ⟨fun w hw _ => Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)),
                Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)),
                fun i hi => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inr (Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)))
        · by_cases hi3 : i = 2 * q - 3
          · subst hi3; exact Or.inr (Or.inr (by simp only [update, eVar, uLast]; repeat (first | omega | rfl | split | simp at *)))
          · by_cases hil : i = 2 * q - 2
            · subst hil; exact Or.inl (by simp only [update, uLast]; repeat (first | omega | rfl | split | simp at *))
            · exact Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *))
      rw [h0, h1]; simp
    -- Essentiality of `eVar (2 * q - 1)` (`e_{2q-1}`) in `f|_{u_1=0, u_{2q-1}=1}`:
    have hdep_eLast : DependsOn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) := by
      let env : Nat → Bool := fun x =>
        if x = v ∨ (N ≤ x ∧ x < N + E) ∨ x = eVar 0 then false else true
      refine ⟨env, ?_⟩
      have h0 : restrictFn (restrictFn f G.n false) uLast true (update env (eVar (2 * q - 1)) false) = false := by
        cases h : restrictFn (restrictFn f G.n false) uLast true (update env (eVar (2 * q - 1)) false); rfl
        rw [restrictFn, restrictFn] at h; simp only [f, G', protectedFn_attachEvenCycle_iff] at h
        rcases h.2.1 with a | b | c | ⟨j, hj, _, d⟩
        · simp only [update, eVar, uLast, env] at a; repeat (first | omega | cases a | split at a | simp at *)
        · simp only [update, eVar, uLast, env] at b; repeat (first | omega | cases b | split at b | simp at *)
        · simp only [update, eVar, uLast, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        · simp only [update, eVar, uLast, env] at d; repeat (first | omega | cases d | split at d | simp at *)
      have h1 : restrictFn (restrictFn f G.n false) uLast true (update env (eVar (2 * q - 1)) true) = true := by
        rw [restrictFn, restrictFn]; simp only [f, G', protectedFn_attachEvenCycle_iff]
        refine ⟨fun w hw hwv => Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)),
                Or.inr (Or.inr (Or.inl (by simp only [update, eVar, uLast]; repeat (first | omega | rfl | split | simp at *)))),
                fun i hi => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inr (Or.inr (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)))
        · by_cases hil : i = 2 * q - 2
          · subst hil; exact Or.inl (by simp only [update, uLast]; repeat (first | omega | rfl | split | simp at *))
          · exact Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *))
      rw [h0, h1]; simp
    -- Essentiality of `uLast` (`u_{2q-1}`) in `f|_{u_1 = 0}`: set `e_{2q-2} = e_{2q-1} = false`, all others `true`!
    have hdep_uLast : DependsOn (restrictFn f G.n false) uLast := by
      let env : Nat → Bool := fun x => if x = eVar (2 * q - 2) ∨ x = eVar (2 * q - 1) then false else true
      refine ⟨env, ?_⟩
      have h0 : restrictFn f G.n false (update env uLast false) = false := by
        cases h : restrictFn f G.n false (update env uLast false); rfl
        rw [restrictFn] at h; simp only [f, G', protectedFn_attachEvenCycle_iff] at h
        rcases h.2.2 (2 * q - 2) (by omega) with a | b | c
        · simp only [update, uLast] at a; repeat (first | omega | cases a | split at a | simp at *)
        · simp only [update, eVar, uLast, env] at b; repeat (first | omega | cases b | split at b | simp at *)
        · simp only [update, eVar, uLast, env] at c; repeat (first | omega | cases c | split at c | simp at *)
      have h1 : restrictFn f G.n false (update env uLast true) = true := by
        rw [restrictFn]; simp only [f, G', protectedFn_attachEvenCycle_iff]
        refine ⟨fun w hw _ => Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)),
                Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)),
                fun i hi => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inr (Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *)))
        · by_cases hil : i = 2 * q - 2
          · subst hil; exact Or.inl (by simp only [update, uLast]; repeat (first | omega | rfl | split | simp at *))
          · exact Or.inl (by simp only [update, eVar, uLast, env]; repeat (first | omega | rfl | split | simp at *))
      rw [h0, h1]; simp
    have hlb1 := pin1_rule (a := false) (need := B_G + 5 * (q - 1)) hdep_ePrev hnc_sub (fcLB_mono hlb_sub (by omega))
    have hnc1 : NonConst (restrictFn (restrictFn (restrictFn f G.n false) uLast true) (eVar (2 * q - 1)) false) := by
      rcases hdep_ePrev with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb2 := pin1_rule (a := false) (need := B_G + 5 * (q - 1) + 1) hdep_eLast hnc1 (fcLB_mono hlb1 (by omega))
    have hnc2 : NonConst (restrictFn (restrictFn f G.n false) uLast true) := by
      rcases hdep_eLast with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb3 := pin1_rule (a := true) (need := B_G + 5 * q - 3) hdep_uLast hnc2 (fcLB_mono hlb2 (by omega))
    exact ⟨by rcases hdep_uLast with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb3⟩
  -- Combine both branches via `SPLIT_2(x_{u_1})` (`+2`)!
  exact split2_rule (need := B_G + (5 * q - 1)) hdep_u1 hbr0.1 hbr1.1
    (fcLB_mono hbr0.2 (by omega)) (fcLB_mono hbr1.2 (by omega))

/-- **Exact Matching Number Change for Exposed Hub (`attachEvenCycle_nu`):**
    If `v < G.n` is left exposed by some maximum matching `M` of `G`, then
    `(attachEvenCycle G v hv q hq).nu = G.nu + q`. -/
theorem attachEvenCycle_nu (G : FinGraph) (v : Nat) (hv : v < G.n) (q : Nat) (hq : 2 ≤ q)
    (hexp : ∃ M : List Nat, G.IsMatching M ∧ M.length = G.nu ∧ v ∉ matchingVerts G M) :
    (attachEvenCycle G v hv q hq).nu = G.nu + q := by
  let G' := attachEvenCycle G v hv q hq
  let E := G.edges.length
  apply Nat.le_antisymm
  · -- Upper bound `G'.nu ≤ G.nu + q`: split max matching `M'` into `M_old` (`< E`) and `M_new` (`≥ E`)!
    rcases exists_max_matching G' with ⟨M', hM', hlen'⟩
    let Mold := M'.filter (fun j => decide (j < E))
    let Mnew := M'.filter (fun j => decide (E ≤ j))
    have hsum_len : Mold.length + Mnew.length = M'.length := by
      have haux : ∀ L : List Nat, (L.filter (fun j => decide (j < E))).length +
          (L.filter (fun j => decide (E ≤ j))).length = L.length := by
        intro L; induction L with
        | nil => rfl
        | cons a r ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases ha : a < E
          · simp [ha, show ¬ (E ≤ a) by omega]; omega
          · simp [ha, show E ≤ a by omega]; omega
      exact haux M'
    have hMold : G.IsMatching Mold := by
      refine ⟨nodup_filter _ hM'.1, fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2,
              fun j1 h1 j2 h2 hne hj1 hj2 => ?_⟩
      have h1' := (List.mem_filter.mp h1).1
      have h2' := (List.mem_filter.mp h2).1
      have hd := hM'.2.2 j1 h1' j2 h2' hne (hM'.2.1 j1 h1') (hM'.2.1 j2 h2')
      rw [attachEvenCycle_edge_old G v hv q hq hj1 (hM'.2.1 j1 h1'),
          attachEvenCycle_edge_old G v hv q hq hj2 (hM'.2.1 j2 h2')] at hd
      exact hd
    have hMold_le : Mold.length ≤ G.nu := matching_le_nu hMold
    -- Every edge in `Mnew` has BOTH endpoints in `S := v :: (List.range (2 * q - 1)).map (fun i => G.n + i)` (`|S| = 2 * q`)!
    have hMnew_le : Mnew.length ≤ q := by
      let S : List Nat := v :: (List.range (2 * q - 1)).map (fun i => G.n + i)
      have hS_len : S.length = 2 * q := by simp [S]; omega
      let Vnew : List Nat := Mnew.flatMap (fun j =>
        let e := G'.edges.getD j (0, 0); [e.1, e.2])
      have hVnew_len : Vnew.length = 2 * Mnew.length := by
        have haux : ∀ L : List Nat, (L.flatMap (fun j => let e := G'.edges.getD j (0, 0); [e.1, e.2])).length = 2 * L.length := by
          intro L; induction L with
          | nil => rfl
          | cons a r ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
        exact haux Mnew
      have hVnew_sub : ∀ x ∈ Vnew, x ∈ S := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨j, hj, hxj⟩
        have hj' := (List.mem_filter.mp hj).1
        have hjE : E ≤ j := of_decide_eq_true (List.mem_filter.mp hj).2
        have hjlt := hM'.2.1 j hj'
        have hget : G'.edges.getD j (0, 0) = G'.edges[j]'hjlt := getD_eq_getElem _ _ _ hjlt
        rw [hget] at hxj
        have hinS : ∀ u, (u = v ∨ (G.n ≤ u ∧ u < G.n + (2 * q - 1))) → u ∈ S := fun u hu => by
          simp only [S, List.mem_cons, List.mem_map, List.mem_range]
          rcases hu with rfl | ⟨h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨u - G.n, by omega, by omega⟩
        by_cases hj0 : j = E
        · subst j; rw [attachEvenCycle_edge_e0] at hxj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
          rcases hxj with rfl | rfl; exact hinS _ (Or.inl rfl); exact hinS _ (Or.inr ⟨by omega, by omega⟩)
        · by_cases hjl : j = E + (2 * q - 1)
          · subst j; rw [attachEvenCycle_edge_last] at hxj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
            rcases hxj with rfl | rfl; exact hinS _ (Or.inr ⟨by omega, by omega⟩); exact hinS _ (Or.inl rfl)
          · have hlenE : G'.edges.length = E + 2 * q := attachEvenCycle_edges_len G v hv q hq
            have hlenE' : (attachEvenCycle G v hv q hq).edges.length = E + 2 * q := hlenE
            have hr : j - E - 1 < 2 * q - 2 := by omega
            have he := attachEvenCycle_edge_mid G v hv q hq hr (by omega)
            have he' : G'.edges[j]'hjlt = (G.n + (j - E - 1), G.n + (j - E - 1) + 1) := by
              have hidx : G'.edges[j]'hjlt = (attachEvenCycle G v hv q hq).edges[E + 1 + (j - E - 1)]'(by omega) := by
                change (attachEvenCycle G v hv q hq).edges[j]'hjlt = _; congr 1; omega
              rw [hidx, he]
            rw [he'] at hxj
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
            rcases hxj with rfl | rfl <;> exact hinS _ (Or.inr ⟨by omega, by omega⟩)
      have hVnew_nd : Vnew.Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j ∈ M') →
            (L.flatMap (fun j => let e := G'.edges.getD j (0, 0); [e.1, e.2])).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hsub; rw [List.nodup_cons] at hnd
            have haM := hsub a (List.mem_cons_self ..)
            have halt := hM'.2.1 a haM
            have hgeta : G'.edges.getD a (0, 0) = G'.edges[a]'halt := getD_eq_getElem _ _ _ halt
            have hne_end : (G'.edges[a]'halt).1 ≠ (G'.edges[a]'halt).2 := (G'.wf_lt _ (List.getElem_mem halt)).2.2
            simp only [List.flatMap_cons, hgeta, List.cons_append, List.nil_append, List.nodup_cons]
            refine ⟨fun hm => ?_, fun hm => ?_, ih hnd.2 (fun j hj => hsub j (List.mem_cons_of_mem _ hj))⟩
            · rw [List.mem_cons] at hm
              rcases hm with h1 | hm2
              · exact hne_end h1
              · rcases List.mem_flatMap.mp hm2 with ⟨b, hbr, hmb⟩
                have hbM := hsub b (List.mem_cons_of_mem _ hbr)
                have hblt := hM'.2.1 b hbM
                rw [getD_eq_getElem _ _ _ hblt] at hmb
                have hab : a ≠ b := fun e => hnd.1 (e ▸ hbr)
                have hdis := hM'.2.2 a haM b hbM hab halt hblt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmb
                rcases hmb with h1 | h2; exact hdis.1 h1; exact hdis.2.1 h2
            · rcases List.mem_flatMap.mp hm with ⟨b, hbr, hmb⟩
              have hbM := hsub b (List.mem_cons_of_mem _ hbr)
              have hblt := hM'.2.1 b hbM
              rw [getD_eq_getElem _ _ _ hblt] at hmb
              have hab : a ≠ b := fun e => hnd.1 (e ▸ hbr)
              have hdis := hM'.2.2 a haM b hbM hab halt hblt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmb
              rcases hmb with h1 | h2; exact hdis.2.2.1 h1; exact hdis.2.2.2 h2
        exact haux Mnew (nodup_filter _ hM'.1) (fun j hj => (List.mem_filter.mp hj).1)
      have hle := nodup_length_le_of_subset hVnew_nd hVnew_sub
      omega
    change G'.nu ≤ G.nu + q
    omega
  · -- Lower bound `G.nu + q ≤ G'.nu`: extend `M` with `q` alternating cycle edges!
    rcases hexp with ⟨M, hM, hMlen, hv_nM⟩
    let Mcyc : List Nat := E :: (List.range (q - 1)).map (fun i => E + 2 + 2 * i)
    have hMcyc_len : Mcyc.length = q := by simp [Mcyc]; omega
    have hMcyc_lt : ∀ j ∈ Mcyc, j < G'.edges.length := by
      intro j hj; have hElen : G'.edges.length = E + 2 * q := attachEvenCycle_edges_len G v hv q hq
      simp only [Mcyc, List.mem_cons, List.mem_map, List.mem_range] at hj
      rcases hj with rfl | ⟨i, hi, rfl⟩ <;> omega
    have hMcyc_nd : Mcyc.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ?_⟩
      · rcases List.mem_map.mp hm with ⟨i, _, hi⟩; omega
      · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => E + 2 + 2 * i)).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
            have : b = a := by omega
            exact h.1 (this ▸ hb)
        exact haux _ List.nodup_range
    have hM_ends : ∀ j ∈ M, ∀ (hj : j < G'.edges.length),
        (G'.edges[j]'hj).1 < G.n ∧ (G'.edges[j]'hj).2 < G.n ∧
        (G'.edges[j]'hj).1 ≠ v ∧ (G'.edges[j]'hj).2 ≠ v := by
      intro j hj hj'
      have hjG := hM.2.1 j hj
      rw [attachEvenCycle_edge_old G v hv q hq hjG hj']
      have hlt := G.wf_lt _ (List.getElem_mem hjG)
      have hne1 : (G.edges[j]'hjG).1 ≠ v := fun e => hv_nM (by
        simp only [matchingVerts, List.mem_flatMap]
        exact ⟨j, hj, by simp [hjG, e]⟩)
      have hne2 : (G.edges[j]'hjG).2 ≠ v := fun e => hv_nM (by
        simp only [matchingVerts, List.mem_flatMap]
        exact ⟨j, hj, by simp [hjG, e]⟩)
      exact ⟨hlt.1, hlt.2.1, hne1, hne2⟩
    have hMcyc_ends : ∀ j ∈ Mcyc, ∀ (hj : j < G'.edges.length),
        (G'.edges[j]'hj = (v, G.n)) ∨
        (∃ i < q - 1, j = E + 2 + 2 * i ∧ G'.edges[j]'hj = (G.n + (2 * i + 1), G.n + (2 * i + 1) + 1)) := by
      intro j hj hj'
      simp only [Mcyc, List.mem_cons, List.mem_map, List.mem_range] at hj
      rcases hj with rfl | ⟨i, hi, rfl⟩
      · exact Or.inl (attachEvenCycle_edge_e0 G v hv q hq hj')
      · refine Or.inr ⟨i, hi, rfl, ?_⟩
        have hlenE := attachEvenCycle_edges_len G v hv q hq
        have he := attachEvenCycle_edge_mid G v hv q hq (i := 2 * i + 1) (by omega) (by omega)
        have hidx : G'.edges[E + 2 + 2 * i]'hj' =
                    (attachEvenCycle G v hv q hq).edges[G.edges.length + 1 + (2 * i + 1)]'(by omega) := by
          change (attachEvenCycle G v hv q hq).edges[E + 2 + 2 * i]'hj' = _; congr 1; omega
        rw [hidx, he]
    have hM' : G'.IsMatching (M ++ Mcyc) := by
      refine ⟨?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hM.1, hMcyc_nd, fun j1 h1 j2 h2 heq => ?_⟩
        subst heq
        have hj1 := hM.2.1 j1 h1
        simp only [Mcyc, List.mem_cons, List.mem_map] at h2
        rcases h2 with rfl | ⟨i, _, rfl⟩ <;> omega
      · intro j hj; rw [List.mem_append] at hj
        rcases hj with h1 | h2
        · have := hM.2.1 j h1; have hElen : G'.edges.length = E + 2 * q := attachEvenCycle_edges_len G v hv q hq; omega
        · exact hMcyc_lt j h2
      · intro j1 h1 j2 h2 hne hj1 hj2
        rw [List.mem_append] at h1 h2
        rcases h1 with h1M | h1C <;> rcases h2 with h2M | h2C
        · rw [attachEvenCycle_edge_old G v hv q hq (hM.2.1 j1 h1M) hj1,
              attachEvenCycle_edge_old G v hv q hq (hM.2.1 j2 h2M) hj2]
          exact hM.2.2 j1 h1M j2 h2M hne (hM.2.1 j1 h1M) (hM.2.1 j2 h2M)
        · have ⟨a1, a2, a3, a4⟩ := hM_ends j1 h1M hj1
          rcases hMcyc_ends j2 h2C hj2 with he2 | ⟨i, _, _, he2⟩
          · rw [he2]; exact ⟨a3, by omega, a4, by omega⟩
          · rw [he2]; exact ⟨by omega, by omega, by omega, by omega⟩
        · have ⟨a1, a2, a3, a4⟩ := hM_ends j2 h2M hj2
          rcases hMcyc_ends j1 h1C hj1 with he1 | ⟨i, _, _, he1⟩
          · rw [he1]; exact ⟨a3.symm, a4.symm, by omega, by omega⟩
          · rw [he1]; exact ⟨by omega, by omega, by omega, by omega⟩
        · rcases hMcyc_ends j1 h1C hj1 with he1 | ⟨i1, _, hj1e, he1⟩ <;>
          rcases hMcyc_ends j2 h2C hj2 with he2 | ⟨i2, _, hj2e, he2⟩
          · -- Both are `E`, impossible since `j1 ≠ j2`!
            exfalso
            have h1E : j1 = E := by
              simp only [Mcyc, List.mem_cons, List.mem_map, List.mem_range] at h1C
              rcases h1C with rfl | ⟨i, hi, rfl⟩
              · rfl
              · have hlenE := attachEvenCycle_edges_len G v hv q hq
                have he := attachEvenCycle_edge_mid G v hv q hq (i := 2 * i + 1) (by omega) (by omega)
                have hidx : G'.edges[E + 2 + 2 * i]'hj1 =
                            (attachEvenCycle G v hv q hq).edges[G.edges.length + 1 + (2 * i + 1)]'(by omega) := by
                  change (attachEvenCycle G v hv q hq).edges[E + 2 + 2 * i]'hj1 = _; congr 1; omega
                have hbad : (G.n + (2 * i + 1), G.n + (2 * i + 1) + 1) = (v, G.n) := by
                  rw [← he, ← hidx, he1]
                have := congrArg Prod.fst hbad; omega
            have h2E : j2 = E := by
              simp only [Mcyc, List.mem_cons, List.mem_map, List.mem_range] at h2C
              rcases h2C with rfl | ⟨i, hi, rfl⟩
              · rfl
              · have hlenE := attachEvenCycle_edges_len G v hv q hq
                have he := attachEvenCycle_edge_mid G v hv q hq (i := 2 * i + 1) (by omega) (by omega)
                have hidx : G'.edges[E + 2 + 2 * i]'hj2 =
                            (attachEvenCycle G v hv q hq).edges[G.edges.length + 1 + (2 * i + 1)]'(by omega) := by
                  change (attachEvenCycle G v hv q hq).edges[E + 2 + 2 * i]'hj2 = _; congr 1; omega
                have hbad : (G.n + (2 * i + 1), G.n + (2 * i + 1) + 1) = (v, G.n) := by
                  rw [← he, ← hidx, he2]
                have := congrArg Prod.fst hbad; omega
            exact hne (h1E.trans h2E.symm)
          · rw [he1, he2]; exact ⟨by omega, by omega, by omega, by omega⟩
          · rw [he1, he2]; exact ⟨by omega, by omega, by omega, by omega⟩
          · have hi_ne : i1 ≠ i2 := fun e => hne (by omega)
            rw [he1, he2]; exact ⟨by omega, by omega, by omega, by omega⟩
    have hle := matching_le_nu hM'
    simp only [List.length_append, hMlen, hMcyc_len] at hle
    exact hle

/-- **Round 5 Corollary 6.1 (`even_cycle_petal_exact`):**
    Whenever `G` (`1 ≤ G.n`) is tight (`FcLB (protectedFn G) G.phi`) and hub `v < G.n` is left
    exposed by a maximum matching of `G`, attaching ANY protected even cycle `C_{2q}` (`q ≥ 2`)
    preserves exact complexity `G.phi + 5 * q - 1` (`B = B_mon = Φ`)! -/
theorem even_cycle_petal_exact (G : FinGraph) (hn : 1 ≤ G.n) (v : Nat) (hv : v < G.n)
    (q : Nat) (hq : 2 ≤ q)
    (htight : FcLB (protectedFn G) G.phi)
    (hexp : ∃ M : List Nat, G.IsMatching M ∧ M.length = G.nu ∧ v ∉ matchingVerts G M) :
    ExactComplexity (protectedFn (attachEvenCycle G v hv q hq)) (G.phi + 5 * q - 1) := by
  have hlb := even_cycle_petal_lb G v hv q hq htight
  have hub := protectedFn_monUB (G := attachEvenCycle G v hv q hq) (by simp [attachEvenCycle]; omega)
  have hphi : (attachEvenCycle G v hv q hq).phi = G.phi + 5 * q - 1 := by
    unfold FinGraph.phi
    rw [attachEvenCycle_nu G v hv q hq hexp, attachEvenCycle_edges_len G v hv q hq]
    have hnu_le : 2 * G.nu ≤ G.n := by
      rcases exists_max_matching G with ⟨M, hM, hlen⟩
      have hnd := matchingVerts_nodup hM
      have hsub : ∀ u ∈ matchingVerts G M, u ∈ List.range G.n := fun u hu => by
        rcases List.mem_flatMap.mp hu with ⟨j, hj, hju⟩
        have hjlt := hM.2.1 j hj
        have hlt := G.wf_lt _ (List.getElem_mem hjlt)
        simp only [hjlt, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hju
        rw [List.mem_range]; rcases hju with rfl | rfl; exact hlt.1; exact hlt.2.1
      have hle := nodup_length_le_of_subset hnd hsub
      rw [matchingVerts_length hM, List.length_range, hlen] at hle; exact hle
    simp only [attachEvenCycle]
    omega
  rw [← hphi]
  exact exactComplexity_of_bounds (by rw [hphi]; exact fcLB_mono hlb (by omega)) hub

/-! ============================================================================
    SECTION 3: Infinite Protected `K_{2,m}^+ ≥ 4m + 4` and Book `B_m^+ ≥ 4m + 6`
    ============================================================================ -/

/-- Exact semantic characterization of `protectedFn (K2mGraph m)`. -/
theorem protectedFn_K2mGraph_iff (m : Nat) (env : Nat → Bool) :
    let N := m + 2
    protectedFn (K2mGraph m) env = true ↔
      (env 0 = true ∨ ∃ i < m, env (N + i) = true) ∧
      (env 1 = true ∨ ∃ i < m, env (N + m + i) = true) ∧
      (∀ i < m, env (2 + i) = true ∨ env (N + i) = true ∨ env (N + m + i) = true) := by
  intro N
  rw [protectedFn_iff]
  have hN : (K2mGraph m).n = N := rfl
  constructor
  · intro hall
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rcases hall 0 (by omega) with h0 | ⟨j, hj, hinc, hev⟩
      · exact Or.inl h0
      · by_cases hjm : j < m
        · exact Or.inr ⟨j, hjm, hev⟩
        · rw [K2mGraph_edge_ge (by omega) hj] at hinc; simp [edgeIncident] at hinc
    · rcases hall 1 (by omega) with h1 | ⟨j, hj, hinc, hev⟩
      · exact Or.inl h1
      · have hj2 : j < 2 * m := by rw [K2mGraph_edges_len] at hj; exact hj
        by_cases hjm : j < m
        · rw [K2mGraph_edge_a hjm hj] at hinc; simp [edgeIncident] at hinc; omega
        · exact Or.inr ⟨j - m, by omega, by simpa [hN, show N + m + (j - m) = N + j by omega] using hev⟩
    · rcases hall (2 + i) (by omega) with hi' | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hi'
      · have hj2 : j < 2 * m := by rw [K2mGraph_edges_len] at hj; exact hj
        by_cases hjm : j < m
        · rw [K2mGraph_edge_a hjm hj] at hinc; simp [edgeIncident] at hinc
          have hji : j = i := by omega
          subst hji; exact Or.inr (Or.inl hev)
        · rw [K2mGraph_edge_ge (by omega) hj] at hinc; simp [edgeIncident] at hinc
          have hji : j - m = i := by omega
          exact Or.inr (Or.inr (by simpa [hN, show N + m + i = N + j by omega] using hev))
  · rintro ⟨h0, h1, hp⟩ v hv
    by_cases hv0 : v = 0
    · subst hv0
      rcases h0 with ha | ⟨i, hi, hev⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i, by rw [K2mGraph_edges_len]; omega, by rw [K2mGraph_edge_a hi]; simp [edgeIncident], hev⟩
    · by_cases hv1 : v = 1
      · subst hv1
        rcases h1 with hb | ⟨i, hi, hev⟩
        · exact Or.inl hb
        · exact Or.inr ⟨m + i, by rw [K2mGraph_edges_len]; omega, by rw [K2mGraph_edge_b]; simp [edgeIncident],
            by simpa [hN, Nat.add_assoc] using hev⟩
      · have hi : v - 2 < m := by omega
        rcases hp (v - 2) hi with hx | ha | hb
        · exact Or.inl (by simpa [show 2 + (v - 2) = v by omega] using hx)
        · exact Or.inr ⟨v - 2, by rw [K2mGraph_edges_len]; omega,
            by rw [K2mGraph_edge_a hi]; simp [edgeIncident]; omega, ha⟩
        · exact Or.inr ⟨m + (v - 2), by rw [K2mGraph_edges_len]; omega,
            by rw [K2mGraph_edge_b]; simp [edgeIncident]; omega,
            by simpa [hN, Nat.add_assoc] using hb⟩

/-- Exact semantic characterization of `protectedFn (bookGraph m)`. -/
theorem protectedFn_bookGraph_iff (m : Nat) (env : Nat → Bool) :
    let N := m + 2
    protectedFn (bookGraph m) env = true ↔
      (env 0 = true ∨ env N = true ∨ ∃ i < m, env (N + 1 + i) = true) ∧
      (env 1 = true ∨ env N = true ∨ ∃ i < m, env (N + 1 + m + i) = true) ∧
      (∀ i < m, env (2 + i) = true ∨ env (N + 1 + i) = true ∨ env (N + 1 + m + i) = true) := by
  intro N
  rw [protectedFn_iff]
  have hN : (bookGraph m).n = N := rfl
  have hE : (bookGraph m).edges.length = 2 * m + 1 := by simp [bookGraph, K2mGraph_edges_len]
  have hsp : ∀ h : 0 < (bookGraph m).edges.length, (bookGraph m).edges[0]'h = (0, 1) := fun _ => rfl
  have hedge : ∀ j (hj : j + 1 < (bookGraph m).edges.length),
      (bookGraph m).edges[j + 1]'hj = (K2mGraph m).edges[j]'(by rw [hE] at hj; rw [K2mGraph_edges_len]; omega) := fun _ _ => rfl
  constructor
  · intro hall
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rcases hall 0 (by omega) with h0 | ⟨j, hj, hinc, hev⟩
      · exact Or.inl h0
      · cases j with
        | zero => exact Or.inr (Or.inl (by simpa [hN] using hev))
        | succ j' =>
          rw [hedge j' hj] at hinc
          by_cases hjm : j' < m
          · exact Or.inr (Or.inr ⟨j', hjm, by simpa [hN, show N + 1 + j' = N + (j' + 1) by omega] using hev⟩)
          · rw [K2mGraph_edge_ge (by omega)] at hinc; simp [edgeIncident] at hinc
    · rcases hall 1 (by omega) with h1 | ⟨j, hj, hinc, hev⟩
      · exact Or.inl h1
      · cases j with
        | zero => exact Or.inr (Or.inl (by simpa [hN] using hev))
        | succ j' =>
          rw [hedge j' hj] at hinc
          have hj2 : j' < 2 * m := by omega
          by_cases hjm : j' < m
          · rw [K2mGraph_edge_a hjm] at hinc; simp [edgeIncident] at hinc; omega
          · exact Or.inr (Or.inr ⟨j' - m, by omega, by simpa [hN, show N + 1 + m + (j' - m) = N + (j' + 1) by omega] using hev⟩)
    · rcases hall (2 + i) (by omega) with hi' | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hi'
      · cases j with
        | zero => rw [hsp hj] at hinc; simp [edgeIncident] at hinc; omega
        | succ j' =>
          rw [hedge j' hj] at hinc
          have hj2 : j' < 2 * m := by omega
          by_cases hjm : j' < m
          · rw [K2mGraph_edge_a hjm] at hinc; simp [edgeIncident] at hinc
            have hji : j' = i := by omega
            subst hji; exact Or.inr (Or.inl (by simpa [hN, show N + 1 + j' = N + (j' + 1) by omega] using hev))
          · rw [K2mGraph_edge_ge (by omega)] at hinc; simp [edgeIncident] at hinc
            have hji : j' - m = i := by omega
            exact Or.inr (Or.inr (by simpa [hN, show N + 1 + m + i = N + (j' + 1) by omega] using hev))
  · rintro ⟨h0, h1, hp⟩ v hv
    by_cases hv0 : v = 0
    · subst hv0
      rcases h0 with ha | hsp' | ⟨i, hi, hev⟩
      · exact Or.inl ha
      · exact Or.inr ⟨0, by omega, by rw [hsp]; simp [edgeIncident], by simpa [hN] using hsp'⟩
      · exact Or.inr ⟨i + 1, by omega, by rw [hedge, K2mGraph_edge_a hi]; simp [edgeIncident],
          by simpa [hN, show N + (i + 1) = N + 1 + i by omega] using hev⟩
    · by_cases hv1 : v = 1
      · subst hv1
        rcases h1 with hb | hsp' | ⟨i, hi, hev⟩
        · exact Or.inl hb
        · exact Or.inr ⟨0, by omega, by rw [hsp]; simp [edgeIncident], by simpa [hN] using hsp'⟩
        · exact Or.inr ⟨m + i + 1, by omega, by rw [hedge, K2mGraph_edge_b]; simp [edgeIncident],
            by simpa [hN, show N + (m + i + 1) = N + 1 + m + i by omega] using hev⟩
      · have hi : v - 2 < m := by omega
        rcases hp (v - 2) hi with hx | ha | hb
        · exact Or.inl (by simpa [show 2 + (v - 2) = v by omega] using hx)
        · exact Or.inr ⟨(v - 2) + 1, by omega, by rw [hedge, K2mGraph_edge_a hi]; simp [edgeIncident]; omega,
            by simpa [hN, show N + (v - 2 + 1) = N + 1 + (v - 2) by omega] using ha⟩
        · exact Or.inr ⟨m + (v - 2) + 1, by omega, by rw [hedge, K2mGraph_edge_b]; simp [edgeIncident]; omega,
            by simpa [hN, show N + (m + (v - 2) + 1) = N + 1 + m + (v - 2) by omega] using hb⟩

/-- Helper: `r5RestrictList f ((List.range k).map (fun i => (2 + i, false)))` evaluates by setting
    every `x ∈ [2 .. 2 + k - 1]` to `false`! -/
theorem eval_restrictList_pages (f : BoolFn Nat) (k : Nat) (env : Nat → Bool) :
    r5RestrictList f ((List.range k).map (fun i => (2 + i, false))) env =
      f (fun w => if 2 ≤ w ∧ w < 2 + k then false else env w) := by
  have hnd : (((List.range k).map (fun i => (2 + i, false))).map Prod.fst).Nodup := by
    rw [List.map_map]
    have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => 2 + i)).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have : b = a := by omega
        exact h.1 (this ▸ hb)
    exact haux _ List.nodup_range
  rw [← restrictPartial_assignList _ f hnd]
  unfold restrictPartial; congr 1; funext w
  have haux : ∀ (L : List Nat), r5AssignList (L.map (fun i => (2 + i, false))) w =
      if ∃ i ∈ L, 2 + i = w then some false else none := by
    intro L; induction L with
    | nil => simp [r5AssignList]
    | cons a r ih =>
      simp only [List.map_cons, r5AssignList, ih]
      by_cases hwa : w = 2 + a
      · subst hwa; simp
      · simp [hwa, show 2 + a ≠ w by omega]
  rw [applyPartial, haux (List.range k)]
  by_cases h : 2 ≤ w ∧ w < 2 + k
  · have hex : ∃ i ∈ List.range k, 2 + i = w := ⟨w - 2, List.mem_range.mpr (by omega), by omega⟩
    simp only [hex, h, ite_true, and_self]
  · have hno : ¬ ∃ i ∈ List.range k, 2 + i = w := by rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
    simp only [hno, h, ite_false]

/-- **Round 5 Theorem 7B (`K2m_prot_ge_4m_plus_4`):**
    For ALL `m ≥ 5`, `FcLB (protectedFn (K2mGraph m)) (4 * m + 4)`! -/
theorem K2m_prot_ge_4m_plus_4 (m : Nat) (hm : 5 ≤ m) :
    FcLB (protectedFn (K2mGraph m)) (4 * m + 4) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m + 1 = 5
    · rw [h5]; exact K25_prot_ge_24
    · have hm5 : 5 ≤ m := by omega
      have hih := ih hm5
      let f := protectedFn (K2mGraph (m + 1))
      let N := m + 3
      let pairs : List (Nat × Bool) := (List.range (m + 1)).map (fun i => (2 + i, false))
      have hnd : (pairs.map Prod.fst).Nodup := by
        simp only [pairs, List.map_map]
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => 2 + i)).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ihr =>
            intro h; rw [List.nodup_cons] at h
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm' => ?_, ihr h.2⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hab⟩
            have : b = a := by omega
            exact h.1 (this ▸ hb)
        exact haux _ List.nodup_range
      have hplen : pairs.length = m + 1 := by simp [pairs]
      -- Step A: For each `i < m + 1`, `x_{2+i} = true` reduces via `PIN_1(a_i = false)` + `PIN_1(b_i = false)` to `K_{2,m}^+`!
      have hna : ∀ i < m + 1, NonConst (restrictFn f (2 + i) true) ∧
          FcLB (restrictFn f (2 + i) true) (4 * (m + 1) + 4 - 2) := by
        intro i hi
        let ai := N + i
        let bi := N + (m + 1) + i
        let skip : Nat → Nat := fun k => if k < i then k else k + 1
        let unskip : Nat → Nat := fun j => if j < i then j else j - 1
        let ψ : Nat → Nat := fun w =>
          if w < 2 then w
          else if 2 ≤ w ∧ w < N then
            if w - 2 = i then 0 else 2 + unskip (w - 2)
          else if N ≤ w ∧ w < N + (m + 1) then
            if w - N = i then 0 else (m + 2) + unskip (w - N)
          else if N + (m + 1) ≤ w ∧ w < N + 2 * (m + 1) then
            if w - (N + (m + 1)) = i then 0 else (m + 2) + m + unskip (w - (N + (m + 1)))
          else 0
        have heq_sub : ∀ env,
            restrictFn (restrictFn (restrictFn f (2 + i) true) ai false) bi false (fun w => env (ψ w)) =
            protectedFn (K2mGraph m) env := by
          intro env; apply Bool.eq_iff_iff.mpr
          rw [restrictFn, restrictFn, restrictFn]
          simp only [f, protectedFn_K2mGraph_iff]
          let e3 := update (update (update (fun w => env (ψ w)) bi false) ai false) (2 + i) true
          have he3_0 : e3 0 = env 0 := by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp [ψ]
          have he3_1 : e3 1 = env 1 := by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp [ψ]
          have he3_x : ∀ j < m + 1, j ≠ i → e3 (2 + j) = env (2 + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_a : ∀ j < m + 1, j ≠ i → e3 (N + j) = env ((m + 2) + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_b : ∀ j < m + 1, j ≠ i → e3 (N + (m + 1) + j) = env ((m + 2) + m + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_ai : e3 (N + i) = false := by
            simp only [e3, update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)
          have he3_bi : e3 (N + (m + 1) + i) = false := by
            simp only [e3, update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)
          have he3_xi : e3 (2 + i) = true := by
            simp only [e3, update]; simp
          have hskip_ok : ∀ k < m, skip k < m + 1 ∧ skip k ≠ i ∧ unskip (skip k) = k := fun k hk => by
            simp only [skip, unskip]; split <;> (try split) <;> omega
          have hunskip_ok : ∀ j < m + 1, j ≠ i → unskip j < m := fun j hj hji => by
            simp only [unskip]; split <;> omega
          change ((e3 0 = true ∨ ∃ j < m + 1, e3 (N + j) = true) ∧
                  (e3 1 = true ∨ ∃ j < m + 1, e3 (N + (m + 1) + j) = true) ∧
                  (∀ j < m + 1, e3 (2 + j) = true ∨ e3 (N + j) = true ∨ e3 (N + (m + 1) + j) = true)) ↔ _
          rw [he3_0, he3_1]
          constructor
          · rintro ⟨h0, h1, hp⟩
            refine ⟨?_, ?_, fun k hk => ?_⟩
            · rcases h0 with a | ⟨j, hj, hb⟩
              · exact Or.inl a
              · by_cases hji : j = i
                · subst hji; rw [he3_ai] at hb; cases hb
                · rw [he3_a j hj hji] at hb; exact Or.inr ⟨unskip j, hunskip_ok j hj hji, hb⟩
            · rcases h1 with a | ⟨j, hj, hb⟩
              · exact Or.inl a
              · by_cases hji : j = i
                · subst hji; rw [he3_bi] at hb; cases hb
                · rw [he3_b j hj hji] at hb; exact Or.inr ⟨unskip j, hunskip_ok j hj hji, hb⟩
            · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
              rcases hp (skip k) hs_lt with a | b | c
              · rw [he3_x _ hs_lt hs_ne, hs_un] at a; exact Or.inl a
              · rw [he3_a _ hs_lt hs_ne, hs_un] at b; exact Or.inr (Or.inl b)
              · rw [he3_b _ hs_lt hs_ne, hs_un] at c; exact Or.inr (Or.inr c)
          · rintro ⟨h0, h1, hp⟩
            refine ⟨?_, ?_, fun j hj => ?_⟩
            · rcases h0 with a | ⟨k, hk, hb⟩
              · exact Or.inl a
              · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
                exact Or.inr ⟨skip k, hs_lt, by rw [he3_a _ hs_lt hs_ne, hs_un]; exact hb⟩
            · rcases h1 with a | ⟨k, hk, hb⟩
              · exact Or.inl a
              · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
                exact Or.inr ⟨skip k, hs_lt, by rw [he3_b _ hs_lt hs_ne, hs_un]; exact hb⟩
            · by_cases hji : j = i
              · subst hji; exact Or.inl he3_xi
              · rcases hp (unskip j) (hunskip_ok j hj hji) with a | b | c
                · exact Or.inl (by rw [he3_x j hj hji]; exact a)
                · exact Or.inr (Or.inl (by rw [he3_a j hj hji]; exact b))
                · exact Or.inr (Or.inr (by rw [he3_b j hj hji]; exact c))
        have hnc_Km : NonConst (protectedFn (K2mGraph m)) := by
          rcases protectedFn_dependsOn_switch (G := K2mGraph m) (v := 0) (by simp [K2mGraph]) with ⟨e, hne⟩
          exact ⟨_, _, hne⟩
        have hlb_sub := fcLB_of_var_map ψ heq_sub hih
        have hnc_sub := nonConst_of_var_equiv ψ hnc_Km heq_sub
        -- `bi` is essential in `f|_{x_{2+i}=1, ai=0}`: set `x_1 = false` and all `b_j = false`, all others `true`!
        have hdep_bi : DependsOn (restrictFn (restrictFn f (2 + i) true) ai false) bi := by
          let env : Nat → Bool := fun w => if w = 1 ∨ (N + (m + 1) ≤ w ∧ w < N + 2 * (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn (restrictFn f (2 + i) true) ai false (update env bi false) = false := by
            cases h : restrictFn (restrictFn f (2 + i) true) ai false (update env bi false); rfl
            rw [restrictFn, restrictFn] at h; simp only [f, protectedFn_K2mGraph_iff] at h
            rcases h.2.1 with a | ⟨j, hj, b⟩
            · simp only [update, ai, bi, N, env] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [update, ai, bi, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : restrictFn (restrictFn f (2 + i) true) ai false (update env bi true) = true := by
            rw [restrictFn, restrictFn]; simp only [f, protectedFn_K2mGraph_iff]
            refine ⟨Or.inl (by simp only [update, ai, bi, N, env]; repeat (first | omega | rfl | split | simp at *)),
                    Or.inr ⟨i, hi, by simp only [update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)⟩,
                    fun j hj => Or.inl (by
                      by_cases hji : j = i
                      · subst hji; simp only [update]; simp
                      · simp only [update, ai, bi, N, env]; repeat (first | omega | rfl | split | simp at *))⟩
          rw [h0, h1]; simp
        -- `ai` is essential in `f|_{x_{2+i}=1}`: set `x_0 = false` and all `a_j = false`, all others `true`!
        have hdep_ai : DependsOn (restrictFn f (2 + i) true) ai := by
          let env : Nat → Bool := fun w => if w = 0 ∨ (N ≤ w ∧ w < N + (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn f (2 + i) true (update env ai false) = false := by
            cases h : restrictFn f (2 + i) true (update env ai false); rfl
            rw [restrictFn] at h; simp only [f, protectedFn_K2mGraph_iff] at h
            rcases h.1 with a | ⟨j, hj, b⟩
            · simp only [update, ai, N, env] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [update, ai, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : restrictFn f (2 + i) true (update env ai true) = true := by
            rw [restrictFn]; simp only [f, protectedFn_K2mGraph_iff]
            refine ⟨Or.inr ⟨i, hi, by simp only [update, ai, N]; repeat (first | omega | rfl | split | simp at *)⟩,
                    Or.inl (by simp only [update, ai, N, env]; repeat (first | omega | rfl | split | simp at *)),
                    fun j hj => Or.inl (by
                      by_cases hji : j = i
                      · subst hji; simp only [update]; simp
                      · simp only [update, ai, N, env]; repeat (first | omega | rfl | split | simp at *))⟩
          rw [h0, h1]; simp
        have hlb1 := pin1_rule (a := false) (need := 4 * m + 5) hdep_bi hnc_sub (fcLB_mono hlb_sub (by omega))
        have hnc1 : NonConst (restrictFn (restrictFn f (2 + i) true) ai false) := by
          rcases hdep_bi with ⟨e, hne⟩; exact ⟨_, _, hne⟩
        have hlb2 := pin1_rule (a := false) (need := 4 * (m + 1) + 4 - 2) hdep_ai hnc1 (fcLB_mono hlb1 (by omega))
        exact ⟨by rcases hdep_ai with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb2⟩
      -- Step B: All-ctrl `r5RestrictList f pairs` reduces via `PIN_1(0 = false)` + `PIN_1(1 = false)` to bare `K2mGraph (m + 1)`!
      have hall_lb : NonConst (r5RestrictList f pairs) ∧ FcLB (r5RestrictList f pairs) (3 * (m + 1) + 1) := by
        have heq_bare : ∀ env, restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false (fun w => env (w - N)) =
            coverFn (K2mGraph (m + 1)) env := by
          intro env; apply Bool.eq_iff_iff.mpr
          rw [restrictFn, restrictFn, eval_restrictList_pages]
          simp only [f, protectedFn_K2mGraph_iff, coverFn_K2mGraph_iff]
          let e2 := fun w => if 2 ≤ w ∧ w < 2 + (m + 1) then false else
            update (update (fun w => env (w - N)) 1 false) 0 false w
          have h0 : e2 0 = false := by simp only [e2, update]; repeat (first | omega | rfl | split | simp at *)
          have h1 : e2 1 = false := by simp only [e2, update]; repeat (first | omega | rfl | split | simp at *)
          have hx : ∀ i < m + 1, e2 (2 + i) = false := fun i hi => by simp only [e2]; split <;> first | rfl | omega
          have ha : ∀ i < m + 1, e2 (N + i) = env i := fun i _ => by
            simp only [e2, N, update]
            repeat (first | omega | split)
            congr 1; omega
          have hb : ∀ i < m + 1, e2 (N + (m + 1) + i) = env ((m + 1) + i) := fun i _ => by
            simp only [e2, N, update]
            repeat (first | omega | split)
            congr 1; omega
          change ((e2 0 = true ∨ ∃ i < m + 1, e2 (N + i) = true) ∧
                  (e2 1 = true ∨ ∃ i < m + 1, e2 (N + (m + 1) + i) = true) ∧
                  (∀ i < m + 1, e2 (2 + i) = true ∨ e2 (N + i) = true ∨ e2 (N + (m + 1) + i) = true)) ↔ _
          simp only [h0, h1, Bool.false_eq_true, false_or]
          constructor
          · rintro ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, hp⟩
            rw [ha i0 hi0] at ha0; rw [hb i1 hi1] at hb1
            refine ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, fun i hi => ?_⟩
            have hpi := hp i hi
            rw [hx i hi, ha i hi, hb i hi] at hpi
            simpa using hpi
          · rintro ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, hp⟩
            refine ⟨⟨i0, hi0, by rw [ha i0 hi0]; exact ha0⟩, ⟨i1, hi1, by rw [hb i1 hi1]; exact hb1⟩, fun i hi => ?_⟩
            rw [ha i hi, hb i hi]
            rcases hp i hi with a | b; exact Or.inr (Or.inl a); exact Or.inr (Or.inr b)
        have hlb_bare := fcLB_of_var_map (fun w => w - N) heq_bare (K2m_bare_ge_3m_sub_1 (m + 1) (by omega))
        have hnc_bare : NonConst (restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false) := by
          apply nonConst_of_var_equiv (fun w => w - N) _ heq_bare
          refine ⟨fun _ => false, fun _ => true, ?_⟩
          have h0 : coverFn (K2mGraph (m + 1)) (fun _ => false) = false := by
            cases h : coverFn (K2mGraph (m + 1)) (fun _ => false); rfl
            rw [coverFn_K2mGraph_iff] at h; rcases h.1 with ⟨_, _, hc⟩; cases hc
          have h1 : coverFn (K2mGraph (m + 1)) (fun _ => true) = true := by
            rw [coverFn_K2mGraph_iff]; exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩, fun _ _ => Or.inl rfl⟩
          rw [h0, h1]; simp
        -- `1` is essential in `(r5RestrictList f pairs)|_{0=0}`: set all `b_j = false`, all `a_j = true`!
        have hdep_1 : DependsOn (restrictFn (r5RestrictList f pairs) 0 false) 1 := by
          let env : Nat → Bool := fun w => if N + (m + 1) ≤ w ∧ w < N + 2 * (m + 1) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn (r5RestrictList f pairs) 0 false (update env 1 false) = false := by
            cases h : restrictFn (r5RestrictList f pairs) 0 false (update env 1 false); rfl
            rw [restrictFn, eval_restrictList_pages] at h; simp only [f, protectedFn_K2mGraph_iff] at h
            rcases h.2.1 with a | ⟨j, hj, b⟩
            · simp [update] at a
            · simp [N, update, env, show ¬ (m + 3 + (m + 1) + j < 2 + (m + 1)) by omega,
                    show m + 3 + (m + 1) + j < m + 3 + 2 * (m + 1) by omega] at b
          have h1 : restrictFn (r5RestrictList f pairs) 0 false (update env 1 true) = true := by
            rw [restrictFn, eval_restrictList_pages]; simp only [f, protectedFn_K2mGraph_iff]
            refine ⟨Or.inr ⟨0, by omega, by simp [N, update, env, show ¬ (m + 3 < 2 + (m + 1)) by omega, show ¬ (m + 3 + (m + 1) ≤ m + 3) by omega]⟩,
                    Or.inl (by simp [update]),
                    fun j hj => Or.inr (Or.inl (by simp [N, update, env, show ¬ (m + 3 + j < 2 + (m + 1)) by omega, show ¬ (m + 3 + (m + 1) ≤ m + 3 + j) by omega]))⟩
          rw [h0, h1]; simp
        -- `0` is essential in `r5RestrictList f pairs`: set all `a_j = false`, all `b_j = true`, `1 = true`!
        have hdep_0 : DependsOn (r5RestrictList f pairs) 0 := by
          let env : Nat → Bool := fun w => if N ≤ w ∧ w < N + (m + 1) then false else true
          refine ⟨env, ?_⟩
          have h0 : r5RestrictList f pairs (update env 0 false) = false := by
            cases h : r5RestrictList f pairs (update env 0 false); rfl
            rw [eval_restrictList_pages] at h; simp only [f, protectedFn_K2mGraph_iff] at h
            rcases h.1 with a | ⟨j, hj, b⟩
            · simp [update] at a
            · simp [N, update, env, show ¬ (m + 3 + j < 2 + (m + 1)) by omega, show m + 3 + j < m + 3 + (m + 1) by omega] at b
          have h1 : r5RestrictList f pairs (update env 0 true) = true := by
            rw [eval_restrictList_pages]; simp only [f, protectedFn_K2mGraph_iff]
            refine ⟨Or.inl (by simp [update]),
                    Or.inl (by simp [N, update, env]),
                    fun j hj => Or.inr (Or.inr (by simp [N, update, env, show ¬ (m + 3 + (m + 1) + j < 2 + (m + 1)) by omega,
                                                         show ¬ (m + 3 + (m + 1) + j < m + 3 + (m + 1)) by omega]))⟩
          rw [h0, h1]; simp
        have hlb1 := pin1_rule (a := false) (need := 3 * (m + 1)) hdep_1 hnc_bare (fcLB_mono hlb_bare (by omega))
        have hnc1 : NonConst (restrictFn (r5RestrictList f pairs) 0 false) := by
          rcases hdep_1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩
        have hlb2 := pin1_rule (a := false) (need := 3 * (m + 1) + 1) hdep_0 hnc1 (fcLB_mono hlb1 (by omega))
        exact ⟨by rcases hdep_0 with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb2⟩
      -- Apply Round 4 Theorem 1 (`f1_semantic_cascade_rule`)!
      apply f1_semantic_cascade_rule (pairs := pairs) (lb_all := 3 * (m + 1) + 1) hnd
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        have hi' := List.mem_range.mp hi
        exact protectedFn_dependsOn_switch (G := K2mGraph (m + 1)) (by simp [K2mGraph]; omega)
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact (hna i (List.mem_range.mp hi)).1
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact (hna i (List.mem_range.mp hi)).2
      · -- Cross-essentiality: `DependsOn (restrictFn f (2 + i) false) (2 + j)` for `i ≠ j`!
        intro p1 hp1 p2 hp2 hne
        rcases List.mem_map.mp hp1 with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨j, hj, rfl⟩
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        have hij : i ≠ j := by intro e; subst e; exact hne rfl
        let env : Nat → Bool := fun w => if w = N + j ∨ w = N + (m + 1) + j then false else true
        refine ⟨env, ?_⟩
        have h0 : restrictFn f (2 + i) false (update env (2 + j) false) = false := by
          cases h : restrictFn f (2 + i) false (update env (2 + j) false); rfl
          rw [restrictFn] at h; simp only [f, protectedFn_K2mGraph_iff] at h
          rcases h.2.2 j hj' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        have h1 : restrictFn f (2 + i) false (update env (2 + j) true) = true := by
          rw [restrictFn]; simp only [f, protectedFn_K2mGraph_iff]
          refine ⟨Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)),
                  Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)), fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *))
          · exact Or.inr (Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)))
        rw [h0, h1]; simp
      · -- Pairwise JNC: `R5HasJNC f (2 + i) false (2 + j)` for `i ≠ j`!
        intro p1 hp1 p2 hp2 hne
        rcases List.mem_map.mp hp1 with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨j, hj, rfl⟩
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        have hij : i ≠ j := by intro e; subst e; exact hne rfl
        let env : Nat → Bool := fun w =>
          if w = N + i ∨ w = N + (m + 1) + i ∨ w = N + j ∨ w = N + (m + 1) + j then false else true
        have h11 : f (update (update env (2 + i) true) (2 + j) true) = true := by
          simp only [f, protectedFn_K2mGraph_iff]
          refine ⟨Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)),
                  Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)), fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact Or.inl (by simp only [update]; simp)
          · by_cases hki : k = i
            · subst hki; exact Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *))
            · exact Or.inr (Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)))
        have h01 : f (update (update env (2 + j) true) (2 + i) false) = false := by
          cases h : f (update (update env (2 + j) true) (2 + i) false); rfl
          simp only [f, protectedFn_K2mGraph_iff] at h
          rcases h.2.2 i hi' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        have h10 : f (update (update env (2 + i) true) (2 + j) false) = false := by
          cases h : f (update (update env (2 + i) true) (2 + j) false); rfl
          simp only [f, protectedFn_K2mGraph_iff] at h
          rcases h.2.2 j hj' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        refine ⟨env, ⟨true, ?_⟩, ?_⟩
        · change f (update (update env (2 + j) true) (2 + i) false) ≠ f (update (update env (2 + j) true) (2 + i) true)
          rw [h01, update_comm env (show 2 + j ≠ 2 + i by omega), h11]; simp
        · change f (update (update env (2 + i) (!false)) (2 + j) false) ≠ f (update (update env (2 + i) (!false)) (2 + j) true)
          simp only [Bool.not_false]; rw [h10, h11]; simp
      · exact hall_lb.1
      · exact hall_lb.2
      · rw [hplen]; omega

/-- **Round 5 Theorem 7C (`book_Bm_prot_ge_4m_plus_6`):**
    For ALL `m ≥ 5`, `FcLB (protectedFn (bookGraph m)) (4 * m + 6)`! -/
theorem book_Bm_prot_ge_4m_plus_6 (m : Nat) (hm : 5 ≤ m) :
    FcLB (protectedFn (bookGraph m)) (4 * m + 6) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m + 1 = 5
    · rw [h5]; exact book_B5_prot_ge_26
    · have hm5 : 5 ≤ m := by omega
      have hih := ih hm5
      let f := protectedFn (bookGraph (m + 1))
      let N := m + 3
      let pairs : List (Nat × Bool) := (List.range (m + 1)).map (fun i => (2 + i, false))
      have hnd : (pairs.map Prod.fst).Nodup := by
        simp only [pairs, List.map_map]
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => 2 + i)).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ihr =>
            intro h; rw [List.nodup_cons] at h
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm' => ?_, ihr h.2⟩
            rcases List.mem_map.mp hm' with ⟨b, hb, hab⟩
            have : b = a := by omega
            exact h.1 (this ▸ hb)
        exact haux _ List.nodup_range
      have hplen : pairs.length = m + 1 := by simp [pairs]
      -- Step A: For each `i < m + 1`, `x_{2+i} = true` reduces via `PIN_1(a_i = false)` + `PIN_1(b_i = false)` to `Book B_m^+`!
      have hna : ∀ i < m + 1, NonConst (restrictFn f (2 + i) true) ∧
          FcLB (restrictFn f (2 + i) true) (4 * (m + 1) + 6 - 2) := by
        intro i hi
        let ai := N + 1 + i
        let bi := N + 1 + (m + 1) + i
        let skip : Nat → Nat := fun k => if k < i then k else k + 1
        let unskip : Nat → Nat := fun j => if j < i then j else j - 1
        let ψ : Nat → Nat := fun w =>
          if w < 2 then w
          else if 2 ≤ w ∧ w < N then
            if w - 2 = i then 0 else 2 + unskip (w - 2)
          else if w = N then m + 2
          else if N + 1 ≤ w ∧ w < N + 1 + (m + 1) then
            if w - (N + 1) = i then 0 else (m + 2) + 1 + unskip (w - (N + 1))
          else if N + 1 + (m + 1) ≤ w ∧ w < N + 1 + 2 * (m + 1) then
            if w - (N + 1 + (m + 1)) = i then 0 else (m + 2) + 1 + m + unskip (w - (N + 1 + (m + 1)))
          else 0
        have heq_sub : ∀ env,
            restrictFn (restrictFn (restrictFn f (2 + i) true) ai false) bi false (fun w => env (ψ w)) =
            protectedFn (bookGraph m) env := by
          intro env; apply Bool.eq_iff_iff.mpr
          rw [restrictFn, restrictFn, restrictFn]
          simp only [f, protectedFn_bookGraph_iff]
          let e3 := update (update (update (fun w => env (ψ w)) bi false) ai false) (2 + i) true
          have he3_0 : e3 0 = env 0 := by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp [ψ]
          have he3_1 : e3 1 = env 1 := by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp [ψ]
          have he3_sp : e3 N = env (m + 2) := by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ]
            repeat (first | omega | rfl | split | simp at *)
          have he3_x : ∀ j < m + 1, j ≠ i → e3 (2 + j) = env (2 + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_a : ∀ j < m + 1, j ≠ i → e3 (N + 1 + j) = env ((m + 2) + 1 + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_b : ∀ j < m + 1, j ≠ i → e3 (N + 1 + (m + 1) + j) = env ((m + 2) + 1 + m + unskip j) := fun j hj hji => by
            simp only [e3, update, ai, bi, N]
            repeat (first | omega | split)
            simp only [ψ, N]
            repeat (first | omega | split)
            all_goals (first | omega | (congr 3; omega))
          have he3_ai : e3 (N + 1 + i) = false := by
            simp only [e3, update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)
          have he3_bi : e3 (N + 1 + (m + 1) + i) = false := by
            simp only [e3, update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)
          have he3_xi : e3 (2 + i) = true := by
            simp only [e3, update]; simp
          have hskip_ok : ∀ k < m, skip k < m + 1 ∧ skip k ≠ i ∧ unskip (skip k) = k := fun k hk => by
            simp only [skip, unskip]; split <;> (try split) <;> omega
          have hunskip_ok : ∀ j < m + 1, j ≠ i → unskip j < m := fun j hj hji => by
            simp only [unskip]; split <;> omega
          change ((e3 0 = true ∨ e3 N = true ∨ ∃ j < m + 1, e3 (N + 1 + j) = true) ∧
                  (e3 1 = true ∨ e3 N = true ∨ ∃ j < m + 1, e3 (N + 1 + (m + 1) + j) = true) ∧
                  (∀ j < m + 1, e3 (2 + j) = true ∨ e3 (N + 1 + j) = true ∨ e3 (N + 1 + (m + 1) + j) = true)) ↔ _
          rw [he3_0, he3_1, he3_sp]
          constructor
          · rintro ⟨h0, h1, hp⟩
            refine ⟨?_, ?_, fun k hk => ?_⟩
            · rcases h0 with a | s | ⟨j, hj, hb⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl s)
              · by_cases hji : j = i
                · subst hji; rw [he3_ai] at hb; cases hb
                · rw [he3_a j hj hji] at hb; exact Or.inr (Or.inr ⟨unskip j, hunskip_ok j hj hji, hb⟩)
            · rcases h1 with a | s | ⟨j, hj, hb⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl s)
              · by_cases hji : j = i
                · subst hji; rw [he3_bi] at hb; cases hb
                · rw [he3_b j hj hji] at hb; exact Or.inr (Or.inr ⟨unskip j, hunskip_ok j hj hji, hb⟩)
            · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
              rcases hp (skip k) hs_lt with a | b | c
              · rw [he3_x _ hs_lt hs_ne, hs_un] at a; exact Or.inl a
              · rw [he3_a _ hs_lt hs_ne, hs_un] at b; exact Or.inr (Or.inl b)
              · rw [he3_b _ hs_lt hs_ne, hs_un] at c; exact Or.inr (Or.inr c)
          · rintro ⟨h0, h1, hp⟩
            refine ⟨?_, ?_, fun j hj => ?_⟩
            · rcases h0 with a | s | ⟨k, hk, hb⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl s)
              · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
                exact Or.inr (Or.inr ⟨skip k, hs_lt, by rw [he3_a _ hs_lt hs_ne, hs_un]; exact hb⟩)
            · rcases h1 with a | s | ⟨k, hk, hb⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl s)
              · have ⟨hs_lt, hs_ne, hs_un⟩ := hskip_ok k hk
                exact Or.inr (Or.inr ⟨skip k, hs_lt, by rw [he3_b _ hs_lt hs_ne, hs_un]; exact hb⟩)
            · by_cases hji : j = i
              · subst hji; exact Or.inl he3_xi
              · rcases hp (unskip j) (hunskip_ok j hj hji) with a | b | c
                · exact Or.inl (by rw [he3_x j hj hji]; exact a)
                · exact Or.inr (Or.inl (by rw [he3_a j hj hji]; exact b))
                · exact Or.inr (Or.inr (by rw [he3_b j hj hji]; exact c))
        have hnc_Bm : NonConst (protectedFn (bookGraph m)) := by
          rcases protectedFn_dependsOn_switch (G := bookGraph m) (v := 0) (by simp [bookGraph]) with ⟨e, hne⟩
          exact ⟨_, _, hne⟩
        have hlb_sub := fcLB_of_var_map ψ heq_sub hih
        have hnc_sub := nonConst_of_var_equiv ψ hnc_Bm heq_sub
        -- `bi` is essential in `f|_{x_{2+i}=1, ai=0}`: set `1 = false`, `spine = N = false`, all `b_j = false`, others `true`!
        have hdep_bi : DependsOn (restrictFn (restrictFn f (2 + i) true) ai false) bi := by
          let env : Nat → Bool := fun w => if w = 1 ∨ w = N ∨ (N + 1 + (m + 1) ≤ w ∧ w < N + 1 + 2 * (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn (restrictFn f (2 + i) true) ai false (update env bi false) = false := by
            cases h : restrictFn (restrictFn f (2 + i) true) ai false (update env bi false); rfl
            rw [restrictFn, restrictFn] at h; simp only [f, protectedFn_bookGraph_iff] at h
            rcases h.2.1 with a | s | ⟨j, hj, b⟩
            · simp only [update, ai, bi, N, env] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [update, ai, bi, N, env] at s; repeat (first | omega | cases s | split at s | simp at *)
            · simp only [update, ai, bi, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : restrictFn (restrictFn f (2 + i) true) ai false (update env bi true) = true := by
            rw [restrictFn, restrictFn]; simp only [f, protectedFn_bookGraph_iff]
            refine ⟨Or.inl (by simp only [update, ai, bi, N, env]; repeat (first | omega | rfl | split | simp at *)),
                    Or.inr (Or.inr ⟨i, hi, by simp only [update, ai, bi, N]; repeat (first | omega | rfl | split | simp at *)⟩),
                    fun j hj => Or.inl (by
                      by_cases hji : j = i
                      · subst hji; simp only [update]; simp
                      · simp only [update, ai, bi, N, env]; repeat (first | omega | rfl | split | simp at *))⟩
          rw [h0, h1]; simp
        -- `ai` is essential in `f|_{x_{2+i}=1}`: set `0 = false`, `spine = N = false`, all `a_j = false`, others `true`!
        have hdep_ai : DependsOn (restrictFn f (2 + i) true) ai := by
          let env : Nat → Bool := fun w => if w = 0 ∨ w = N ∨ (N + 1 ≤ w ∧ w < N + 1 + (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn f (2 + i) true (update env ai false) = false := by
            cases h : restrictFn f (2 + i) true (update env ai false); rfl
            rw [restrictFn] at h; simp only [f, protectedFn_bookGraph_iff] at h
            rcases h.1 with a | s | ⟨j, hj, b⟩
            · simp only [update, ai, N, env] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [update, ai, N, env] at s; repeat (first | omega | cases s | split at s | simp at *)
            · simp only [update, ai, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : restrictFn f (2 + i) true (update env ai true) = true := by
            rw [restrictFn]; simp only [f, protectedFn_bookGraph_iff]
            refine ⟨Or.inr (Or.inr ⟨i, hi, by simp only [update, ai, N]; repeat (first | omega | rfl | split | simp at *)⟩),
                    Or.inl (by simp only [update, ai, N, env]; repeat (first | omega | rfl | split | simp at *)),
                    fun j hj => Or.inl (by
                      by_cases hji : j = i
                      · subst hji; simp only [update]; simp
                      · simp only [update, ai, N, env]; repeat (first | omega | rfl | split | simp at *))⟩
          rw [h0, h1]; simp
        have hlb1 := pin1_rule (a := false) (need := 4 * m + 7) hdep_bi hnc_sub (fcLB_mono hlb_sub (by omega))
        have hnc1 : NonConst (restrictFn (restrictFn f (2 + i) true) ai false) := by
          rcases hdep_bi with ⟨e, hne⟩; exact ⟨_, _, hne⟩
        have hlb2 := pin1_rule (a := false) (need := 4 * (m + 1) + 6 - 2) hdep_ai hnc1 (fcLB_mono hlb1 (by omega))
        exact ⟨by rcases hdep_ai with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb2⟩
      -- Step B: All-ctrl `r5RestrictList f pairs` reduces via `PIN_1(0=0)` + `PIN_1(1=0)` + `PIN_1(N=0)` to bare `K2mGraph (m + 1)`!
      have hall_lb : NonConst (r5RestrictList f pairs) ∧ FcLB (r5RestrictList f pairs) (3 * (m + 1) + 2) := by
        have heq_bare : ∀ env,
            restrictFn (restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false) N false (fun w => env (w - (N + 1))) =
            coverFn (K2mGraph (m + 1)) env := by
          intro env; apply Bool.eq_iff_iff.mpr
          rw [restrictFn, restrictFn, restrictFn, eval_restrictList_pages]
          simp only [f, protectedFn_bookGraph_iff, coverFn_K2mGraph_iff]
          let e3 := fun w => if 2 ≤ w ∧ w < 2 + (m + 1) then false else
            update (update (update (fun w => env (w - (N + 1))) N false) 1 false) 0 false w
          have h0 : e3 0 = false := by simp only [e3, update, N]; repeat (first | omega | rfl | split | simp at *)
          have h1 : e3 1 = false := by simp only [e3, update, N]; repeat (first | omega | rfl | split | simp at *)
          have hsp : e3 N = false := by simp only [e3, update, N]; repeat (first | omega | rfl | split | simp at *)
          have hx : ∀ i < m + 1, e3 (2 + i) = false := fun i hi => by simp only [e3]; split <;> first | rfl | omega
          have ha : ∀ i < m + 1, e3 (N + 1 + i) = env i := fun i _ => by
            simp only [e3, N, update]
            repeat (first | omega | split)
            congr 1; omega
          have hb : ∀ i < m + 1, e3 (N + 1 + (m + 1) + i) = env ((m + 1) + i) := fun i _ => by
            simp only [e3, N, update]
            repeat (first | omega | split)
            congr 1; omega
          change ((e3 0 = true ∨ e3 N = true ∨ ∃ i < m + 1, e3 (N + 1 + i) = true) ∧
                  (e3 1 = true ∨ e3 N = true ∨ ∃ i < m + 1, e3 (N + 1 + (m + 1) + i) = true) ∧
                  (∀ i < m + 1, e3 (2 + i) = true ∨ e3 (N + 1 + i) = true ∨ e3 (N + 1 + (m + 1) + i) = true)) ↔ _
          simp only [h0, h1, hsp, Bool.false_eq_true, false_or]
          constructor
          · rintro ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, hp⟩
            rw [ha i0 hi0] at ha0; rw [hb i1 hi1] at hb1
            refine ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, fun i hi => ?_⟩
            have hpi := hp i hi; rw [hx i hi, ha i hi, hb i hi] at hpi; simpa using hpi
          · rintro ⟨⟨i0, hi0, ha0⟩, ⟨i1, hi1, hb1⟩, hp⟩
            refine ⟨⟨i0, hi0, by rw [ha i0 hi0]; exact ha0⟩, ⟨i1, hi1, by rw [hb i1 hi1]; exact hb1⟩, fun i hi => ?_⟩
            rw [ha i hi, hb i hi]; rcases hp i hi with a | b; exact Or.inr (Or.inl a); exact Or.inr (Or.inr b)
        have hlb_bare := fcLB_of_var_map (fun w => w - (N + 1)) heq_bare (K2m_bare_ge_3m_sub_1 (m + 1) (by omega))
        have hnc_bare : NonConst (restrictFn (restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false) N false) := by
          apply nonConst_of_var_equiv (fun w => w - (N + 1)) _ heq_bare
          refine ⟨fun _ => false, fun _ => true, ?_⟩
          have h0 : coverFn (K2mGraph (m + 1)) (fun _ => false) = false := by
            cases h : coverFn (K2mGraph (m + 1)) (fun _ => false); rfl
            rw [coverFn_K2mGraph_iff] at h; rcases h.1 with ⟨_, _, hc⟩; cases hc
          have h1 : coverFn (K2mGraph (m + 1)) (fun _ => true) = true := by
            rw [coverFn_K2mGraph_iff]; exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, rfl⟩, fun _ _ => Or.inl rfl⟩
          rw [h0, h1]; simp
        -- `N` (spine) is essential at `0 = 1 = 0`: set all `a_j = false`, all `b_j = true`!
        have hdep_sp : DependsOn (restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false) N := by
          let env : Nat → Bool := fun w => if N + 1 ≤ w ∧ w < N + 1 + (m + 1) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false (update env N false) = false := by
            cases h : restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false (update env N false); rfl
            rw [restrictFn, restrictFn, eval_restrictList_pages] at h; simp only [f, protectedFn_bookGraph_iff] at h
            rcases h.1 with a | s | ⟨j, hj, b⟩
            · simp [update] at a
            · simp [N, update, show ¬ (m + 3 < 2 + (m + 1)) by omega] at s
            · simp [N, update, env, show ¬ (m + 3 + 1 + j < 2 + (m + 1)) by omega,
                    show m + 3 + 1 + j < m + 3 + 1 + (m + 1) by omega] at b
          have h1 : restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false (update env N true) = true := by
            rw [restrictFn, restrictFn, eval_restrictList_pages]; simp only [f, protectedFn_bookGraph_iff]
            refine ⟨Or.inr (Or.inl (by simp only [N, update]; repeat (first | omega | rfl | split | simp at *))),
                    Or.inr (Or.inl (by simp only [N, update]; repeat (first | omega | rfl | split | simp at *))),
                    fun j hj => Or.inr (Or.inr (by simp only [N, update, env]; repeat (first | omega | rfl | split | simp at *)))⟩
          rw [h0, h1]; simp
        -- `1` is essential at `0 = 0`: set `N = false`, all `b_j = false`, all `a_j = true`!
        have hdep_1 : DependsOn (restrictFn (r5RestrictList f pairs) 0 false) 1 := by
          let env : Nat → Bool := fun w => if w = N ∨ (N + 1 + (m + 1) ≤ w ∧ w < N + 1 + 2 * (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : restrictFn (r5RestrictList f pairs) 0 false (update env 1 false) = false := by
            cases h : restrictFn (r5RestrictList f pairs) 0 false (update env 1 false); rfl
            rw [restrictFn, eval_restrictList_pages] at h; simp only [f, protectedFn_bookGraph_iff] at h
            rcases h.2.1 with a | s | ⟨j, hj, b⟩
            · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [N, update, env] at s; repeat (first | omega | cases s | split at s | simp at *)
            · simp only [N, update, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : restrictFn (r5RestrictList f pairs) 0 false (update env 1 true) = true := by
            rw [restrictFn, eval_restrictList_pages]; simp only [f, protectedFn_bookGraph_iff]
            refine ⟨Or.inr (Or.inr ⟨0, by omega, by simp only [N, update, env]; repeat (first | omega | rfl | split | simp at *)⟩),
                    Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *)),
                    fun j hj => Or.inr (Or.inl (by simp only [N, update, env]; repeat (first | omega | rfl | split | simp at *)))⟩
          rw [h0, h1]; simp
        -- `0` is essential in `r5RestrictList f pairs`: set `N = false`, all `a_j = false`, all `b_j = true`, `1 = true`!
        have hdep_0 : DependsOn (r5RestrictList f pairs) 0 := by
          let env : Nat → Bool := fun w => if w = N ∨ (N + 1 ≤ w ∧ w < N + 1 + (m + 1)) then false else true
          refine ⟨env, ?_⟩
          have h0 : r5RestrictList f pairs (update env 0 false) = false := by
            cases h : r5RestrictList f pairs (update env 0 false); rfl
            rw [eval_restrictList_pages] at h; simp only [f, protectedFn_bookGraph_iff] at h
            rcases h.1 with a | s | ⟨j, hj, b⟩
            · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
            · simp only [N, update, env] at s; repeat (first | omega | cases s | split at s | simp at *)
            · simp only [N, update, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          have h1 : r5RestrictList f pairs (update env 0 true) = true := by
            rw [eval_restrictList_pages]; simp only [f, protectedFn_bookGraph_iff]
            refine ⟨Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *)),
                    Or.inl (by simp only [N, update, env]; repeat (first | omega | rfl | split | simp at *)),
                    fun j hj => Or.inr (Or.inr (by simp only [N, update, env]; repeat (first | omega | rfl | split | simp at *)))⟩
          rw [h0, h1]; simp
        have hlb1 := pin1_rule (a := false) (need := 3 * (m + 1)) hdep_sp hnc_bare (fcLB_mono hlb_bare (by omega))
        have hnc1 : NonConst (restrictFn (restrictFn (r5RestrictList f pairs) 0 false) 1 false) := by
          rcases hdep_sp with ⟨e, hne⟩; exact ⟨_, _, hne⟩
        have hlb2 := pin1_rule (a := false) (need := 3 * (m + 1) + 1) hdep_1 hnc1 (fcLB_mono hlb1 (by omega))
        have hnc2 : NonConst (restrictFn (r5RestrictList f pairs) 0 false) := by
          rcases hdep_1 with ⟨e, hne⟩; exact ⟨_, _, hne⟩
        have hlb3 := pin1_rule (a := false) (need := 3 * (m + 1) + 2) hdep_0 hnc2 (fcLB_mono hlb2 (by omega))
        exact ⟨by rcases hdep_0 with ⟨e, hne⟩; exact ⟨_, _, hne⟩, hlb3⟩
      -- Apply Round 4 Theorem 1 (`f1_semantic_cascade_rule`)!
      apply f1_semantic_cascade_rule (pairs := pairs) (lb_all := 3 * (m + 1) + 2) hnd
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        have hi' := List.mem_range.mp hi
        exact protectedFn_dependsOn_switch (G := bookGraph (m + 1)) (by simp [bookGraph]; omega)
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact (hna i (List.mem_range.mp hi)).1
      · intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact (hna i (List.mem_range.mp hi)).2
      · -- Cross-essentiality: `DependsOn (restrictFn f (2 + i) false) (2 + j)` for `i ≠ j`!
        intro p1 hp1 p2 hp2 hne
        rcases List.mem_map.mp hp1 with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨j, hj, rfl⟩
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        have hij : i ≠ j := by intro e; subst e; exact hne rfl
        let env : Nat → Bool := fun w => if w = N + 1 + j ∨ w = N + 1 + (m + 1) + j then false else true
        refine ⟨env, ?_⟩
        have h0 : restrictFn f (2 + i) false (update env (2 + j) false) = false := by
          cases h : restrictFn f (2 + i) false (update env (2 + j) false); rfl
          rw [restrictFn] at h; simp only [f, protectedFn_bookGraph_iff] at h
          rcases h.2.2 j hj' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        have h1 : restrictFn f (2 + i) false (update env (2 + j) true) = true := by
          rw [restrictFn]; simp only [f, protectedFn_bookGraph_iff]
          refine ⟨Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)),
                  Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)), fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *))
          · exact Or.inr (Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)))
        rw [h0, h1]; simp
      · -- Pairwise JNC: `R5HasJNC f (2 + i) false (2 + j)` for `i ≠ j`!
        intro p1 hp1 p2 hp2 hne
        rcases List.mem_map.mp hp1 with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨j, hj, rfl⟩
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        have hij : i ≠ j := by intro e; subst e; exact hne rfl
        let env : Nat → Bool := fun w =>
          if w = N + 1 + i ∨ w = N + 1 + (m + 1) + i ∨ w = N + 1 + j ∨ w = N + 1 + (m + 1) + j then false else true
        have h11 : f (update (update env (2 + i) true) (2 + j) true) = true := by
          simp only [f, protectedFn_bookGraph_iff]
          refine ⟨Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)),
                  Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)), fun k hk => ?_⟩
          by_cases hkj : k = j
          · subst hkj; exact Or.inl (by simp only [update]; simp)
          · by_cases hki : k = i
            · subst hki; exact Or.inl (by simp only [update]; repeat (first | omega | rfl | split | simp at *))
            · exact Or.inr (Or.inl (by simp only [update, N, env]; repeat (first | omega | rfl | split | simp at *)))
        have h01 : f (update (update env (2 + j) true) (2 + i) false) = false := by
          cases h : f (update (update env (2 + j) true) (2 + i) false); rfl
          simp only [f, protectedFn_bookGraph_iff] at h
          rcases h.2.2 i hi' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        have h10 : f (update (update env (2 + i) true) (2 + j) false) = false := by
          cases h : f (update (update env (2 + i) true) (2 + j) false); rfl
          simp only [f, protectedFn_bookGraph_iff] at h
          rcases h.2.2 j hj' with a | b | c
          · simp only [update] at a; repeat (first | omega | cases a | split at a | simp at *)
          · simp only [update, N, env] at b; repeat (first | omega | cases b | split at b | simp at *)
          · simp only [update, N, env] at c; repeat (first | omega | cases c | split at c | simp at *)
        refine ⟨env, ⟨true, ?_⟩, ?_⟩
        · change f (update (update env (2 + j) true) (2 + i) false) ≠ f (update (update env (2 + j) true) (2 + i) true)
          rw [h01, update_comm env (show 2 + j ≠ 2 + i by omega), h11]; simp
        · change f (update (update env (2 + i) (!false)) (2 + j) false) ≠ f (update (update env (2 + i) (!false)) (2 + j) true)
          simp only [Bool.not_false]; rw [h10, h11]; simp
      · exact hall_lb.1
      · exact hall_lb.2
      · rw [hplen]; omega

end FcKernel
