/-
  FcLadder/Ladder/Basic.lean

  Protected ladder functions as a recursive monotone CNF over an explicit variable type,
  plus the structural lemmas (congruence, evaluation, top-substitution, reflection) used
  in the all-`k` ladder proof.

  `L j env eu ev` is the protected `2 × j` ladder CNF where the two end-corner clauses of
  rung `j` additionally contain the Boolean disjuncts `eu` (top corner `u_j`) and `ev`
  (bottom corner `v_j`).

  Built on the vendored `FcKernel` circuit library (snapshot of `scratch/lean_kernel`,
  see `FcKernel/SNAPSHOT_SHA256.txt`).  Zero sorry, zero extra axioms.
-/
import FcKernel.Rules

namespace FcLadder

open FcKernel

/-- Variables of protected ladders / pendant ladders. -/
inductive LV where
  | xu (i : Nat)   -- switch of top vertex `u_i`
  | xv (i : Nat)   -- switch of bottom vertex `v_i`
  | r (i : Nat)    -- rung edge `(u_i, v_i)`
  | t (i : Nat)    -- top rail edge `(u_i, u_{i+1})`
  | b (i : Nat)    -- bottom rail edge `(v_i, v_{i+1})`
  | xp             -- switch of the pendant vertex `p`
  | ep             -- pendant edge `(v_k, p)`
  deriving DecidableEq, Repr

/-- Value of the top rail edge feeding rung `j + 1` (no rail before rung `1`). -/
def tv (env : LV → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => env (.t (j + 1))

/-- Value of the bottom rail edge feeding rung `j + 1`. -/
def bv (env : LV → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => env (.b (j + 1))

/-- The protected `2 × j` ladder CNF with extra disjuncts `eu, ev` on the last corners. -/
def L : Nat → (LV → Bool) → Bool → Bool → Bool
  | 0, _, _, _ => true
  | j + 1, env, eu, ev =>
    L j env (tv env j) (bv env j) &&
    (env (.xu (j + 1)) || env (.r (j + 1)) || tv env j || eu) &&
    (env (.xv (j + 1)) || env (.r (j + 1)) || bv env j || ev)

/-- Protected ladder `F_k`. -/
def Fk (k : Nat) : BoolFn LV := fun env => L k env false false

/-- Single-pendant ladder `P_k` (pendant `p` on corner `v_k` via edge `ep`). -/
def Pk (k : Nat) : BoolFn LV := fun env => L k env false (env .ep) && (env .xp || env .ep)

/-- Double-corner-pinned cap `K(F_m) = F_{m+1}|_{x_{u_{m+1}} = x_{v_{m+1}} = 0}`. -/
def Kk (m : Nat) : BoolFn LV := fun env =>
  (env (.r (m + 1)) || env (.t m)) && (env (.r (m + 1)) || env (.b m)) &&
    L m env (env (.t m)) (env (.b m))

/-- Variables occurring in `L j`. -/
def inL (j : Nat) : LV → Prop
  | .xu i => 1 ≤ i ∧ i ≤ j
  | .xv i => 1 ≤ i ∧ i ≤ j
  | .r i => 1 ≤ i ∧ i ≤ j
  | .t i => 1 ≤ i ∧ i + 1 ≤ j
  | .b i => 1 ≤ i ∧ i + 1 ≤ j
  | .xp => False
  | .ep => False

theorem inL_mono {j j' : Nat} (h : j ≤ j') {v : LV} (hv : inL j v) : inL j' v := by
  cases v <;> simp only [inL] at hv ⊢ <;> omega

theorem tv_congr {env env' : LV → Bool} {j : Nat}
    (h : ∀ v, inL (j + 1) v → env v = env' v) : tv env j = tv env' j := by
  cases j with
  | zero => rfl
  | succ j => exact h (.t (j + 1)) (by simp only [inL]; omega)

theorem bv_congr {env env' : LV → Bool} {j : Nat}
    (h : ∀ v, inL (j + 1) v → env v = env' v) : bv env j = bv env' j := by
  cases j with
  | zero => rfl
  | succ j => exact h (.b (j + 1)) (by simp only [inL]; omega)

theorem L_congr : ∀ (j : Nat) (env env' : LV → Bool) (eu ev : Bool),
    (∀ v, inL j v → env v = env' v) → L j env eu ev = L j env' eu ev
  | 0, _, _, _, _, _ => rfl
  | j + 1, env, env', eu, ev, h => by
    have h' : ∀ v, inL j v → env v = env' v := fun v hv => h v (inL_mono (by omega) hv)
    simp only [L]
    rw [L_congr j env env' _ _ h', tv_congr h, bv_congr h,
      h (.xu (j + 1)) (by simp only [inL]; omega), h (.xv (j + 1)) (by simp only [inL]; omega),
      h (.r (j + 1)) (by simp only [inL]; omega)]

theorem L_update_indep (j : Nat) (env : LV → Bool) (x : LV) (c : Bool) (eu ev : Bool)
    (hx : ¬ inL j x) : L j (update env x c) eu ev = L j env eu ev := by
  apply L_congr
  intro v hv
  have hvx : v ≠ x := fun h => hx (h ▸ hv)
  exact update_other env hvx c

/-- `L j` is satisfied when all switches of rungs `1..j` are on. -/
theorem L_true : ∀ (j : Nat) (env : LV → Bool) (eu ev : Bool),
    (∀ i, 1 ≤ i → i ≤ j → env (.xu i) = true ∧ env (.xv i) = true) → L j env eu ev = true
  | 0, _, _, _, _ => rfl
  | j + 1, env, eu, ev, h => by
    simp only [L]
    rw [L_true j env _ _ (fun i h1 h2 => h i h1 (by omega)),
      (h (j + 1) (by omega) (Nat.le_refl _)).1, (h (j + 1) (by omega) (Nat.le_refl _)).2]
    rfl

/-- Unfolding `L` at a positive width. -/
theorem L_succ (j : Nat) (env : LV → Bool) (eu ev : Bool) :
    L (j + 1) env eu ev =
      (L j env (tv env j) (bv env j) &&
      (env (.xu (j + 1)) || env (.r (j + 1)) || tv env j || eu) &&
      (env (.xv (j + 1)) || env (.r (j + 1)) || bv env j || ev)) := rfl

/-- Substituting `x_{u_j} ← x_{u_j} ∨ a` adds the disjunct `a` to the top end corner. -/
theorem L_or_u (j : Nat) (env : LV → Bool) (a eu ev : Bool) :
    L (j + 1) (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) eu ev =
      L (j + 1) env (eu || a) ev := by
  have hL : L j (update env (.xu (j + 1)) (env (.xu (j + 1)) || a))
      (tv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j)
      (bv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j) =
      L j env (tv env j) (bv env j) := by
    have htv : tv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j = tv env j := by
      cases j <;> simp [tv, update]
    have hbv : bv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j = bv env j := by
      cases j <;> simp [bv, update]
    rw [htv, hbv, L_update_indep j env _ _ _ _ (by simp only [inL]; omega)]
  have htv : tv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j = tv env j := by
    cases j <;> simp [tv, update]
  have hbv : bv (update env (.xu (j + 1)) (env (.xu (j + 1)) || a)) j = bv env j := by
    cases j <;> simp [bv, update]
  simp only [L_succ]
  rw [hL, htv, hbv]
  simp only [update, if_pos rfl, LV.xv.injEq, LV.r.injEq, reduceCtorEq, if_false]
  cases env (.xu (j + 1)) <;> cases env (.r (j + 1)) <;> cases tv env j <;> cases eu <;>
    cases a <;> simp

/-- Substituting `x_{v_j} ← x_{v_j} ∨ a` adds the disjunct `a` to the bottom end corner. -/
theorem L_or_v (j : Nat) (env : LV → Bool) (a eu ev : Bool) :
    L (j + 1) (update env (.xv (j + 1)) (env (.xv (j + 1)) || a)) eu ev =
      L (j + 1) env eu (ev || a) := by
  have htv : tv (update env (.xv (j + 1)) (env (.xv (j + 1)) || a)) j = tv env j := by
    cases j <;> simp [tv, update]
  have hbv : bv (update env (.xv (j + 1)) (env (.xv (j + 1)) || a)) j = bv env j := by
    cases j <;> simp [bv, update]
  have hL : L j (update env (.xv (j + 1)) (env (.xv (j + 1)) || a))
      (tv env j) (bv env j) = L j env (tv env j) (bv env j) :=
    L_update_indep j env _ _ _ _ (by simp only [inL]; omega)
  simp only [L_succ]
  rw [htv, hbv, hL]
  simp only [update, if_pos rfl, LV.xu.injEq, LV.r.injEq, reduceCtorEq, if_false]
  cases env (.xv (j + 1)) <;> cases env (.r (j + 1)) <;> cases bv env j <;> cases ev <;>
    cases a <;> simp

/-- Vertical reflection of the ladder (`u ↔ v`, `t ↔ b`). -/
def refl : LV → LV
  | .xu i => .xv i
  | .xv i => .xu i
  | .r i => .r i
  | .t i => .b i
  | .b i => .t i
  | .xp => .xp
  | .ep => .ep

theorem refl_refl (v : LV) : refl (refl v) = v := by
  cases v <;> rfl

theorem L_refl : ∀ (j : Nat) (env : LV → Bool) (eu ev : Bool),
    L j (fun v => env (refl v)) eu ev = L j env ev eu
  | 0, _, _, _ => rfl
  | j + 1, env, eu, ev => by
    have htv : tv (fun v => env (refl v)) j = bv env j := by cases j <;> rfl
    have hbv : bv (fun v => env (refl v)) j = tv env j := by cases j <;> rfl
    simp only [L_succ]
    rw [htv, hbv, L_refl j env]
    simp only [refl]
    cases L j env (tv env j) (bv env j) <;> simp [Bool.and_comm]

/-! ### Standard evaluation environments -/

/-- All switches on, all edges off. -/
def envS : LV → Bool
  | .xu _ => true
  | .xv _ => true
  | .xp => true
  | _ => false

/-- All switches on, all edges on. -/
def envT : LV → Bool := fun _ => true

theorem L_envS_true (j : Nat) (eu ev : Bool) (env : LV → Bool)
    (h : ∀ i, 1 ≤ i → i ≤ j → env (.xu i) = true ∧ env (.xv i) = true) :
    L j env eu ev = true := L_true j env eu ev h

end FcLadder
