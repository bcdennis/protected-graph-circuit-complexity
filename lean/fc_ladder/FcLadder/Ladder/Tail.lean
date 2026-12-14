/-
  FcLadder/Ladder/Tail.lean

  Generic gate-elimination helpers on the `FcKernel` model and Lemma 0
  (Universal 2-Pendant Tail Theorem, lower bound): attaching a protected path
  `v - w - p` to a protected function costs at least 5 gates.

  The host function is abstracted as `G env a`, meaning "the host with the extra
  disjunct `a` added to the attachment vertex `v`" (i.e. `G env a = g(x_v ← x_v ∨ a)`).

  Zero sorry, zero extra axioms.
-/
import FcLadder.Ladder.Basic

namespace FcLadder

open FcKernel

/-! ### Small generic helpers -/

theorem dependsOn_of_vals {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} (env : α → Bool)
    (h : f (update env x false) ≠ f (update env x true)) : DependsOn f x := ⟨env, h⟩

theorem nonConst_of_vals {α : Type} {f : BoolFn α} (e1 e2 : α → Bool)
    (h1 : f e1 = true) (h2 : f e2 = false) : NonConst f :=
  ⟨e1, e2, by rw [h1, h2]; decide⟩

theorem fcLB_of_eq {α : Type} {f g : BoolFn α} {n : Nat} (h : f = g) (hf : FcLB f n) :
    FcLB g n := h ▸ hf

theorem nonConst_of_eq {α : Type} {f g : BoolFn α} (h : f = g) (hf : NonConst f) :
    NonConst g := h ▸ hf

theorem dependsOn_of_eq {α : Type} [DecidableEq α] {f g : BoolFn α} {x : α} (h : f = g)
    (hf : DependsOn f x) : DependsOn g x := h ▸ hf

/-- Renaming: if `f env = g (env ∘ φ)` for all `env`, lower bounds transfer from `g` to `f`. -/
theorem fcLB_rename {α β : Type} {f : BoolFn α} {g : BoolFn β} {n : Nat}
    (φ : α → β) (ψ : β → α) (hψφ : ∀ b, φ (ψ b) = b)
    (hfg : ∀ env : β → Bool, f (fun a => env (φ a)) = g env) (hg : FcLB g n) : FcLB f n := by
  apply fcLB_of_mapVars φ hfg hg

/-! ### Lemma 0: the 2-pendant tail -/

/-- The tail attachment: `G(v ← v ∨ e1) ∧ (x_w ∨ e1 ∨ e2) ∧ (x_p ∨ e2)`. -/
def tailFn {α : Type} (G : (α → Bool) → Bool → Bool) (e1 xw e2 xp : α) : BoolFn α :=
  fun env => G env (env e1) && (env xw || env e1 || env e2) && (env xp || env e2)

/-- `G` does not read the variables in `S`. -/
def GIndep {α : Type} (G : (α → Bool) → Bool → Bool) (S : α → Prop) : Prop :=
  ∀ env env' a, (∀ v, ¬ S v → env v = env' v) → G env a = G env' a

theorem GIndep.upd {α : Type} [DecidableEq α] {G : (α → Bool) → Bool → Bool} {S : α → Prop}
    (hG : GIndep G S) {y : α} (hy : S y) (env : α → Bool) (c a : Bool) :
    G (update env y c) a = G env a :=
  hG _ _ a (fun v hv => update_other env (fun h => hv (by rw [h]; exact hy)) c)

/-- **Lemma 0 (lower bound).** -/
theorem tail_lb {α : Type} [DecidableEq α] (G : (α → Bool) → Bool → Bool) (S : α → Prop)
    (e1 xw e2 xp : α)
    (hS1 : S e1) (hSw : S xw) (hS2 : S e2) (hSp : S xp)
    (h1w : e1 ≠ xw) (h12 : e1 ≠ e2) (h1p : e1 ≠ xp) (hw2 : xw ≠ e2) (hwp : xw ≠ xp)
    (h2p : e2 ≠ xp)
    (hG : GIndep G S)
    (hflip : ∃ env, G env false = false ∧ G env true = true)
    (htrue : ∃ env, G env false = true)
    {m : Nat} (hm : FcLB (fun env => G env false) m) :
    FcLB (tailFn G e1 xw e2 xp) (m + 5) := by
  obtain ⟨ef, hef0, hef1⟩ := hflip
  obtain ⟨et, het⟩ := htrue
  -- useful update facts
  have u : ∀ (env : α → Bool) (x y : α) (c : Bool), y ≠ x → update env x c y = env y :=
    fun env x y c h => update_other env h c
  -- restrictions
  have hR1 : restrictFn (tailFn G e1 xw e2 xp) xw true =
      fun env => G env (env e1) && (env xp || env e2) := by
    funext env
    simp only [restrictFn, tailFn, hG.upd hSw, update_same, u env xw e1 true h1w,
      u env xw e2 true hw2.symm, u env xw xp true hwp.symm]
    cases G env (env e1) <;> simp
  have hR0 : restrictFn (tailFn G e1 xw e2 xp) xw false =
      fun env => G env (env e1) && (env e1 || env e2) && (env xp || env e2) := by
    funext env
    simp only [restrictFn, tailFn, hG.upd hSw, update_same, u env xw e1 false h1w,
      u env xw e2 false hw2.symm, u env xw xp false hwp.symm, Bool.false_or]
  -- Branch xw = 1
  have hB1 : FcLB (restrictFn (tailFn G e1 xw e2 xp) xw true) (m + 3) := by
    rw [hR1]
    -- pin e1 = 0
    have hr1 : restrictFn (fun env => G env (env e1) && (env xp || env e2)) e1 false =
        fun env => G env false && (env xp || env e2) := by
      funext env
      simp only [restrictFn, hG.upd hS1, update_same, u env e1 xp false h1p.symm,
        u env e1 e2 false h12.symm]
    have hr2 : restrictFn (fun env => G env false && (env xp || env e2)) e2 false =
        fun env => G env false && env xp := by
      funext env
      simp only [restrictFn, hG.upd hS2, update_same, u env e2 xp false h2p.symm, Bool.or_false]
    have hr3 : restrictFn (fun env => G env false && env xp) xp true = fun env => G env false := by
      funext env
      simp only [restrictFn, hG.upd hSp, update_same, Bool.and_true]
    have hnc3 : NonConst (fun env => G env false) := nonConst_of_vals et ef het hef0
    have s3 : FcLB (fun env => G env false && env xp) (m + 1) := by
      refine pin1_add (x := xp) (a := true) ?_ (by rw [hr3]; exact hnc3) (by rw [hr3]; exact hm)
      refine dependsOn_of_vals et ?_
      simp only [hG.upd hSp, update_same, het]; simp
    have s2 : FcLB (fun env => G env false && (env xp || env e2)) (m + 2) := by
      refine pin1_add (x := e2) (a := false) ?_ ?_ (by rw [hr2]; exact s3)
      · refine dependsOn_of_vals (update et xp false) ?_
        simp only [hG.upd hS2, hG.upd hSp, update_same, u _ e2 xp _ h2p.symm, het]; simp
      · rw [hr2]
        refine nonConst_of_vals (update et xp true) (update et xp false) ?_ ?_ <;>
          simp only [hG.upd hSp, update_same, het] <;> rfl
    refine pin1_add (x := e1) (a := false) ?_ ?_ (by rw [hr1]; exact s2)
    · refine dependsOn_of_vals (update ef xp true) ?_
      simp only [hG.upd hS1, hG.upd hSp, update_same, u _ e1 xp _ h1p.symm, hef0, hef1]
      simp
    · rw [hr1]
      refine nonConst_of_vals (update et xp true) (update ef xp true) ?_ ?_ <;>
        simp only [hG.upd hSp, update_same, het, hef0] <;> rfl
  -- Branch xw = 0
  have hB0 : FcLB (restrictFn (tailFn G e1 xw e2 xp) xw false) (m + 3) := by
    rw [hR0]
    have hr1 : restrictFn (fun env => G env (env e1) && (env e1 || env e2) && (env xp || env e2))
        xp false = fun env => G env (env e1) && env e2 := by
      funext env
      simp only [restrictFn, hG.upd hSp, update_same, u env xp e1 false h1p,
        u env xp e2 false h2p, Bool.false_or]
      cases G env (env e1) <;> cases env e1 <;> cases env e2 <;> rfl
    have hr2 : restrictFn (fun env => G env (env e1) && env e2) e2 true =
        fun env => G env (env e1) := by
      funext env
      simp only [restrictFn, hG.upd hS2, update_same, u env e2 e1 true h12, Bool.and_true]
    have hr3 : restrictFn (fun env => G env (env e1)) e1 false = fun env => G env false := by
      funext env
      simp only [restrictFn, hG.upd hS1, update_same]
    have hnc3 : NonConst (fun env => G env false) := nonConst_of_vals et ef het hef0
    have s3 : FcLB (fun env => G env (env e1)) (m + 1) := by
      refine pin1_add (x := e1) (a := false) ?_ (by rw [hr3]; exact hnc3) (by rw [hr3]; exact hm)
      refine dependsOn_of_vals ef ?_
      simp only [hG.upd hS1, update_same, hef0, hef1]; simp
    have s2 : FcLB (fun env => G env (env e1) && env e2) (m + 2) := by
      refine pin1_add (x := e2) (a := true) ?_ ?_ (by rw [hr2]; exact s3)
      · refine dependsOn_of_vals (update ef e1 true) ?_
        simp only [hG.upd hS2, hG.upd hS1, update_same, u _ e2 e1 _ h12, hef1]; simp
      · rw [hr2]
        refine nonConst_of_vals (update ef e1 true) (update ef e1 false) ?_ ?_ <;>
          simp only [hG.upd hS1, update_same, hef0, hef1]
    refine pin1_add (x := xp) (a := false) ?_ ?_ (by rw [hr1]; exact s2)
    · refine dependsOn_of_vals (update (update ef e1 true) e2 false) ?_
      simp only [hG.upd hSp, hG.upd hS2, hG.upd hS1, update_same, u _ xp e1 _ h1p,
        u _ xp e2 _ h2p, u _ e2 e1 _ h12, hef1]
      simp
    · rw [hr1]
      refine nonConst_of_vals (update (update ef e1 true) e2 true)
        (update (update ef e1 true) e2 false) ?_ ?_ <;>
        simp only [hG.upd hS2, hG.upd hS1, update_same, u _ e2 e1 _ h12, hef1] <;> rfl
  -- SPLIT_2 on xw
  have hdep : DependsOn (tailFn G e1 xw e2 xp) xw := by
    refine dependsOn_of_vals (update (update (update et e1 false) e2 false) xp true) ?_
    simp only [tailFn, hG.upd hSw, hG.upd hSp, hG.upd hS2, hG.upd hS1, update_same,
      u _ xw e1 _ h1w, u _ xw e2 _ hw2.symm, u _ xw xp _ hwp.symm,
      u _ xp e1 _ h1p, u _ xp e2 _ h2p, u _ e2 e1 _ h12, het]
    simp
  have hnc1 : NonConst (restrictFn (tailFn G e1 xw e2 xp) xw true) := by
    rw [hR1]
    refine nonConst_of_vals (update (update (update et e1 false) xp false) e2 true)
      (update (update (update et e1 false) xp false) e2 false) ?_ ?_ <;>
      simp only [hG.upd hS2, hG.upd hSp, hG.upd hS1, update_same, u _ e2 e1 _ h12,
        u _ e2 xp _ h2p.symm, u _ xp e1 _ h1p, het] <;> rfl
  have hnc0 : NonConst (restrictFn (tailFn G e1 xw e2 xp) xw false) := by
    rw [hR0]
    refine nonConst_of_vals (update (update (update et e1 false) xp false) e2 true)
      (update (update (update et e1 false) xp false) e2 false) ?_ ?_ <;>
      simp only [hG.upd hS2, hG.upd hSp, hG.upd hS1, update_same, u _ e2 e1 _ h12,
        u _ e2 xp _ h2p.symm, u _ xp e1 _ h1p, het] <;> rfl
  have := split2_add hdep hnc0 hnc1 hB0 hB1
  simpa using this

end FcLadder
