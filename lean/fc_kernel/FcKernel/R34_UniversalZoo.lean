/-
  FcKernel/R34_UniversalZoo.lean
  Formalization of Round-3 Results 3 & 4:
  Universal Zero-FIRST_GATE Attachment Zoo & Universal Bridge-C_4 `Ω(|V|)` Separation!

  Headline Theorems (UNCONDITIONAL, ALL `base` / ALL `G`, ZERO `FIRST_GATE`):
  1. `universal_attach_P2_exact`:    `ExactComplexity (attachP2 base xv) (B + 5)`
  2. `universal_attach_P3_lb`:       `FcLB (attachP3 base xv) (B + 7)`
  3. `universal_attach_P4_exact`:    `ExactComplexity (attachP4 base xv) (B + 10)`
  4. `universal_attach_C4_prot_lb`:  `FcLB (attachC4Prot base xv) (B + 9)`
  5. `universal_bridge_C4_exact`:    `ExactComplexity (attachBridgeC4 base xv) (B + 7)`
     plus `attachBridgeC4Graph_nu` (`ν(G + bridge + C_4) = ν(G) + 2`),
     `attachBridgeC4Graph_ubMatch` (`Δ UB_match = +8` vs `Δ B = Δ C = Δ B_mon = +7`),
     and `universal_bridge_C4_graph_exact` on concrete `FinGraph`s!
  6. `bridge_C4_star_separation`:    For ALL `m ≥ 1`, the connected Bridge-C_4 Star `H_m^+`
     (`|V| = 4m + 1`, `|E| = 5m`, `ν = 2m`) achieves exact `7m < 8m = UB_match(H_m^+)`,
     giving an unbounded linear separation `UB_match - B = m = (|V| - 1) / 4 = Ω(|V|)`.

  Zero sorry, zero admit, zero axiom, zero native_decide.
-/

import FcKernel.DisjointNonRO
import FcKernel.R34_CyclesPaths

namespace FcKernel

open Classical

/-! ### Section 1: Positive Essentiality, `attachFn`, and Universal Combinators -/

/-- A variable `xv` is positively essential in `base` if there is an environment `e0` where
    flipping `xv` from `false` to `true` flips `base` from `false` to `true`.
    (Holds automatically for every protected vertex bit `x_v` of any `FinGraph`!) -/
def PosEssential {α : Type} [DecidableEq α] (base : BoolFn α) (xv : α) : Prop :=
  ∃ e0 : α → Bool, base (update e0 xv false) = false ∧ base (update e0 xv true) = true

theorem PosEssential.dependsOn {α : Type} [DecidableEq α] {base : BoolFn α} {xv : α}
    (h : PosEssential base xv) : DependsOn base xv := by
  rcases h with ⟨e0, h0, h1⟩
  exact ⟨e0, by rw [h0, h1]; decide⟩

theorem PosEssential.nonConst {α : Type} [DecidableEq α] {base : BoolFn α} {xv : α}
    (h : PosEssential base xv) : NonConst base :=
  dependsOn_nonConst h.dependsOn

/-- Generic gadget attachment to a base function `base` at a protected variable `xv`:
    `attachFn base xv cl bnd env := evalCNF cl env && base (update env xv (env xv || evalClause bnd env))`. -/
def attachFn (base : BoolFn Nat) (xv : Nat) (cl : CNF) (bnd : Clause) : BoolFn Nat :=
  fun env => evalCNF cl env && base (update env xv (env xv || evalClause bnd env))

/-- If `base` does not depend on any variable `< K`, then `base e1 = base e2` whenever `e1, e2` agree on `≥ K`. -/
theorem base_eq_of_ge {base : BoolFn Nat} :
    ∀ (K : Nat), (∀ y < K, ¬ DependsOn base y) →
    ∀ (e1 e2 : Nat → Bool), (∀ y, K ≤ y → e1 y = e2 y) → base e1 = base e2 := by
  intro K
  induction K with
  | zero =>
    intro _ e1 e2 h
    have heq : e1 = e2 := funext fun y => h y (Nat.zero_le y)
    rw [heq]
  | succ k ih =>
    intro hnd e1 e2 hge
    have hnd_k : ¬ DependsOn base k := hnd k (Nat.lt_succ_self k)
    have hnd_lt : ∀ y < k, ¬ DependsOn base y := fun y hy => hnd y (Nat.lt_succ_of_lt hy)
    let e1' := update e1 k (e2 k)
    have hstep1 : base e1 = base e1' := by
      have hflip : base (update e1 k false) = base (update e1 k true) :=
        Classical.byContradiction fun hne => hnd_k ⟨e1, hne⟩
      have h1 : e1 = update e1 k (e1 k) := by
        funext y; by_cases hy : y = k <;> simp [update, hy]
      rw [h1]
      dsimp only [e1']
      cases e1 k <;> cases e2 k
      · rfl
      · exact hflip
      · exact hflip.symm
      · rfl
    have hstep2 : base e1' = base e2 := by
      apply ih hnd_lt e1' e2
      intro y hy
      by_cases hyk : y = k
      · subst hyk; simp [e1', update_same]
      · simp [e1', update_other _ hyk, hge y (by omega)]
    exact hstep1.trans hstep2

/-- Computable check that all variables in a clause are `< K`. -/
def clauseVarsLt (K : Nat) (c : Clause) : Bool :=
  c.all (fun u => decide (u < K))

/-- Computable check that all variables in a CNF are `< K`. -/
def cnfVarsLt (K : Nat) (cl : CNF) : Bool :=
  cl.all (clauseVarsLt K)

/-- Computable check that no clause in `cl` is empty. -/
def cnfNoEmpty (cl : CNF) : Bool :=
  cl.all (fun c => !c.isEmpty)

/-- Computable sufficient condition for `DependsOn (attachFn base xv cl bnd) v`
    (assuming `isNormCNF cl`, `isStrictlySorted bnd`, vars `< K ≤ xv`, `PosEssential base xv`). -/
def attachVarEss (cl : CNF) (bnd : Clause) (v : Nat) : Bool :=
  cnfDependsOn cl v ||
  (clauseContains bnd v && cl.all (fun c => c.any (fun u => !clauseContains bnd u || u == v)))

private theorem clauseVarsLt_mem {K : Nat} {c : Clause} (h : clauseVarsLt K c = true) :
    ∀ u ∈ c, u < K := by
  simp only [clauseVarsLt, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private theorem cnfVarsLt_mem {K : Nat} {cl : CNF} (h : cnfVarsLt K cl = true) :
    ∀ c ∈ cl, ∀ u ∈ c, u < K := by
  simp only [cnfVarsLt, List.all_eq_true] at h
  exact fun c hc => clauseVarsLt_mem (h c hc)

/-- `attachFn base xv cl bnd` is `NonConst` whenever `cl` has no empty clause and all gadget vars `< K ≤ xv`. -/
theorem attachFn_nonConst {base : BoolFn Nat} {xv K : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause}
    (hne : cnfNoEmpty cl = true) (hcl_lt : cnfVarsLt K cl = true) (hbnd_lt : clauseVarsLt K bnd = true) :
    NonConst (attachFn base xv cl bnd) := by
  rcases hpos with ⟨e0, h0, h1⟩
  let eHi : Nat → Bool := fun u => if u < K then true else update e0 xv true u
  let eLo : Nat → Bool := fun u => if u < K then false else update e0 xv false u
  have hcl_hi : evalCNF cl eHi = true := by
    rw [evalCNF_iff]; intro c hc
    simp only [cnfNoEmpty, List.all_eq_true, Bool.not_eq_true'] at hne
    cases hc_eq : c with
    | nil => have := hne c hc; simp [hc_eq] at this
    | cons u rest =>
      rw [evalClause_iff]
      have hu : u < K := cnfVarsLt_mem hcl_lt (u :: rest) (hc_eq ▸ hc) u (List.mem_cons_self ..)
      exact ⟨u, List.mem_cons_self .., by simp [eHi, hu]⟩
  have hbase_hi : base (update eHi xv (eHi xv || evalClause bnd eHi)) = true := by
    have hxv : eHi xv = true := by simp [eHi, show ¬ (xv < K) by omega, update_same]
    rw [hxv, Bool.true_or]
    rw [base_eq_of_ge K hdisj _ (update e0 xv true) (fun y hy => by
      by_cases hyx : y = xv
      · subst hyx; simp [update_same]
      · simp [update_other _ hyx, eHi, show ¬ (y < K) by omega])]
    exact h1
  have hbnd_lo : evalClause bnd eLo = false := by
    cases h : evalClause bnd eLo
    · rfl
    · rcases (evalClause_iff bnd eLo).mp h with ⟨u, hu, huv⟩
      have hlt := clauseVarsLt_mem hbnd_lt u hu
      simp [eLo, hlt] at huv
  have hbase_lo : base (update eLo xv (eLo xv || evalClause bnd eLo)) = false := by
    have hxv : eLo xv = false := by simp [eLo, show ¬ (xv < K) by omega, update_same]
    rw [hxv, hbnd_lo, Bool.false_or]
    rw [base_eq_of_ge K hdisj _ (update e0 xv false) (fun y hy => by
      by_cases hyx : y = xv
      · subst hyx; simp [update_same]
      · simp [update_other _ hyx, eLo, show ¬ (y < K) by omega])]
    exact h0
  refine ⟨eLo, eHi, ?_⟩
  simp [attachFn, hcl_hi, hbase_hi, hbase_lo]

/-- Soundness of `attachVarEss`: `attachVarEss cl bnd v = true → DependsOn (attachFn base xv cl bnd) v`. -/
theorem attachFn_dependsOn {base : BoolFn Nat} {xv K : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause} {v : Nat}
    (hnorm : isNormCNF cl = true) (hbnd_s : isStrictlySorted bnd = true)
    (hcl_lt : cnfVarsLt K cl = true) (hbnd_lt : clauseVarsLt K bnd = true) (hv_lt : v < K)
    (hess : attachVarEss cl bnd v = true) :
    DependsOn (attachFn base xv cl bnd) v := by
  rcases hpos with ⟨e0, h0, h1⟩
  simp only [attachVarEss, Bool.or_eq_true, Bool.and_eq_true] at hess
  rcases hess with hcl_dep | ⟨hbnd_v, hcl_ok⟩
  · -- Case 1: `v` appears in some clause `c ∈ cl`
    simp only [cnfDependsOn, List.any_eq_true] at hcl_dep
    rcases hcl_dep with ⟨c, hc_mem, hc_v⟩
    have hv_c : v ∈ c := (clauseContains_iff_mem (isNormCNF_clauses hnorm c hc_mem).2 v).mp hc_v
    let env : Nat → Bool := fun u => if u < K then (if u ∈ c then false else true) else update e0 xv true u
    have hbase_t : ∀ b : Bool, base (update (update env v b) xv ((update env v b) xv || evalClause bnd (update env v b))) = true := by
      intro b
      have hxv : (update env v b) xv = true := by
        rw [update_other _ (show xv ≠ v by omega)]
        simp [env, show ¬ (xv < K) by omega, update_same]
      rw [hxv, Bool.true_or]
      rw [base_eq_of_ge K hdisj _ (update e0 xv true) (fun y hy => by
        by_cases hyx : y = xv
        · subst hyx; simp [update_same]
        · simp [update_other _ hyx, update_other _ (show y ≠ v by omega), env, show ¬ (y < K) by omega])]
      exact h1
    have hcl_f : evalCNF cl (update env v false) = false := by
      cases h : evalCNF cl (update env v false)
      · rfl
      · exfalso
        rcases (evalClause_iff c _).mp ((evalCNF_iff cl _).mp h c hc_mem) with ⟨u, huc, huv⟩
        have hult := cnfVarsLt_mem hcl_lt c hc_mem u huc
        by_cases huv_eq : u = v
        · subst huv_eq; simp [update_same] at huv
        · simp [update_other _ huv_eq, env, hult, huc] at huv
    have hcl_t : evalCNF cl (update env v true) = true := by
      rw [evalCNF_iff]; intro k hk
      by_cases hkc : k = c
      · subst hkc; exact (evalClause_iff k _).mpr ⟨v, hv_c, update_same _ _ _⟩
      · have hnsub := isNormCNF_irredundant hnorm c hc_mem k hk hkc
        have hex : ∃ u ∈ k, u ∉ c := by
          apply Classical.byContradiction
          intro hall
          exact hnsub (fun u hu => Classical.byContradiction (fun hn => hall ⟨u, hu, hn⟩))
        rcases hex with ⟨u, huk, hunc⟩
        have hult := cnfVarsLt_mem hcl_lt k hk u huk
        have huv_ne : u ≠ v := fun e => hunc (e ▸ hv_c)
        exact (evalClause_iff k _).mpr ⟨u, huk, by simp [update_other _ huv_ne, env, hult, hunc]⟩
    refine ⟨env, ?_⟩
    simp [attachFn, hbase_t false, hbase_t true, hcl_f, hcl_t]
  · -- Case 2: `v ∈ bnd` and every `c ∈ cl` has a literal outside `bnd` or equal to `v`
    have hv_bnd : v ∈ bnd := (clauseContains_iff_mem hbnd_s v).mp hbnd_v
    let env : Nat → Bool := fun u => if u < K then (if u ∈ bnd then false else true) else update e0 xv false u
    have hbnd_f : evalClause bnd (update env v false) = false := by
      cases h : evalClause bnd (update env v false)
      · rfl
      · exfalso
        rcases (evalClause_iff bnd _).mp h with ⟨u, hub, huv⟩
        have hult := clauseVarsLt_mem hbnd_lt u hub
        by_cases huv_eq : u = v
        · subst huv_eq; simp [update_same] at huv
        · simp [update_other _ huv_eq, env, hult, hub] at huv
    have hbnd_t : evalClause bnd (update env v true) = true :=
      (evalClause_iff bnd _).mpr ⟨v, hv_bnd, update_same _ _ _⟩
    have hbase_f : base (update (update env v false) xv ((update env v false) xv || evalClause bnd (update env v false))) = false := by
      have hxv : (update env v false) xv = false := by
        rw [update_other _ (show xv ≠ v by omega)]
        simp [env, show ¬ (xv < K) by omega, update_same]
      rw [hxv, hbnd_f, Bool.false_or]
      rw [base_eq_of_ge K hdisj _ (update e0 xv false) (fun y hy => by
        by_cases hyx : y = xv
        · subst hyx; simp [update_same]
        · simp [update_other _ hyx, update_other _ (show y ≠ v by omega), env, show ¬ (y < K) by omega])]
      exact h0
    have hbase_t : base (update (update env v true) xv ((update env v true) xv || evalClause bnd (update env v true))) = true := by
      rw [hbnd_t, Bool.or_true]
      rw [base_eq_of_ge K hdisj _ (update e0 xv true) (fun y hy => by
        by_cases hyx : y = xv
        · subst hyx; simp [update_same]
        · simp [update_other _ hyx, update_other _ (show y ≠ v by omega), env, show ¬ (y < K) by omega])]
      exact h1
    have hcl_t : evalCNF cl (update env v true) = true := by
      rw [evalCNF_iff]; intro c hc
      simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcl_ok
      rcases hcl_ok c hc with ⟨u, huc, hu_nb | rfl⟩
      · have hult := cnfVarsLt_mem hcl_lt c hc u huc
        have hunb : u ∉ bnd := fun hm => by
          have := (clauseContains_iff_mem hbnd_s u).mpr hm
          rw [this] at hu_nb; cases hu_nb
        have huv_ne : u ≠ v := fun e => hunb (e ▸ hv_bnd)
        exact (evalClause_iff c _).mpr ⟨u, huc, by simp [update_other _ huv_ne, env, hult, hunb]⟩
      · exact (evalClause_iff c _).mpr ⟨u, huc, update_same _ _ _⟩
    refine ⟨env, ?_⟩
    simp [attachFn, hbase_f, hbase_t, hcl_t]

/-- Exact functional equality for restricting `attachFn` at `v < K` (when `a = false ∨ v ∉ bnd`). -/
theorem restrictFn_attachFn {base : BoolFn Nat} {xv K : Nat}
    (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause} {v : Nat} {a : Bool}
    (hsort_cl : ∀ c ∈ cl, isStrictlySorted c = true) (hbnd_s : isStrictlySorted bnd = true)
    (hv_lt : v < K) (hsafe : a = false ∨ clauseContains bnd v = false) :
    restrictFn (attachFn base xv cl bnd) v a =
      attachFn base xv (restrictCNF cl v a) (if a then bnd else clauseErase bnd v) := by
  funext env
  simp only [restrictFn, attachFn]
  rw [evalCNF_restrictCNF hsort_cl v a env]
  have hbase_eq : base (update (update env v a) xv (update env v a xv || evalClause bnd (update env v a))) =
      base (update env xv (env xv || evalClause (if a then bnd else clauseErase bnd v) env)) := by
    have hxv : update env v a xv = env xv := update_other env (show xv ≠ v by omega) a
    have hbnd_eq : evalClause bnd (update env v a) =
        evalClause (if a then bnd else clauseErase bnd v) env := by
      cases a
      · simp only [Bool.false_eq_true, ite_false]
        apply Bool.eq_iff_iff.mpr; rw [evalClause_iff, evalClause_iff]
        constructor
        · rintro ⟨u, hub, huv⟩
          have huv_ne : u ≠ v := fun e => by subst e; simp [update_same] at huv
          rw [update_other env huv_ne] at huv
          exact ⟨u, (mem_clauseErase_iff hbnd_s v u).mpr ⟨hub, huv_ne⟩, huv⟩
        · rintro ⟨u, hue, huv⟩
          rcases (mem_clauseErase_iff hbnd_s v u).mp hue with ⟨hub, huv_ne⟩
          exact ⟨u, hub, by rw [update_other env huv_ne]; exact huv⟩
      · simp only [ite_true]
        have hv_nb : v ∉ bnd := by
          rcases hsafe with h | h
          · cases h
          · intro hm; have := (clauseContains_iff_mem hbnd_s v).mpr hm; rw [this] at h; cases h
        apply Bool.eq_iff_iff.mpr; rw [evalClause_iff, evalClause_iff]
        constructor <;> rintro ⟨u, hub, huv⟩
        · have huv_ne : u ≠ v := fun e => hv_nb (e ▸ hub)
          rw [update_other env huv_ne] at huv; exact ⟨u, hub, huv⟩
        · have huv_ne : u ≠ v := fun e => hv_nb (e ▸ hub)
          exact ⟨u, hub, by rw [update_other env huv_ne]; exact huv⟩
    rw [hxv, hbnd_eq]
    exact base_eq_of_ge K hdisj _ _ (fun y hy => by
      by_cases hyx : y = xv
      · subst hyx; simp [update_same]
      · simp [update_other _ hyx, update_other _ (show y ≠ v by omega)])
  rw [hbase_eq]; rfl

/-- Combinator 1 (`BASE_TAIL`): `attachFn base xv [] [] = base`. -/
theorem attach_base {base : BoolFn Nat} {xv B : Nat} (hlb : FcLB base B) :
    FcLB (attachFn base xv [] []) B := by
  have heq : attachFn base xv [] [] = base := by
    funext env
    have hupd : update env xv (env xv) = env := by
      funext y; by_cases hy : y = xv <;> simp [update, hy]
    simp [attachFn, evalCNF, evalClause, hupd]
  rw [heq]; exact hlb

/-- Combinator 2 (`REDUCE_RO_COMP` / Disjoint Normalized CNF on `bnd = []`):
    gives `FcLB (attachFn base xv cl []) (B + (essVars cl).length)`. -/
theorem attach_disjoint_cnf {base : BoolFn Nat} {xv K B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y)
    (hlb : FcLB base B) {cl : CNF}
    (hnorm : isNormCNF cl = true) (hcl_lt : cnfVarsLt K cl = true) :
    FcLB (attachFn base xv cl []) (B + (essVars cl).length) := by
  have heq : attachFn base xv cl [] = fun env => evalCNF cl env && base env := by
    funext env
    have hupd : update env xv (env xv) = env := by
      funext y; by_cases hy : y = xv <;> simp [update, hy]
    simp [attachFn, evalClause, hupd]
  rw [heq]
  apply disjoint_ess_conj_lb (essVars_nodup cl)
  · intro x hx; exact (isNormCNF_dependsOn_iff hnorm x).mpr hx
  · intro e1 e2 hagree
    apply Bool.eq_iff_iff.mpr; rw [evalCNF_iff, evalCNF_iff]
    constructor <;> intro h c hc
    · rcases (evalClause_iff c e1).mp (h c hc) with ⟨u, huc, hu1⟩
      have hu_ess : u ∈ essVars cl := (mem_essVars_iff cl u).mpr ⟨c, hc, huc⟩
      exact (evalClause_iff c e2).mpr ⟨u, huc, (hagree u hu_ess).symm ▸ hu1⟩
    · rcases (evalClause_iff c e2).mp (h c hc) with ⟨u, huc, hu2⟩
      have hu_ess : u ∈ essVars cl := (mem_essVars_iff cl u).mpr ⟨c, hc, huc⟩
      exact (evalClause_iff c e1).mpr ⟨u, huc, (hagree u hu_ess) ▸ hu2⟩
  · refine ⟨fun _ => true, ?_⟩
    rw [evalCNF_iff]; intro c hc
    have hne := (isNormCNF_clauses hnorm c hc).1
    cases hc_eq : c with
    | nil => exact (hne hc_eq).elim
    | cons u _ => exact (evalClause_iff _ _).mpr ⟨u, List.mem_cons_self .., rfl⟩
  · exact hpos.nonConst
  · intro x hx
    rcases (mem_essVars_iff cl x).mp hx with ⟨c, hc, hxc⟩
    exact hdisj x (cnfVarsLt_mem hcl_lt c hc x hxc)
  · exact hlb

/-- Combinator 3 (`PIN_1` / `REDUCE_UNIT` / `REDUCE_BND_DUP` / `REDUCE_DUP`):
    restricting `v` to `a` adds `+1` gate! -/
theorem attach_pin1 {base : BoolFn Nat} {xv K m : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause} (v : Nat) (a : Bool)
    (hnorm : isNormCNF cl = true) (hbnd_s : isStrictlySorted bnd = true)
    (hcl_lt : cnfVarsLt K cl = true) (hbnd_lt : clauseVarsLt K bnd = true)
    (hv_lt : v < K) (hsafe : a = false ∨ clauseContains bnd v = false)
    (hess : attachVarEss cl bnd v = true)
    (hne_sub : cnfNoEmpty (restrictCNF cl v a) = true)
    (hcl_sub_lt : cnfVarsLt K (restrictCNF cl v a) = true)
    (hbnd_sub_lt : clauseVarsLt K (if a then bnd else clauseErase bnd v) = true)
    (hsub : FcLB (attachFn base xv (restrictCNF cl v a) (if a then bnd else clauseErase bnd v)) m) :
    FcLB (attachFn base xv cl bnd) (m + 1) := by
  have hdep := attachFn_dependsOn hpos hdisj hK hnorm hbnd_s hcl_lt hbnd_lt hv_lt hess
  have hres := restrictFn_attachFn hdisj hK (fun c hc => (isNormCNF_clauses hnorm c hc).2) hbnd_s hv_lt hsafe
  have hnc := attachFn_nonConst hpos hdisj hK hne_sub hcl_sub_lt hbnd_sub_lt
  exact pin1_add hdep (by rw [hres]; exact hnc) (by rw [hres]; exact hsub)

/-- Combinator 4 (`SPLIT_2`): splitting on non-boundary `v < K` adds `+2` gates! -/
theorem attach_split2 {base : BoolFn Nat} {xv K m : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause} (v : Nat)
    (hnorm : isNormCNF cl = true) (hbnd_s : isStrictlySorted bnd = true)
    (hcl_lt : cnfVarsLt K cl = true) (hbnd_lt : clauseVarsLt K bnd = true)
    (hv_lt : v < K) (hnb : clauseContains bnd v = false)
    (hess : attachVarEss cl bnd v = true)
    (hne0 : cnfNoEmpty (restrictCNF cl v false) = true)
    (hlt0 : cnfVarsLt K (restrictCNF cl v false) = true)
    (hne1 : cnfNoEmpty (restrictCNF cl v true) = true)
    (hlt1 : cnfVarsLt K (restrictCNF cl v true) = true)
    (hsub0 : FcLB (attachFn base xv (restrictCNF cl v false) bnd) m)
    (hsub1 : FcLB (attachFn base xv (restrictCNF cl v true) bnd) m) :
    FcLB (attachFn base xv cl bnd) (m + 2) := by
  have hdep := attachFn_dependsOn hpos hdisj hK hnorm hbnd_s hcl_lt hbnd_lt hv_lt hess
  have hsort := fun c hc => (isNormCNF_clauses hnorm c hc).2
  have herase : clauseErase bnd v = bnd := by
    have hv_notin : v ∉ bnd := fun hm => by
      have := (clauseContains_iff_mem hbnd_s v).mpr hm; rw [this] at hnb; cases hnb
    exact sorted_eq_of_subset (clauseErase_sorted hbnd_s v) hbnd_s
      (fun u hu => ((mem_clauseErase_iff hbnd_s v u).mp hu).1)
      (fun u hu => (mem_clauseErase_iff hbnd_s v u).mpr ⟨hu, fun e => hv_notin (e ▸ hu)⟩)
  have hres0 := restrictFn_attachFn (a := false) hdisj hK hsort hbnd_s hv_lt (Or.inl rfl)
  simp only [Bool.false_eq_true, ite_false, herase] at hres0
  have hres1 := restrictFn_attachFn (a := true) hdisj hK hsort hbnd_s hv_lt (Or.inr hnb)
  simp only [ite_true] at hres1
  exact split2_add hdep
    (by rw [hres0]; exact attachFn_nonConst hpos hdisj hK hne0 hlt0 hbnd_lt)
    (by rw [hres1]; exact attachFn_nonConst hpos hdisj hK hne1 hlt1 hbnd_lt)
    (by rw [hres0]; exact hsub0)
    (by rw [hres1]; exact hsub1)

/-- Combinator 5 (`F1_PAIR_CASCADE` / `f1_pair_cc_rule` on two non-boundary variables `v1 ≠ v2 < K`). -/
theorem attach_f1_pair {base : BoolFn Nat} {xv K need : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    {cl : CNF} {bnd : Clause} (v1 v2 : Nat) (a1 a2 : Bool)
    (hvne : v1 ≠ v2)
    (hnorm : isNormCNF cl = true) (hbnd_s : isStrictlySorted bnd = true)
    (hcl_lt : cnfVarsLt K cl = true) (hbnd_lt : clauseVarsLt K bnd = true)
    (hv1_lt : v1 < K) (hv2_lt : v2 < K)
    (hnb1 : clauseContains bnd v1 = false) (hnb2 : clauseContains bnd v2 = false)
    (hess1 : attachVarEss cl bnd v1 = true) (hess2 : attachVarEss cl bnd v2 = true)
    (hnorm_a1 : isNormCNF (restrictCNF cl v1 a1) = true)
    (hnorm_a2 : isNormCNF (restrictCNF cl v2 a2) = true)
    (hguard1 : attachVarEss (restrictCNF cl v1 a1) bnd v2 = true)
    (hguard2 : attachVarEss (restrictCNF cl v2 a2) bnd v1 = true)
    (hne_n1 : cnfNoEmpty (restrictCNF cl v1 (!a1)) = true)
    (hlt_n1 : cnfVarsLt K (restrictCNF cl v1 (!a1)) = true)
    (hne_n2 : cnfNoEmpty (restrictCNF cl v2 (!a2)) = true)
    (hlt_n2 : cnfVarsLt K (restrictCNF cl v2 (!a2)) = true)
    (hne_a1 : cnfNoEmpty (restrictCNF cl v1 a1) = true)
    (hlt_a1 : cnfVarsLt K (restrictCNF cl v1 a1) = true)
    (hne_a2 : cnfNoEmpty (restrictCNF cl v2 a2) = true)
    (hlt_a2 : cnfVarsLt K (restrictCNF cl v2 a2) = true)
    (hne_aa : cnfNoEmpty (restrictCNF (restrictCNF cl v1 a1) v2 a2) = true)
    (hlt_aa : cnfVarsLt K (restrictCNF (restrictCNF cl v1 a1) v2 a2) = true)
    (hpr1 : FcLB (attachFn base xv (restrictCNF cl v1 (!a1)) bnd) (need - 2))
    (hpr2 : FcLB (attachFn base xv (restrictCNF cl v2 (!a2)) bnd) (need - 2))
    (hc1  : FcLB (attachFn base xv (restrictCNF cl v1 a1) bnd) (need - 3))
    (hc2  : FcLB (attachFn base xv (restrictCNF cl v2 a2) bnd) (need - 3))
    (hcc  : FcLB (attachFn base xv (restrictCNF (restrictCNF cl v1 a1) v2 a2) bnd) (need - 4)) :
    FcLB (attachFn base xv cl bnd) need := by
  have hsort := fun c hc => (isNormCNF_clauses hnorm c hc).2
  have hsort_a1 := fun c hc => (isNormCNF_clauses hnorm_a1 c hc).2
  have herase_of_nb : ∀ v, clauseContains bnd v = false → clauseErase bnd v = bnd := by
    intro v hnb
    have hv_notin : v ∉ bnd := fun hm => by
      have := (clauseContains_iff_mem hbnd_s v).mpr hm; rw [this] at hnb; cases hnb
    exact sorted_eq_of_subset (clauseErase_sorted hbnd_s v) hbnd_s
      (fun u hu => ((mem_clauseErase_iff hbnd_s v u).mp hu).1)
      (fun u hu => (mem_clauseErase_iff hbnd_s v u).mpr ⟨hu, fun e => hv_notin (e ▸ hu)⟩)
  have hres_nb : ∀ (c' : CNF) (hs' : ∀ c ∈ c', isStrictlySorted c = true) (v : Nat) (b : Bool),
      v < K → clauseContains bnd v = false →
      restrictFn (attachFn base xv c' bnd) v b = attachFn base xv (restrictCNF c' v b) bnd := by
    intro c' hs' v b hv hnb
    have h := restrictFn_attachFn (a := b) hdisj hK hs' hbnd_s hv (Or.inr hnb)
    rw [herase_of_nb v hnb] at h
    cases b <;> simpa using h
  have hr_n1 := hres_nb cl hsort v1 (!a1) hv1_lt hnb1
  have hr_n2 := hres_nb cl hsort v2 (!a2) hv2_lt hnb2
  have hr_a1 := hres_nb cl hsort v1 a1 hv1_lt hnb1
  have hr_a2 := hres_nb cl hsort v2 a2 hv2_lt hnb2
  have hr_aa : restrictFn (restrictFn (attachFn base xv cl bnd) v1 a1) v2 a2 =
      attachFn base xv (restrictCNF (restrictCNF cl v1 a1) v2 a2) bnd := by
    rw [hr_a1]; exact hres_nb _ hsort_a1 v2 a2 hv2_lt hnb2
  exact f1_pair_cc_rule hvne (a1 := a1) (a2 := a2)
    (attachFn_dependsOn hpos hdisj hK hnorm hbnd_s hcl_lt hbnd_lt hv1_lt hess1)
    (attachFn_dependsOn hpos hdisj hK hnorm hbnd_s hcl_lt hbnd_lt hv2_lt hess2)
    (by rw [hr_n1]; exact attachFn_nonConst hpos hdisj hK hne_n1 hlt_n1 hbnd_lt)
    (by rw [hr_n1]; exact hpr1)
    (by rw [hr_n2]; exact attachFn_nonConst hpos hdisj hK hne_n2 hlt_n2 hbnd_lt)
    (by rw [hr_n2]; exact hpr2)
    (by rw [hr_a1]; exact attachFn_dependsOn hpos hdisj hK hnorm_a1 hbnd_s hlt_a1 hbnd_lt hv2_lt hguard1)
    (by rw [hr_a2]; exact attachFn_dependsOn hpos hdisj hK hnorm_a2 hbnd_s hlt_a2 hbnd_lt hv1_lt hguard2)
    (by rw [hr_a1]; exact attachFn_nonConst hpos hdisj hK hne_a1 hlt_a1 hbnd_lt)
    (by rw [hr_a1]; exact hc1)
    (by rw [hr_a2]; exact attachFn_nonConst hpos hdisj hK hne_a2 hlt_a2 hbnd_lt)
    (by rw [hr_a2]; exact hc2)
    (by rw [hr_aa]; exact attachFn_nonConst hpos hdisj hK hne_aa hlt_aa hbnd_lt)
    (by rw [hr_aa]; exact hcc)

/-- Universal monotone-circuit variable substitution (`xv ↦ xv ∨ b`) costing `+1` monotone gate! -/
def substVarOrCircuit {α : Type} [DecidableEq α] (xv b : α) (C : Circuit α) : Circuit α :=
  let mapW : Wire α → Wire α
    | .const c => .const c
    | .var y   => if y = xv then .gate 0 else .var y
    | .gate j  => .gate (j + 1)
  let mapL (l : Lit α) : Lit α := ⟨mapW l.wire, l.neg⟩
  { size := C.size + 1
    gate := fun i =>
      if i = 0 then ⟨.or, Lit.var xv, Lit.var b⟩
      else
        let g := C.gate (i - 1)
        ⟨g.op, mapL g.lhs, mapL g.rhs⟩
    out := mapL C.out }

theorem monUB_substVar_or {α : Type} [DecidableEq α] {base : BoolFn α} {n : Nat}
    (xv b : α) (hub : MonUB base n) :
    MonUB (fun env => base (update env xv (env xv || env b))) (n + 1) := by
  rcases hub with ⟨C, hwf, hmon, hev, hsz⟩
  let C' := substVarOrCircuit xv b C
  have hwf' : C'.WellFormed := by
    have hW : ∀ (w : Wire α) (k : Nat), w.lt k →
        (match w with | .const c => Wire.const c | .var y => if y = xv then .gate 0 else .var y | .gate j => .gate (j + 1)).lt (k + 1) := by
      intro w k hw
      cases w with
      | const _ => trivial
      | var y => by_cases hy : y = xv <;> simp [hy, Wire.lt]
      | gate j => change j < k at hw; show j + 1 < k + 1; omega
    refine ⟨fun i hi => ?_, hW C.out.wire C.size hwf.2⟩
    by_cases hi0 : i = 0
    · subst hi0; simp [C', substVarOrCircuit, Gate.lt, Lit.var, Wire.lt]
    · simp only [C', substVarOrCircuit, hi0, ite_false]
      have ⟨hl, hr⟩ := hwf.1 (i - 1) (by change i < C.size + 1 at hi; omega)
      have hi_eq : (i - 1) + 1 = i := by omega
      exact ⟨by rw [← hi_eq]; exact hW _ _ hl, by rw [← hi_eq]; exact hW _ _ hr⟩
  have hmon' : C'.IsMonotone := by
    refine ⟨fun i hi => ?_, hmon.2⟩
    by_cases hi0 : i = 0
    · subst hi0; simp [C', substVarOrCircuit, Lit.var]
    · simp only [C', substVarOrCircuit, hi0, ite_false]
      exact hmon.1 (i - 1) (by change i < C.size + 1 at hi; omega)
  have hev' : C'.eval = fun env => base (update env xv (env xv || env b)) := by
    funext env
    let env' := update env xv (env xv || env b)
    have hg0 : C'.evalGate env 0 = (env xv || env b) := by
      rw [Circuit.evalGate_eq hwf' env (by change 0 < C.size + 1; omega)]
      have hgate0 : C'.gate 0 = ⟨.or, Lit.var xv, Lit.var b⟩ := rfl
      rw [hgate0]; simp [GateOp.eval, Circuit.evalLit, Circuit.evalWire, Lit.var]
    have hge : ∀ i < C.size, C'.evalGate env (i + 1) = C.evalGate env' i := by
      intro i
      induction i using Nat.strongRecOn with
      | _ i ih =>
        intro hi
        rw [Circuit.evalGate_eq hwf' env (by change i + 1 < C.size + 1; omega),
            Circuit.evalGate_eq hwf env' hi]
        have ⟨hl, hr⟩ := hwf.1 i hi
        have hW : ∀ w : Wire α, w.lt i →
            C'.evalWire env (match w with | .const c => .const c | .var y => if y = xv then .gate 0 else .var y | .gate j => .gate (j + 1)) =
            C.evalWire env' w := by
          intro w hw
          cases w with
          | const _ => rfl
          | var y =>
            by_cases hy : y = xv
            · subst hy; simp [Circuit.evalWire, hg0, env', update_same]
            · simp [hy, Circuit.evalWire, env', update_other env hy]
          | gate j =>
            simp only [Circuit.evalWire]
            exact ih j hw (Nat.lt_trans hw hi)
        have hgi : C'.gate (i + 1) =
            ⟨(C.gate i).op,
             ⟨match (C.gate i).lhs.wire with | .const c => .const c | .var y => if y = xv then .gate 0 else .var y | .gate j => .gate (j + 1), (C.gate i).lhs.neg⟩,
             ⟨match (C.gate i).rhs.wire with | .const c => .const c | .var y => if y = xv then .gate 0 else .var y | .gate j => .gate (j + 1), (C.gate i).rhs.neg⟩⟩ := by
          simp [C', substVarOrCircuit]
        rw [hgi]
        simp only [Circuit.evalLit, hW _ hl, hW _ hr]
    rw [← hev]
    simp only [Circuit.eval, Circuit.evalLit]
    have ho := hwf.2
    have hout : C'.out = ⟨match C.out.wire with | .const c => .const c | .var y => if y = xv then .gate 0 else .var y | .gate j => .gate (j + 1), C.out.neg⟩ := rfl
    rw [hout]
    cases hw : C.out.wire with
    | const _ => simp [Circuit.evalWire]
    | var y =>
      by_cases hy : y = xv
      · subst hy; simp [Circuit.evalWire, hg0, update_same]
      · simp [hy, Circuit.evalWire, update_other env hy]
    | gate j =>
      rw [hw] at ho
      simp only [Circuit.evalWire, hge j ho]; rfl
  exact ⟨C', hwf', hmon', hev', by change C.size + 1 ≤ n + 1; omega⟩

/-! ### Section 2: The 5 Universal Attachment Theorems (Round-3 Results 3 & 4) -/

/-- Shared inner `+4` lemma: `attachFn base xv [[0, 1], [1, w]] [0]` has `FcLB (B + 4)` for any `1 < w < K`. -/
private theorem attach_inner_2clause_lb {base : BoolFn Nat} {xv K B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < K, ¬ DependsOn base y) (hK : K ≤ xv)
    (hlb : FcLB base B) {a b w : Nat}
    (ha : a < K) (hb : b < K) (hw : w < K) (hab : a < b) (hbw : b < w) :
    FcLB (attachFn base xv [[a, b], [b, w]] [a]) (B + 4) := by
  have hnorm : isNormCNF [[a, b], [b, w]] = true := by
    simp [isNormCNF, isStrictlySorted, isIrredundantAux, clauseSubset,
          show (a == b) = false by exact beq_false_of_ne (by omega),
          show (b == a) = false by exact beq_false_of_ne (by omega),
          show ¬ (b < a) by omega, hab, hbw]
  have hbnd_s : isStrictlySorted [a] = true := rfl
  have hcl_lt : cnfVarsLt K [[a, b], [b, w]] = true := by simp [cnfVarsLt, clauseVarsLt, ha, hb, hw]
  have hbnd_lt : clauseVarsLt K [a] = true := by simp [clauseVarsLt, ha]
  have hnb_w : clauseContains [a] w = false := by
    simp [clauseContains, show (a == w) = false by exact beq_false_of_ne (by omega), show ¬ (w < a) by omega]
  have hess_w : attachVarEss [[a, b], [b, w]] [a] w = true := by
    simp [attachVarEss, cnfDependsOn, clauseContains,
          show (b == w) = false by exact beq_false_of_ne (by omega), show ¬ (w < b) by omega]
  -- `w = false` reduces to `[[b]]`, `bnd = [a]` (`+2` via `PIN_1(b=1)` + `PIN_1(a=0)`)
  have hsub0 : FcLB (attachFn base xv (restrictCNF [[a, b], [b, w]] w false) [a]) (B + 2) := by
    have hcl0 : restrictCNF [[a, b], [b, w]] w false = [[b]] := by
      simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed,
            clauseLt, clauseSubset,
            show (a == w) = false by exact beq_false_of_ne (by omega),
            show (b == w) = false by exact beq_false_of_ne (by omega),
            show ¬ (w < a) by omega, show ¬ (w < b) by omega, hab]
    rw [hcl0]
    have h1 := attach_pin1 hpos hdisj hK (cl := [[b]]) (bnd := [a]) b true
      (by simp [isNormCNF, isStrictlySorted, isIrredundantAux]) rfl
      (by simp [cnfVarsLt, clauseVarsLt, hb]) hbnd_lt hb
      (Or.inr (by simp [clauseContains, show (a == b) = false by exact beq_false_of_ne (by omega), show ¬ (b < a) by omega]))
      (by simp [attachVarEss, cnfDependsOn, clauseContains])
      (by simp [restrictCNF, clauseContains, cnfNoEmpty])
      (by simp [restrictCNF, clauseContains, cnfVarsLt])
      hbnd_lt
      (by
        have hcl1 : restrictCNF [[b]] b true = [] := by simp [restrictCNF, clauseContains]
        rw [hcl1]; simp only [ite_true]
        have h2 := attach_pin1 hpos hdisj hK (cl := []) (bnd := [a]) a false
          rfl rfl rfl hbnd_lt ha (Or.inl rfl)
          (by simp [attachVarEss, clauseContains]) rfl rfl (by simp [clauseErase, clauseVarsLt])
          (by
            have hce : clauseErase [a] a = [] := by simp [clauseErase]
            simp only [Bool.false_eq_true, ite_false, hce]
            have hr0 : restrictCNF [] a false = [] := rfl
            rw [hr0]; exact attach_base hlb)
        exact h2)
    exact fcLB_mono h1 (by omega)
  -- `w = true` reduces to `[[a, b]]`, `bnd = [a]` (`+2` via `PIN_1(a=0)` + `attach_disjoint_cnf [[b]]`)
  have hsub1 : FcLB (attachFn base xv (restrictCNF [[a, b], [b, w]] w true) [a]) (B + 2) := by
    have hcl1 : restrictCNF [[a, b], [b, w]] w true = [[a, b]] := by
      simp [restrictCNF, clauseContains,
            show (a == w) = false by exact beq_false_of_ne (by omega),
            show (b == w) = false by exact beq_false_of_ne (by omega),
            show ¬ (w < a) by omega, show ¬ (w < b) by omega]
    rw [hcl1]
    have h1 := attach_pin1 hpos hdisj hK (cl := [[a, b]]) (bnd := [a]) a false
      (by simp [isNormCNF, isStrictlySorted, isIrredundantAux, hab]) rfl
      (by simp [cnfVarsLt, clauseVarsLt, ha, hb]) hbnd_lt ha (Or.inl rfl)
      (by simp [attachVarEss, cnfDependsOn, clauseContains])
      (by simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed, cnfNoEmpty])
      (by simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed, cnfVarsLt, clauseVarsLt, hb])
      (by simp [clauseErase, clauseVarsLt])
      (by
        have hr0 : restrictCNF [[a, b]] a false = [[b]] := by
          simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed]
        have hce : clauseErase [a] a = [] := by simp [clauseErase]
        simp only [Bool.false_eq_true, ite_false, hr0, hce]
        have hd := attach_disjoint_cnf hpos hdisj hlb (cl := [[b]])
          (by simp [isNormCNF, isStrictlySorted, isIrredundantAux])
          (by simp [cnfVarsLt, clauseVarsLt, hb])
        simpa [essVars, mergeClause, insertVar] using hd)
    exact fcLB_mono h1 (by omega)
  have hsp := attach_split2 hpos hdisj hK (cl := [[a, b], [b, w]]) (bnd := [a]) w
    hnorm hbnd_s hcl_lt hbnd_lt hw hnb_w hess_w
    (by
      have hcl0 : restrictCNF [[a, b], [b, w]] w false = [[b]] := by
        simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed,
              clauseLt, clauseSubset,
              show (a == w) = false by exact beq_false_of_ne (by omega),
              show (b == w) = false by exact beq_false_of_ne (by omega),
              show ¬ (w < a) by omega, show ¬ (w < b) by omega, hab]
      rw [hcl0]; rfl)
    (by
      have hcl0 : restrictCNF [[a, b], [b, w]] w false = [[b]] := by
        simp [restrictCNF, clauseErase, normalizeCNF, sortClauses, insertClause, filterSubsumed,
              clauseLt, clauseSubset,
              show (a == w) = false by exact beq_false_of_ne (by omega),
              show (b == w) = false by exact beq_false_of_ne (by omega),
              show ¬ (w < a) by omega, show ¬ (w < b) by omega, hab]
      rw [hcl0]; simp [cnfVarsLt, clauseVarsLt, hb])
    (by
      have hcl1 : restrictCNF [[a, b], [b, w]] w true = [[a, b]] := by
        simp [restrictCNF, clauseContains,
              show (a == w) = false by exact beq_false_of_ne (by omega),
              show (b == w) = false by exact beq_false_of_ne (by omega),
              show ¬ (w < a) by omega, show ¬ (w < b) by omega]
      rw [hcl1]; rfl)
    (by
      have hcl1 : restrictCNF [[a, b], [b, w]] w true = [[a, b]] := by
        simp [restrictCNF, clauseContains,
              show (a == w) = false by exact beq_false_of_ne (by omega),
              show (b == w) = false by exact beq_false_of_ne (by omega),
              show ¬ (w < a) by omega, show ¬ (w < b) by omega]
      rw [hcl1]; simp [cnfVarsLt, clauseVarsLt, ha, hb])
    hsub0 hsub1
  exact fcLB_mono hsp (by omega)

/-- Gadget U2 (`G + P_2(v)`): local clauses `[[1, 3], [0, 1, 2]]`, boundary `[0]` (`4` fresh vars `0..3`). -/
def attachP2 (base : BoolFn Nat) (xv : Nat) : BoolFn Nat :=
  attachFn base xv [[1, 3], [0, 1, 2]] [0]

/-- **Round-3 Result 3 (`U2`): Universal Protected `P_2` Tail Theorem (`EXACT +5`, ALL `base`).** -/
theorem universal_attach_P2_exact {base : BoolFn Nat} {xv B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < 4, ¬ DependsOn base y) (hK : 4 ≤ xv)
    (hex : ExactComplexity base B) :
    ExactComplexity (attachP2 base xv) (B + 5) := by
  have hlb : FcLB (attachP2 base xv) (B + 5) := by
    unfold attachP2
    have h4 := attach_inner_2clause_lb (K := 4) hpos hdisj hK hex.1 (a := 0) (b := 1) (w := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 := attach_pin1 (K := 4) hpos hdisj hK (cl := [[1, 3], [0, 1, 2]]) (bnd := [0]) 2 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h4
    exact fcLB_mono h5 (by omega)
  have hub : MonUB (attachP2 base xv) (B + 5) := by
    -- Local CNF `[[1, 3], [0, 1, 2]]` = `e1 ∨ ((e0 ∨ e2) ∧ e3)` (3 monotone gates!)
    have hloc : MonUB (fun env : Nat → Bool => evalCNF [[1, 3], [0, 1, 2]] env) 3 := by
      have h3 : MonUB (fun env : Nat → Bool => env 1 || ((env 0 || env 2) && env 3)) 3 :=
        monUB_or (monUB_var 1) (monUB_and (monUB_or (monUB_var 0) (monUB_var 2)) (monUB_var 3))
      refine monUB_eq h3 (fun env => ?_)
      simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil]
      cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> rfl
    have hbase' : MonUB (fun env : Nat → Bool => base (update env xv (env xv || evalClause [0] env))) (B + 1) :=
      monUB_eq (monUB_substVar_or xv 0 hex.2.2.2.2) (fun env => by simp [evalClause])
    have hcomb := monUB_and hloc hbase'
    exact monUB_mono hcomb (by omega)
  exact exactComplexity_of_bounds hlb hub

/-- Gadget U2b (`G + P_3(v)`): local clauses `[[2, 5], [0, 1, 3], [1, 2, 4]]`, boundary `[0]` (`6` fresh vars `0..5`). -/
def attachP3 (base : BoolFn Nat) (xv : Nat) : BoolFn Nat :=
  attachFn base xv [[2, 5], [0, 1, 3], [1, 2, 4]] [0]

/-- **Round-3 Result 3 (`U2b`): Universal Protected `P_3` Tail Lower Bound (`≥ +7`, ALL `base`).** -/
theorem universal_attach_P3_lb {base : BoolFn Nat} {xv B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < 6, ¬ DependsOn base y) (hK : 6 ≤ xv)
    (hlb : FcLB base B) :
    FcLB (attachP3 base xv) (B + 7) := by
  unfold attachP3
  have h3a : FcLB (attachFn base xv [[1], [2, 5]] []) (B + 3) :=
    attach_disjoint_cnf (K := 6) hpos hdisj hlb (by decide) (by decide)
  have h3b : FcLB (attachFn base xv [[1, 2], [2, 5]] []) (B + 3) :=
    attach_disjoint_cnf (K := 6) hpos hdisj hlb (by decide) (by decide)
  have h5 : FcLB (attachFn base xv [[1, 2], [1, 3], [2, 5]] []) (B + 5) :=
    attach_split2 (K := 6) hpos hdisj hK (cl := [[1, 2], [1, 3], [2, 5]]) (bnd := []) 3
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h3a h3b
  have h6 : FcLB (attachFn base xv [[1, 3], [2, 5], [1, 2, 4]] []) (B + 6) :=
    attach_pin1 (K := 6) hpos hdisj hK (cl := [[1, 3], [2, 5], [1, 2, 4]]) (bnd := []) 4 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h5
  have h7 : FcLB (attachFn base xv [[2, 5], [0, 1, 3], [1, 2, 4]] [0]) (B + 7) :=
    attach_pin1 (K := 6) hpos hdisj hK (cl := [[2, 5], [0, 1, 3], [1, 2, 4]]) (bnd := [0]) 0 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h6
  exact fcLB_mono h7 (by omega)

/-- Gadget U2c (`G + P_4(v)`): local clauses `[[3, 7], [0, 1, 4], [1, 2, 5], [2, 3, 6]]`, boundary `[0]` (`8` fresh vars `0..7`). -/
def attachP4 (base : BoolFn Nat) (xv : Nat) : BoolFn Nat :=
  attachFn base xv [[3, 7], [0, 1, 4], [1, 2, 5], [2, 3, 6]] [0]

/-- **Round-3 Result 3 (`U2c`): Universal Protected `P_4` Tail Theorem (`EXACT +10`, ALL `base`).** -/
theorem universal_attach_P4_exact {base : BoolFn Nat} {xv B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < 8, ¬ DependsOn base y) (hK : 8 ≤ xv)
    (hex : ExactComplexity base B) :
    ExactComplexity (attachP4 base xv) (B + 10) := by
  have hlb : FcLB (attachP4 base xv) (B + 10) := by
    unfold attachP4
    have h4 : FcLB (attachFn base xv [[0, 1], [1, 2]] [0]) (B + 4) :=
      attach_inner_2clause_lb (K := 8) hpos hdisj hK hex.1 (a := 0) (b := 1) (w := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5a : FcLB (attachFn base xv [[3], [0, 1], [1, 2]] [0]) (B + 5) :=
      attach_pin1 (K := 8) hpos hdisj hK (cl := [[3], [0, 1], [1, 2]]) (bnd := [0]) 3 true
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
        (by decide) (by decide) (by decide) h4
    have h5b : FcLB (attachFn base xv [[0, 1], [1, 2], [2, 3]] [0]) (B + 5) :=
      attach_pin1 (K := 8) hpos hdisj hK (cl := [[0, 1], [1, 2], [2, 3]]) (bnd := [0]) 3 true
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
        (by decide) (by decide) (by decide) h4
    have h7 : FcLB (attachFn base xv [[0, 1], [1, 2], [2, 3], [3, 7]] [0]) (B + 7) :=
      attach_split2 (K := 8) hpos hdisj hK (cl := [[0, 1], [1, 2], [2, 3], [3, 7]]) (bnd := [0]) 7
        (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h5a h5b
    have h8 : FcLB (attachFn base xv [[0, 1], [1, 2], [3, 7], [2, 3, 6]] [0]) (B + 8) :=
      attach_pin1 (K := 8) hpos hdisj hK (cl := [[0, 1], [1, 2], [3, 7], [2, 3, 6]]) (bnd := [0]) 6 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide) h7
    have h9 : FcLB (attachFn base xv [[0, 1], [3, 7], [1, 2, 5], [2, 3, 6]] [0]) (B + 9) :=
      attach_pin1 (K := 8) hpos hdisj hK (cl := [[0, 1], [3, 7], [1, 2, 5], [2, 3, 6]]) (bnd := [0]) 5 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide) h8
    have h10 : FcLB (attachFn base xv [[3, 7], [0, 1, 4], [1, 2, 5], [2, 3, 6]] [0]) (B + 10) :=
      attach_pin1 (K := 8) hpos hdisj hK (cl := [[3, 7], [0, 1, 4], [1, 2, 5], [2, 3, 6]]) (bnd := [0]) 4 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide) h9
    exact fcLB_mono h10 (by omega)
  have hub : MonUB (attachP4 base xv) (B + 10) := by
    -- Local CNF = `(e1 ∨ ((e0 ∨ e4) ∧ (e2 ∨ e5))) ∧ (e3 ∨ ((e2 ∨ e6) ∧ e7))` (4 + 3 + 1 = 8 monotone gates!)
    have hpart1 : MonUB (fun env : Nat → Bool => env 1 || ((env 0 || env 4) && (env 2 || env 5))) 4 :=
      monUB_or (monUB_var 1) (monUB_and (monUB_or (monUB_var 0) (monUB_var 4)) (monUB_or (monUB_var 2) (monUB_var 5)))
    have hpart2 : MonUB (fun env : Nat → Bool => env 3 || ((env 2 || env 6) && env 7)) 3 :=
      monUB_or (monUB_var 3) (monUB_and (monUB_or (monUB_var 2) (monUB_var 6)) (monUB_var 7))
    have hloc : MonUB (fun env : Nat → Bool => evalCNF [[3, 7], [0, 1, 4], [1, 2, 5], [2, 3, 6]] env) 8 := by
      refine monUB_eq (monUB_and hpart1 hpart2) (fun env => ?_)
      have h1 : ((env 1 || ((env 0 || env 4) && (env 2 || env 5))) =
                ((env 0 || env 1 || env 4) && (env 1 || env 2 || env 5))) := by
        cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 4 <;> cases env 5 <;> rfl
      have h2 : ((env 3 || ((env 2 || env 6) && env 7)) =
                ((env 3 || env 7) && (env 2 || env 3 || env 6))) := by
        cases env 2 <;> cases env 3 <;> cases env 6 <;> cases env 7 <;> rfl
      rw [h1, h2]
      simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
                 Bool.or_false, Bool.and_true]
      cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;>
      cases env 4 <;> cases env 5 <;> cases env 6 <;> cases env 7 <;> rfl
    have hbase' : MonUB (fun env : Nat → Bool => base (update env xv (env xv || evalClause [0] env))) (B + 1) :=
      monUB_eq (monUB_substVar_or xv 0 hex.2.2.2.2) (fun env => by simp [evalClause])
    exact monUB_mono (monUB_and hloc hbase') (by omega)
  exact exactComplexity_of_bounds hlb hub

/-- Gadget U6 (`G + C_4^{+ext}(v)` sharing vertex `v`):
    local clauses `[[0, 2, 4], [1, 3, 6], [2, 3, 5]]`, boundary `[0, 1]` (`7` fresh vars `0..6`). -/
def attachC4Prot (base : BoolFn Nat) (xv : Nat) : BoolFn Nat :=
  attachFn base xv [[0, 2, 4], [1, 3, 6], [2, 3, 5]] [0, 1]

/-- **Round-3 Result 3 (`U6`): Universal Protected `C_4(v)` Lower Bound (`≥ +9`, ALL `base`).** -/
theorem universal_attach_C4_prot_lb {base : BoolFn Nat} {xv B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < 7, ¬ DependsOn base y) (hK : 7 ≤ xv)
    (hlb : FcLB base B) :
    FcLB (attachC4Prot base xv) (B + 9) := by
  unfold attachC4Prot
  -- Left branch (`6 = false`): `+6`
  have h1 : FcLB (attachFn base xv [[3]] []) (B + 1) :=
    attach_disjoint_cnf (K := 7) hpos hdisj hlb (by decide) (by decide)
  have h2 : FcLB (attachFn base xv [[1, 3]] [1]) (B + 2) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[1, 3]]) (bnd := [1]) 1 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h1
  have h3 : FcLB (attachFn base xv [[2], [1, 3]] [1]) (B + 3) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[2], [1, 3]]) (bnd := [1]) 2 true
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
      (by decide) (by decide) (by decide) h2
  have h4a : FcLB (attachFn base xv [[0, 2], [1, 3], [2, 3]] [0, 1]) (B + 4) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[0, 2], [1, 3], [2, 3]]) (bnd := [0, 1]) 0 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h3
  have h4b : FcLB (attachFn base xv [[0, 2], [1, 3]] [0, 1]) (B + 4) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[0, 2], [1, 3]]) (bnd := [0, 1]) 0 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h3
  have h6L : FcLB (attachFn base xv [[0, 2], [1, 3], [2, 3, 5]] [0, 1]) (B + 6) :=
    attach_split2 (K := 7) hpos hdisj hK (cl := [[0, 2], [1, 3], [2, 3, 5]]) (bnd := [0, 1]) 5
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h4a h4b
  -- Right branch (`6 = true`): `+6`
  have h4R : FcLB (attachFn base xv [[0, 2], [2, 3]] [0]) (B + 4) :=
    attach_inner_2clause_lb (K := 7) hpos hdisj hK hlb (a := 0) (b := 2) (w := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5R : FcLB (attachFn base xv [[0, 2], [2, 3, 5]] [0]) (B + 5) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[0, 2], [2, 3, 5]]) (bnd := [0]) 5 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h4R
  have h6R : FcLB (attachFn base xv [[0, 2], [2, 3, 5]] [0, 1]) (B + 6) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[0, 2], [2, 3, 5]]) (bnd := [0, 1]) 1 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h5R
  -- Combine via `SPLIT_2(6)` (`+8`) and `PIN_1(4 = false)` (`+9`)!
  have h8 : FcLB (attachFn base xv [[0, 2], [1, 3, 6], [2, 3, 5]] [0, 1]) (B + 8) :=
    attach_split2 (K := 7) hpos hdisj hK (cl := [[0, 2], [1, 3, 6], [2, 3, 5]]) (bnd := [0, 1]) 6
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h6L h6R
  have h9 : FcLB (attachFn base xv [[0, 2, 4], [1, 3, 6], [2, 3, 5]] [0, 1]) (B + 9) :=
    attach_pin1 (K := 7) hpos hdisj hK (cl := [[0, 2, 4], [1, 3, 6], [2, 3, 5]]) (bnd := [0, 1]) 4 false
      (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
      (by decide) (by decide) (by decide) h8
  exact fcLB_mono h9 (by omega)

/-- Gadget U5 (`G + Bridge-C_4(v)`):
    bridge edge `0`, cycle edges `1, 2, 3, 4` around `u0-u1-u2-u3-u0`;
    local clauses `[[1, 2], [2, 3], [3, 4], [0, 1, 4]]`, boundary `[0]` (`5` fresh vars `0..4`). -/
def attachBridgeC4 (base : BoolFn Nat) (xv : Nat) : BoolFn Nat :=
  attachFn base xv [[1, 2], [2, 3], [3, 4], [0, 1, 4]] [0]

/-- **Round-3 Result 4 (`U5`): Universal Bridge-`C_4` Exact Theorem (`EXACT +7`, ALL `base`).**
    Attaching a bare `C_4` by a bridge to a protected vertex raises exact complexity (`B = C = B_mon`)
    by **EXACTLY `+7`** (beating `Δ UB_match = +8` by 1 gate unconditionally!). -/
theorem universal_bridge_C4_exact {base : BoolFn Nat} {xv B : Nat}
    (hpos : PosEssential base xv) (hdisj : ∀ y < 5, ¬ DependsOn base y) (hK : 5 ≤ xv)
    (hex : ExactComplexity base B) :
    ExactComplexity (attachBridgeC4 base xv) (B + 7) := by
  have hlb : FcLB (attachBridgeC4 base xv) (B + 7) := by
    unfold attachBridgeC4
    -- `n1` (`1 = false`, `+5`): `PIN_1(2=1)` + `SPLIT_2(3)` on `[[0, 4], [3, 4]]` `[0]`
    have hn1_4 : FcLB (attachFn base xv [[0, 4], [3, 4]] [0]) (B + 4) := by
      have hsub0 : FcLB (attachFn base xv [[4]] [0]) (B + 2) :=
        attach_pin1 (K := 5) hpos hdisj hK (cl := [[4]]) (bnd := [0]) 4 true
          (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
          (by decide) (by decide) (by decide)
          (attach_pin1 (K := 5) hpos hdisj hK (cl := []) (bnd := [0]) 0 false
            (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
            (by decide) (by decide) (by decide) (attach_base hex.1))
      have hsub1 : FcLB (attachFn base xv [[0, 4]] [0]) (B + 2) :=
        attach_pin1 (K := 5) hpos hdisj hK (cl := [[0, 4]]) (bnd := [0]) 0 false
          (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
          (by decide) (by decide) (by decide)
          (attach_disjoint_cnf (K := 5) hpos hdisj hex.1 (cl := [[4]]) (by decide) (by decide))
      exact attach_split2 (K := 5) hpos hdisj hK (cl := [[0, 4], [3, 4]]) (bnd := [0]) 3
        (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hsub0 hsub1
    have hn1 : FcLB (attachFn base xv [[2], [0, 4], [3, 4]] [0]) (B + 5) :=
      attach_pin1 (K := 5) hpos hdisj hK (cl := [[2], [0, 4], [3, 4]]) (bnd := [0]) 2 true
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
        (by decide) (by decide) (by decide) hn1_4
    -- `n2` (`4 = false`, `+5`): `PIN_1(3=1)` + `SPLIT_2(2)` on `[[0, 1], [1, 2]]` `[0]`
    have hn2_4 : FcLB (attachFn base xv [[0, 1], [1, 2]] [0]) (B + 4) :=
      attach_inner_2clause_lb (K := 5) hpos hdisj hK hex.1 (a := 0) (b := 1) (w := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hn2 : FcLB (attachFn base xv [[3], [0, 1], [1, 2]] [0]) (B + 5) :=
      attach_pin1 (K := 5) hpos hdisj hK (cl := [[3], [0, 1], [1, 2]]) (bnd := [0]) 3 true
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inr (by decide)) (by decide)
        (by decide) (by decide) (by decide) hn2_4
    -- `ca1` (`1 = true`, `+4`): `PIN_1(0=0)` + `attach_disjoint_cnf [[2, 3], [3, 4]]` (+3)
    have hca1 : FcLB (attachFn base xv [[2, 3], [3, 4]] [0]) (B + 4) :=
      attach_pin1 (K := 5) hpos hdisj hK (cl := [[2, 3], [3, 4]]) (bnd := [0]) 0 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide)
        (attach_disjoint_cnf (K := 5) hpos hdisj hex.1 (cl := [[2, 3], [3, 4]]) (by decide) (by decide))
    -- `ca2` (`4 = true`, `+4`): `PIN_1(0=0)` + `attach_disjoint_cnf [[1, 2], [2, 3]]` (+3)
    have hca2 : FcLB (attachFn base xv [[1, 2], [2, 3]] [0]) (B + 4) :=
      attach_pin1 (K := 5) hpos hdisj hK (cl := [[1, 2], [2, 3]]) (bnd := [0]) 0 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide)
        (attach_disjoint_cnf (K := 5) hpos hdisj hex.1 (cl := [[1, 2], [2, 3]]) (by decide) (by decide))
    -- `caa` (`1 = true, 4 = true`, `+3`): `PIN_1(0=0)` + `attach_disjoint_cnf [[2, 3]]` (+2)
    have hcaa : FcLB (attachFn base xv [[2, 3]] [0]) (B + 3) :=
      attach_pin1 (K := 5) hpos hdisj hK (cl := [[2, 3]]) (bnd := [0]) 0 false
        (by decide) (by decide) (by decide) (by decide) (by omega) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide)
        (attach_disjoint_cnf (K := 5) hpos hdisj hex.1 (cl := [[2, 3]]) (by decide) (by decide))
    -- Close with `F1_PAIR_CASCADE` (`f1_pair_cc_rule`) on `(v1=1, a1=true), (v2=4, a2=true)`!
    exact attach_f1_pair (K := 5) (need := B + 7) hpos hdisj hK
      (cl := [[1, 2], [2, 3], [3, 4], [0, 1, 4]]) (bnd := [0]) 1 4 true true
      (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fcLB_mono hn1 (by omega)) (fcLB_mono hn2 (by omega))
      (fcLB_mono hca1 (by omega)) (fcLB_mono hca2 (by omega))
      (fcLB_mono hcaa (by omega))
  have hub : MonUB (attachBridgeC4 base xv) (B + 7) := by
    -- Local 5-gate monotone circuit: `(e1 ∧ e3) ∨ (e2 ∧ (e4 ∨ (e3 ∧ e0)))`!
    -- (Here `0=eb, 1=e0, 2=e1, 3=e2, 4=e3`.)
    have h5 : MonUB (fun env : Nat → Bool =>
        (env 1 && env 3) || (env 2 && (env 4 || (env 3 && env 0)))) 5 :=
      monUB_or (monUB_and (monUB_var 1) (monUB_var 3))
        (monUB_and (monUB_var 2) (monUB_or (monUB_var 4) (monUB_and (monUB_var 3) (monUB_var 0))))
    have hloc : MonUB (fun env : Nat → Bool => evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 4]] env) 5 := by
      refine monUB_eq h5 (fun env => ?_)
      simp only [evalCNF, evalClause, List.all_cons, List.all_nil, List.any_cons, List.any_nil]
      cases env 0 <;> cases env 1 <;> cases env 2 <;> cases env 3 <;> cases env 4 <;> rfl
    have hbase' : MonUB (fun env : Nat → Bool => base (update env xv (env xv || evalClause [0] env))) (B + 1) :=
      monUB_eq (monUB_substVar_or xv 0 hex.2.2.2.2) (fun env => by simp [evalClause])
    exact monUB_mono (monUB_and hloc hbase') (by omega)
  exact exactComplexity_of_bounds hlb hub

/-! ### Section 3: Concrete `FinGraph` Bridge-`C_4` Attachment, `Δ UB_match = +8`, & Bridge-`C_4` Star Separation `H_m^+` -/

/-- Partially protected edge-cover function of a finite graph `G` where subset `prot : Nat → Bool`
    of vertices carry external protection bits (variable `v` for `v < G.n`, edge `j` at `G.n + j`). -/
def protCoverFn (G : FinGraph) (prot : Nat → Bool) : BoolFn Nat :=
  fun env =>
    (List.range G.n).all (fun v =>
      (prot v && env v) ||
      (List.range G.edges.length).any (fun j =>
        edgeIncident (G.edges.getD j (0, 0)) v && env (G.n + j)))

theorem protCoverFn_iff (G : FinGraph) (prot : Nat → Bool) (env : Nat → Bool) :
    protCoverFn G prot env = true ↔
      ∀ v < G.n,
        (prot v = true ∧ env v = true) ∨
        ∃ (j : Nat) (hj : j < G.edges.length),
          edgeIncident (G.edges[j]'hj) v = true ∧ env (G.n + j) = true := by
  simp only [protCoverFn, List.all_eq_true, List.mem_range, Bool.or_eq_true,
             Bool.and_eq_true, List.any_eq_true]
  constructor
  · intro h v hv
    rcases h v hv with hp | ⟨j, hj, hinc, henv⟩
    · exact Or.inl hp
    · have hget : G.edges.getD j (0, 0) = G.edges[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
      rw [hget] at hinc
      exact Or.inr ⟨j, hj, hinc, henv⟩
  · intro h v hv
    rcases h v hv with hp | ⟨j, hj, hinc, henv⟩
    · exact Or.inl hp
    · have hget : G.edges.getD j (0, 0) = G.edges[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
      exact Or.inr ⟨j, hj, hget.symm ▸ hinc, henv⟩

/-- The matching-factorization upper bound `UB_match(G, prot) = 2|E| + |S| - 1 - ν(G)`. -/
noncomputable def ubMatch (G : FinGraph) (prot : Nat → Bool) : Nat :=
  2 * G.edges.length + countTrue prot G.n - 1 - G.nu

/-- Attach a bare `C_4` (4 new vertices `G.n .. G.n + 3`, 5 new edges: bridge `(v, G.n)` plus 4 cycle edges)
    to vertex `v < G.n` of ANY finite simple graph `G`. -/
def attachBridgeC4Graph (G : FinGraph) (v : Nat) (hv : v < G.n) : FinGraph where
  n := G.n + 4
  edges := G.edges ++
    [(v, G.n), (G.n, G.n + 1), (G.n + 1, G.n + 2), (G.n + 2, G.n + 3), (G.n, G.n + 3)]
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with h | h
    · have ⟨h1, h2, h3⟩ := G.wf_lt e h
      exact ⟨by omega, by omega, h3⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    refine ⟨G.wf_nodup, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                 List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩) <;> omega
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · intro h1; omega
    · intro a ha b hb hab
      subst hab
      have ⟨_, ha2, _⟩ := G.wf_lt a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with h1 | h1 <;> rcases hrev with h2 | h2
    · exact G.wf_no_rev e h1 h2
    · have ⟨ha1, ha2, _⟩ := G.wf_lt e h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h | h <;>
        (have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h; dsimp at hp1 hp2; omega)
    · have ⟨ha1, ha2, _⟩ := G.wf_lt (e.2, e.1) h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> (dsimp at ha1 ha2; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h <;>
        (have hp1 := congrArg Prod.fst h; have hp2 := congrArg Prod.snd h; dsimp at hp1 hp2; omega)

/-- Exact matching number identity: `(attachBridgeC4Graph G v hv).nu = G.nu + 2` for EVERY graph `G`! -/
theorem attachBridgeC4Graph_nu (G : FinGraph) (v : Nat) (hv : v < G.n) :
    (attachBridgeC4Graph G v hv).nu = G.nu + 2 := by
  let G' := attachBridgeC4Graph G v hv
  let E := G.edges.length
  have hE' : G'.edges.length = E + 5 := by simp [G', attachBridgeC4Graph, E]
  have hedge_old : ∀ j (hj : j < E) (hj' : j < G'.edges.length), G'.edges[j]'hj' = G.edges[j]'hj := by
    intro j hj hj'; simp [G', attachBridgeC4Graph, List.getElem_append_left hj]
  have hedge_new : ∀ k (hk : k < 5) (hj' : E + k < G'.edges.length),
      G'.edges[E + k]'hj' =
        ([(v, G.n), (G.n, G.n + 1), (G.n + 1, G.n + 2), (G.n + 2, G.n + 3), (G.n, G.n + 3)][k]'hk) := by
    intro k hk hj'
    simp only [G', attachBridgeC4Graph]
    rw [List.getElem_append_right (by omega : E ≤ E + k)]
    simp [E]
  apply Nat.le_antisymm
  · -- Upper bound: `G'.nu ≤ G.nu + 2` (every new edge hits either `G.n` or `G.n + 2`!)
    rcases exists_max_matching G' with ⟨M', hM', hlen'⟩
    let M_old := M'.filter (fun j => decide (j < E))
    let M_new := M'.filter (fun j => decide (E ≤ j))
    have hsplit : M'.length = M_old.length + M_new.length := by
      have haux : ∀ L : List Nat,
          L.length = (L.filter (fun j => decide (j < E))).length +
                     (L.filter (fun j => decide (E ≤ j))).length := by
        intro L; induction L with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.length_cons, List.filter_cons]
          by_cases ha : a < E
          · have hge : ¬ (E ≤ a) := by omega
            simp [ha, hge]; omega
          · have hge : E ≤ a := by omega
            simp [ha, hge]; omega
      exact haux M'
    have hM_old : G.IsMatching M_old := by
      refine ⟨nodup_filter _ hM'.1, fun j hj => decide_eq_true_eq.mp (List.mem_filter.mp hj).2, ?_⟩
      intro j1 hj1 j2 hj2 hne hlt1 hlt2
      have h1m := (List.mem_filter.mp hj1).1
      have h2m := (List.mem_filter.mp hj2).1
      have h1lt' : j1 < G'.edges.length := hM'.2.1 j1 h1m
      have h2lt' : j2 < G'.edges.length := hM'.2.1 j2 h2m
      have hd := hM'.2.2 j1 h1m j2 h2m hne h1lt' h2lt'
      rw [hedge_old j1 hlt1 h1lt', hedge_old j2 hlt2 h2lt'] at hd
      exact hd
    have hold_le : M_old.length ≤ G.nu := matching_le_nu hM_old
    -- Every `j ∈ M_new` is one of `E, E+1, E+4` (all incident to `G.n`) or `E+2, E+3` (both incident to `G.n + 2`)!
    have hnew_le2 : M_new.length ≤ 2 := by
      have hsub : ∀ (j : Nat) (hj : j ∈ M_new),
          edgeIncident (G'.edges[j]'(hM'.2.1 j (List.mem_filter.mp hj).1)) G.n = true ∨
          edgeIncident (G'.edges[j]'(hM'.2.1 j (List.mem_filter.mp hj).1)) (G.n + 2) = true := by
        intro j hj
        have hjm := (List.mem_filter.mp hj).1
        have hge : E ≤ j := decide_eq_true_eq.mp (List.mem_filter.mp hj).2
        have hlt := hM'.2.1 j hjm
        have hk : j - E < 5 := by omega
        have hge_e : G'.edges[j]'hlt = ([(v, G.n), (G.n, G.n + 1), (G.n + 1, G.n + 2), (G.n + 2, G.n + 3), (G.n, G.n + 3)][j - E]'hk) := by
          simp only [G', attachBridgeC4Graph]
          rw [List.getElem_append_right (by omega : E ≤ j)]
        rw [hge_e]
        have hcases : j - E = 0 ∨ j - E = 1 ∨ j - E = 2 ∨ j - E = 3 ∨ j - E = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [h, edgeIncident]
      have hno_two_inc : ∀ w, ∀ (j1 : Nat) (hj1 : j1 ∈ M_new) (j2 : Nat) (hj2 : j2 ∈ M_new), j1 ≠ j2 →
          ¬ (edgeIncident (G'.edges[j1]'(hM'.2.1 j1 (List.mem_filter.mp hj1).1)) w = true ∧
             edgeIncident (G'.edges[j2]'(hM'.2.1 j2 (List.mem_filter.mp hj2).1)) w = true) := by
        intro w j1 hj1 j2 hj2 hne ⟨hi1, hi2⟩
        have hd := hM'.2.2 j1 (List.mem_filter.mp hj1).1 j2 (List.mem_filter.mp hj2).1 hne
          (hM'.2.1 j1 (List.mem_filter.mp hj1).1) (hM'.2.1 j2 (List.mem_filter.mp hj2).1)
        rw [edgeIncident_iff] at hi1 hi2
        rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
        · exact hd.1 (h1.trans h2.symm)
        · exact hd.2.1 (h1.trans h2.symm)
        · exact hd.2.2.1 (h1.trans h2.symm)
        · exact hd.2.2.2 (h1.trans h2.symm)
      -- Pigeonhole: if `M_new` has ≥ 3 distinct elements `a, b, c`, two hit the same vertex in `{G.n, G.n + 2}`!
      cases hL : M_new with
      | nil => simp
      | cons a r1 =>
        cases r1 with
        | nil => simp
        | cons b r2 =>
          cases r2 with
          | nil => simp
          | cons c r3 =>
            exfalso
            have hndN : M_new.Nodup := nodup_filter _ hM'.1
            rw [hL, List.nodup_cons, List.nodup_cons] at hndN
            have haM : a ∈ M_new := by rw [hL]; simp
            have hbM : b ∈ M_new := by rw [hL]; simp
            have hcM : c ∈ M_new := by rw [hL]; simp
            have hab : a ≠ b := fun e => hndN.1 (e ▸ List.mem_cons_self ..)
            have hac : a ≠ c := fun e => hndN.1 (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self ..))
            have hbc : b ≠ c := fun e => hndN.2.1 (e ▸ List.mem_cons_self ..)
            rcases hsub a haM with ha1 | ha2 <;>
            rcases hsub b hbM with hb1 | hb2 <;>
            rcases hsub c hcM with hc1 | hc2
            · exact hno_two_inc G.n a haM b hbM hab ⟨ha1, hb1⟩
            · exact hno_two_inc G.n a haM b hbM hab ⟨ha1, hb1⟩
            · exact hno_two_inc G.n a haM c hcM hac ⟨ha1, hc1⟩
            · exact hno_two_inc (G.n + 2) b hbM c hcM hbc ⟨hb2, hc2⟩
            · exact hno_two_inc G.n b hbM c hcM hbc ⟨hb1, hc1⟩
            · exact hno_two_inc (G.n + 2) a haM c hcM hac ⟨ha2, hc2⟩
            · exact hno_two_inc (G.n + 2) a haM b hbM hab ⟨ha2, hb2⟩
            · exact hno_two_inc (G.n + 2) a haM b hbM hab ⟨ha2, hb2⟩
    show G'.nu ≤ G.nu + 2; omega
  · -- Lower bound: `G.nu + 2 ≤ G'.nu` (extend any max matching `M` of `G` with `(G.n, G.n+1)` and `(G.n+2, G.n+3)`!)
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    let M' := M ++ [E + 1, E + 3]
    have hM' : G'.IsMatching M' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hM.1, by simp, fun a ha b hb hab => ?_⟩
        subst hab
        have hlt := hM.2.1 a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
      · intro j hj
        rw [List.mem_append] at hj
        rcases hj with h | h
        · have := hM.2.1 j h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> omega
      · intro j1 hj1 j2 hj2 hne hlt1 hlt2
        rw [List.mem_append] at hj1 hj2
        rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2
        · have h1lt := hM.2.1 j1 h1
          have h2lt := hM.2.1 j2 h2
          rw [hedge_old j1 h1lt hlt1, hedge_old j2 h2lt hlt2]
          exact hM.2.2 j1 h1 j2 h2 hne h1lt h2lt
        · have h1lt := hM.2.1 j1 h1
          have ⟨ha1, ha2, _⟩ := G.wf_lt (G.edges[j1]'h1lt) (List.getElem_mem h1lt)
          rw [hedge_old j1 h1lt hlt1]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · rw [hedge_new 1 (by omega) hlt2]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · rw [hedge_new 3 (by omega) hlt2]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
        · have h2lt := hM.2.1 j2 h2
          have ⟨ha1, ha2, _⟩ := G.wf_lt (G.edges[j2]'h2lt) (List.getElem_mem h2lt)
          rw [hedge_old j2 h2lt hlt2]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · rw [hedge_new 1 (by omega) hlt1]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · rw [hedge_new 3 (by omega) hlt1]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hne rfl).elim
          · rw [hedge_new 1 (by omega) hlt1, hedge_new 3 (by omega) hlt2]
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · rw [hedge_new 3 (by omega) hlt1, hedge_new 1 (by omega) hlt2]
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · exact (hne rfl).elim
    have hle := matching_le_nu hM'
    simp only [M', List.length_append, List.length_cons, List.length_nil] at hle
    show G.nu + 2 ≤ G'.nu; omega

/-- Extended protection predicate for `attachBridgeC4Graph G v hv`: keeps `prot` on `< G.n`, bare (`false`) on the 4 new `C_4` vertices! -/
def extendProtBare (G : FinGraph) (prot : Nat → Bool) : Nat → Bool :=
  fun u => if u < G.n then prot u else false

/-- Exact `Δ UB_match = +8` for attaching a bare `C_4` by a bridge to a protected vertex `v` of ANY graph `G`! -/
theorem attachBridgeC4Graph_ubMatch (G : FinGraph) (prot : Nat → Bool)
    (v : Nat) (hv : v < G.n) (hprot_v : prot v = true) :
    ubMatch (attachBridgeC4Graph G v hv) (extendProtBare G prot) = ubMatch G prot + 8 := by
  have hcnt : countTrue (extendProtBare G prot) (G.n + 4) = countTrue prot G.n := by
    have hstep : ∀ k, countTrue (extendProtBare G prot) (G.n + k) = countTrue (extendProtBare G prot) G.n := by
      intro k; induction k with
      | zero => rfl
      | succ m ih =>
        rw [show G.n + (m + 1) = (G.n + m) + 1 by omega, countTrue]
        simp [extendProtBare, show ¬ (G.n + m < G.n) by omega, ih]
    rw [hstep 4]
    have hsame : ∀ m ≤ G.n, countTrue (extendProtBare G prot) m = countTrue prot m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [countTrue, extendProtBare, show k < G.n by omega, ite_true, ih (by omega)]
    exact hsame G.n (Nat.le_refl _)
  have hcnt_pos : 1 ≤ countTrue prot G.n := by
    have h := sumNat_ge_of_elem (f := fun u => if prot u = true then 1 else 0) hv
    rw [sumNat_eq_countTrue] at h; simp [hprot_v] at h; omega
  have hnu_le : G.nu ≤ G.edges.length := by
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    have hsub : ∀ j ∈ M, j ∈ List.range G.edges.length := fun j hj => List.mem_range.mpr (hM.2.1 j hj)
    have := nodup_length_le_of_subset hM.1 hsub
    rw [List.length_range] at this; omega
  unfold ubMatch
  have hE : (attachBridgeC4Graph G v hv).edges.length = G.edges.length + 5 := by
    simp [attachBridgeC4Graph]
  have hN : (attachBridgeC4Graph G v hv).n = G.n + 4 := rfl
  rw [hE, hN, hcnt, attachBridgeC4Graph_nu G v hv]
  omega

/-- Concrete `FinGraph` version of `universal_bridge_C4_exact`:
    attaching a bare `C_4` by a bridge to ANY protected vertex `v` of ANY graph `G`
    raises exact 3-basis complexity (`B = C = B_mon`) by **EXACTLY `+7`**
    (while `ubMatch` increases by **EXACTLY `+8`**!). -/
theorem universal_bridge_C4_graph_exact (G : FinGraph) (prot : Nat → Bool)
    (v : Nat) (hv : v < G.n) (hprot_v : prot v = true)
    (hpos : PosEssential (protCoverFn G prot) v)
    {B : Nat} (hex : ExactComplexity (protCoverFn G prot) B) :
    ExactComplexity (protCoverFn (attachBridgeC4Graph G v hv) (extendProtBare G prot)) (B + 7) ∧
    PosEssential (protCoverFn (attachBridgeC4Graph G v hv) (extendProtBare G prot)) v := by
  let G' := attachBridgeC4Graph G v hv
  let prot' := extendProtBare G prot
  -- Shift `base` variables by `+5` so gadget variables sit cleanly in `0..4`!
  let baseShift : BoolFn Nat := fun env => protCoverFn G prot (fun y => env (y + 5))
  have hdisj : ∀ y < 5, ¬ DependsOn baseShift y := by
    intro y hy ⟨env, hne⟩
    apply hne
    have heq : (fun z => update env y false (z + 5)) = (fun z => update env y true (z + 5)) := by
      funext z; simp [update, show z + 5 ≠ y by omega]
    dsimp only [baseShift]; rw [heq]
  have hpos_shift : PosEssential baseShift (v + 5) := by
    rcases hpos with ⟨e0, h0, h1⟩
    refine ⟨fun u => e0 (u - 5), ?_, ?_⟩
    · dsimp only [baseShift]
      have heq : (fun y => update (fun u => e0 (u - 5)) (v + 5) false (y + 5)) = update e0 v false := by
        funext y; by_cases hyv : y = v <;> simp [update, hyv]
      rw [heq]; exact h0
    · dsimp only [baseShift]
      have heq : (fun y => update (fun u => e0 (u - 5)) (v + 5) true (y + 5)) = update e0 v true := by
        funext y; by_cases hyv : y = v <;> simp [update, hyv]
      rw [heq]; exact h1
  have hex_shift : ExactComplexity baseShift B := by
    apply exactComplexity_of_bounds
    · exact fcLB_of_var_equiv (fun y => y - 5) hex.1 (fun _ => rfl)
    · exact monUB_of_var_map (fun y => y + 5) hex.2.2.2.2 (fun _ => rfl)
  have hex_att : ExactComplexity (attachBridgeC4 baseShift (v + 5)) (B + 7) :=
    universal_bridge_C4_exact hpos_shift hdisj (by omega) hex_shift
  -- Explicit bijection between `protCoverFn G' prot'` and `attachBridgeC4 baseShift (v + 5)`!
  -- Map `φ_to_att` (from `attachBridgeC4` var index `z` to `G'` var index):
  --   `z < 5` (gadget edge `z`)      ↦ `G'.n + (G.edges.length + z)`
  --   `5 ≤ z < G.n + 5` (old vertex) ↦ `z - 5`
  --   `G.n + 5 ≤ z` (old edge)       ↦ `G'.n + (z - 5 - G.n)`
  let φ : Nat → Nat := fun z =>
    if z < 5 then G'.n + G.edges.length + z
    else if z < G.n + 5 then z - 5
    else G'.n + (z - (G.n + 5))
  -- Inverse map `ψ` (from `G'` var index `u` to `attachBridgeC4` var index):
  --   `u < G.n` (old vertex)                   ↦ `u + 5`
  --   `G.n ≤ u < G'.n` (unused bare C_4 bit)   ↦ `0` (unused)
  --   `G'.n ≤ u < G'.n + E` (old edge)         ↦ `5 + G.n + (u - G'.n)`
  --   `G'.n + E ≤ u < G'.n + E + 5` (new edge) ↦ `u - (G'.n + E)`
  let ψ : Nat → Nat := fun u =>
    if u < G.n then u + 5
    else if u < G'.n then 0
    else if u < G'.n + G.edges.length then G.n + 5 + (u - G'.n)
    else u - (G'.n + G.edges.length)
  have hE' : G'.edges.length = G.edges.length + 5 := by simp [G', attachBridgeC4Graph]
  have hN' : G'.n = G.n + 4 := rfl
  have hedge_old : ∀ j (hj : j < G.edges.length) (hj' : j < G'.edges.length),
      G'.edges[j]'hj' = G.edges[j]'hj := fun j hj _ => by
    simp [G', attachBridgeC4Graph, List.getElem_append_left hj]
  have hedge_new : ∀ (j : Nat) (hj' : j < G'.edges.length) (hge : G.edges.length ≤ j),
      G'.edges[j]'hj' =
        ([(v, G.n), (G.n, G.n + 1), (G.n + 1, G.n + 2), (G.n + 2, G.n + 3), (G.n, G.n + 3)][j - G.edges.length]'(by simp; omega)) := by
    intro j hj' hge
    simp only [G', attachBridgeC4Graph]
    rw [List.getElem_append_right hge]
  -- Master equivalence: `∀ env, protCoverFn G' prot' env = attachBridgeC4 baseShift (v + 5) (fun z => env (φ z))`!
  have heq_fwd : ∀ env, protCoverFn G' prot' env = attachBridgeC4 baseShift (v + 5) (fun z => env (φ z)) := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [protCoverFn_iff]
    simp only [attachBridgeC4, attachFn, baseShift, Bool.and_eq_true, evalCNF, evalClause,
               List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    rw [protCoverFn_iff]
    have hφ_g : ∀ k < 5, φ k = G'.n + G.edges.length + k := fun k hk => by simp [φ, hk]
    have hφ_v : ∀ u < G.n, φ (u + 5) = u := fun u hu => by
      simp [φ, show ¬ (u + 5 < 5) by omega, show u + 5 < G.n + 5 by omega]
    have hφ_e : ∀ j, φ (G.n + j + 5) = G'.n + j := fun j => by
      simp [φ, show ¬ (G.n + j + 5 < 5) by omega, show ¬ (G.n + j + 5 < G.n + 5) by omega,
            show G.n + j + 5 - (G.n + 5) = j by omega]
    constructor
    · intro h
      -- 1. Extract the 4 local `C_4` vertex clauses (`G.n .. G.n + 3`)
      have hnew_cov : ∀ (k : Nat), k < 4 →
          ∃ (j : Nat) (hj : j < G'.edges.length),
            edgeIncident (G'.edges[j]'hj) (G.n + k) = true ∧ env (G'.n + j) = true := by
        intro k hk
        rcases h (G.n + k) (by omega) with ⟨hp, _⟩ | hex_j
        · simp [prot', extendProtBare, show ¬ (G.n + k < G.n) by omega] at hp
        · exact hex_j
      have honly_new : ∀ (k : Nat) (j : Nat) (hj : j < G'.edges.length),
          edgeIncident (G'.edges[j]'hj) (G.n + k) = true → G.edges.length ≤ j := by
        intro k j hj hinc
        apply Classical.byContradiction; intro hlt
        have hlt' : j < G.edges.length := by omega
        rw [hedge_old j hlt' hj] at hinc
        have ⟨h1, h2, _⟩ := G.wf_lt (G.edges[j]'hlt') (List.getElem_mem hlt')
        rw [edgeIncident_iff] at hinc; omega
      have hc0 : (env (φ 0) || (env (φ 1) || env (φ 4))) = true := by
        rcases hnew_cov 0 (by omega) with ⟨j, hj, hinc, henv⟩
        have hge := honly_new 0 j hj hinc
        rw [hedge_new j hj hge] at hinc
        have hcs : j - G.edges.length = 0 ∨ j - G.edges.length = 1 ∨ j - G.edges.length = 2 ∨
                   j - G.edges.length = 3 ∨ j - G.edges.length = 4 := by omega
        rcases hcs with h' | h' | h' | h' | h' <;>
          simp [h', edgeIncident] at hinc <;>
          try omega
        · rw [hφ_g 0 (by omega)]; have : G'.n + G.edges.length + 0 = G'.n + j := by omega
          rw [this, henv]; rfl
        · rw [hφ_g 1 (by omega)]; have : G'.n + G.edges.length + 1 = G'.n + j := by omega
          rw [this, henv]; simp
        · rw [hφ_g 4 (by omega)]; have : G'.n + G.edges.length + 4 = G'.n + j := by omega
          rw [this, henv]; simp
      have hc1 : (env (φ 1) || env (φ 2)) = true := by
        rcases hnew_cov 1 (by omega) with ⟨j, hj, hinc, henv⟩
        have hge := honly_new 1 j hj hinc
        rw [hedge_new j hj hge] at hinc
        have hcs : j - G.edges.length = 0 ∨ j - G.edges.length = 1 ∨ j - G.edges.length = 2 ∨
                   j - G.edges.length = 3 ∨ j - G.edges.length = 4 := by omega
        rcases hcs with h' | h' | h' | h' | h' <;>
          simp [h', edgeIncident] at hinc <;>
          try omega
        · rw [hφ_g 1 (by omega)]; have : G'.n + G.edges.length + 1 = G'.n + j := by omega
          rw [this, henv]; rfl
        · rw [hφ_g 2 (by omega)]; have : G'.n + G.edges.length + 2 = G'.n + j := by omega
          rw [this, henv]; simp
      have hc2 : (env (φ 2) || env (φ 3)) = true := by
        rcases hnew_cov 2 (by omega) with ⟨j, hj, hinc, henv⟩
        have hge := honly_new 2 j hj hinc
        rw [hedge_new j hj hge] at hinc
        have hcs : j - G.edges.length = 0 ∨ j - G.edges.length = 1 ∨ j - G.edges.length = 2 ∨
                   j - G.edges.length = 3 ∨ j - G.edges.length = 4 := by omega
        rcases hcs with h' | h' | h' | h' | h' <;>
          simp [h', edgeIncident] at hinc <;>
          try omega
        · rw [hφ_g 2 (by omega)]; have : G'.n + G.edges.length + 2 = G'.n + j := by omega
          rw [this, henv]; rfl
        · rw [hφ_g 3 (by omega)]; have : G'.n + G.edges.length + 3 = G'.n + j := by omega
          rw [this, henv]; simp
      have hc3 : (env (φ 3) || env (φ 4)) = true := by
        rcases hnew_cov 3 (by omega) with ⟨j, hj, hinc, henv⟩
        have hge := honly_new 3 j hj hinc
        rw [hedge_new j hj hge] at hinc
        have hcs : j - G.edges.length = 0 ∨ j - G.edges.length = 1 ∨ j - G.edges.length = 2 ∨
                   j - G.edges.length = 3 ∨ j - G.edges.length = 4 := by omega
        rcases hcs with h' | h' | h' | h' | h' <;>
          simp [h', edgeIncident] at hinc <;>
          try omega
        · rw [hφ_g 3 (by omega)]; have : G'.n + G.edges.length + 3 = G'.n + j := by omega
          rw [this, henv]; rfl
        · rw [hφ_g 4 (by omega)]; have : G'.n + G.edges.length + 4 = G'.n + j := by omega
          rw [this, henv]; simp
      refine ⟨⟨hc1, hc2, hc3, hc0⟩, fun u hu => ?_⟩
      -- 2. Old vertices `u < G.n`
      rcases h u (by omega) with ⟨hp, hu_ev⟩ | ⟨j, hj, hinc, henv⟩
      · simp only [prot', extendProtBare, hu, ite_true] at hp
        left
        refine ⟨hp, ?_⟩
        by_cases huv : u = v
        · subst huv; simp [update_same, hφ_v u hu, hu_ev]
        · simp [update_other _ (show u + 5 ≠ v + 5 by omega), hφ_v u hu, hu_ev]
      · by_cases hlt : j < G.edges.length
        · rw [hedge_old j hlt hj] at hinc
          right
          refine ⟨j, hlt, hinc, ?_⟩
          rw [update_other _ (show G.n + j + 5 ≠ v + 5 by omega), hφ_e j]
          exact henv
        · rw [hedge_new j hj (by omega)] at hinc
          have hcs : j - G.edges.length = 0 ∨ j - G.edges.length = 1 ∨ j - G.edges.length = 2 ∨
                     j - G.edges.length = 3 ∨ j - G.edges.length = 4 := by omega
          rcases hcs with h' | h' | h' | h' | h' <;>
            simp [h', edgeIncident] at hinc <;>
            try omega
          -- Must be the bridge edge `j = G.edges.length` at vertex `u = v`!
          have huv : u = v := by omega
          subst huv
          left
          refine ⟨hprot_v, ?_⟩
          simp only [update_same, Bool.or_eq_true]
          right
          rw [hφ_g 0 (by omega)]
          have : G'.n + G.edges.length + 0 = G'.n + j := by omega
          rw [this]; exact henv
    · rintro ⟨hcl_c4, hbase_ok⟩ u hu
      by_cases huG : u < G.n
      · rcases hbase_ok u huG with ⟨hp, hu_ev⟩ | ⟨j, hj, hinc, henv⟩
        · by_cases huv : u = v
          · subst huv
            simp only [update_same, Bool.or_eq_true] at hu_ev
            rcases hu_ev with hv_ev | hb_ev
            · rw [hφ_v u huG] at hv_ev
              exact Or.inl ⟨by simp [prot', extendProtBare, huG, hp], hv_ev⟩
            · rw [hφ_g 0 (by omega)] at hb_ev
              right
              refine ⟨G.edges.length, by omega, ?_, by simpa using hb_ev⟩
              rw [hedge_new G.edges.length (by omega) (Nat.le_refl _)]
              simp [edgeIncident]
          · rw [update_other _ (show u + 5 ≠ v + 5 by omega), hφ_v u huG] at hu_ev
            exact Or.inl ⟨by simp [prot', extendProtBare, huG, hp], hu_ev⟩
        · rw [update_other _ (show G.n + j + 5 ≠ v + 5 by omega), hφ_e j] at henv
          right
          refine ⟨j, by omega, ?_, henv⟩
          rw [hedge_old j hj]; exact hinc
      · -- New `C_4` vertex `u ∈ {G.n, G.n + 1, G.n + 2, G.n + 3}`
        simp only [Bool.or_eq_true] at hcl_c4
        rcases hcl_c4 with ⟨hc1, hc2, hc3, hc0⟩
        have hcs : u = G.n ∨ u = G.n + 1 ∨ u = G.n + 2 ∨ u = G.n + 3 := by omega
        right
        rcases hcs with rfl | rfl | rfl | rfl
        · rcases hc0 with h0 | h1 | h4
          · rw [hφ_g 0 (by omega)] at h0
            refine ⟨G.edges.length + 0, by omega, ?_, h0⟩
            rw [hedge_new (G.edges.length + 0) (by omega) (by omega)]; simp [edgeIncident]
          · rw [hφ_g 1 (by omega)] at h1
            refine ⟨G.edges.length + 1, by omega, ?_, h1⟩
            rw [hedge_new (G.edges.length + 1) (by omega) (by omega)]; simp [edgeIncident]
          · rw [hφ_g 4 (by omega)] at h4
            refine ⟨G.edges.length + 4, by omega, ?_, h4⟩
            rw [hedge_new (G.edges.length + 4) (by omega) (by omega)]; simp [edgeIncident]
        · rcases hc1 with h1 | h2
          · rw [hφ_g 1 (by omega)] at h1
            refine ⟨G.edges.length + 1, by omega, ?_, h1⟩
            rw [hedge_new (G.edges.length + 1) (by omega) (by omega)]; simp [edgeIncident]
          · rw [hφ_g 2 (by omega)] at h2
            refine ⟨G.edges.length + 2, by omega, ?_, h2⟩
            rw [hedge_new (G.edges.length + 2) (by omega) (by omega)]; simp [edgeIncident]
        · rcases hc2 with h2 | h3
          · rw [hφ_g 2 (by omega)] at h2
            refine ⟨G.edges.length + 2, by omega, ?_, h2⟩
            rw [hedge_new (G.edges.length + 2) (by omega) (by omega)]; simp [edgeIncident]
          · rw [hφ_g 3 (by omega)] at h3
            refine ⟨G.edges.length + 3, by omega, ?_, h3⟩
            rw [hedge_new (G.edges.length + 3) (by omega) (by omega)]; simp [edgeIncident]
        · rcases hc3 with h3 | h4
          · rw [hφ_g 3 (by omega)] at h3
            refine ⟨G.edges.length + 3, by omega, ?_, h3⟩
            rw [hedge_new (G.edges.length + 3) (by omega) (by omega)]; simp [edgeIncident]
          · rw [hφ_g 4 (by omega)] at h4
            refine ⟨G.edges.length + 4, by omega, ?_, h4⟩
            rw [hedge_new (G.edges.length + 4) (by omega) (by omega)]; simp [edgeIncident]
  have heq_bwd : ∀ env, protCoverFn G' prot' (fun u => env (ψ u)) = attachBridgeC4 baseShift (v + 5) env := by
    intro env
    rw [heq_fwd]
    simp only [attachBridgeC4, attachFn, baseShift]
    have h5_id : ∀ z < 5, ψ (φ z) = z := fun z hz => by
      simp [φ, ψ, hz, show ¬ (G'.n + G.edges.length + z < G.n) by omega,
            show ¬ (G'.n + G.edges.length + z < G'.n) by omega,
            show ¬ (G'.n + G.edges.length + z < G'.n + G.edges.length) by omega]
    have hcl_eq : evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 4]] (fun z => env (ψ (φ z))) =
                  evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 4]] env := by
      simp [evalCNF, evalClause, h5_id 0 (by omega), h5_id 1 (by omega), h5_id 2 (by omega),
            h5_id 3 (by omega), h5_id 4 (by omega)]
    have hbnd_eq : evalClause [0] (fun z => env (ψ (φ z))) = evalClause [0] env := by
      simp [evalClause, h5_id 0 (by omega)]
    have hbase_eq : protCoverFn G prot (fun y => update (fun z => env (ψ (φ z))) (v + 5)
        (env (ψ (φ (v + 5))) || evalClause [0] (fun z => env (ψ (φ z)))) (y + 5)) =
        protCoverFn G prot (fun y => update env (v + 5) (env (v + 5) || evalClause [0] env) (y + 5)) := by
      apply Bool.eq_iff_iff.mpr; rw [protCoverFn_iff, protCoverFn_iff]
      have hv_id : ψ (φ (v + 5)) = v + 5 := by
        simp [φ, ψ, show ¬ (v + 5 < 5) by omega, show v + 5 < G.n + 5 by omega, hv]
      have hu_id : ∀ u < G.n, ψ (φ (u + 5)) = u + 5 := fun u hu => by
        simp [φ, ψ, show ¬ (u + 5 < 5) by omega, show u + 5 < G.n + 5 by omega, hu]
      have hj_id : ∀ j < G.edges.length, ψ (φ (G.n + j + 5)) = G.n + j + 5 := by
        intro j hj
        have h1 : φ (G.n + j + 5) = G'.n + j := by
          simp [φ, show ¬ (G.n + j + 5 < 5) by omega, show ¬ (G.n + j + 5 < G.n + 5) by omega,
                show G.n + j + 5 - (G.n + 5) = j by omega]
        rw [h1]
        simp [ψ, show ¬ (G'.n + j < G.n) by omega, show ¬ (G'.n + j < G'.n) by omega,
              show G'.n + j < G'.n + G.edges.length by omega]
        omega
      rw [hv_id, hbnd_eq]
      constructor <;> intro h u hu
      · rcases h u hu with ⟨hp, hu_ev⟩ | ⟨j, hj, hinc, henv⟩
        · left; refine ⟨hp, ?_⟩
          by_cases huv : u = v
          · subst huv; simpa [update_same] using hu_ev
          · simpa [update_other _ (show u + 5 ≠ v + 5 by omega), hu_id u hu] using hu_ev
        · right; refine ⟨j, hj, hinc, ?_⟩
          simpa [update_other _ (show G.n + j + 5 ≠ v + 5 by omega), hj_id j hj] using henv
      · rcases h u hu with ⟨hp, hu_ev⟩ | ⟨j, hj, hinc, henv⟩
        · left; refine ⟨hp, ?_⟩
          by_cases huv : u = v
          · subst huv; simpa [update_same] using hu_ev
          · simpa [update_other _ (show u + 5 ≠ v + 5 by omega), hu_id u hu] using hu_ev
        · right; refine ⟨j, hj, hinc, ?_⟩
          simpa [update_other _ (show G.n + j + 5 ≠ v + 5 by omega), hj_id j hj] using henv
    rw [hcl_eq, hbase_eq]
  refine ⟨?_, ?_⟩
  · apply exactComplexity_of_bounds
    · exact fcLB_of_var_equiv ψ hex_att.1 heq_bwd
    · exact monUB_of_var_map φ hex_att.2.2.2.2 heq_fwd
  · -- Preserve `PosEssential` at vertex `v`!
    rcases hpos with ⟨e0, h0, h1⟩
    let e' : Nat → Bool := fun u =>
      if u < G.n then e0 u
      else if u < G'.n then false
      else if u < G'.n + G.edges.length then e0 (G.n + (u - G'.n))
      else if u = G'.n + G.edges.length then false
      else true
    have hpt : ∀ (b : Bool),
        attachBridgeC4 baseShift (v + 5) (fun z => update e' v b (φ z)) =
        protCoverFn G prot (update e0 v b) := by
      intro b
      have hφ_g : ∀ k < 5, φ k = G'.n + G.edges.length + k := fun k hk => by simp [φ, hk]
      have hcl_t : evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 4]] (fun z => update e' v b (φ z)) = true := by
        simp [evalCNF, evalClause, hφ_g 0 (by omega), hφ_g 1 (by omega), hφ_g 2 (by omega),
              hφ_g 3 (by omega), hφ_g 4 (by omega), update, e',
              show G'.n + G.edges.length + 1 ≠ v by omega,
              show G'.n + G.edges.length + 2 ≠ v by omega,
              show G'.n + G.edges.length + 3 ≠ v by omega,
              show G'.n + G.edges.length + 4 ≠ v by omega,
              show ¬ (G'.n + G.edges.length + 1 < G.n) by omega,
              show ¬ (G'.n + G.edges.length + 1 < G'.n) by omega,
              show ¬ (G'.n + G.edges.length + 1 < G'.n + G.edges.length) by omega,
              show ¬ (G'.n + G.edges.length + 3 < G.n) by omega,
              show ¬ (G'.n + G.edges.length + 3 < G'.n) by omega,
              show ¬ (G'.n + G.edges.length + 3 < G'.n + G.edges.length) by omega]
      have hb0_f : evalClause [0] (fun z => update e' v b (φ z)) = false := by
        simp [evalClause, hφ_g 0 (by omega), update, e',
              show G'.n + G.edges.length ≠ v by omega,
              show ¬ (G'.n + G.edges.length < G.n) by omega,
              show ¬ (G'.n + G.edges.length < G'.n) by omega,
              show ¬ (G'.n + G.edges.length < G'.n + G.edges.length) by omega]
      simp only [attachBridgeC4, attachFn, baseShift, hcl_t, hb0_f, Bool.true_and, Bool.or_false]
      apply Bool.eq_iff_iff.mpr; rw [protCoverFn_iff, protCoverFn_iff]
      have hv_eq : update e' v b (φ (v + 5)) = b := by
        have hφv : φ (v + 5) = v := by simp [φ, show ¬ (v + 5 < 5) by omega, show v + 5 < G.n + 5 by omega]
        rw [hφv, update_same]
      have hu_eq : ∀ u < G.n,
          update (fun z => update e' v b (φ z)) (v + 5) (update e' v b (φ (v + 5))) (u + 5) =
          update e0 v b u := by
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [update_same, hv_eq]
        · have hφu : φ (u + 5) = u := by simp [φ, show ¬ (u + 5 < 5) by omega, show u + 5 < G.n + 5 by omega]
          simp [update_other _ (show u + 5 ≠ v + 5 by omega), hφu, update_other _ huv, e', hu]
      have hj_eq : ∀ j < G.edges.length,
          update (fun z => update e' v b (φ z)) (v + 5) (update e' v b (φ (v + 5))) (G.n + j + 5) =
          update e0 v b (G.n + j) := by
        intro j hj
        have hφe : φ (G.n + j + 5) = G'.n + j := by
          simp [φ, show ¬ (G.n + j + 5 < 5) by omega, show ¬ (G.n + j + 5 < G.n + 5) by omega,
                show G.n + j + 5 - (G.n + 5) = j by omega]
        rw [update_other _ (show G.n + j + 5 ≠ v + 5 by omega), hφe,
            update_other _ (show G'.n + j ≠ v by omega),
            update_other _ (show G.n + j ≠ v by omega)]
        simp [e', show ¬ (G'.n + j < G.n) by omega, show ¬ (G'.n + j < G'.n) by omega,
              show G'.n + j < G'.n + G.edges.length by omega]
      constructor <;> intro h u hu
      · rcases h u hu with ⟨hp, huv⟩ | ⟨j, hj, hinc, henv⟩
        · exact Or.inl ⟨hp, hu_eq u hu ▸ huv⟩
        · exact Or.inr ⟨j, hj, hinc, hj_eq j hj ▸ henv⟩
      · rcases h u hu with ⟨hp, huv⟩ | ⟨j, hj, hinc, henv⟩
        · exact Or.inl ⟨hp, (hu_eq u hu).symm ▸ huv⟩
        · exact Or.inr ⟨j, hj, hinc, (hj_eq j hj).symm ▸ henv⟩
    refine ⟨e', ?_, ?_⟩
    · rw [heq_fwd, hpt false, h0]
    · rw [heq_fwd, hpt true, h1]

private def bridgeC4StarGraphAux : (m : Nat) → { G : FinGraph // G.n = 4 * m + 1 }
  | 0 => ⟨{ n := 1, edges := [], wf_lt := by simp, wf_nodup := List.nodup_nil, wf_no_rev := by simp }, rfl⟩
  | m + 1 =>
    let prev := bridgeC4StarGraphAux m
    ⟨attachBridgeC4Graph prev.1 0 (by rw [prev.2]; omega), by
      show prev.1.n + 4 = 4 * (m + 1) + 1; rw [prev.2]; omega⟩

/-- The connected **Bridge-`C_4` Star** `H_m^+`: hub vertex `0` (protected) with `m` disjoint bare `C_4`s
    attached via bridges to vertex `0` (`|V| = 4m + 1`, `|E| = 5m`, `ν = 2m`). -/
def bridgeC4StarGraph (m : Nat) : FinGraph := (bridgeC4StarGraphAux m).1

theorem bridgeC4StarGraph_n (m : Nat) : (bridgeC4StarGraph m).n = 4 * m + 1 :=
  (bridgeC4StarGraphAux m).2

theorem bridgeC4StarGraph_succ (m : Nat) :
    bridgeC4StarGraph (m + 1) = attachBridgeC4Graph (bridgeC4StarGraph m) 0 (by rw [bridgeC4StarGraph_n]; omega) := rfl

theorem bridgeC4StarGraph_edges_length (m : Nat) : (bridgeC4StarGraph m).edges.length = 5 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [bridgeC4StarGraph_succ]
    simp only [attachBridgeC4Graph, List.length_append, List.length_cons, List.length_nil, ih]; omega

theorem bridgeC4StarGraph_nu (m : Nat) : (bridgeC4StarGraph m).nu = 2 * m := by
  induction m with
  | zero =>
    apply Nat.le_antisymm
    · rcases exists_max_matching (bridgeC4StarGraph 0) with ⟨M, hM, hlen⟩
      cases M with
      | nil => simp at hlen; omega
      | cons a _ =>
        have := hM.2.1 a (List.mem_cons_self ..)
        simp [bridgeC4StarGraph, bridgeC4StarGraphAux] at this
    · exact Nat.zero_le _
  | succ k ih =>
    rw [bridgeC4StarGraph_succ, attachBridgeC4Graph_nu, ih]; omega

/-- **Round-3 Result 4 (Corollary: Unbounded `Ω(|V|)` Connected Separation from `UB_match`):**
    For EVERY `m ≥ 1`, the connected Bridge-`C_4` Star `H_m^+` (`|V| = 4m + 1`, `|E| = 5m`, `ν = 2m`)
    satisfies:
    1. `ExactComplexity (protCoverFn (bridgeC4StarGraph m) (· == 0)) (7 * m)` (`B = C = B_mon = 7m`),
    2. `ubMatch (bridgeC4StarGraph m) (· == 0) = 8 * m`,
    3. Strictly separated by `8 * m - 7 * m = m = (|V| - 1) / 4`! -/
theorem bridge_C4_star_separation (m : Nat) (hm : 1 ≤ m) :
    ExactComplexity (protCoverFn (bridgeC4StarGraph m) (fun v => v == 0)) (7 * m) ∧
    ubMatch (bridgeC4StarGraph m) (fun v => v == 0) = 8 * m ∧
    (bridgeC4StarGraph m).n = 4 * m + 1 ∧
    7 * m < ubMatch (bridgeC4StarGraph m) (fun v => v == 0) := by
  have hind : ∀ k : Nat,
      ExactComplexity (protCoverFn (bridgeC4StarGraph k) (fun v => v == 0)) (7 * k) ∧
      PosEssential (protCoverFn (bridgeC4StarGraph k) (fun v => v == 0)) 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : protCoverFn (bridgeC4StarGraph 0) (fun v => v == 0) = fun env => env 0 := by
        funext env; simp [protCoverFn, bridgeC4StarGraph, bridgeC4StarGraphAux]
      rw [h0]
      refine ⟨exactComplexity_of_bounds (fcLB_zero _) (monUB_var 0),
              ⟨fun _ => false, by simp [update_same], by simp [update_same]⟩⟩
    | succ k ih =>
      have hprot_eq : extendProtBare (bridgeC4StarGraph k) (fun v => v == 0) = (fun v => v == 0) := by
        funext u
        by_cases hu : u = 0
        · subst hu; simp [extendProtBare, bridgeC4StarGraph_n]
        · by_cases hlt : u < (bridgeC4StarGraph k).n <;> simp [extendProtBare, hlt, hu]
      have hstep := universal_bridge_C4_graph_exact (bridgeC4StarGraph k) (fun v => v == 0) 0
        (by rw [bridgeC4StarGraph_n]; omega) rfl ih.2 ih.1
      rw [hprot_eq] at hstep
      rw [bridgeC4StarGraph_succ]
      simpa [show 7 * k + 7 = 7 * (k + 1) by omega] using hstep
  have hub_eq : ubMatch (bridgeC4StarGraph m) (fun v => v == 0) = 8 * m := by
    unfold ubMatch
    have hcnt : countTrue (fun v => v == 0) (bridgeC4StarGraph m).n = 1 := by
      have haux : ∀ k, 1 ≤ k → countTrue (fun v => v == 0) k = 1 := by
        intro k; induction k with
        | zero => omega
        | succ t ih =>
          intro _
          by_cases ht : t = 0
          · subst ht; rfl
          · simp [countTrue, ht, ih (by omega)]
      exact haux _ (by rw [bridgeC4StarGraph_n]; omega)
    rw [bridgeC4StarGraph_edges_length, hcnt, bridgeC4StarGraph_nu]
    omega
  refine ⟨(hind m).1, hub_eq, bridgeC4StarGraph_n m, by omega⟩

end FcKernel
